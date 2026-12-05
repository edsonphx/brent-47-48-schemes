#!/usr/bin/env node
// Independent exact restricted chart and tangent replay. No Lean or archived code.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const pins={
  "verification/lwh-laurent.npy": "d8684b12334e95bba5ff2958c3bd6223e7ade258",
  "verification/rational12.json": "ef917ac53b7467e4c215a70b36a6904bb8ca4579",
  "verification/rational-chart2.json": "5161a7142aaa535e2ffbbda27ec59bffc16601b8",
  "verification/rational-chart3.json": "0637d5c94fd2abe3a43e221d234012fb3b18ae33",
  "verification/rational-chart4.json": "3f59da5a47be7a3c743e4e81f220f0801f895ed8",
  "verification/dps48-external-curve-Q.json": "369900b9f6fb1a47892e5a563f595eeb119628ef",
  "verification/dps48-external-Q.json": "8eed5389d1b444dfcf056663260374146beb02b4",
  "verification/dps48-external-quarter-Q.json": "3fb8d2fd7d2bb7a928ef834f52d77377c53946a2",
  "verification/results.jsonl": "3a5fc5da1ebd73ebcddb509cd36d24ac8fd6a944"
};
function replay(rawBytes,charts,section,atTwo,atQuarter,recorded){
 const check=(ok,m)=>{if(!ok)throw Error(m)};
 const v=new DataView(rawBytes.buffer,rawBytes.byteOffset,rawBytes.byteLength);
 check(rawBytes[0]===147&&String.fromCharCode(...rawBytes.slice(1,6))==="NUMPY"&&rawBytes[6]===1&&rawBytes[7]===0,"NPY header");
 const off=10+v.getUint16(8,true),header=String.fromCharCode(...rawBytes.slice(10,off));
 check(header.includes("'descr': '<i8'")&&header.includes("'fortran_order': False")&&header.includes("'shape': (3, 48, 3, 16)")&&rawBytes.length===off+3*2304*8,"NPY shape");
 const raw=Array.from({length:3},(_,m)=>Array.from({length:2304},(_,i)=>v.getBigInt64(off+8*(m*2304+i),true)));
 const groups=[[4,17,34,40],[9,25,28,35],[12,19,22,32],[15,38,44,48]],supports=[...Array(4)].map((_,i)=>groups.filter((_,j)=>j!==3-i).flat());
 const core=new Set(groups.flat()),active=[5,6,8,10,11,13,16,18,20,23,24,26,36,37,41,46];
 const checkSupport=(inds)=>check(JSON.stringify([...new Set(inds.map(i=>Math.floor(i/48)+1).filter(i=>!core.has(i)))].sort((a,b)=>a-b))===JSON.stringify(active),"external support");
 const add=(a,b)=>a.map((x,i)=>x+b[i]),scaled=(a,s)=>a.map(x=>x*s);
 const D2=raw[0].map((x,i)=>x+2n*raw[1][i]+4n*raw[2][i]),Dq=raw[0].map((x,i)=>16n*x+4n*raw[1][i]+raw[2][i]);
 const target=Array.from({length:4096},(_,i)=>{let a=i>>8,b=(i>>4)&15,c=i&15;return a%4===b>>2&&a>>2===c>>2&&b%4===c%4?1n:0n});
 const nz=a=>a.map((x,i)=>[i,x]).filter(x=>x[1]!==0n);
 function contract(a,b,c,out){for(let s=0;s<48;s++){let A=nz(a.slice(s*48,s*48+16)),B=nz(b.slice(s*48+16,s*48+32)),C=nz(c.slice(s*48+32,s*48+48));for(const [i,x] of A)for(const [j,y] of B){let xy=x*y;for(const [k,z] of C)out[256*i+16*j+k]+=xy*z}}}
 function tensor(a){let out=Array(4096).fill(0n);contract(a,a,a,out);return out}
 function differential(a,b){let out=Array(4096).fill(0n);contract(b,a,a,out);contract(a,b,a,out);contract(a,a,b,out);return out}
 function assertTensor(a,scale,label){check(tensor(a).every((x,i)=>x===scale*target[i]),label)}
 assertTensor(D2,16n**3n,"D2 tensor");assertTensor(Dq,32n**3n,"quarter tensor");
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};const lcm=(a,b)=>a/gcd(a,b)*b;
 const frac=s=>{const [n,d="1"]=String(s).split("/");let a=BigInt(n),b=BigInt(d);check(b>0n,"denominator");return [a,b]};
 const evalPoly=(p,t)=>p.reduceRight((a,b)=>a*t+b,0n);
 const snapshots=[],chartResults=[];
 for(let j=0;j<4;j++){
  let chart=charts[j];check(JSON.stringify(chart.support_1based)===JSON.stringify(supports[j])&&chart.factor_scale===16&&chart.numerators.length===576,"chart source inventory");
  const all=[chart.denominator,...chart.numerators].map(p=>p.map(frac)),denom=all.flat().reduce((a,[n,d])=>lcm(a,d),1n);
  const [den,...nums]=all.map(p=>p.map(([n,d])=>n*(denom/d)));
  const degree=Math.max(den.length-1,...nums.map(p=>p.length-1));
  function at(t){const d=evalPoly(den,t),a=scaled(D2,d);for(let k=0;k<12;k++)for(let i=0;i<48;i++)a[(supports[j][k]-1)*48+i]=evalPoly(nums[k*48+i],t);return [d,a]}
  const [d0,a0]=at(0n);check(d0!==0n&&a0.every((x,i)=>x===d0*D2[i]),"anchor");
  for(let t=0;t<=3*degree;t++){let [d,a]=at(BigInt(t));assertTensor(a,(16n*d)**3n,"chart "+j+" node "+t)}
  const [d,a]=at(1n);check(d!==0n,"sample pole");snapshots.push([d,a]);
  chartResults.push({chart:j+1,polynomial_degree:degree,interpolation_nodes:3*degree+1,tensor_coordinates:4096*(3*degree+1),anchor_coordinates:2304});
 }
 const failures=[];
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let [di,ai]=snapshots[i],[dj,aj]=snapshots[j],mixed=ai.map((x,k)=>dj*x+di*aj[k]-di*dj*D2[k]),res=tensor(mixed).map((x,k)=>x-(16n*di*dj)**3n*target[k]);let count=res.filter(x=>x!==0n).length,first=res.findIndex(x=>x!==0n);check(count>0,"superposition");failures.push({charts:[i+1,j+1],nonzero_brent_coordinates:count,first_nonzero_coordinate_0_based:[first>>8,(first>>4)&15,first&15]})}
 const original=recorded.find(x=>x.DPS48_D2_additive_superposition);
 check(original&&JSON.stringify(failures.map(x=>[x.charts,x.nonzero_brent_coordinates,x.first_nonzero_coordinate_0_based]))===JSON.stringify(original.DPS48_D2_additive_superposition.map(x=>[x.charts,x.nonzero_brent_coordinates,x.first_nonzero_coordinate_0_based])),"historical superposition record");
 function mod(x,p){return Number((x%BigInt(p)+BigInt(p))%BigInt(p))}
 function jacRank(a,ss,p){
  const inverse=Array(p).fill(0);for(let i=1;i<p;i++)for(let j=1;j<p;j++)if(i*j%p===1){inverse[i]=j;break}
  const basis=Array(4096).fill(null),row=new Int16Array(4096);let rank=0;
  for(const s of ss){const part=Array.from({length:3},(_,m)=>Array.from({length:16},(_,k)=>mod(a[(s-1)*48+16*m+k],p)));check(part.every(x=>x.some(Boolean)),"zero factor");
   for(let m=0;m<3;m++)for(let k=0;k<16;k++){row.fill(0);let vs=part.map((x,i)=>i===m?[[k,1]]:x.map((q,j)=>[j,q]).filter(x=>x[1]));for(const [i,x] of vs[0])for(const [j,y] of vs[1])for(const [l,z] of vs[2])row[256*i+16*j+l]=x*y*z%p;
    for(let q=0;q<4096;q++){const value=row[q];if(!value)continue;let b=basis[q];if(b){for(let i=0;i<b.pos.length;i++){const k=b.pos[i];let x=row[k]-value*b.val[i];row[k]=(x%p+p)%p}}else{let pos=[],val=[],u=inverse[value];for(let r=q;r<4096;r++)if(row[r]){pos.push(r);val.push(row[r]*u%p)}basis[q]={pos,val};rank++;break}}
   }
  }
  return rank
 }
 const markedRanks={};for(const [name,a] of [["1/4",Dq],["2",D2]]){markedRanks[name]=supports.map(s=>jacRank(a,s,3));check(markedRanks[name].every(x=>x===551),"marked rank "+name)}
 const offDiagonal=[];for(let j=0;j<4;j++){const [d,a]=snapshots[j];check(mod(d,101)!==0,"bad reduction");for(let i=0;i<4;i++)if(i!==j){let r=jacRank(a,supports[i],101);check(r===552,"off-diagonal rank");offDiagonal.push([i+1,j+1,r])}}
 check(JSON.stringify(offDiagonal)===JSON.stringify(original.generic_off_diagonal_support_ranks_mod_101),"historical off-diagonal ranks");
 const validIndices=entries=>check(entries.every(([k,x],i)=>Number.isInteger(k)&&k>=0&&k<2304&&(i===0||k>entries[i-1][0])),"witness indices");
 validIndices(section);validIndices(atTwo);validIndices(atQuarter);
 const c0=Array(2304).fill(0n),c1=Array(2304).fill(0n);for(const [i,[a,b]] of section){c0[i]=BigInt(a);c1[i]=BigInt(b);check(c0[i]||c1[i],"zero coefficient")};checkSupport(section.map(x=>x[0]));
 const dense=entries=>{let out=Array(2304).fill(0n);for(const [i,x] of entries)out[i]=BigInt(x);return out};
 const tw=dense(atTwo),qu=dense(atQuarter);
 check(c0.every((x,i)=>x+2n*c1[i]===tw[i]&&4n*x+c1[i]===4n*qu[i]),"curve specialization");
 checkSupport(atTwo.map(x=>x[0]));checkSupport(atQuarter.map(x=>x[0]));
 // Compute full polynomial coefficients directly, rather than sample six nodes.
 const coeff=Array.from({length:6},()=>Array(4096).fill(0n));
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<2;c++){let w=c===0?c0:c1;contract(w,raw[a],raw[b],coeff[a+b+c]);contract(raw[a],w,raw[b],coeff[a+b+c]);contract(raw[a],raw[b],w,coeff[a+b+c])}
 check(coeff.every(x=>x.every(y=>y===0n)),"polynomial external differential");
 check(differential(D2,tw).every(x=>x===0n)&&differential(Dq,qu).every(x=>x===0n),"marked differential");
 return {base_tensor_coordinates:8192,charts:chartResults,superposition_failures:failures,marked_restricted_ranks_mod3:markedRanks,off_diagonal_ranks_mod101:offDiagonal,external_witness:{affine_nonzero_coordinate_pairs:section.length,external_terms:active,exact_polynomial_coefficient_identities:24576,marked_differential_identities:8192,marked_specializations_exact:true},historical_superposition_and_rank_results_match:true,lean_kernel_receipt:false}
}
const root=process.argv[2] || '.';
function load(n){const p='verification/'+n, b=fs.readFileSync(path.join(root,p));const hash=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');if(hash!==pins[p])throw Error('blob pin '+p);return b}
const j=n=>JSON.parse(load(n));
console.log(JSON.stringify(replay(load('lwh-laurent.npy'),['rational12.json','rational-chart2.json','rational-chart3.json','rational-chart4.json'].map(j),j('dps48-external-curve-Q.json'),j('dps48-external-Q.json'),j('dps48-external-quarter-Q.json'),load('results.jsonl').toString().trim().split('\n').map(JSON.parse)),null,2));
