#!/usr/bin/env node
// Exact independent modular support witness and cover regeneration.
import fs from 'node:fs';import path from 'node:path';import crypto from 'node:crypto';
const pins={
  "verification/lwh-laurent.npy": "d8684b12334e95bba5ff2958c3bd6223e7ade258",
  "verification/dps48-external-Q.json": "8eed5389d1b444dfcf056663260374146beb02b4",
  "verification/dps48-external-quarter-Q.json": "3fb8d2fd7d2bb7a928ef834f52d77377c53946a2",
  "verification/results.jsonl": "3a5fc5da1ebd73ebcddb509cd36d24ac8fd6a944"
};
function replay(bytes,records,witnesses){
 const ck=(b,m)=>{if(!b)throw Error(m)},dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),off=10+dv.getUint16(8,true);
 ck(bytes[0]===147&&String.fromCharCode(...bytes.slice(1,6))==="NUMPY"&&bytes[6]===1&&bytes[7]===0&&String.fromCharCode(...bytes.slice(10,off)).includes("'shape': (3, 48, 3, 16)")&&String.fromCharCode(...bytes.slice(10,off)).includes("'descr': '<i8'")&&String.fromCharCode(...bytes.slice(10,off)).includes("'fortran_order': False")&&bytes.length===off+6912*8,"npy");
 const p=Array.from({length:3},(_,m)=>Array.from({length:2304},(_,i)=>dv.getBigInt64(off+8*(2304*m+i),true)));
 const mod=x=>Number((BigInt(x)%3n+3n)%3n),N=2304,B=Array.from({length:4096},(_,i)=>1n<<BigInt(i)),T=Array.from({length:2304},(_,i)=>1n<<BigInt(i+4096));
 function pack(row){let a=0n,b=0n;for(let i=0;i<row.length;i++){let x=row[i];if(x===1)a|=B[i];else if(x===2)b|=B[i];else ck(x===0,"trit")}return [a,b]}
 function val([a,b],i){return a&B[i]?1:b&B[i]?2:0}
 const dense=(p,n=N)=>Array.from({length:n},(_,i)=>val(p,i));
 class E{
 constructor(width){this.width=BigInt(width);this.mask=(1n<<this.width)-1n;this.p=new Map()}
 add([a,b],tag){if(tag!==undefined)a|=T[tag];for(;;){const m=(a|b)&this.mask;if(!m)return [a>>this.width,b>>this.width];const l=m&-m;const row=this.p.get(l);if(!row){this.p.set(l,a&l?[a,b]:[b,a]);return null}let [c,d]=row;if(a&l)[c,d]=[d,c];const z=~(a|b),w=~(c|d);[a,b]=[(a&w)|(z&c)|(b&d),(b&w)|(z&d)|(a&c)]}}
 get rank(){return this.p.size}
 }
 function span(rows,width=N){let e=new E(width);for(const row of rows)e.add(row);return e}
 function combinations(xs,k){if(k===0)return [[]];let out=[];for(let i=0;i<=xs.length-k;i++)for(const tail of combinations(xs.slice(i+1),k-1))out.push([xs[i],...tail]);return out}
 const core=[4,17,34,40,9,25,28,35,12,19,22,32,15,38,44,48],active=[5,6,8,10,11,13,16,18,20,23,24,26,36,37,41,46],lines=[[1,5,6,7,10,14,31,36],[16,20,21,23,27,29,43,46],[2,8,13,18,26,30,33,39],[3,11,24,37,41,42,45,47]],all=Array.from({length:48},(_,i)=>i+1);
 ck(new Set([...core,...lines.flat()]).size===48&&core.length+lines.flat().length===48,"partition");
 const vars=ss=>ss.flatMap(s=>Array.from({length:48},(_,i)=>(s-1)*48+i));
 function jacobian(point){let out=[];for(let s=0;s<48;s++){let f=Array.from({length:3},(_,m)=>point.slice(48*s+16*m,48*s+16*m+16).flatMap((x,k)=>x?[[k,x]]:[]));ck(f.every(x=>x.length),"zero factor");for(let m=0;m<3;m++)for(let k=0;k<16;k++){let u=f.map((x,j)=>j===m?[[k,1]]:x),a=0n,b=0n;for(const [i,x] of u[0])for(const [j,y] of u[1])for(const [l,z] of u[2]){let pos=B[256*i+16*j+l];if(x*y*z%3===1)a|=pos;else b|=pos}out.push([a,b])}}return out}
 function kernel(j,ss){let e=new E(4096),out=[];for(const i of vars(ss)){let r=e.add(j[i],i);if(r!==null){ck(r[0]||r[1],"empty dependency");out.push(r)}}return [e.rank,out]}
 function orbit(point){let out=[];for(let s=0;s<48;s++)for(const leg of [1,2]){let a=Array(N).fill(0);for(let k=0;k<16;k++){a[48*s+k]=point[48*s+k];a[48*s+16*leg+k]=(3-point[48*s+16*leg+k])%3}out.push(pack(a))}
 // original coordinate convention: E^T A, -E C; -A E^T, E^T B; -B E^T, C E.
 for(let g=0;g<3;g++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){let a=Array(N).fill(0);for(let s=0;s<48;s++){let q=48*s;for(let k=0;k<4;k++){if(g===0){a[q+4*j+k]=point[q+4*i+k];a[q+32+4*i+k]=(3-point[q+32+4*j+k])%3}else if(g===1){a[q+4*k+i]=(3-point[q+4*k+j])%3;a[q+16+4*j+k]=point[q+16+4*i+k]}else{a[q+16+4*k+i]=(3-point[q+16+4*k+j])%3;a[q+32+4*k+j]=point[q+32+4*k+i]}}}out.push(pack(a))}return out}
 function gauge(point,row){let r=dense(row);for(let s=0;s<48;s++)for(let m=0;m<2;m++){let q=48*s+16*m;let k=point.slice(q,q+16).findIndex(Boolean);ck(k>=0,"gauge pivot");const c=r[q+k]*point[q+k]%3;for(let k=0;k<16;k++){r[q+k]=(r[q+k]+(3-c)*point[q+k])%3;const j=48*s+32+k;r[j]=(r[j]+c*point[j])%3}}return pack(r)}
 const out=[];
 for(const label of ["2","1/4"]){
 const point=p[0].map((x,i)=>mod(label==="2"?x+2n*p[1][i]+4n*p[2][i]:16n*x+4n*p[1][i]+p[2][i])),der=pack(p[0].map((x,i)=>mod(label==="2"?4n*p[2][i]-x:p[2][i]-16n*x))),j=jacobian(point);
 const [rank,K]=kernel(j,all),O=orbit(point),oRank=span(O).rank,quot=new E(N),Q=[];
 for(const v of K){const g=gauge(point,v);if(quot.add(g)===null)Q.push(g)}
 ck(rank===2153&&K.length===151&&oRank===141&&Q.length===55,"ambient ranks");
 const [cr,KC]=kernel(j,core),coreQ=span(KC.map(v=>gauge(point,v))).rank;
 ck(coreQ===4&&KC.length===36,"core quotient");
 const known=span([...O,...KC]);ck(known.rank===145,"orbit core");known.add(der);ck(known.rank===146,"known");
 const w=Array(N).fill(0);for(const [i,c] of witnesses[label])w[i]=mod(c);const rational=pack(w),rk=span([...O,...KC,der,rational]).rank;ck(rk===147,"rational witness independent");
 const projection=Array.from({length:48},(_,s)=>Array.from({length:48},(_,k)=>pack(Q.map(v=>val(v,s*48+k)))));
 const covers=[];for(const line of lines){let good=[];for(const group of combinations(line,4)){let rank=span(group.flatMap(s=>projection[s-1]),55).rank;if(rank===51)good.push(group)}const covered=combinations(line,5).filter(g=>good.some(q=>q.every(s=>g.includes(s)))).length;ck(good.length===40&&covered===56,"quartet cover");covers.push({line,rank51_quartets:good,covered_five_sets:covered})}
 const [rr,C]=kernel(j,[...core,...active]);ck(rr===1467&&C.length===69,"support restricted rank");let newWitness=null;for(const v of C)if(known.add(v)===null){ck(newWitness===null,"two new directions");newWitness=v}ck(newWitness!==null&&known.rank===147,"new witness");
 const coords=dense(newWitness).flatMap((x,i)=>x?[[i,x]]:[]);
 const old=records.find(x=>x.DPS48_parameter===label&&x.field==="F3");
 ck(old&&JSON.stringify(coords)===JSON.stringify(old.witness_sparse_coordinates_0_based),"stored modular witness exact mismatch");
 const ext=[...new Set(coords.map(([i])=>Math.floor(i/48)+1).filter(s=>!core.includes(s)))].sort((a,b)=>a-b);ck(JSON.stringify(ext)===JSON.stringify(active),"support");
 out.push({parameter:label,jacobian_rank:rank,kernel_dimension:K.length,orbit_rank:oRank,scaling_quotient_dimension:Q.length,core_jacobian_rank:cr,core_kernel_dimension:KC.length,core_quotient_dimension:coreQ,known_rank:146,rational_witness_augmented_rank:rk,quartets_tested:280,rank51_quartets:160,five_sets_covered:224,covers,active_restricted_rank:rr,active_kernel_dimension:C.length,modular_witness_nonzero_coordinates:coords.length,original_modular_witness_exact_match:true,modular_witness:coords,external_support:ext});
 }
 return {points:out,quartets_tested:560,rank51_quartets:320,five_sets_covered:448,exact_original_modular_witnesses_regenerated:2,lean_kernel_receipt:false}
}
const root=process.argv[2]||'.';function load(n){const p='verification/'+n,b=fs.readFileSync(path.join(root,p));if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==pins[p])throw Error('input pin '+p);return b}const j=n=>JSON.parse(load(n));console.log(JSON.stringify(replay(load('lwh-laurent.npy'),load('results.jsonl').toString().trim().split('\n').map(JSON.parse),{'2':j('dps48-external-Q.json'),'1/4':j('dps48-external-quarter-Q.json')}),null,2));
