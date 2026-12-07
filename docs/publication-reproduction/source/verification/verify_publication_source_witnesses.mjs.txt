#!/usr/bin/env node
// Exact, independent binary witness regeneration and publisher table comparison.
// Run from any directory. No Lean invocation or CI.
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {resolve} from "node:path";
const root=fileURLToPath(new URL("../",import.meta.url));
const pins={
  "lean/Brent/Paper2/Data/AT47.lean": "04e9be7663d2a3ccddbb4c83e6ac0e8ec675ace2",
  "lean/Brent/Paper2/Data/KM47.lean": "20055198a985a458a202bb617d70accef92b7cc3",
  "lean/Brent/Paper2/Data/C3.lean": "e2d8d37db394dc67832732a3f5e0e621a9dccdea",
  "lean/Brent/Paper2/Data/C4.lean": "f7dc1ff711dec7030cf4f0f2c532273ef16b1400",
  "lean/Brent/Paper2/Data/C5.lean": "121637a1eb4844985a694d4f3056ac1d56c8816e",
  "lean/Brent/Paper2/Data/Gamma47B.lean": "bc1acf4ea9a80fe9823483cc7b4611d685d96e68",
  "verification/hensel-witnesses.json": "94e147abf4ddf0a236ec8e4f5022b24f2152f094",
  "lean/Brent/Paper2/BinaryOrbit/LiteralWitnessCore.lean": "df27ebfa64d82650603c819fbb58de660c8b054e",
  "lean/Brent/Paper2/Early/Catalogue18/Moran_Schwartz_Yuan/Data.lean": "e938f37410ca45c92a9de8dbee670ad602965dbd"
};
function read(p){
  const b=readFileSync(resolve(root,p));
  const sha=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
  if(pins[p]&&sha!==pins[p])throw Error("changed pinned source: "+p);
  return b.toString("utf8");
}
function binaryReplay(tableTexts,witnessText,leanMasks) {
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const names=["AT47","KM47","C3","C4","C5","Gamma47B"];
  const tags=["at47","km47","c3","c4","c5","gamma47B"];
  const jsonNames=["AT47","KM47","C3","C4","C5","Gamma47-B"];
  const bits=Array.from({length:4096},(_,i)=>1n<<BigInt(i));
  const parity=x=>{let p=0;while(x){x&=x-1n;p^=1}return p};
  const support=(x,n)=>Array.from({length:n},(_,i)=>i).filter(i=>x&bits[i]);
  const mask=(a,n)=>{assert(Array.isArray(a)&&a.every((x,i)=>Number.isInteger(x)&&x>=0&&x<n&&(i===0||a[i-1]<x)),"invalid support");return a.reduce((v,i)=>v|bits[i],0n)};
  const records=JSON.parse(witnessText);
  const literal=new Map(Array.from(leanMasks.matchAll(/\|\s*\.(\w+)\s*=>\s*(0x[0-9a-f]+)\s*$/gm),m=>[m[1],BigInt(m[2])]));
  assert(literal.size===6&&Object.keys(records).length===6,"representative inventory");
  const out=[];
  for(let k=0;k<names.length;k++){
    const name=names[k],m=tableTexts[k].match(/def\s+\w+Table\s*:\s*Array Int\s*:=\s*#\[([\s\S]*?)\]/);
    assert(m,"missing table "+name);
    const a=m[1].split(",").map(x=>x.trim()).filter(Boolean).map(x=>{assert(/^[01]$/.test(x),"nonbinary coefficient");return Number(x)});
    assert(a.length===2256,"table shape");
    const rows=Array(4096).fill(0n),cols=Array(2256).fill(0n);
    let rhs=0n;
    for(let i=0;i<16;i++)for(let j=0;j<16;j++)for(let l=0;l<16;l++){
      const e=256*i+16*j+l;let sum=0,r=0n;
      for(let t=0;t<47;t++){
        const u=a[48*t+i],v=a[48*t+16+j],w=a[48*t+32+l];
        sum+=u*v*w;
        if(v*w)r|=bits[48*t+i];
        if(u*w)r|=bits[48*t+16+j];
        if(u*v)r|=bits[48*t+32+l];
      }
      rows[e]=r;
      const target=Number(i%4===Math.floor(j/4)&&Math.floor(i/4)===Math.floor(l/4)&&j%4===l%4);
      const d=sum-target;assert(d%2===0,"incorrect tensor "+name);
      if((d/2)%2!==0)rhs|=bits[e];
      let z=r;
      while(z){let b=z&-z;const v=b.toString(2).length-1;cols[v]|=bits[e];z^=b}
    }
    // Regenerate the first separating dependency in original equation order.
    const p=new Map(),variableMask=(1n<<2256n)-1n;let first=null,firstEquation=null;
    for(let e=0;e<4096;e++){
      let z=rows[e]|(1n<<BigInt(2256+e));
      while(z&variableMask){const s=z&variableMask,b=s&-s;if(p.has(b))z^=p.get(b);else{p.set(b,z);break}}
      if((z&variableMask)===0n&&first===null&&parity((z>>2256n)&rhs)===1){first=z>>2256n;firstEquation=e}
    }
    assert(p.size===2117&&first!==null,"row rank / first separator "+name);
    const q=new Map();
    for(let z of cols){while(z){let b=z&-z;if(q.has(b))z^=q.get(b);else{q.set(b,z);break}}}
    let projection=rhs;
    for(const b of [...q.keys()].sort((a,b)=>a<b?-1:a>b?1:0))if(projection&b)projection^=q.get(b);
    const record=records[jsonNames[k]];
    assert(record&&record.rank===2117&&q.size===2117&&projection!==0n,"column rank "+name);
    assert(mask(record.witness_support,4096)===first,"regenerated witness mismatch "+name);
    assert(mask(record.projection_support,4096)===projection,"regenerated projection mismatch "+name);
    assert(literal.get(tags[k])===first,"Lean literal mask mismatch "+name);
    assert(cols.every(c=>parity(c&first)===0)&&parity(rhs&first)===1,"functional verification "+name);
    assert(parity(rhs&0n)===0,"zero-witness control");
    out.push({name:jsonNames[k],jacobian_rank:2117,first_separating_equation:firstEquation,projection_weight:support(projection,4096).length,dual_weight:support(first,4096).length,coefficient_slots:2256,tensor_equations:4096,jacobian_columns_checked:2256,exact_archived_witness_match:true,exact_lean_mask_match:true});
  }
  return out;
}
function msyReplay(sourceText,leanText) {
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const lines=sourceText.trim().split(/\n/);
  const table=Array.from(leanText.matchAll(/private def tableChunk(\d+) : Array Int :=\s*#\[([^\]]+)\]/g),m=>[Number(m[1]),m[2].split(",").map(x=>{assert(/^-?\d+$/.test(x.trim()),"integer");return Number(x)})]);
  assert(lines.length===48&&table.length===48,"term inventory");
  const data=[];let noTranspose=0;
  for(let i=0;i<48;i++){
    const groups=lines[i].split("|").map(x=>x.trim().split(/\s+/));
    assert(groups.length===3&&groups.every(g=>g.length===4&&g.every(x=>/^[0-9Aabcdefghij]{4}$/.test(x))),"bad row shape "+i);
    const raw=groups.map(g=>Array.from(g.join(""),c=>c>="a"&&c<="j"?-(c.charCodeAt(0)-96):parseInt(c,16)));
    const a=raw.flatMap((row,j)=>j<2?row:Array.from({length:16},(_,k)=>row[4*(k%4)+Math.floor(k/4)]));
    assert(table[i][0]===i&&table[i][1].length===48,"Lean table shape");
    assert(a.every((x,j)=>x===table[i][1][j]),"literal coefficient mismatch "+(i+1));
    noTranspose+=raw.flat().filter((x,j)=>x!==a[j]).length;
    data.push(...a);
  }
  let incorrectUntransposed=0;
  for(let i=0;i<16;i++)for(let j=0;j<16;j++)for(let k=0;k<16;k++){
    let s=0,n=0;
    for(let t=0;t<48;t++){
      let u=data[48*t+i]*data[48*t+16+j];
      s+=u*data[48*t+32+k];
      n+=u*data[48*t+32+4*(k%4)+Math.floor(k/4)];
    }
    const want=32*Number(i%4===Math.floor(j/4)&&Math.floor(i/4)===Math.floor(k/4)&&j%4===k%4);
    assert(s===want,"tensor mismatch");
    if(n!==want)incorrectUntransposed++;
  }
  assert(noTranspose>0&&incorrectUntransposed>0,"transpose negative control");
  return {terms:48,matrices:144,coefficient_slots:2304,tensor_equations:4096,mismatches:0,untransposed_coefficient_mismatches:noTranspose,untransposed_tensor_mismatches:incorrectUntransposed,target_scale:32,denominators:[2,2,8]};
}
const paths=[
  "lean/Brent/Paper2/Data/AT47.lean",
  "lean/Brent/Paper2/Data/KM47.lean",
  "lean/Brent/Paper2/Data/C3.lean",
  "lean/Brent/Paper2/Data/C4.lean",
  "lean/Brent/Paper2/Data/C5.lean",
  "lean/Brent/Paper2/Data/Gamma47B.lean",
  "verification/hensel-witnesses.json",
  "lean/Brent/Paper2/BinaryOrbit/LiteralWitnessCore.lean",
  "lean/Brent/Paper2/Early/Catalogue18/Moran_Schwartz_Yuan/Data.lean"
];
const binary=binaryReplay(paths.slice(0,6).map(read),read(paths[6]),read(paths[7]));
const msy=msyReplay(read("verification/moran_schwartz_yuan_appendix_a.txt"),read(paths[8]));
console.log(JSON.stringify({binary,msy},null,2));
