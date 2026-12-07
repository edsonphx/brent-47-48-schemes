#!/usr/bin/env node
// Independent source-level audit. No Lean invocation, external proof oracle,
// generated Jacobian, archived verifier execution, or CI dispatch.
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {resolve} from "node:path";

const root = fileURLToPath(new URL("../", import.meta.url));
const pins = {
  "verification/dps48-external-curve-Q.json": "369900b9f6fb1a47892e5a563f595eeb119628ef",
  "verification/dps48-external-Q.json": "8eed5389d1b444dfcf056663260374146beb02b4",
  "verification/dps48-external-quarter-Q.json": "3fb8d2fd7d2bb7a928ef834f52d77377c53946a2",
  "lean/Brent/Paper2/RestrictedTangents/External/Data.lean": "04383984c934c653e764d177302127ab4c8606a7",
  "lean/Brent/Paper2/Early/RationalFamilies/LwhData.lean": "22a3e003043973b15c4850a0530be43506b3a13f"
};
function require(ok, msg) { if (!ok) throw Error(msg); }
function read(path) {
  const bytes = readFileSync(resolve(root,path));
  const blob = createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  require(!pins[path] || blob === pins[path], "changed pinned blob: "+path);
  return {text:bytes.toString("utf8"),blob,sha256:createHash("sha256").update(bytes).digest("hex")};
}
const inputs = Object.fromEntries(Object.keys(pins).map(p=>[p,read(p)]));
const files = Object.keys(pins);
const [curve,two,quarter] = files.slice(0,3).map(p=>JSON.parse(inputs[p].text));
function sparse(entries,affine) {
  let a=Array.from({length:2304},()=>affine?[0,0]:0);
  let prev=-1;
  for(const [i,v] of entries) {
    require(Number.isInteger(i)&&i>prev&&i<2304, "invalid sparse coordinate");
    require(affine?Array.isArray(v)&&v.length===2&&v.every(Number.isSafeInteger)&&v.some(Boolean):Number.isSafeInteger(v)&&v!==0,"invalid sparse coefficient");
    a[i]=v;prev=i;
  }
  return a;
}
const P=sparse(curve,true),T=sparse(two,false),Q=sparse(quarter,false);
function readRows(content, name, fallback) {
  const pos=content.indexOf("def "+name+" (");
  require(pos>=0,"missing row definition "+name);
  const rest=content.slice(pos);
  const end=rest.indexOf("\n  | _ => []");
  require(end>=0,"missing row fallback "+name);
  const rows=new Map();
  for(const m of rest.slice(0,end).matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\[.*\])\s*$/gm)) {
    const k=+m[1], row=JSON.parse(m[2]);
    require(k>=0&&k<48&&!rows.has(k)&&row.length===48,"invalid row "+k);
    rows.set(k,row);
  }
  return Array.from({length:48},(_,s)=>rows.get(s)??fallback());
}
const data=readRows(inputs[files[3]].text,"coefficients",()=>[]);
const binding=read("lean/Brent/Paper2/RestrictedTangents/External/SourceBinding.lean");
const sourceCurve=readRows(binding.text,"curveRows",()=>[]);
const sourceTwo=readRows(binding.text,"twoRows",()=>[]);
const sourceQuarter=readRows(binding.text,"quarterRows",()=>[]);
for(let s=0;s<48;s++) {
  require(JSON.stringify(data[s])===JSON.stringify(sourceCurve[s]),"literal row mismatch "+s);
  for(let j=0;j<48;j++) {
    const i=48*s+j,a=data[s][j]??[];
    require(a.length<=2&&(a[0]??0)===P[i][0]&&(a[1]??0)===P[i][1],"curve mismatch "+i);
    require(P[i][0]+2*P[i][1]===T[i]&&4*P[i][0]+P[i][1]===4*Q[i],"mark mismatch "+i);
    require((sourceTwo[s][j]??0)===T[i]&&(sourceQuarter[s][j]??0)===Q[i],"literal mark mismatch "+i);
  }
}
const factors=["u","v","w"].map(m=>{
  const match=inputs[files[4]].text.match(new RegExp("def "+m+"Rows[^\\n]*:= !\\[([\\s\\S]*?)\\n\\]"));
  require(match,"missing LWH factor table "+m);
  const a=JSON.parse("["+match[1]+"]");
  require(a.length===16&&a.every(row=>row.length===48&&row.every(q=>q.length<=3&&q.every(Number.isSafeInteger))),"invalid factor shape");
  return a;
});
let maxAbs=0n;
for(let a=0;a<16;a++) for(let b=0;b<16;b++) for(let c=0;c<16;c++) {
  const result=Array(6).fill(0n),e=[a,b,c];
  for(let s=0;s<48;s++) for(let m=0;m<3;m++) {
    const ps=[P[48*s+16*m+e[m]],factors[(m+1)%3][e[(m+1)%3]][s],factors[(m+2)%3][e[(m+2)%3]][s]];
    for(let i=0;i<ps[0].length;i++) for(let j=0;j<ps[1].length;j++) for(let k=0;k<ps[2].length;k++) {
      result[i+j+k]+=BigInt(ps[0][i])*BigInt(ps[1][j])*BigInt(ps[2][k]);
      const z=result[i+j+k]<0n?-result[i+j+k]:result[i+j+k];
      if(z>maxAbs)maxAbs=z;
    }
  }
  require(result.every(x=>x===0n),"nonzero residual at "+e.join(","));
}
const core=new Set([3,16,33,39,8,24,27,34,11,18,21,31,14,37,43,47]);
const support=[...new Set(curve.map(([i])=>Math.floor(i/48)))].filter(s=>!core.has(s)).sort((a,b)=>a-b);
require(JSON.stringify(support)===JSON.stringify([4,5,7,9,10,12,15,17,19,22,23,25,35,36,40,45]),"external support mismatch");
console.log(JSON.stringify({
  scope:"Independent exact source correspondence and differential reconstruction; not kernel acceptance or reconstruction of the witness itself",
  inputs:Object.fromEntries(Object.entries(inputs).map(([p,x])=>[p,{blob:x.blob,sha256:x.sha256}])),
  binding:{blob:binding.blob,sha256:binding.sha256},
  sparse_entries:[curve.length,two.length,quarter.length],
  affine_scalar_comparisons:4608,
  marked_coordinate_comparisons:4608,
  literal_rows_compared:48,
  differential_equations:4096,
  polynomial_coefficients:24576,
  mismatches:0,
  max_intermediate_abs:maxAbs.toString(),
  external_support_zero_based:support
},null,2));
