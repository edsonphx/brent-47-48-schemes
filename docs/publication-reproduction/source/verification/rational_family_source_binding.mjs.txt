#!/usr/bin/env node
// Independent original NPY/JSON-to-Lean coefficient reconstruction.
// Standard Node.js only, exact BigInt, no Lean or CI invocation.
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {fileURLToPath} from "node:url";
import {resolve} from "node:path";

const root=fileURLToPath(new URL("../",import.meta.url));
const sourcePaths=["verification/rational12.json","verification/rational-chart2.json","verification/rational-chart3.json","verification/rational-chart4.json"];
const leanPaths=["lean/Brent/Paper2/Early/RationalFamilies/LwhData.lean",...Array.from({length:4},(_,k)=>"lean/Brent/Paper2/Early/RationalFamilies/Chart"+(k+1)+"Data.lean")];
const pins={
  "verification/lwh-laurent.npy":"d8684b12334e95bba5ff2958c3bd6223e7ade258",
  [sourcePaths[0]]:"ef917ac53b7467e4c215a70b36a6904bb8ca4579",
  [sourcePaths[1]]:"5161a7142aaa535e2ffbbda27ec59bffc16601b8",
  [sourcePaths[2]]:"0637d5c94fd2abe3a43e221d234012fb3b18ae33",
  [sourcePaths[3]]:"3f59da5a47be7a3c743e4e81f220f0801f895ed8",
  [leanPaths[0]]:"22a3e003043973b15c4850a0530be43506b3a13f",
  [leanPaths[1]]:"b31e46d61550972238d6b874f50a59017363bb06",
  [leanPaths[2]]:"5aa196e7d99caa74b057fad91bd14765d7db8aef",
  [leanPaths[3]]:"02c46868ba281894ff8d50d7ae61b7f627707921",
  [leanPaths[4]]:"ac50069395c22d63800ad3b8882dd5e4b2dff026"
};
function require(ok,msg){if(!ok)throw Error(msg)}
const receipt={};
function read(path){
  const b=readFileSync(resolve(root,path));
  const blob=createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex");
  require(blob===pins[path],"pinned blob mismatch: "+path);
  receipt[path]={blob,sha256:createHash("sha256").update(b).digest("hex")};
  return b;
}
const bytes=read("verification/lwh-laurent.npy");
require(bytes.subarray(0,6).equals(Buffer.from([147,78,85,77,80,89]))&&bytes[6]===1&&bytes[7]===0,"unexpected NPY version");
const headerLen=bytes.readUInt16LE(8);
const header=bytes.subarray(10,10+headerLen).toString("ascii");
require(header.includes("'<i8'")&&header.includes("(3, 48, 3, 16)")&&header.includes("'fortran_order': False"),"wrong NPY layout");
const off=10+headerLen;
require(bytes.length===off+3*2304*8,"wrong NPY length");
const raw=Array.from({length:3},(_,d)=>Array.from({length:2304},(_,i)=>bytes.readBigInt64LE(off+8*(d*2304+i))));
const src=sourcePaths.map(path=>JSON.parse(read(path).toString("utf8")));
function trim(a){while(a.length&&a[a.length-1]===0n)a.pop();return a}
// Do not pass large integer literals through JavaScript Number.
function parseNums(s){return JSON.parse(s.replace(/-?\d+/g,x=>'"'+x+'"'))}
function rowTable(c,m){
  const mm=c.match(new RegExp("def "+m+"Rows[^\\n]*:= !\\[([\\s\\S]*?)\\n\\]"));
  require(mm,"no table "+m);
  if(mm[1].includes(m+"Row0")) {
    const names=mm[1].match(/\w+Row\d+/g);
    require(names&&names.length===16&&names.every((s,i)=>s===m+"Row"+i),"bad private row order");
    return Array.from({length:16},(_,i)=>{
      const q=c.match(new RegExp("private def "+m+"Row"+i+" : List Coeffs := (\\[.*\\])"));
      require(q,"missing private row");
      return parseNums(q[1]).map(a=>a.map(BigInt));
    });
  }
  return parseNums("["+mm[1]+"]").map(row=>row.map(a=>a.map(BigInt)));
}
const tbl=leanPaths.map(path=>{
  const c=read(path).toString("utf8");
  const rows=["u","v","w"].map(m=>rowTable(c,m));
  require(rows.every(m=>m.length===16&&m.every(a=>a.length===48)),"bad Lean shape "+path);
  const den=parseNums(c.match(/^\s*den := (\[.*\])$/m)[1]).map(BigInt);
  return {rows,den};
});
const eq=(a,b)=>a.length===b.length&&a.every((v,j)=>v===b[j]);
require(eq(tbl[0].den,[0n,8n]),"LWH denominator mismatch");
for(let s=0;s<48;s++) for(let m=0;m<3;m++) for(let a=0;a<16;a++){
  const i=48*s+16*m+a;
  require(eq(trim(raw.map(q=>q[i])),tbl[0].rows[m][a][s]),"LWH mismatch "+i);
}
const charts=[];
for(let k=0;k<4;k++){
  const x=src[k], support=x.support_1based;
  const den=x.denominator.map(BigInt), scale=BigInt(x.factor_scale);
  require(support.length===12&&new Set(support).size===12&&support.every(i=>Number.isInteger(i)&&i>=1&&i<=48)&&x.numerators.length===576,"bad chart inventory");
  const chart=tbl[k+1];
  require(eq(den.map(v=>v*scale),chart.den),"chart denominator mismatch "+k);
  let inside=0,outside=0,maxDegree=0,scalarCount=0;
  for(let s=0;s<48;s++) for(let m=0;m<3;m++) for(let a=0;a<16;a++){
    const i=48*s+16*m+a, q=support.indexOf(s+1);
    let p;
    if(q>=0){p=trim(x.numerators[q*48+m*16+a].map(BigInt));inside++}
    else {p=trim(den.map(v=>v*(raw[0][i]+2n*raw[1][i]+4n*raw[2][i])));outside++}
    maxDegree=Math.max(maxDegree,p.length-1);
    scalarCount+=p.length;
    require(eq(p,chart.rows[m][a][s]),"chart "+(k+1)+" mismatch at "+i);
  }
  charts.push({chart:k+1,inside,outside,coefficient_lists_compared:2304,stored_scalar_coefficients:scalarCount,max_degree:maxDegree,mismatches:0});
}
console.log(JSON.stringify({
  scope:"Exact reconstruction of five source tables and four fixed-support complements; not independent mathematical derivation of the original parametrizations, external ZIP authentication, or kernel acceptance",
  inputs:receipt,lwh_coefficient_lists:2304,lwh_scalar_slots:6912,
  chart_coefficient_lists:9216,denominators_matched:5,charts,
  mismatches:0
},null,2));
