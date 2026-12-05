// Run from the repository root: node verification/symmetry_classification_rank_generate.mjs
// This generates only SymmetryClassification-owned modular trace modules, never changes refs.
import fs from "node:fs";
import path from "node:path";
import generate from "./symmetry_classification_rank_codegen.mjs";
const data=JSON.parse(fs.readFileSync("verification/symmetry-classification-saturated-kernel-witnesses.json","utf8")).results;
const wanted=process.argv.slice(2);
for(const [name,record] of Object.entries(data)){
  if(wanted.length&&!wanted.includes(name))continue;
  const source=fs.readFileSync("lean/Brent/Paper2/SymmetryClassification/Trace/"+name+".lean","utf8");
  const rows=source.match(/def rawRows : Array Nat := #\[([\s\S]*?)\]/);
  if(!rows)throw Error("Missing rawRows");
  const raw=rows[1].match(/\d+/g).flatMap(s=>{
    const n=BigInt(s);
    return Array.from({length:48},(_,i)=>Number((n>>BigInt(i*32))&4294967295n)-2147483648);
  });
  const g=generate(name,raw,record);
  for(const [p,c] of Object.entries({...g.dataFiles,...g.smallFiles})){
    fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,c);
  }
  console.log(JSON.stringify({name,...g.stats}));
}
