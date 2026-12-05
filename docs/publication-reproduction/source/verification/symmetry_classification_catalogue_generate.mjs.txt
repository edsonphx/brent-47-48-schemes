// Run from repository root: node verification/symmetry_classification_catalogue_generate.mjs
import fs from "node:fs";
import path from "node:path";
import generate from "./symmetry_classification_catalogue_codegen.mjs";
const base="lean/Brent/Paper2/Early/Catalogue18/";
const parse=(text,name)=>text.match(new RegExp("def "+name+" : Array Nat := #\\[([\\s\\S]*?)\\]"))[1].match(/\d+/g).flatMap(s=>{let n=BigInt(s);return Array.from({length:48},(_,i)=>Number((n>>BigInt(8*i))&255n)-128)});
const source=parse(fs.readFileSync(base+"PackedTable.lean","utf8"),"dps48PackedRows");
const maps=JSON.parse(fs.readFileSync("verification/dps48-catalogue-maps.json","utf8"));
const specs=[
["T201_balanced","201-balanced",4,"packedRows","table_eq_unpackTable"],
["T201","201",4,"packedRows","table_eq_unpackTable"],
["T202","202",4,"packedRows","table_eq_unpackTable"],
["T204","204",4,"atlasPackedRows","atlas_table_binding"],
["accurate_262","accurate_262",8,"cronosPackedRows","cronos_table_binding"],
["accurate","accurate",16,"cronosPackedRows","cronos_table_binding"],
["canonical","canonical",4,"cronosPackedRows","cronos_table_binding"],
["rational","rational",16,"cronosPackedRows","cronos_table_binding"],
["sparse","sparse",4,"cronosPackedRows","cronos_table_binding"],
["Moran_Schwartz_Yuan","Moran-Schwartz-Yuan",32,"atlasPackedRows","atlas_table_binding"]];
for(const [name,key,scale,p,b] of specs){
 if(process.argv.length>2&&!process.argv.slice(2).includes(name))continue;
 const target=parse(fs.readFileSync(base+name+"/Data.lean","utf8"),p);
 const g=generate(name,source,target,maps[key],scale,p,b);
 for(const [f,c] of Object.entries(g.files)){fs.mkdirSync(path.dirname(f),{recursive:true});fs.writeFileSync(f,c)}
 console.log(JSON.stringify(g.receipt));
}
