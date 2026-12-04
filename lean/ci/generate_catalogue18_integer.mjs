// Deterministic CRONOS integer-certificate staging generator. No production CI changes.
const MODULE="Brent.Paper2.Early.Catalogue18";
const DIR="lean/Brent/Paper2/Early/Catalogue18";
const OWNED=["accurate","accurate_262","accurate_262_16ALT_composed","accurate_262_47ALT_composed","accurate_ALT_composed","canonical","canonical_ALT_composed","rational","rational_ALT_composed","sparse","sparse_ALT_composed"];
const HELPER="import Brent.Paper2.Early.Catalogue18.PackedTable\n\n/-! Generic denominator clearing for generated CRONOS integer certificates.\nAll witness and arithmetic facts are hypotheses or kernel-checked lemmas. -/\nnamespace Brent.Paper2.Early.Catalogue18.CronosInteger\n\nabbrev ZM := Matrix (Fin 4) (Fin 4) Int\n\ndef castM (A : ZM) : M := fun i j => (A i j : ℚ)\n\ndef packedZ (rows : Array Nat) (s : Fin 48) (m : Fin 3) : ZM :=\n  fun i j =>\n    if m = 2 then packedEntry rows (48 * s.val + 32 + 4 * j.val + i.val)\n    else packedEntry rows (48 * s.val + 16 * m.val + 4 * i.val + j.val)\n\ntheorem cast_packedZ (rows : Array Nat) (s : Fin 48) (m : Fin 3) :\n    castM (packedZ rows s m) = packedCycRaw rows s m := by\n  ext i j\n  simp only [castM, packedZ, packedCycRaw]\n  split_ifs <;> rfl\n\ntheorem cast_mul_entry (A B : ZM) (i j : Fin 4) :\n    ((A * B) i j : ℚ) = (castM A * castM B) i j := by\n  simp only [Matrix.mul_apply, castM] <;> push_cast <;> rfl\n\ntheorem restore (G A B H : ZM) (d k : Int) (l : ℚ)\n    (hd : (d : ℚ) ≠ 0) (hl : l = (k : ℚ) / (d : ℚ)) (i j : Fin 4)\n    (h : k * (G * A) i j = d * (B * H) i j) :\n    (l • (castM G * castM A)) i j = (castM B * castM H) i j := by\n  have hc := congrArg (fun z : Int => (z : ℚ)) h\n  simp only [Int.cast_mul, cast_mul_entry] at hc\n  simp only [Matrix.smul_apply, smul_eq_mul]\n  rw [hl, div_mul_eq_mul_div]\n  exact (div_eq_iff hd).2 (hc.trans (mul_comm _ _))\n\nend Brent.Paper2.Early.Catalogue18.CronosInteger\n";
function require(ok,msg){if(!ok)throw Error(msg);}

function keyFor(name){return name.replace(/_ALT_composed$/,"-ALT-composed").replace(/_(16|47)ALT_composed$/,"-$1ALT-composed");}

function gcd(a,b){return b===0n?(a<0n?-a:a):gcd(b,a%b);}

function fraction(s){let v=String(s).trim().replace(/[()\s]/g,"");require(/^-?\d+(?:\/[1-9]\d*)?$/.test(v),"invalid exact fraction: "+s);let [n,d="1"]=v.split("/").map(BigInt);d=BigInt(d);let g=gcd(n,d);return[n/g,d/g];}

function lcm(a,b){return a/gcd(a,b)*b;}

function intList(s){return s.split(",").map(x=>{let t=x.trim();require(/^-?\d+$/.test(t),"invalid integer literal");return BigInt(t)});}

function parseDPS(s){let m=s.match(/def dps48Table : Array Int :=\s*#\[([^\]]+)\]/);require(m,"missing DPS48 table");let a=intList(m[1]);require(a.length===2304,"DPS48 table length");return a;}

function parseEntry(name,main,data,maps,meta){
  require(OWNED.includes(name),"entry outside CRONOS ownership: "+name);
  const key=keyFor(name),map=maps[key],target=meta[key]?.target_scale;
  require(map&&Number.isSafeInteger(target)&&target>0,"missing authoritative map or scale: "+key);
  const rotation=map.order?.[0];
  require([0,1,2].includes(rotation)&&JSON.stringify(map.order)===JSON.stringify([rotation,(rotation+1)%3,(rotation+2)%3]),"invalid rotation: "+name);
  let prefix;
  if(data!==null){const p=data.indexOf("\ndef cronosPackedRows");require(p>=0,"unexpected split source: "+name);prefix=data.slice(0,p).trimEnd()+"\n\n";}
  else{const original=main.indexOf("set_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ntheorem gauge_entries");
    const alias=main.indexOf("\ntheorem cronosTable_parent");
    const p=original>=0?original:alias;require(p>=0,"unexpected unsplit source: "+name);prefix=main.slice(0,p).trimEnd()+"\n\n";}
  // Normalize generated imports so repeated staging is byte-identical.
  const parent=main.match(/^theorem cronosTable_parent : table = ([A-Za-z0-9_]+)\.table := by rfl$/m)?.[1];
  prefix=prefix.split("\n").filter(line=>line!==`import ${MODULE}.CronosInteger` && (!parent || line!==`import ${MODULE}.${parent}`)).join("\n");
  const chunks=[...prefix.matchAll(/^private def tableChunk(\d+) : Array Int :=\s*#\[([^\]]+)\]/gm)];
  require(chunks.length===48&&chunks.every((m,i)=>Number(m[1])===i),"incomplete/reordered chunks: "+name);
  const rows=chunks.map(m=>intList(m[2]));
  require(rows.every(row=>row.length===48&&row.every(x=>x>=-128n&&x<=127n)),"invalid packed rows: "+name);
  const tab=prefix.match(/\ndef table : Array Int :=\s*([\s\S]*?)\n\ndef G :/);
  require(tab,"missing table assembly: "+name);
  const sequence=[...tab[1].matchAll(/tableChunk(\d+)/g)].map(x=>Number(x[1]));
  require(sequence.length===48&&sequence.every((x,i)=>x===i)&&tab[1].replace(/tableChunk\d+|\+\+|[()\s]/g,"")==="","unexpected table assembly: "+name);
  const gm=prefix.match(/\ndef G : Fin 3 → M :=\s*([\s\S]*?)\n\ndef Gi/);
  const pm=prefix.match(/\ndef perm : Fin 48 → Fin 48 :=\s*!\[([^\]]+)\]/);
  const sm=prefix.match(/\ndef scale : Fin 48 → Fin 3 → ℚ :=\s*([\s\S]*?)\n\ntheorem left_entries/);
  require(gm&&pm&&sm,"missing witness definitions: "+name);
  const G=[...gm[1].matchAll(/!!\[([^\]]+)\]/g)].map(m=>m[1].split(";").map(intList));
  require(G.length===3&&G.every(m=>m.length===4&&m.every(row=>row.length===4)),"invalid matrix shape: "+name);
  require(JSON.stringify(G.map(m=>m.map(row=>row.map(String))))===JSON.stringify(map.vertex_matrices.map(m=>m.map(row=>row.map(String)))),"gauge source/map mismatch: "+name);
  const perm=intList(pm[1]).map(Number);
  require(perm.length===48&&new Set(perm).size===48&&perm.every(x=>x>=0&&x<48)&&JSON.stringify(perm)===JSON.stringify(map.term_permutation),"permutation source/map mismatch: "+name);
  const scales=[...sm[1].matchAll(/!\[([^\[\]]+)\]/g)].map(m=>m[1].split(",").map(fraction));
  require(scales.length===48&&scales.every(row=>row.length===3)&&map.scalars.length===48&&scales.every((row,i)=>row.every(([n,d],j)=>{let [mn,md]=fraction(map.scalars[i][j]);return n===mn&&d===md;})),"scale source/map mismatch: "+name);
  for(const row of scales){let n=row.reduce((p,x)=>p*x[0],1n),d=row.reduce((p,x)=>p*x[1],1n);require(16n*n===BigInt(target)*d,"bad scaling product: "+name);}
  const den=scales.flat().reduce((a,[n,d])=>lcm(a,d),1n);
  const mu=scales.map(row=>row.map(([n,d])=>n*(den/d)));
  const sig=main.match(/theorem gauge_entries :[\s\S]*?(?= := by)/)?.[0];
  const expected=`theorem gauge_entries : ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,\n    (scale s m • (G m * cycRaw dps48Table s (m + ${rotation}))) i j =\n      (cycRaw table (perm s) m * G (m + 1)) i j`;
  require(sig===expected,"original gauge type mismatch: "+name);
  const tail=main.slice(main.indexOf("\ntheorem raw :"));
  require(tail.startsWith(`\ntheorem raw : RawEquivalent (cycRaw dps48Table) (cycRaw table) ${rotation} (${target} / 16) :=`)&&tail.includes(`theorem equivalent :\n    RawEquivalent (ratCyc (cycRaw dps48Table) 16) (ratCyc (cycRaw table) ${target}) ${rotation} 1 :=`),"original equivalence type mismatch: "+name);
  const core=prefix.slice(prefix.indexOf("private def tableChunk0"));
  const fingerprint=core+"\n"+sig+"\n"+tail.slice(0,tail.indexOf("\n/-- The rational table"))+`\n${rotation}/${target}`;
  return {name,key,rotation,target,den,mu,G,perm,rows,prefix,sig,tail,fingerprint,gText:gm[1]};
}

function replay(a,e){
  const b=e.rows.flat(),entry=(t,s,m,i,j)=>t[48*s+16*m+(m===2?4*j+i:4*i+j)];
  let count=0,max=0n;
  for(let s=0;s<48;s++)for(let m=0;m<3;m++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){
    let left=0n,right=0n;
    for(let k=0;k<4;k++){left+=e.G[m][i][k]*entry(a,s,(m+e.rotation)%3,k,j);right+=entry(b,e.perm[s],m,i,k)*e.G[(m+1)%3][k][j];}
    const x=e.mu[s][m]*left,y=e.den*right;
    require(x===y,`integer replay failed: ${e.name} ${s},${m},${i},${j}`);
    const abs=x<0n?-x:x;if(abs>max)max=abs;count++;
  }
  return {checks:count,maxScaledEntry:String(max)};
}

function makeInteger(e,blockSize){
  const ns=`${MODULE}.${e.name}`,base=`${DIR}/${e.name}`,out={};
  const p=e.prefix.replace(`import ${MODULE}.Base`,`import ${MODULE}.PackedTable`);
  require(p.includes(`import ${MODULE}.PackedTable`),"missing packed-table import");
  const packed=e.rows.map(row=>row.reduce((acc,x,i)=>acc+((x+128n)<<BigInt(8*i)),0n));
  const muText="!["+e.mu.map(row=>"!["+row.join(", ")+"]").join(",\n    ")+"]";
  out[`${base}/Data.lean`]=`import ${MODULE}.CronosInteger\n`+p+
`def cronosPackedRows : Array Nat := #[
  ${packed.join(",\n  ")}
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem cronos_table_binding : table = unpackTable cronosPackedRows := by
  decide +kernel

def cronosGZ : Fin 3 → CronosInteger.ZM :=
  ${e.gText}

def cronosMu : Fin 48 → Fin 3 → Int :=
  ${muText}

def cronosDenom : Int := ${e.den}

theorem cronosDenom_nonzero : (cronosDenom : ℚ) ≠ 0 := by decide +kernel

theorem cronosGZ_bind : ∀ m : Fin 3, ∀ i j : Fin 4,
    CronosInteger.castM (cronosGZ m) i j = G m i j := by decide +kernel

theorem cronosGZ_matrix (m : Fin 3) : CronosInteger.castM (cronosGZ m) = G m :=
  Matrix.ext (cronosGZ_bind m)

theorem cronosMu_bind : ∀ s : Fin 48, ∀ m : Fin 3,
    scale s m = (cronosMu s m : ℚ) / (cronosDenom : ℚ) := by decide +kernel

def CronosGaugeZ (s : Fin 48) : Prop :=
  ∀ m : Fin 3, ∀ i j : Fin 4,
    cronosMu s m * (cronosGZ m * CronosInteger.packedZ dps48PackedRows s (m + ${e.rotation})) i j =
      cronosDenom * (CronosInteger.packedZ cronosPackedRows (perm s) m * cronosGZ (m + 1)) i j

end ${ns}
`;
  let imports=[],names=[];
  for(let start=0;start<48;start+=blockSize){
    let block=`Block${Math.floor(start/blockSize)}`;
    imports.push(`import ${ns}.${block}`);
    let certs=[];
    for(let s=start;s<Math.min(start+blockSize,48);s++){names.push(`cronosGauge${s}`);certs.push(`set_option maxHeartbeats 0 in\nset_option maxRecDepth 1000000 in\ntheorem cronosGauge${s} : CronosGaugeZ ${s} := by\n  unfold CronosGaugeZ\n  decide +kernel\n`);}
    out[`${base}/${block}.lean`]=`import ${ns}.Data\n\nnamespace ${ns}\n\n`+certs.join("\n")+`\nend ${ns}\n`;
  }
  out[`${base}.lean`]=imports.join("\n")+`\n\nnamespace ${ns}\nopen Brent.Paper2 ${MODULE}\n\nprivate theorem cronosGaugeAll (s : Fin 48) : CronosGaugeZ s := by\n  fin_cases s\n`+names.map(n=>`  · exact ${n}`).join("\n")+`\n\n${e.sig} := by
  intro s m i j
  have h := CronosInteger.restore (cronosGZ m)
    (CronosInteger.packedZ dps48PackedRows s (m + ${e.rotation}))
    (CronosInteger.packedZ cronosPackedRows (perm s) m) (cronosGZ (m + 1))
    cronosDenom (cronosMu s m) (scale s m) cronosDenom_nonzero
    (cronosMu_bind s m) i j (cronosGaugeAll s m i j)
  simp only [cronosGZ_matrix, CronosInteger.cast_packedZ] at h
  simpa only [dps48Table_eq_unpackTable, cronos_table_binding, cycRaw_unpackTable] using h
`+e.tail;
  return out;
}

function makeAlias(e,parent){
  const ns=`${MODULE}.${e.name}`,base=`${DIR}/${e.name}`;
  require(e.fingerprint===parent.fingerprint,"reuse requires identical original proof inputs");
  // Keep all original table/witness definitions and prove their equality in Lean.
  const p=e.prefix.replace(`import ${MODULE}.PackedTable`,`import ${MODULE}.Base`);
  return {[`${base}.lean`]:`import ${MODULE}.${parent.name}\n`+p+
`theorem cronosTable_parent : table = ${parent.name}.table := by rfl
theorem cronosG_parent : G = ${parent.name}.G := by rfl
theorem cronosPerm_parent : perm = ${parent.name}.perm := by rfl
theorem cronosScale_parent : scale = ${parent.name}.scale := by rfl

${e.sig} := by
  simpa only [cronosTable_parent, cronosG_parent, cronosPerm_parent, cronosScale_parent]
    using ${parent.name}.gauge_entries
`+e.tail};
}

function makePlan(entries,a,blockSize,deduplicate=true){
  require(Number.isSafeInteger(blockSize)&&blockSize>=1&&blockSize<=48,"block size must be 1..48");
  require(entries.length>0&&new Set(entries.map(e=>e.name)).size===entries.length,"empty or duplicate entries");
  const files={[`${DIR}/CronosInteger.lean`]:HELPER},parents=new Map(),results=[];
  for(const e of entries){
    const measured=replay(a,e);
    const parent=deduplicate?parents.get(e.fingerprint):undefined;
    if(!parent)parents.set(e.fingerprint,e);
    const generated=parent?makeAlias(e,parent):makeInteger(e,blockSize);
    for(const [p,s] of Object.entries(generated)){require(!(p in files),"duplicate generated file: "+p);files[p]=s;}
    results.push({entry:e.name,rotation:e.rotation,denominator:String(e.den),targetScale:e.target,parent:parent?.name??null,...measured});
  }
  return {files,report:{blockSize,entries:results,scalarChecks:results.reduce((n,e)=>n+e.checks,0),independentGaugeProofs:results.filter(x=>!x.parent).length*48,aliases:results.filter(x=>x.parent).length}};
}

import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"../..");
const args=process.argv.slice(2);
function arg(flag){const i=args.indexOf(flag);return i<0?undefined:args[i+1];}
const out=arg("--out");
const selected=arg("--entry");
const all=args.includes("--all");
if(!out|| (all&&selected))throw Error("usage: node lean/ci/generate_catalogue18_integer.mjs --out STAGE [--entry sparse | --all] [--block-size 8] [--check] [--no-deduplicate]");
const stage=path.resolve(out), lean=path.join(root,"lean");
require(stage!==root&&stage!==lean&&!stage.startsWith(lean+path.sep),"stage must not overwrite repository Lean sources");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const maps=JSON.parse(read("verification/dps48-catalogue-maps.json"));
const meta=JSON.parse(read("verification/scan-inputs.json"));
const entries=(all?OWNED:[selected||"sparse"]).map(name=>{
  require(OWNED.includes(name),"entry outside CRONOS ownership: "+name);
  const main=read(DIR+"/"+name+".lean");
  const dataPath=DIR+"/"+name+"/Data.lean";
  const data=fs.existsSync(path.join(root,dataPath))?read(dataPath):null;
  return parseEntry(name,main,data,maps,meta);
});
const plan=makePlan(entries,parseDPS(read("lean/Brent/Paper2/Data/DPS48.lean")),Number(arg("--block-size")||8),!args.includes("--no-deduplicate"));
const payload={...plan.files,"cronos-integer-manifest.json":JSON.stringify(plan.report,null,2)+"\n"};
if(args.includes("--check")){
  for(const [p,s] of Object.entries(payload))require(fs.existsSync(path.join(stage,p))&&fs.readFileSync(path.join(stage,p),"utf8")===s,"stale or missing staged file: "+p);
  // Reject stale generated blocks left by changed block sizes.
  for(const e of entries){const d=path.join(stage,DIR,e.name);if(fs.existsSync(d))for(const f of fs.readdirSync(d))if(f.endsWith(".lean"))require((DIR+"/"+e.name+"/"+f) in payload,"stale staged module: "+f);}
}else{
  require(!fs.existsSync(stage)||fs.readdirSync(stage).length===0,"use an empty stage directory (or --check)");
  for(const [p,s] of Object.entries(payload)){const dest=path.join(stage,p);fs.mkdirSync(path.dirname(dest),{recursive:true});fs.writeFileSync(dest,s,"utf8");}
}
console.log(JSON.stringify(plan.report,null,2));
