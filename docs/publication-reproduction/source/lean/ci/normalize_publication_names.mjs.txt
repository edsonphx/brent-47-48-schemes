#!/usr/bin/env node
// Source-only publication naming migration. Dry run by default.
// Run from the publication checkout with --apply to change tracked files.
// This temporary utility deletes itself after a successful apply.
// No Lean invocation, CI, git commit, push, or cache manipulation.
import {readFileSync,writeFileSync,existsSync,mkdirSync,unlinkSync,statSync,chmodSync} from "node:fs";
import {dirname} from "node:path";
import {execFileSync} from "node:child_process";
import {createHash} from "node:crypto";
const mapping={
  "Atlas": "BinaryScheme",
  "Caldrix": "RestrictedTangents",
  "Dimetrix": "RestrictedDimensions",
  "Ferrox": "BinaryOrbit",
  "Finitrix": "FiniteJet",
  "Generix": "GenericRestricted",
  "Helios": "RationalFamilies",
  "Jetrix": "JetCertificate",
  "Prometheus": "IntegralGeometry",
  "Spectrix": "SpectralCompatibility",
  "Tessar": "FamilyDegeneration",
  "Vectrix": "SymmetryClassification",
  "Boss": "Publication",
  "Orbitrix": "RestrictedOrbits",
  "Originix": "SourceProvenance",
  "Geometrix": "MarkedGeometry",
  "Kernix": "IntegralCompletion",
  "Veridon": "PublicationTrust",
  "Orvex": "IndependentReplay",
  "Cronos": "IntegerGaugeCertificate"
};
const fixed={
  "AtlasIntegerGauge": "DenominatorClearedGauge",
  "CronosInteger": "CatalogueIntegerArithmetic",
  "BossDimetrixSaturationAudit": "RestrictedSaturationAudit",
  "BossGeometrixRegularityAudit": "MarkedGeometryRegularityAudit",
  "BossOriginixComposedAAudit": "ComposedSourceProvenanceAAudit",
  "BossOriginixDirectAAudit": "DirectSourceProvenanceAAudit",
  "BossOriginixDirectBAudit": "DirectSourceProvenanceBAudit",
  "BossOriginixDirectCAudit": "DirectSourceProvenanceCAudit",
  "KernixIntegralCompletionAudit": "OriginalIntegralCompletionAudit",
  "PrometheusIntegralModelsAudit": "IntegralModelsAudit",
  "PrometheusTruncatedComparisonAudit": "IntegralTruncatedComparisonAudit",
  "VeridonPublicationAudit": "PublicationTrustAudit",
  "AtlasBinaryTangentAudit": "BinaryTangentAudit",
  "JetrixFiniteCertificateAudit": "FiniteJetCertificateAudit",
  "FerroxOrbitOpennessAudit": "BinaryOrbitOpennessAudit"
};
const kebab=s=>s.replace(/([a-z])([A-Z])/g,"$1-$2").toLowerCase();
const snake=s=>kebab(s).replaceAll("-","_");
function rename(s){
 for(const [a,b] of Object.entries(fixed))s=s.replaceAll(a,b);
 for(const [a,b] of Object.entries(mapping)){
  s=s.replace(new RegExp(a+"(?![a-z])","g"),b);
  s=s.replace(new RegExp("(?<![A-Za-z0-9])"+a.toUpperCase()+"(?![A-Za-z0-9])","g"),snake(b).toUpperCase());
  s=s.replace(new RegExp("(?<![A-Za-z0-9])"+a.toLowerCase()+"(?![a-z0-9])","g"),(m,off,src)=>src[off+m.length]==="-"||src[off-1]==="-"?kebab(b):src[off+m.length]==="_"||src[off-1]==="_"?snake(b):/^[A-Z]/.test(src.slice(off+m.length))?b[0].toLowerCase()+b.slice(1):snake(b));
 }
 return s.replace(/(?<![A-Za-z0-9])agent-(\d+)(?=[-./]|$)/gi,"source-batch-$1");
}
function rewrite(s,p){
 // Historical JSON receipts retain the original revision and blob paths.
 if(p.endsWith(".json")&&p!=="lean/ci/closure_groups.json")return s;
 const keep=[];
 s=s.replace(/https?:\/\/[^\s<>"'`]*\/(?:blob|tree)\/[0-9a-f]{7,40}\/[^\s<>"'`]+|audit\/prometheus-integral-publication|"[A-Za-z0-9+\/=_-]{128,}"/g,x=>`\x01${keep.push(x)-1}\x02`);
 s=rename(s);
 return s.replace(/\x01(\d+)\x02/g,(_,i)=>keep[+i]);
}
const mod=p=>p.startsWith("lean/")&&p.endsWith(".lean")?p.slice(5,-5).replaceAll("/","."):null;
const imports=s=>[...s.matchAll(/^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/).filter(Boolean));
function makePlan(files,tracked){
 const dest=new Map(tracked.map(p=>[p,files.has(p)?rename(p):p])),seen=new Set();
 for(const [p,q] of dest){if(seen.has(q))throw Error("Destination collision: "+p+" -> "+q);seen.add(q)}
 const modules=new Map([...dest].filter(([p])=>mod(p)).map(([p,q])=>[mod(p),mod(q)]));
 const newModules=new Set([...modules.values()]);
 let out=new Map(),moves=0,queries=0;
 for(const [p,s] of files){
  const q=dest.get(p),t=rewrite(s,p);
  if(!q)throw Error("Untracked migration source: "+p);
  if(p.endsWith(".lean")){
   const a=imports(s),b=imports(t);
   if(a.length!==b.length||a.some((x,i)=>modules.has(x)&&b[i]!==modules.get(x)))throw Error("Import changed incorrectly: "+p);
   if(a.some((x,i)=>modules.has(x)&&!newModules.has(b[i])))throw Error("Local import missing: "+p);
   const n=(s.match(/#print[ \t]+axioms\b/g)||[]).length;
   if(n!==(t.match(/#print[ \t]+axioms\b/g)||[]).length)throw Error("Axiom-query count changed: "+p);
   queries+=n;
   if(JSON.stringify(s.match(/\d+/g)||[])!==JSON.stringify(t.match(/\d+/g)||[]))throw Error("Numeric source token changed: "+p);
  }
  if(p==="lean/ci/closure_groups.json"){
   const groups=JSON.parse(t),old=JSON.parse(s);
   if(groups.length!==old.length||new Set(groups.map(g=>g.name)).size!==groups.length)throw Error("Closure group count or identity collision");
   for(const g of groups)for(const x of [...(g.targets??[]),...(g.audits??[])])if(!newModules.has(x.replaceAll("/",".")))throw Error("Missing closure module: "+g.name+" / "+x);
  }
  if(q!==p)moves++;
  if(q!==p||t!==s)out.set(p,{path:q,content:t});
 }
 const legacy=Object.keys(mapping).join("|")+"|agent-\\d+",remaining=new RegExp(legacy,"i");
 for(const [p,q] of dest)if(remaining.test(q))throw Error("Temporary filename remains: "+q);
 return {out,dest,summary:{selected_files:files.size,renamed_files:moves,changed_files:out.size,checked_axiom_queries:queries,active_modules:modules.size}};
}
function selfTest(){
 const input=new Map([
 ["lean/Brent/Paper2/Jetrix/Example.lean","namespace Brent.Paper2.Jetrix\ntheorem good : 151 = 151 := rfl\nend Brent.Paper2.Jetrix\n"],
 ["lean/ExampleAudit.lean","import Brent.Paper2.Jetrix.Example\n#print axioms Brent.Paper2.Jetrix.good\n"],
 ["lean/ci/closure_groups.json",'[{"name":"jetrix-example","targets":["Brent.Paper2.Jetrix.Example"],"audits":["ExampleAudit"]}]'],
 ["verification/originix-receipt.json",'{"old":"lean/Brent/Paper2/Jetrix/Example.lean","sha":"abcd"}'],
 ["docs/caldrix-open-locus.md","See Brent.Paper2.Jetrix.Example and https://github.com/example/repo/blob/1234567/lean/Brent/Paper2/Jetrix/Example.lean.\n"]
 ]);
 const p=makePlan(input,[...input.keys()]);
 if(rename("lean/Brent/Paper2/Early/Catalogue18/AtlasIntegerGauge.lean")!=="lean/Brent/Paper2/Early/Catalogue18/DenominatorClearedGauge.lean"||rename("lean/consolidation/agent-01.json")!=="lean/consolidation/source-batch-01.json"||rename("verification/finitrix_independent_regeneration.cjs")!=="verification/finite_jet_independent_regeneration.cjs"||rename("CronosInteger")!=="CatalogueIntegerArithmetic")throw Error("Legacy naming regression failed");
 if(p.summary.renamed_files!==3||!p.out.get("lean/ExampleAudit.lean").content.includes("Brent.Paper2.JetCertificate.Example")||p.out.get("verification/originix-receipt.json").content!==input.get("verification/originix-receipt.json")||!p.out.get("docs/caldrix-open-locus.md").content.includes("blob/1234567/lean/Brent/Paper2/Jetrix/Example.lean"))throw Error("Migration self-test failed");
}
selfTest();
const args=process.argv.slice(2);
if(args.includes("--self-test")){console.log("Publication naming regression passed.");process.exit(0)}
if(args.some(x=>x!=="--apply"))throw Error("Usage: node lean/ci/normalize_publication_names.mjs [--apply|--self-test]");
const git=(...args)=>execFileSync("git",args,{encoding:"utf8",maxBuffer:32*1024*1024});
process.chdir(git("rev-parse","--show-toplevel").trim());
if(git("status","--porcelain","--untracked-files=no").trim())throw Error("Require a clean tracked checkout");
const scriptPath="lean/ci/normalize_publication_names.mjs";
const tracked=git("ls-files","-z").split("\0").filter(Boolean);
// Scan every tracked source and configuration: some legacy names predate
// this publication PR, and unchanged files may import moved modules.
const selected=tracked.filter(p=>p!==scriptPath&&(/\.(lean|md|json|py|mjs|cjs|js|sh|toml|ya?ml|tex|txt|rst|cfg|ini)$/i.test(p)||/(^|\/)(Makefile|Dockerfile|\.gitignore|\.gitattributes)$/.test(p)));
const files=new Map(selected.map(p=>[p,readFileSync(p,"utf8")]));
const p=makePlan(files,tracked);

// The changed-file-only plan validates the imports of files it rewrites.
// Also inspect untouched Lean modules: an unchanged importer can still
// reference a moved module, even when every changed file is internally valid.
function preflightUnchanged(plan,tracked){
 const moved=new Map([...plan.dest].filter(([p,q])=>p!==q&&mod(p))
    .map(([p,q])=>[mod(p),mod(q)]));
 const broken=[];
 for(const p of tracked){
  if(!p.endsWith(".lean")||plan.out.has(p))continue;
  for(const name of imports(readFileSync(p,"utf8"))){
   if(moved.has(name))broken.push({importer:p,old_module:name,new_module:moved.get(name)});
  }
 }
 return broken;
}
// Historical receipts must retain their original digests. A live verifier
// containing a pin for a rewritten Lean blob is a separate migration concern.
// Report it rather than silently changing a digest to make the verifier pass.
function preflightPins(plan,files,tracked){
 const blob=s=>{const b=Buffer.from(s,"utf8");return createHash("sha1")
    .update("blob "+b.length+"\0").update(b).digest("hex")};
 const changedBlobs=new Map();
 for(const [old,next] of plan.out){
  if(!old.endsWith(".lean"))continue;
  const before=blob(files.get(old)),after=blob(next.content);
  if(before!==after)changedBlobs.set(before,{old_path:old,new_path:next.path,
     old_blob:before,new_blob:after});
 }
 const stale=[];
 for(const p of tracked){
  if(p===scriptPath||!/\.(py|mjs|cjs|js|sh)$/.test(p))continue;
  const next=plan.out.get(p);
  const source=next?.content??readFileSync(p,"utf8");
  const refs=new Set(source.match(/\b[0-9a-f]{40}\b/g)??[]);
  for(const pin of refs){
   if(changedBlobs.has(pin))stale.push({verifier:next?.path??p,...changedBlobs.get(pin)});
  }
 }
 return stale;
}
const brokenImports=preflightUnchanged(p,tracked);
const stalePins=preflightPins(p,files,tracked);
if(brokenImports.length)console.error(JSON.stringify({broken_untouched_imports:brokenImports},null,2));
if(stalePins.length)console.error(JSON.stringify({candidate_stale_source_pins:stalePins},null,2));
// Never permit an import break. A pin hit may intentionally reference a
// historical Git blob; keep it visible for review, not an automatic rewrite.
if(brokenImports.length)throw Error("Untouched modules import moved modules; extend the migration plan.");

const head=git("rev-parse","HEAD").trim();
const manifest="SHA256SUMS.txt";
let manifestOut=null;
if(existsSync(manifest)){
 const original=readFileSync(manifest,"utf8");
 manifestOut=original.split("\n").map(line=>{
  if(!line.trim())return line;
  const m=/^([0-9a-f]{64})  (.+)$/.exec(line);if(!m)throw Error("Malformed checksum manifest");
  const raw=m[2],old=raw.replace(/^\.\//,""),next=p.out.get(old);
  if(!next)return line;
  const hash=buf=>createHash("sha256").update(buf).digest("hex");
  if(hash(readFileSync(old))!==m[1])throw Error("Existing checksum mismatch: "+old);
  return hash(next.content)+"  "+(raw.startsWith("./")?"./":"")+next.path;
 }).join("\n");
}
for(const [old,next] of p.out)if(next.path!==old&&existsSync(next.path)&&!files.has(next.path))throw Error("Destination already exists: "+next.path);
const receipt={source_commit:head,scope:"Source-only path and identifier normalization; historical receipt bytes preserved. No theorem acceptance claimed.",...p.summary, candidate_stale_source_pins:stalePins};
console.log(JSON.stringify(receipt,null,2));
if(!args.includes("--apply")){console.log("Dry run only. Use --apply to modify the clean checkout.");process.exit(0)}
if(stalePins.length)throw Error("Live verifier source pins need explicit reconciliation before migration; inspect the dry-run output.");
if(git("rev-parse","HEAD").trim()!==head||git("status","--porcelain","--untracked-files=no").trim())throw Error("Checkout changed after planning");
const receiptPath="docs/publication-naming-receipt.json";
if(existsSync(receiptPath))throw Error("Receipt already exists; inspect before replacing");
const modes=new Map([...p.out].map(([old,next])=>[next.path,statSync(old).mode&0o777]));
for(const [old,next] of p.out)if(next.path!==old)unlinkSync(old);
for(const [old,next] of p.out){mkdirSync(dirname(next.path),{recursive:true});writeFileSync(next.path,next.content,"utf8");chmodSync(next.path,modes.get(next.path))}
if(manifestOut!==null&&manifestOut!==readFileSync(manifest,"utf8"))writeFileSync(manifest,manifestOut,"utf8");
writeFileSync(receiptPath,JSON.stringify(receipt,null,2)+"\n","utf8");
if(existsSync(scriptPath))unlinkSync(scriptPath);
console.log("Migration applied locally. Inspect git diff --check and commit separately; no build or push performed.");
