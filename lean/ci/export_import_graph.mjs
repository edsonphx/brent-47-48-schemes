#!/usr/bin/env node
// Read-only Git source extraction. No network requests, uploads, ref changes, or compiler invocation.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
const SCRIPT_PATH = fileURLToPath(import.meta.url);

function leanHeaderPrefix(source) {
 let depth=0,inString=false,inLine=false,maskedLine="",tokenStart=-1,awaitingModule=false;
 function finishLine(){
  const line=maskedLine.trim();
  if(!line)return null;
  if(awaitingModule){awaitingModule=false;return null;}
  if(line==="module"||line==="prelude")return null;
  const m=line.match(/^(?:(?:public|private|meta)\s+)*import(?:\s+(.*))?$/u);
  if(m){awaitingModule=!(m[1]??"").trim();return null;}
  return tokenStart;
 }
 for(let i=0;i<source.length;i++){
  const ch=source[i],next=source[i+1];
  if(ch==="\n"){const stop=finishLine();if(stop!==null)return source.slice(0,stop);maskedLine="";tokenStart=-1;inLine=false;continue;}
  if(inLine){maskedLine+=" ";continue;}
  if(depth){if(ch==="/"&&next==="-"){depth++;maskedLine+="  ";i++;}else if(ch==="-"&&next==="/"){depth--;maskedLine+="  ";i++;}else maskedLine+=" ";continue;}
  if(inString){if(ch==="\\"){maskedLine+=" ";if(i+1<source.length&&source[i+1]!=="\n"){i++;maskedLine+=" ";}}else if(ch==='"'){inString=false;maskedLine+=" ";}else maskedLine+=" ";continue;}
  if(ch==="-"&&next==="-"){inLine=true;maskedLine+="  ";i++;continue;}
  if(ch==="/"&&next==="-"){depth=1;maskedLine+="  ";i++;continue;}
  if(!/\s/u.test(ch)&&tokenStart<0)tokenStart=i;
  if(ch==='"'){inString=true;maskedLine+=" ";continue;}
  maskedLine+=ch;
 }
 const stop=finishLine();return stop===null?source:source.slice(0,stop);
}

function parseLeanHeader(source) {
 source=leanHeaderPrefix(source);
 let masked="",depth=0,inString=false,inLine=false;
 for(let i=0;i<source.length;i++){
  const ch=source[i],next=source[i+1];
  if(inLine){if(ch==="\n"){inLine=false;masked+="\n";}else masked+=" ";continue;}
  if(depth){if(ch==="/"&&next==="-"){depth++;masked+="  ";i++;}else if(ch==="-"&&next==="/"){depth--;masked+="  ";i++;}else masked+=ch==="\n"?"\n":" ";continue;}
  if(inString){if(ch==="\\"){masked+=" ";if(i+1<source.length){i++;masked+=source[i]==="\n"?"\n":" ";}}else if(ch==='"'){inString=false;masked+=" ";}else masked+=ch==="\n"?"\n":" ";continue;}
  if(ch==="-"&&next==="-"){inLine=true;masked+="  ";i++;continue;}
  if(ch==="/"&&next==="-"){depth=1;masked+="  ";i++;continue;}
  if(ch==='"'){inString=true;masked+=" ";continue;}masked+=ch;
 }
 if(depth)throw new Error("Unclosed block comment");if(inString)throw new Error("Unclosed quoted string");
 const imports=[];let prelude=false,explicitModule=false;
 const name=/^(?:[\p{L}_][\p{L}\p{N}_']*|«[^»]+»)(?:\.(?:[\p{L}_][\p{L}\p{N}_']*|«[^»]+»))*$/u;
 const lines=masked.split(/\r?\n/);
 for(let i=0;i<lines.length;i++){
  const line=lines[i].trim();if(!line)continue;
  if(line==="module"){explicitModule=true;continue;}if(line==="prelude"){prelude=true;continue;}
  const m=line.match(/^(?:(?:public|private|meta)\s+)*import(?:\s+(.*))?$/u);
  if(m){let rest=(m[1]??"").trim();if(!rest){do{i++;rest=(lines[i]??"").trim();}while(!rest&&i<lines.length);}rest=rest.replace(/^all(?:\s+|$)/u,"").trim();if(!rest)throw new Error("Missing import module");for(const mod of rest.split(/\s+/u)){if(!name.test(mod))throw new Error("Unexpected import token "+mod);imports.push(mod);}}
  else break;
 }
 return {imports,prelude,explicitModule};
}

function buildImportGraph(records, requestedRoots=["Brent"]) {
 const compare=(a,b)=>a<b?-1:a>b?1:0;
 const ordered=[...records].sort((a,b)=>compare(a.path,b.path)),modules=new Map();
 for(const r of ordered){if(modules.has(r.module))throw new Error("Duplicate module identity: "+r.module);modules.set(r.module,r);}
 const graph=Object.create(null),external=new Set(),missing=[],duplicates=[];
 for(const r of ordered){
  graph[r.module]=[...new Set(r.imports.filter(m=>modules.has(m)))].sort(compare);
  const seen=new Set();
  for(const m of r.imports){if(seen.has(m))duplicates.push([r.module,m]);seen.add(m);if(!modules.has(m)){external.add(m);if(m==="Brent"||m.startsWith("Brent.")||(!m.includes(".")&&m.endsWith("Audit")))missing.push([r.module,m]);}}
 }
 const color=new Map(),order=[],cycles=[];
 for(const root of modules.keys()){
  if(color.has(root))continue;
  const frames=[{node:root,next:0}],active=[root],indices=new Map([[root,0]]);
  color.set(root,1);
  while(frames.length){
   const frame=frames[frames.length-1],deps=graph[frame.node];
   if(frame.next===deps.length){frames.pop();active.pop();indices.delete(frame.node);color.set(frame.node,2);order.push(frame.node);continue;}
   const child=deps[frame.next++],state=color.get(child)||0;
   if(state===0){color.set(child,1);indices.set(child,active.length);active.push(child);frames.push({node:child,next:0});}
   else if(state===1)cycles.push([...active.slice(indices.get(child)),child]);
  }
 }
 const closures=Object.create(null),missingRoots=[];
 for(const root of [...new Set(requestedRoots)]){
  if(!modules.has(root)){missingRoots.push(root);closures[root]=[];continue;}
  const seen=new Set(),todo=[root];while(todo.length){const m=todo.pop();if(seen.has(m))continue;seen.add(m);todo.push(...graph[m]);}closures[root]=[...seen].sort(compare);
 }
 return {
  records:ordered,graph,external_explicit_imports:[...external].sort(compare),
  implicit_init_modules:ordered.filter(r=>!r.prelude).map(r=>r.module),
  missing_project_or_audit_imports:missing,duplicate_imports:duplicates,
  cycles,topological_order:cycles.length?null:order,closures,missing_requested_roots:missingRoots,
  counts:{files:ordered.length,source_bytes:ordered.reduce((n,r)=>n+r.git_bytes,0),
   explicit_import_occurrences:ordered.reduce((n,r)=>n+r.imports.length,0),
   project_import_edges:Object.values(graph).reduce((n,d)=>n+d.length,0),
   external_explicit_modules:external.size,closure_sizes:Object.fromEntries(Object.entries(closures).map(([m,c])=>[m,c.length]))}
 };
}

function runImportGraphTests(parseHeader,buildGraph) {
 let checks=0;
 const eq=(actual,expected,label)=>{if(JSON.stringify(actual)!==JSON.stringify(expected))throw new Error("Self-test failed: "+label);checks++;};
 const good=parseHeader('/- outer /- import Bad.Nested -/ import Bad.Outer -/\nmodule\nprelude\nimport all Init.Data.List.Basic\npublic meta import Brent.One\nimport Brent.Two\n#check "import Bad.String"\n');
 eq(good.imports,["Init.Data.List.Basic","Brent.One","Brent.Two"],"nested comments and qualifiers");
 const body=parseHeader("import Brent.One\nexample : True := by\n  module\n");
 eq(body.explicitModule,false,"module tactic is not a module header");
 const explicit=parseHeader("module\nprelude\nimport Init\n");
 eq([explicit.explicitModule,explicit.prelude],[true,true],"module and prelude headers");
 const continuation=parseHeader("import\n  Brent.One\nnamespace Example\n");
 eq(continuation.imports,["Brent.One"],"continued import");
 let rejected=false;try{parseHeader("/- unterminated");}catch{rejected=true;}eq(rejected,true,"malformed comments fail closed");
 const record=(module,imports)=>({path:"lean/"+module.replaceAll(".","/")+".lean",module,git_blob_sha:"0".repeat(40),git_bytes:0,sha256:"0".repeat(64),imports,prelude:false,explicitModule:false});
 const diamond=buildGraph([record("Brent",["Brent.Left","Brent.Right"]),record("Brent.Left",["Brent.Leaf"]),record("Brent.Right",["Brent.Leaf"]),record("Brent.Leaf",["Init"])]);
 eq(diamond.closures.Brent,["Brent","Brent.Leaf","Brent.Left","Brent.Right"],"diamond closure without duplicated nodes");
 eq(diamond.counts.project_import_edges,4,"project edges");
 for(const[m,deps]of Object.entries(diamond.graph))for(const d of deps)if(diamond.topological_order.indexOf(d)>diamond.topological_order.indexOf(m))throw new Error("Self-test failed: dependency order");
 checks++;
 const bad=buildGraph([record("Brent",["Brent.Loop","MissingAudit","Mathlib.Data.Nat.Basic"]),record("Brent.Loop",["Brent","Brent"])]);
 eq(bad.cycles,[["Brent","Brent.Loop","Brent"]],"cycle detection");
 eq(bad.missing_project_or_audit_imports,[["Brent","MissingAudit"]],"missing local audit versus external Mathlib");
 eq(bad.duplicate_imports,[["Brent.Loop","Brent"]],"duplicate import");
 const prototype=buildGraph([record("Brent",["__proto__"]),record("__proto__",["Brent.Leaf"]),record("Brent.Leaf",[])],["Brent","__proto__"]);
 eq(Object.keys(prototype.graph).sort(),["Brent","Brent.Leaf","__proto__"],"prototype-like module is an ordinary graph key");
 eq(prototype.closures["__proto__"],["Brent.Leaf","__proto__"],"prototype-like requested root");
 eq(prototype.counts.project_import_edges,2,"prototype-like module edges");

 // Header-only regressions: legal Lean character/raw-string bodies are opaque here.
 eq(parseHeader("import Init\n\ndef quote : Char := '\\\"'\n").imports,["Init"],"legal quoted character in body is not a header string");
 eq(parseHeader("import Init\n\ndef raw : String := r#\"contains a \\\" quote\"#\n").imports,["Init"],"raw body string does not affect header");
 eq(parseHeader("import Init\n/- declaration documentation\n-/ def quote : Char := '\\\"'\n").imports,["Init"],"comment closes on first body line");
 eq(parseHeader("import\n/- separator -/\n  Init\n\ndef quote : Char := '\\\"'\n").imports,["Init"],"continued import before a quoted-character body");
 eq(parseHeader("module\nprelude\npublic import Lean.Elab.Command\npublic import Lean.Parser.Syntax\npublic meta import Lean.Parser.Syntax\nimport Init.Data.String.Modify\nimport Init.Omega\n\npublic section\n\ndef quote : Char := '\\\"'\n").imports,["Lean.Elab.Command","Lean.Parser.Syntax","Lean.Parser.Syntax","Init.Data.String.Modify","Init.Omega"],"pinned core header preserves duplicate meta import");
 for(const [source,label] of [["import Init bad-token\n","unsupported import token"],["import\n","missing import module"],["import \"Init\n","unclosed quoted import header"]]){
  rejected=false;try{parseHeader(source);}catch{rejected=true;}eq(rejected,true,label);
 }
 return checks;
}

function main() {
 const args=process.argv.slice(2);
 const usage="Usage: node lean/ci/export_import_graph.mjs --output NEW.json [--rev HEAD|FULL_COMMIT_SHA] [--root MODULE ...]\n       node lean/ci/export_import_graph.mjs --self-test";
 if(args.length===1&&args[0]==="--self-test"){console.log("Import graph core checks passed: "+runImportGraphTests(parseLeanHeader,buildImportGraph));return;}
 if(args.length===1&&args[0]==="--help"){console.log(usage);return;}
 let revision="HEAD",output=null;const roots=["Brent"],seenOptions=new Set();
 for(let i=0;i<args.length;i++){
  const key=args[i];if(!["--rev","--output","--root"].includes(key)||i+1>=args.length)throw new Error(usage);
  const value=args[++i];if(value.startsWith("--"))throw new Error("Missing value for "+key);
  if(key!=="--root"&&seenOptions.has(key))throw new Error("Repeated option "+key);seenOptions.add(key);
  if(key==="--rev")revision=value;else if(key==="--output")output=value;else roots.push(value);
 }
 if(!output)throw new Error(usage);
 if(!/^(?:HEAD|[0-9a-f]{40})$/i.test(revision))throw new Error("--rev must be HEAD or a complete 40-digit commit SHA");
 let repoRoot=process.cwd();
 const git=(argv,options={})=>execFileSync("git",["--no-replace-objects","--no-lazy-fetch",...argv],{cwd:repoRoot,maxBuffer:64*1024*1024,...options});
 repoRoot=git(["rev-parse","--show-toplevel"],{encoding:"utf8"}).trim();
 const commit=git(["rev-parse","--verify",revision+"^{commit}"],{encoding:"utf8"}).trim();
 if(!/^[0-9a-f]{40}$/.test(commit))throw new Error("Unexpected Git commit identity");
 const tree=git(["rev-parse",commit+"^{tree}"],{encoding:"utf8"}).trim();
 const rawTree=git(["ls-tree","-r","-l","-z",commit,"--","lean"],{encoding:"utf8"});
 const entries=[];
 for(const entry of rawTree.split("\0")){
  if(!entry)continue;const tab=entry.indexOf("\t");if(tab<0)throw new Error("Malformed ls-tree record");
  const path=entry.slice(tab+1);if(!path.startsWith("lean/")||!path.endsWith(".lean"))continue;
  const [mode,type,sha,sizeText,...extra]=entry.slice(0,tab).trim().split(/\s+/),size=Number(sizeText);
  if(!["100644","100755"].includes(mode)||type!=="blob"||!/^[0-9a-f]{40}$/.test(sha)||!Number.isSafeInteger(size)||size<0||extra.length)throw new Error("Unexpected Lean source object: "+path);
  entries.push({path,sha,size});
 }
 entries.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 if(!entries.length)throw new Error("No tracked Lean source files at the requested commit");
 const sourceBytes=entries.reduce((n,e)=>n+e.size,0);
 if(sourceBytes>256*1024*1024)throw new Error("Requested source snapshot exceeds the 256 MiB extraction limit");
 const batch=git(["cat-file","--batch"],{input:entries.map(e=>e.sha).join("\n")+"\n",maxBuffer:sourceBytes+entries.length*128+1024});
 const hash=(kind,value)=>createHash(kind).update(value).digest("hex");
 const records=[];let offset=0;
 for(const e of entries){
  const newline=batch.indexOf(10,offset);if(newline<0)throw new Error("Truncated cat-file header");
  const header=batch.subarray(offset,newline).toString("ascii");
  if(header!==e.sha+" blob "+e.size)throw new Error("Blob header differs from pinned tree: "+e.path);
  const start=newline+1,end=start+e.size;if(end>=batch.length||batch[end]!==10)throw new Error("Truncated blob: "+e.path);
  const bytes=batch.subarray(start,end),source=bytes.toString("utf8");
  if(!Buffer.from(source,"utf8").equals(bytes))throw new Error("Invalid UTF-8 source: "+e.path);
  const objectHash=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  if(objectHash!==e.sha)throw new Error("Git source identity mismatch: "+e.path);
  records.push({path:e.path,module:e.path.slice(5,-5).replaceAll("/","."),git_blob_sha:e.sha,git_bytes:bytes.length,sha256:hash("sha256",bytes),...parseLeanHeader(source)});
  offset=end+1;
 }
 if(offset!==batch.length)throw new Error("Unexpected trailing cat-file output");
 const analysis=buildImportGraph(records,roots);
 const report={schema_version:1,kind:"lexical_source_import_graph",source_commit:commit,source_git_tree:tree,extractor_sha256:hash("sha256",readFileSync(SCRIPT_PATH)),scope:"Tracked Lean sources from the exact committed Git tree; excludes the worktree and archive/. This is not a Lean compiler dependency check or kernel/axiom acceptance.",...analysis};
 const content=JSON.stringify(report,null,2)+"\n",target=resolve(output);
 mkdirSync(dirname(target),{recursive:true});
 writeFileSync(target,content,{encoding:"utf8",flag:"wx"});
 console.log(JSON.stringify({output:target,sha256:hash("sha256",content),source_commit:commit,...analysis.counts},null,2));
 if(analysis.cycles.length||analysis.missing_project_or_audit_imports.length||analysis.missing_requested_roots.length)process.exitCode=1;
}

try { main(); } catch (error) { console.error(error instanceof Error ? error.message : String(error)); process.exitCode=1; }
