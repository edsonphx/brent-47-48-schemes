import { readFileSync, writeFileSync, existsSync, unlinkSync, mkdirSync } from "node:fs";
import { dirname } from "node:path";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";

function migrate(files){
  const fixed={
    Agent1AffineNormalization:"AffineReceivingNormalization",
    Agent1InverseFactor:"InverseFactorCancellation",
    Agent1NormalizationAudit:"AffineReceivingNormalizationAudit",
    Agent2TransportAudit:"RegularTransportAudit",
    Agent6RepairAudit:"PhysicalSourceAudit",
    CoordinatorCompilerAudit:"ClosureSpectralAudit",
    Agent1ActualAffineNormalization:"ActualAffineReceivingNormalization",
    Agent2MovingTransport:"MovingRootPhysicalTransport",
    Agent2RegularRootJet:"RegularOrderedRootJet",
    Agent2GraphDerivativeHandoff:"GraphDerivativeObligations",
    Agent5IntegrationBridge:"MarkedReceivingIntegration",
    Agent5IntegrationAudit:"MarkedReceivingIntegrationAudit",
    Agent6BaselineAudit:"DPS48BaselineAudit",
    Agent6ReleaseAudit:"DPS48ReleaseAudit",
    Agent111FinalIntegration:"MarkedReceivingFrontier",
    Agent100FinalProof:"MarkedEvenCentralizer",
    Agent34PhysicalUnits:"OrderedCoverPhysicalUnits",
    Agent52PhysicalUnits:"OddGraphPhysicalUnits",
    Agent66Completion:"WeightedCyclicCompletion",
    Agent76FinalClosure:"MarkedCyclicClosure",
    Agent134CertificateOptimization:"ForwardPivotCertificate",
    AGENT6_PRODUCTION:"ProductionVerification",
    Agent1FirstCrossReport:"FirstMarkedCrossReport"
  };
  const production=new Set(Object.keys(fixed).slice(0,6));
  const prefixes=Object.keys(fixed).sort((a,b)=>b.length-a.length||a.localeCompare(b));
  const tok=/[\p{L}_][\p{L}\p{N}\p{M}_]*/gu;
  const label=t=>/^(?:agent_?\d+[\p{L}\p{N}\p{M}_]*|coordinator[\p{L}\p{N}\p{M}_]*)$/iu.test(t);
  const numbered=t=>/^agent_?\d+[_\p{L}][\p{L}\p{N}\p{M}_]*$/iu.test(t);
  const stem=p=>p.split("/").at(-1).replace(/\.[^.]+$/,"");
  const tokens=s=>s.match(tok)||[];
  function mask(s){
    let o=[],i=0,d=0;
    const blank=c=>c==="\n"?"\n":" ";
    while(i<s.length){
      if(d){
        if(s.startsWith("/-",i)){o.push("  ");i+=2;d++;}
        else if(s.startsWith("-/",i)){o.push("  ");i+=2;d--;}
        else o.push(blank(s[i++]));
      }else if(s.startsWith("/-",i)){o.push("  ");i+=2;d=1;}
      else if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n")o.push(blank(s[i++]));}
      else if(s[i]==='"'){
        o.push(" ");i++;
        while(i<s.length){const c=s[i++];o.push(blank(c));if(c==='"')break;if(c==="\\"&&i<s.length)o.push(blank(s[i++]));}
      }else o.push(s[i++]);
    }
    return o.join("");
  }
  const lean=[...files].filter(([p])=>p.endsWith(".lean")),code=new Map(lean.map(([p,s])=>[p,mask(s)]));
  const names=new Set(),stems=new Set([...files.keys()].map(stem).filter(label)),reserved=new Set();
  for(const t of stems)names.add(t);
  for(const [p,s] of code)for(const t of tokens(s)){if(label(t))names.add(t);else reserved.add(t);}
  for(const p of files.keys())if(!label(stem(p)))reserved.add(stem(p));
  for(const [p,s] of files)for(const t of tokens(s))if(numbered(t)||Object.hasOwn(fixed,t)||/^Coordinator[A-Z]/.test(t))names.add(t);
  const map=new Map(),used=new Set(reserved);
  const suffixes=["Identities","Algebra","Certificate","Criterion","Lemmas","Reduction","Binding","Transport","Results","Proofs"];
  for(const old of [...names].sort((a,b)=>Number(production.has(b))-Number(production.has(a))||Number(Object.hasOwn(fixed,b))-Number(Object.hasOwn(fixed,a))||Number(stems.has(b))-Number(stems.has(a))||a.localeCompare(b))){
    const f=prefixes.find(k=>old.startsWith(k));
    const want=(f?fixed[f]+old.slice(f.length):old.replace(/^agent_?\d+_?/i,"").replace(/^coordinator_?/i,""))||"DevelopmentProof";
    if(production.has(old)&&used.has(want))throw Error("Production naming conflict: "+old+" -> "+want);
    const next=[want,...suffixes.map(x=>want+x)].find(n=>!used.has(n)&&!label(n)&&/^[\p{L}_][\p{L}\p{N}\p{M}_]*$/u.test(n));
    if(!next)throw Error("Unresolved identifier collision: "+old);
    map.set(old,next);used.add(next);
  }
  const rewrite=s=>s.replace(tok,t=>map.get(t)??t),rev=new Map([...map].map(([a,b])=>[b,a])),reverse=s=>s.replace(tok,t=>rev.get(t)??t);
  const squash=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>[...s.matchAll(/^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const result=new Map(),paths=new Map();
  for(const [p,old] of files){
    let s=old;
    if(p===".github/workflows/lean-audit.yml")s=s.replace("name: Lean verification (Agent 6)","name: Lean development verification").replace("'lean/agent6-production-audit', ","");
    s=rewrite(s);
    if(p.endsWith(".lean")){
      s=s.replace(/\bAgent\s*#?\s*\d+(?![\w])\s*[:.\u2013\u2014-]?\s*/gi,"Proof development: ")
       .replace(/\bCoordinator(?:'s)?\b/g,"Integration")
       .replace(/\bagent(s)?\b/gi,"development contributor$1");
      const after=mask(s),before=code.get(p);
      if(squash(after)!==squash(rewrite(before))||squash(reverse(after))!==squash(before))throw Error("Non-reversible Lean source change: "+p);
      if(JSON.stringify(imports(after))!==JSON.stringify(imports(before).map(rewrite)))throw Error("Import changed: "+p);
      const remain=tokens(after).filter(label);
      if(remain.length)throw Error("Temporary Lean identifiers remain: "+p+" "+remain.join(","));
    }
    const q=rewrite(p);
    if(result.has(q))throw Error("Path collision: "+p+" -> "+q);
    result.set(q,s);paths.set(p,q);
  }
  const mod=p=>p.slice(5,-5).replaceAll("/",".");
  const active=p=>p.startsWith("lean/")&&p.endsWith(".lean");
  const oldMods=new Map(lean.filter(([p])=>active(p)).map(([p])=>[mod(p),p]));
  const newMods=new Set([...result.keys()].filter(active).map(mod));
  if(oldMods.size!==newMods.size)throw Error("Module count changed");
  for(const [m,p] of oldMods){
    if(!newMods.has(mod(paths.get(p))))throw Error("Lost module: "+m);
    for(const dep of imports(code.get(p)))if(oldMods.has(dep)&&!newMods.has(rewrite(dep)))throw Error("Lost dependency: "+m+" -> "+dep);
  }
  const lingering=[...result.keys()].filter(p=>p.endsWith(".lean")&&/agent|coordinator/i.test(p));
  if(lingering.length)throw Error("Temporary filenames remain: "+lingering.join(","));
  const queries=s=>(s.match(/^\s*#print[ \t]+axioms\b/gm)||[]).length;
  const beforeQ=lean.reduce((n,[p,s])=>n+queries(s),0),afterQ=[...result].filter(([p])=>p.endsWith(".lean")).reduce((n,[p,s])=>n+queries(s),0);
  if(beforeQ!==afterQ)throw Error("Axiom query count changed");
  return {result,paths,map,summary:{leanFiles:lean.length,activeModules:oldMods.size,renamedLeanFiles:lean.filter(([p])=>paths.get(p)!==p).length,changedFiles:[...files].filter(([p,s])=>paths.get(p)!==p||result.get(p)!==s).length,renamedIdentifiers:map.size,axiomQueries:beforeQ}};
}

const script="lean/ci/normalize_lean_names.mjs",workflow=".github/workflows/normalize-lean-names.yml",receiptPath="lean/LEAN_NAME_MAP.json";
const tracked=execFileSync("git",["ls-files","-z"],{encoding:"utf8"}).split("\0").filter(Boolean);
const selected=tracked.filter(p=>p!==script&&p!==workflow&&p!==receiptPath&&(p.endsWith(".lean")||p==="README.md"||p==="Makefile"||((p.startsWith("lean/")||p.startsWith("tools/")||p.startsWith(".github/"))&&/\.(md|py|sh|toml|json|ya?ml)$/i.test(p))));
const files=new Map(selected.map(p=>[p,readFileSync(p,"utf8")]));
const plan=migrate(files);
if(!plan.summary.renamedLeanFiles){console.log("No temporary Lean filenames left.");process.exit(0);}
const manifest="SHA256SUMS.txt";
let manifestText=null;
if(tracked.includes(manifest)){
  manifestText=readFileSync(manifest,"utf8").split("\n").map(line=>{
    if(!line.trim())return line;
    const m=/^([0-9a-f]{64})  (.+)$/.exec(line);
    if(!m)throw Error("Unexpected manifest line: "+line);
    const [_,hash,raw]=m,p=raw.replace(/^\.\//,"");
    if(!plan.paths.has(p))return line;
    const q=plan.paths.get(p),s=plan.result.get(q);
    if(q===p&&s===files.get(p))return line;
    if(createHash("sha256").update(readFileSync(p)).digest("hex")!==hash)throw Error("Pre-migration checksum mismatch: "+p);
    return createHash("sha256").update(s,"utf8").digest("hex")+"  "+(raw.startsWith("./")?"./":"")+q;
  }).join("\n");
}
for(const [p,q] of plan.paths)if(q!==p&&existsSync(q)&&!files.has(q))throw Error("Would overwrite unselected file: "+q);
for(const [p,q] of plan.paths)if(q!==p)unlinkSync(p);
for(const [p,s] of plan.result){if(files.get(p)===s&&existsSync(p))continue;mkdirSync(dirname(p),{recursive:true});writeFileSync(p,s,"utf8");}
if(manifestText!==null&&manifestText!==readFileSync(manifest,"utf8"))writeFileSync(manifest,manifestText,"utf8");
const receipt={sourceCommit:execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim(),...plan.summary,identifiers:Object.fromEntries([...plan.map].sort(([a],[b])=>a.localeCompare(b))),files:Object.fromEntries([...plan.paths].filter(([a,b])=>a!==b)),scope:"Reversible identifier and file renaming only. No mathematical hypotheses discharged.",instructions:"Use the new identifiers for all future development and production. Do not restore obsolete filenames from an outdated checkout."};
writeFileSync(receiptPath,JSON.stringify(receipt,null,2)+"\n","utf8");
console.log(JSON.stringify(plan.summary,null,2));
