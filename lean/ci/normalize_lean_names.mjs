import { readFileSync, writeFileSync, existsSync, unlinkSync, mkdirSync } from "node:fs";
import { dirname } from "node:path";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";

function scanLean(s){
  const parts=[];
  let i=0,start=0;
  while(i<s.length){
    let kind=null;
    if(s.startsWith("/-",i)||s.startsWith("--",i))kind="comment";
    else if(s[i]==='"')kind="string";
    if(!kind){i++;continue;}
    if(start<i)parts.push({kind:"code",text:s.slice(start,i)});
    const a=i;
    if(s.startsWith("/-",i)){
      i+=2;
      let depth=1;
      while(i<s.length&&depth){
        if(s.startsWith("/-",i)){i+=2;depth++;}
        else if(s.startsWith("-/",i)){i+=2;depth--;}
        else i++;
      }
    }else if(s.startsWith("--",i)){
      while(i<s.length&&s[i]!=="\n")i++;
    }else{
      i++;
      while(i<s.length){
        const c=s[i++];
        if(c==='"')break;
        if(c==="\\"&&i<s.length)i++;
      }
    }
    parts.push({kind,text:s.slice(a,i)});
    start=i;
  }
  if(start<s.length)parts.push({kind:"code",text:s.slice(start)});
  return parts;
}

function transformLean(s,codeFn,commentFn){
  return scanLean(s).map(p=>p.kind==="code"?codeFn(p.text):p.kind==="comment"?commentFn(p.text):p.text).join("");
}

function cleanAttribution(s){
  return s.replace(/\bAgent[ \t]*#?[ \t]*\d+(?![\w])/gi,"development contributor")
    .replace(/\bCoordinator(?:'s)?\b/g,"Integration")
    .replace(/\bagent(s)?\b/gi,"development contributor$1");
}

function leanShape(s){
  return scanLean(s).map(p=>p.kind==="comment"?" "+"\n".repeat((p.text.match(/\n/g)||[]).length):p.text).join("");
}

function maskLean(s){
  return scanLean(s).map(p=>p.kind==="code"?p.text:p.text.replace(/[^\n]/g," ")).join("");
}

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
    Agent6Release:"DPS48Release",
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
  const mask=maskLean;
  const lean=[...files].filter(([p])=>p.endsWith(".lean")),code=new Map(lean.map(([p,s])=>[p,mask(s)]));
  const names=new Set(),stems=new Set([...files.keys()].map(stem).filter(label)),reserved=new Set();
  for(const t of stems)names.add(t);
  for(const [p,s] of code)for(const t of tokens(s)){if(label(t))names.add(t);else reserved.add(t);}
  for(const p of files.keys())if(!label(stem(p)))reserved.add(stem(p));
  for(const [p,s] of files)for(const t of tokens(s))if(numbered(t)||Object.hasOwn(fixed,t)||/^Coordinator[A-Z]/.test(t))names.add(t);
  const map=new Map(),used=new Set(reserved),canonicalAliases=new Map();
  const suffixes=["Identities","Algebra","Certificate","Criterion","Lemmas","Reduction","Binding","Transport","Results","Proofs"];
  for(const old of [...names].sort((a,b)=>Number(production.has(b))-Number(production.has(a))||Number(Object.hasOwn(fixed,b))-Number(Object.hasOwn(fixed,a))||Number(stems.has(b))-Number(stems.has(a))||a.localeCompare(b))){
    const f=prefixes.find(k=>old.startsWith(k));
    const want=(f?fixed[f]+old.slice(f.length):old.replace(/^agent_?\d+_?/i,"").replace(/^coordinator_?/i,""))||"DevelopmentProof";
    if(production.has(old)&&used.has(want)){
      // A concurrent production rename may already have installed the
      // intended canonical module. Do not rename that module a second time.
      const declared=v=>[...v.matchAll(/^\s*namespace\s+([^\s]+)/gm)]
        .some(m=>m[1].split(".").includes(old));
      if(stems.has(old)||![...files.keys()].some(p=>stem(p)===want)||
          [...code.values()].some(declared))
        throw Error("Production naming conflict: "+old+" -> "+want);
      map.set(old,want);canonicalAliases.set(old,want);
      continue;
    }
    const next=[want,...suffixes.map(x=>want+x)].find(n=>!used.has(n)&&!label(n)&&/^[\p{L}_][\p{L}\p{N}\p{M}_]*$/u.test(n));
    if(!next)throw Error("Unresolved identifier collision: "+old);
    map.set(old,next);used.add(next);
  }
  const rewrite=s=>s.replace(tok,t=>map.get(t)??t);
  const canonicalize=s=>s.replace(tok,t=>canonicalAliases.get(t)??t);
  // Only newly allocated names are inverted globally. A canonicalized
  // reference is intentionally identical to its already-renamed target.
  const rev=new Map([...map].filter(([a])=>!canonicalAliases.has(a)).map(([a,b])=>[b,a]));
  const reverse=s=>s.replace(tok,t=>rev.get(t)??t);
  const squash=s=>s.replace(/\s+/g," ").trim();
  const imports=s=>[...s.matchAll(/^\s*(?:(?:public|private|meta)\s+)*import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const result=new Map(),paths=new Map();
  for(const [p,old] of files){
    let s=old;
    if(p===".github/workflows/lean-audit.yml")s=s.replace("name: Lean verification (Agent 6)","name: Lean development verification").replace("'lean/agent6-production-audit', ","");
    if(p.endsWith(".lean")){
      // Identifier renaming is confined to code; strings remain unchanged.
      // Cosmetic attribution cleanup is confined to comments and cannot
      // consume the newline that terminates a line comment.
      s=transformLean(old,rewrite,c=>cleanAttribution(rewrite(c)));
      const after=mask(s),before=code.get(p);
      const restored=transformLean(s,reverse,c=>c);
      if(squash(after)!==squash(rewrite(before))||
          leanShape(restored)!==leanShape(transformLean(old,canonicalize,c=>c)))
        throw Error("Non-reversible Lean source change: "+p);
      if(JSON.stringify(imports(after))!==JSON.stringify(imports(before).map(rewrite)))throw Error("Import changed: "+p);
      const remain=tokens(after).filter(label);
      if(remain.length)throw Error("Temporary Lean identifiers remain: "+p+" "+remain.join(","));
    }else{
      s=rewrite(s);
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


/** Regression: a contributor reference at the end of a line comment
 * must not swallow the next Lean declaration. Test the complete migration,
 * including namespace references and literal strings. */
function testMigration(){
  const source="import Brent\nimport Brent.Paper2.Geometry.ActualJacobianRank\nimport Brent.Paper2.Residual.ActualPhysicalClosure\n\nnamespace Brent.Paper2.Agent6Release\ntheorem exactDimension : ringKrullDim DPS48LocalRing = 151 :=\n  Brent.Paper2.dps48_local_dimension\ntheorem exactCombined :\n    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153 :=\n  Brent.Paper2.dps48_dimension_and_jacobian\n-- Proposed public API name, to be coordinated with Agent 5.\ntheorem exactReceiving : Residual.ActualPhysicalClosure.ReceivingCompatible :=\n  Brent.Paper2.dps48_receiving_compatible\nend Brent.Paper2.Agent6Release\n\n#print axioms Brent.Paper2.Agent6Release.exactDimension\n#print axioms Brent.Paper2.Agent6Release.exactCombined\n#print axioms Brent.Paper2.Agent6Release.exactReceiving\n";
  const stringFixture="-- Agent 5.\ndef label := \"Agent 5.\\nCoordinator\"\n/- Agent 6.\n  /- Agent 7. -/\n-/\ntheorem good : True := True.intro\n";
  const input=new Map([
    ["lean/Agent6ReleaseAudit.lean",source],
    ["lean/Example.lean",stringFixture]
  ]);
  const plan=migrate(input);
  const audit=plan.result.get("lean/DPS48ReleaseAudit.lean");
  if(!audit||!audit.includes("\ntheorem exactReceiving :")||
      !audit.includes("#print axioms Brent.Paper2.DPS48Release.exactReceiving"))
    throw Error("Release-audit line-comment regression");
  if(leanShape(plan.result.get("lean/Example.lean"))!==leanShape(stringFixture))
    throw Error("String/nested-comment regression");
  if(plan.summary.axiomQueries!==3||plan.summary.renamedLeanFiles!==1)
    throw Error("Regression changed the audit query or module count");
  const canonical="lean/Brent/Paper2/Nonlinear/AffineReceivingNormalization.lean";
  const partial=new Map([
    [canonical,"namespace Brent.Paper2.Nonlinear.AffineReceivingNormalization\ntheorem ok : True := True.intro\nend Brent.Paper2.Nonlinear.AffineReceivingNormalization\n"],
    ["lean/Agent1ActualAffineNormalizationAudit.lean","import Brent.Paper2.Nonlinear.Agent1AffineNormalization\n#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.ok\n"]
  ]);
  const merged=migrate(partial);
  const expected="import Brent.Paper2.Nonlinear.AffineReceivingNormalization\n#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.ok\n";
  if(merged.result.get(canonical)!==partial.get(canonical)||
      merged.result.get("lean/ActualAffineReceivingNormalizationAudit.lean")!==expected)
    throw Error("Concurrent canonical-name regression");
  console.log("Naming migration regression tests passed.");
}
testMigration();
if(process.argv.includes("--self-test"))process.exit(0);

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
