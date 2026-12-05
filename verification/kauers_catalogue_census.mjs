#!/usr/bin/env node
// Independent catalogue census. No Lean invocation. All per-file
// permutations are emitted as JSONL, while only four canonical tables
// and one decoded input table are held in memory.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"..");
const paths=["lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_0.lean","lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_1.lean","lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_2.lean","lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_3.lean","verification/symmetry-classification-tomar-appendix-transcription.json"];
const representativePaths=["lean/Brent/Paper2/Data/AT47.lean","lean/Brent/Paper2/Data/KM47.lean","lean/Brent/Paper2/Data/C3.lean"];
const rankCache=new Int8Array(65536).fill(-1);
function check(p,s){if(!p)throw Error(s)}

function repsOf(text){const x=JSON.parse(text);check(x.rows.length===47&&x.rows.every((r,i)=>r.term===i&&r.masks.length===15),"representative data shape");return Object.fromEntries(x.table_columns.map((s,i)=>[s.toLowerCase(),x.rows.map(r=>r.masks.slice(i*3,i*3+3))]))}

function leanRepresentative(text,name){
  const m=text.match(new RegExp("def "+name+"Table : Array Int := #\\[([\\s\\S]*?)\\]"));check(m,"missing Lean representative "+name);
  const a=m[1].trim().split(",").map(x=>x.trim());if(a.at(-1)==="")a.pop();
  check(a.length===2256&&a.every(x=>x==="0"||x==="1"),"invalid binary array "+name);
  return Array.from({length:47},(_,t)=>Array.from({length:3},(_,m)=>{
    let mask=0;
    for(let i=0;i<4;i++)for(let j=0;j<4;j++)mask|=Number(a[48*t+16*m+(m===2?4*j+i:4*i+j)])<<(4*i+j);
    return mask;
  }));
}
function bindRepresentatives(transcription,texts){
  const reps=repsOf(transcription);
  for(const [i,name] of ["at47","km47","c3"].entries()){
    const actual=leanRepresentative(texts[i],name);validateRows(actual);
    check(JSON.stringify(actual)===JSON.stringify(reps[name]),"transcription differs from Lean table "+name);reps[name]=actual;
  }return reps;
}
function recoveredOf(texts){let out=[];for(const t of texts)for(const m of t.matchAll(/namespace K(\d+)\n([\s\S]*?)\nend K\1/g)){let get=r=>{let a=m[2].match(r);check(a,"missing "+r);return a[1]},nums=r=>get(r).split(",").map(Number);let a=nums(/def rows : Array Nat := #\[([^\]]+)\]/);check(a.length===141,"row count");out.push({index:+m[1],name:get(/def filename : String := "([^"]+)"/),sha256:get(/def sourceSHA256 : String := "([^"]+)"/),rows:Array.from({length:47},(_,i)=>a.slice(i*3,i*3+3)),rep:get(/def representative : BinaryPoint := \.(\w+)/),code:+get(/def code : Fin 6 := (\d+)/),G:nums(/def G .*?!\[([^\]]+)\]/),Gi:nums(/def Gi .*?!\[([^\]]+)\]/),perm:nums(/def perm .*?#\[([^\]]+)\]/)})}out.sort((a,b)=>a.index-b.index);check(out.length===19&&out.every((x,i)=>x.index===i)&&new Set(out.map(x=>x.name)).size===19,"recovered census");return out}

function transpose(a){let c=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)c|=((a>>(4*i+j))&1)<<(4*j+i);return c}

function mul(a,b){let c=0;for(let i=0;i<4;i++){let q=0;for(let k=0;k<4;k++)if(a&(1<<(4*i+k)))q^=(b>>(4*k))&15;c|=q<<(4*i)}return c}

function inv(a){let r=Array.from({length:4},(_,i)=>((a>>(4*i))&15)|(1<<(4+i)));for(let j=0;j<4;j++){let p=r.findIndex((x,i)=>i>=j&&((x>>j)&1));if(p<0)return null;[r[p],r[j]]=[r[j],r[p]];for(let i=0;i<4;i++)if(i!==j&&(r[i]&(1<<j)))r[i]^=r[j]}return r.reduce((v,x,i)=>v|((x>>4)<<(4*i)),0)}

function position(rows,code){return rows.map(row=>{let t=code<3?row.slice():row.slice().reverse().map(transpose);let k=code%3;return t.slice(k).concat(t.slice(0,k))})}

function validateRows(rows){check(rows.length===47&&rows.every(r=>r.length===3&&r.every(x=>Number.isInteger(x)&&x>0&&x<65536)),"invalid mask table")}

function termCode(r){return r[0]*4294967296+r[1]*65536+r[2]}

function canonical(rows){validateRows(rows);const ordered=rows.map((r,i)=>({v:termCode(r),i})).sort((a,b)=>a.v-b.v||a.i-b.i);let perm=Array(47);for(let k=0;k<47;k++)perm[ordered[k].i]=k;return {key:ordered.map(x=>x.v.toString(16).padStart(12,"0")).join(""),rows:ordered.map(x=>rows[x.i]),perm}}

function reorder(rows,target){const buckets=new Map;for(let i=0;i<47;i++){let v=termCode(target[i]);if(!buckets.has(v))buckets.set(v,[]);buckets.get(v).push(i)}let p=[];for(const r of rows){let q=buckets.get(termCode(r));if(!q?.length)return null;p.push(q.pop())}return p}

function makeIndex(rows){
  const buckets=new Map;
  for(let i=0;i<rows.length;i++){const key=termCode(rows[i]);if(!buckets.has(key))buckets.set(key,[]);buckets.get(key).push(i)}
  return buckets;
}
function indexedPermutation(codes,buckets){
  if(codes.length!==47)return null;
  const used=new Uint8Array(47),perm=new Uint8Array(47);
  for(let i=0;i<47;i++){const slots=buckets.get(codes[i]);if(!slots)return null;
    let j=-1;for(const k of slots)if(!used[k]){j=k;break}
    if(j<0)return null;used[j]=1;perm[i]=j;
  }return perm;
}
function locateGroup(rows,groups){
  validateRows(rows);const codes=rows.map(termCode);
  for(const group of groups.values()){const perm=indexedPermutation(codes,group.buckets);if(perm)return {group,perm}}
  return null;
}
function verify(rows,target,w){validateRows(rows);validateRows(target);check(Number.isInteger(w.code)&&w.code>=0&&w.code<6&&w.G.length===3&&w.Gi.length===3&&[...w.G,...w.Gi].every(x=>Number.isInteger(x)&&x>0&&x<65536),"gauge shape");check(w.perm.length===47&&new Set(w.perm).size===47&&w.perm.every(x=>Number.isInteger(x)&&x>=0&&x<47),"permutation");for(let m=0;m<3;m++)check(mul(w.G[m],w.Gi[m])===0x8421&&mul(w.Gi[m],w.G[m])===0x8421,"inverse");let a=position(rows,w.code);for(let s=0;s<47;s++)for(let m=0;m<3;m++)check(mul(w.G[m],a[s][m])===mul(target[w.perm[s]][m],w.G[(m+1)%3]),"cross");return true}

function parseExpression(text){
  check(/^[\x09\x0a\x0d\x20-\x7e]+$/.test(text),"non-ASCII expression");
  const lines=text.trim().split(/\r?\n/);check(lines.length===47,"expression row count");
  const rows=lines.map(line=>{
    const m=line.trim().match(/^\(\s*([^()]*)\s*\)\s*\*\s*\(\s*([^()]*)\s*\)\s*\*\s*\(\s*([^()]*)\s*\)$/);
    check(m,"unsupported original expression syntax");
    return m.slice(1).map((q,i)=>{let mask=0;
      for(const token of q.split("+")){const v=token.trim();check(v.length===3&&v[0]==="abc"[i]&&/^[1-4]{2}$/.test(v.slice(1)),"invalid variable");mask^=1<<(4*(+v[1]-1)+(+v[2]-1))}
      return mask;
    });
  });validateRows(rows);return rows;
}

function encodeExpression(rows){return rows.map(r=>r.map((m,j)=>"("+Array.from({length:16},(_,i)=>i).filter(i=>(m>>i)&1).map(i=>"abc"[j]+(1+(i>>2))+(1+(i%4))).join("+")+")").join("*")).join("\n")+"\n"}

function tensor(rows){for(let i=0;i<16;i++)for(let j=0;j<16;j++)for(let k=0;k<16;k++){let t=4*(k%4)+(k>>2),v=0;for(const [a,b,c] of rows)v^=((a>>i)&(b>>j)&(c>>t)&1);check(v===Number(i%4===(j>>2)&&k===4*(i>>2)+j%4),"tensor identity")}}

function rank(mask){if(rankCache[mask]>=0)return rankCache[mask];let rows=Array.from({length:4},(_,i)=>(mask>>(4*i))&15),r=0;for(let j=0;j<4;j++){let p=rows.findIndex((x,i)=>i>=r&&(x&(1<<j)));if(p<0)continue;[rows[p],rows[r]]=[rows[r],rows[p]];for(let i=r+1;i<4;i++)if(rows[i]&(1<<j))rows[i]^=rows[r];r++}rankCache[mask]=r;return r}

function graph(rows){let color=r=>r.map(rank).join("");return {vertices:rows.map(color),edges:rows.map(a=>rows.map(b=>color(a.map((x,i)=>x^b[i]))))}}

class SearchBudgetError extends Error {}
function spend(budget,key){if(--budget[key]<0)throw new SearchBudgetError(key+" search limit; no certificate for this search")}
function solveGauge(a,b,p,budget){let piv=Array(48).fill(0n);for(let s=0;s<47;s++)for(let m=0;m<3;m++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){let v=0n;for(let k=0;k<4;k++){if((a[s][m]>>(4*k+j))&1)v^=1n<<BigInt(16*m+4*i+k);if((b[p[s]][m]>>(4*i+k))&1)v^=1n<<BigInt(16*((m+1)%3)+4*k+j)}while(v){let q=v.toString(2).length-1;if(piv[q])v^=piv[q];else{piv[q]=v;break}}}const free=Array.from({length:48},(_,i)=>i).filter(i=>!piv[i]);function complete(x){spend(budget,"gauges");for(let i=0;i<48;i++)if(piv[i]){let y=x&piv[i],v=0;while(y){v^=1;y&=y-1n}if(v)x|=1n<<BigInt(i)}const G=[0,1,2].map(m=>Number((x>>BigInt(m*16))&65535n)),Gi=G.map(inv);return Gi.every(x=>x!==null)?{G,Gi}:null}function visit(i,x){if(i===free.length)return complete(x);return visit(i+1,x|(1n<<BigInt(free[i])))??visit(i+1,x)}return visit(0,0n)}

function match(rows,target){const budget={nodes:200000,gauges:100000};const h=graph(target);for(let code=0;code<6;code++){const a=position(rows,code),g=graph(a);function join(x,y){const d=new Map;return [x,y].map(z=>z.map(v=>{if(!d.has(v))d.set(v,d.size);return d.get(v)}))}function counts(x){let d=new Map;for(let v of x)d.set(v,(d.get(v)||0)+1);return d}function refine(x,y){for(;;){let cx=counts(x),cy=counts(y);if(cx.size!==cy.size||[...cx].some(([c,n])=>cy.get(c)!==n))return null;const sig=(v,e)=>v.map((c,i)=>c+"|"+v.map((d,j)=>d+":"+e[i][j]).sort().join(";"));let [xx,yy]=join(sig(x,g.edges),sig(y,h.edges));if(counts(xx).size===cx.size){let nx=counts(xx),ny=counts(yy);return nx.size===ny.size&&[...nx].every(([c,n])=>ny.get(c)===n)?[xx,yy]:null}x=xx;y=yy}}function search(x,y){spend(budget,"nodes");let r=refine(x,y);if(!r)return null;[x,y]=r;let c=counts(x);if(c.size===47){let lookup=new Map(y.map((v,i)=>[v,i])),p=x.map(v=>lookup.get(v)),w=solveGauge(a,target,p,budget);if(!w)return null;let result={code,perm:p,...w};verify(rows,target,result);return result}let color=[...c].filter(([,n])=>n>1).sort((a,b)=>a[1]-b[1])[0][0],i=x.indexOf(color),fresh=Math.max(...x,...y)+1;for(let j=0;j<47;j++)if(y[j]===color){let xx=x.slice(),yy=y.slice();xx[i]=fresh;yy[j]=fresh;let w=search(xx,yy);if(w)return w}return null}let [x,y]=join(g.vertices,h.vertices);let w=search(x,y);if(w)return w}return null}

function tests(recovered,reps,n=10000){const fresh=[];for(const x of recovered){verify(x.rows,reps[x.rep],x);tensor(x.rows);let rows=parseExpression(encodeExpression(x.rows));check(JSON.stringify(rows)===JSON.stringify(x.rows),"parser roundtrip");const rev=x.rows.slice().reverse(),p=reorder(rev,x.rows);verify(rev,reps[x.rep],{...x,perm:p.map(i=>x.perm[i])});let c=canonical(rev);check(c.key===canonical(x.rows).key&&rev.every((r,i)=>termCode(r)===termCode(c.rows[c.perm[i]])),"canonical ordering")}for(const rep of ["at47","km47","c3"]){const x=recovered.find(r=>r.rep===rep),w=match(canonical(x.rows).rows,reps[rep]);check(w,"fresh witness "+rep);fresh.push({rep,position:w.code})}let bad={...recovered[0],G:recovered[0].G.slice()};bad.G[0]^=1;let rejected=false;try{verify(bad.rows,reps[bad.rep],bad)}catch{rejected=true}check(rejected,"corrupt gauge accepted");let rejectedExpr=false;try{parseExpression(encodeExpression(recovered[0].rows).replace("a11","a99"))}catch{rejectedExpr=true}check(rejectedExpr,"invalid expression accepted");let keys=new Set(),rows=recovered[0].rows,expected=canonical(rows).key;for(let i=0;i<n;i++){const k=i%47,r=rows.slice(k).concat(rows.slice(0,k)),c=canonical(r);check(c.key===expected&&r.every((x,j)=>termCode(x)===termCode(c.rows[c.perm[j]])),"repeated catalogue permutation");keys.add(c.key)}check(keys.size===1,"dedup");return {recovered_tables:19,stored_cross_equalities:2679,stored_inverse_equalities:114,tensor_entries:77824,parser_roundtrips:19,reversed_order_tests:19,fresh_matches:fresh,negative_gauge:rejected,negative_expression:rejectedExpr,synthetic_reordered_entries:n,synthetic_unique_tables:1,original_catalogues_authenticated:false,lean_kernel_receipt:false}}
function indexedTests(recovered,n=99101){
  const groups=new Map;
  for(const x of recovered){const c=canonical(x.rows);if(!groups.has(c.key)){if(groups.size===4)break;groups.set(c.key,{rows:c.rows,buckets:makeIndex(c.rows)})}}
  check(groups.size===4,"need four distinct synthetic tables");const entries=[...groups.values()];
  for(let i=0;i<n;i++){const g=entries[i%4],k=i%47,rows=g.rows.slice(k).concat(g.rows.slice(0,k)),hit=locateGroup(rows,groups);check(hit&&hit.group===g&&rows.every((r,j)=>termCode(r)===termCode(g.rows[hit.perm[j]])),"indexed permutation mismatch")}
  const dup=Array.from({length:47},(_,i)=>[i<2?1:i,2,3]),buckets=makeIndex(canonical(dup).rows);
  check(indexedPermutation(dup.map(termCode),buckets)!==null,"duplicate term rejected");
  const bad=dup.map(r=>r.slice());bad[2]=bad[0].slice();check(indexedPermutation(bad.map(termCode),buckets)===null,"wrong multiplicity accepted");
  const sample=encodeExpression(recovered[0].rows);let rejected=false;
  try{parseExpression(sample.replace(/a([1-4])([1-4])/,"a$1 $2"))}catch{rejected=true}
  check(rejected,"embedded whitespace accepted");
  check(JSON.stringify(parseExpression(sample.replaceAll("*"," * ")))===JSON.stringify(recovered[0].rows),"valid whitespace rejected");
  return {synthetic_files:n,synthetic_canonical_tables:4,exact_term_bindings:n*47,duplicate_multiplicity_checked:true,wrong_multiplicity_rejected:true,embedded_whitespace_rejected:true};
}
const sha=b=>crypto.createHash("sha256").update(b).digest("hex");
const sources=paths.map(p=>fs.readFileSync(path.join(root,p)));
const recovered=recoveredOf(sources.slice(0,4).map(b=>b.toString("utf8")));
const representativeSources=representativePaths.map(p=>fs.readFileSync(path.join(root,p)));
const reps=bindRepresentatives(sources[4].toString("utf8"),representativeSources.map(b=>b.toString("utf8")));
function validPath(name){
  check(typeof name==="string"&&/^[A-Za-z0-9_./-]+$/.test(name)&&name.split("/").every(s=>s!==""&&s!=="."&&s!==".."),"unsafe inventory path");
}
function walk(dir,prefix=""){
  check(fs.lstatSync(dir).isDirectory(),"non-directory or symlink "+dir);
  const names=[];
  for(const ent of fs.readdirSync(dir,{withFileTypes:true})){
    const rel=prefix+ent.name;validPath(rel);
    check(!ent.isSymbolicLink(),"symlink in snapshot");
    if(ent.isDirectory())for(const p of walk(path.join(dir,ent.name),rel+"/"))names.push(p);
    else{check(ent.isFile(),"nonregular snapshot entry");names.push(rel)}
  }
  return names;
}
function inventory(snapshot,collection,manifest,count){
  const m=manifest[collection];
  check(m&&typeof m==="object"&&!Array.isArray(m),"missing manifest "+collection);
  const names=Object.keys(m).sort();
  check(names.length===count,"wrong inventory count "+collection);
  for(const name of names){validPath(name);check(typeof m[name]==="string"&&/^[0-9a-f]{64}$/.test(m[name]),"invalid digest")}
  const dir=path.join(snapshot,collection),actual=walk(dir).sort();
  check(actual.length===names.length&&actual.every((x,i)=>x===names[i]),"extra or missing files "+collection);
  return {dir,names,m};
}
function readOriginal(inv,name){
  const file=path.join(inv.dir,name);
  // Snapshot must be immutable during this offline check.
  const stat=fs.lstatSync(file);
  check(stat.isFile()&&stat.size<=65536,"unexpected expression file type or size "+name);
  const raw=fs.readFileSync(file),digest=sha(raw);
  check(digest===inv.m[name],"source digest mismatch "+name);
  // latin1 preserves non-ASCII byte values for strict rejection.
  return {rows:parseExpression(raw.toString("latin1")),digest};
}
function scan(snapshot,manifestFile,manifestDigest,output){
  check(/^[0-9a-f]{64}$/.test(manifestDigest),"independent manifest SHA-256 required");
  const raw=fs.readFileSync(manifestFile);
  check(sha(raw)===manifestDigest,"manifest digest mismatch");
  const manifest=JSON.parse(raw.toString("utf8"));
  check(Object.keys(manifest).sort().join(",")==="47,x47","unexpected collections");
  const small=inventory(snapshot,"47",manifest,19),large=inventory(snapshot,"x47",manifest,99101);
  const known=new Map(recovered.map(x=>[x.name,x])),groups=new Map;
  // Keep receipt unpublished until every check succeeds; no overwrite.
  const temp=output+".partial-"+crypto.randomBytes(8).toString("hex");
  const fd=fs.openSync(temp,"wx",0o600);
  let closed=false;
  let pending=[],pendingBytes=0;
  const flush=()=>{if(pending.length){fs.writeFileSync(fd,pending.join(""));pending=[];pendingBytes=0}};
  const emit=x=>{const line=JSON.stringify(x)+"\n";pending.push(line);pendingBytes+=line.length;if(pendingBytes>=65536)flush()};
  try{
    emit({kind:"header",manifest_sha256:manifestDigest,manifest_scope:"caller-pinned independent inventory; not proof of official origin",source_blobs:[...paths,...representativePaths].map((p,i)=>({path:p,sha256:sha([...sources,...representativeSources][i])})),lean_kernel_receipt:false});
    for(const name of small.names){
      const {rows,digest}=readOriginal(small,name),r=known.get(name);
      check(r&&r.sha256===digest,"historic source digest or name mismatch "+name);
      const perm=reorder(rows,r.rows);
      check(perm,"recovered term mismatch "+name);
      verify(rows,reps[r.rep],{...r,perm:perm.map(i=>r.perm[i])});
      emit({kind:"file",collection:"47",name,sha256:digest,canonical_index:r.index,permutation:Buffer.from(perm).toString("hex")});
    }
    for(const name of large.names){
      const {rows,digest}=readOriginal(large,name);
      const located=locateGroup(rows,groups);
      let group=located?.group,perm=located?.perm;
      if(!group){
        const c=canonical(rows);
        check(groups.size<4,"more than four exact x47 term multisets");
        tensor(c.rows);
        let witness=null,rep=null,exhausted=[];
        for(const candidate of ["at47","km47"]){
          for(const r of recovered.filter(x=>x.rep===candidate)){
            const p=reorder(c.rows,r.rows);
            if(p){witness={code:r.code,G:r.G,Gi:r.Gi,perm:p.map(i=>r.perm[i])};break}
          }
          if(!witness){try{witness=match(c.rows,reps[candidate])}catch(e){if(!(e instanceof SearchBudgetError))throw e;exhausted.push(candidate+": "+e.message)}}
          if(witness){rep=candidate;break}
        }
        check(witness,"no exact x47 witness"+(exhausted.length?"; "+exhausted.join("; "):""));
        verify(c.rows,reps[rep],witness);
        group={index:groups.size,rep,witness,count:0,rows:c.rows,buckets:makeIndex(c.rows)};groups.set(c.key,group);
        perm=c.perm;
        emit({kind:"canonical",collection:"x47",index:group.index,representative:rep,rows:c.rows,witness});
      }
      // Equal fixed-width keys encode the exact sorted triples, not a hash.
      check(rows.every((r,i)=>termCode(r)===termCode(group.rows[perm[i]])),"literal permutation binding");
      group.count++;
      emit({kind:"file",collection:"x47",name,sha256:digest,canonical_index:group.index,permutation:Buffer.from(perm).toString("hex")});
    }
    const summary=[...groups.values()].map(({index,rep,count})=>({index,rep,count}));
    check(summary.length===4&&summary.filter(x=>x.rep==="at47").length===2&&summary.filter(x=>x.rep==="km47").length===2&&summary.reduce((s,x)=>s+x.count,0)===99101,"wrong final x47 census");
    emit({kind:"complete",file_counts:{"47":19,x47:99101},canonical:summary,exact_arithmetic_passed:true,official_inventory_authentication_requires_external_evidence:true,lean_kernel_receipt:false});
    flush();fs.fsyncSync(fd);fs.closeSync(fd);closed=true;
    fs.linkSync(temp,output);
    try{fs.unlinkSync(temp)}catch(e){console.warn("complete receipt published; temporary hard link remains: "+e.message)}
  }catch(e){
    if(!closed)fs.closeSync(fd);
    try{fs.unlinkSync(temp)}catch{}
    throw e;
  }
}
if(process.argv[2]==="--self-test"&&process.argv.length===3)console.log(JSON.stringify({...tests(recovered,reps),indexed:indexedTests(recovered)},null,2));
else if(process.argv.length===6)scan(...process.argv.slice(2));
else throw Error("Usage: node verification/kauers_catalogue_census.mjs --self-test OR SNAPSHOT MANIFEST.json TRUSTED_SHA256 NEW_RECEIPT.jsonl");
