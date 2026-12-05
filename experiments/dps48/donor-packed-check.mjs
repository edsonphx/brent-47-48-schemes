// Independent exact experiment, NOT a Lean kernel receipt.
// Run: node experiments/dps48/donor-packed-check.mjs [--baseline|--unfactored|--matrix-only] [--cap=160] [--no-offset] [--full-box]
// Extracts audited source formulas; rejects unsupported syntax and structural drift.
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { resolve } from "node:path";
const names=["DonorResolventSourcePolynomial","ReducedEvenPencil","DonorPencilPolynomialData","PencilCoefficientData","EtaPolynomialFactorization","SourceGraphScalars","PhysicalSource","DonorDivisionResidueQuotient","DonorEvenResolventData"];
function build(src,factored=true,compact=factored){
  const nodes=[],intern=new Map();
  function N(key,typ,a,b,deg,L){if(intern.has(key))return intern.get(key);const n={id:nodes.length,typ,a,b,deg,L};nodes.push(n);intern.set(key,n);return n}
  function c(x){x=BigInt(x);return N("c"+x,"c",x,null,[0,0,0,0],x<0n?-x:x)}
  const Z=c(0),O=c(1);
  function v(i){return N("v"+i,"v",i,null,[0,1,2,3].map(j=>+(i===j)),1n)}
  function rawOp(k,a,b){if(k==="+"){if(a===Z)return b;if(b===Z)return a}if(k==="-"){if(b===Z)return a;if(a===b)return Z}if(k==="*"){if(a===Z||b===Z)return Z;if(a===O)return b;if(b===O)return a}if(a.typ==="c"&&b.typ==="c")return c(k==="+"?a.a+b.a:k==="-"?a.a-b.a:a.a*b.a);if(k!=="-"&&a.id>b.id)[a,b]=[b,a];return N(k+a.id+","+b.id,k,a,b,a.deg.map((x,i)=>k==="*"?x+b.deg[i]:Math.max(x,b.deg[i])),k==="*"?a.L*b.L:a.L+b.L)}
  // Exact semantic interning is restricted to tiny polynomials. It never
  // identifies expressions by a numerical fingerprint. Keys encode every
  // exponent and signed integer coefficient; degree checks prevent collisions.
  const polys=new Map(),canonical=new Map();
  let internProducts=0,internHits=0;
  function getPoly(n){
    if(polys.has(n.id))return polys.get(n.id);
    let p=null;
    if(n.typ==="c")p=n.a===0n?new Map():new Map([[0,n.a]]);
    else if(n.typ==="v")p=new Map([[32**n.a,1n]]);
    else if(n.deg.every(d=>d<32)){
      const a=getPoly(n.a),b=getPoly(n.b);
      if(a&&b){
        function put(k,v){const x=(p.get(k)||0n)+v;if(x)p.set(k,x);else p.delete(k)}
        if(n.typ==="*"&&a.size*b.size<=64){p=new Map();for(const[i,x]of a)for(const[j,y]of b){put(i+j,x*y);internProducts++}}
        else if(n.typ!=="*"&&a.size+b.size<=16){p=new Map(a);for(const[i,x]of b)put(i,n.typ==="+"?x:-x)}
        if(p&&p.size>8)p=null;
      }
    }
    polys.set(n.id,p);return p;
  }
  function op(k,a,b){
    const n=rawOp(k,a,b);
    if(!compact)return n;
    const p=getPoly(n);
    if(!p)return n;
    if(!p.size)return Z;
    if(p.size===1&&p.has(0))return c(p.get(0));
    const key=[...p].sort((a,b)=>a[0]-b[0]).map(([k,v])=>k+":"+v).join(";");
    const old=canonical.get(key);
    if(old){if(old!==n)internHits++;return old}
    canonical.set(key,n);return n;
  }
  const P=a=>a===Z?new Map():new Map([[0,a]]),term=(s,r,a)=>new Map([[s*32+r,a]]);
  function comb(a,b,k){const out=new Map(a);for(const[i,x]of b){const q=op(k,out.get(i)||Z,x);if(q===Z)out.delete(i);else out.set(i,q)}return out}
  const add=(a,b)=>comb(a,b,"+"),sub=(a,b)=>comb(a,b,"-"),neg=a=>sub(new Map(),a);
  function mul(a,b){const out=new Map();for(const[i,x]of a)for(const[j,y]of b){if(i%32+j%32>=32)throw Error("frame key overflow");const q=op("+",out.get(i+j)||Z,op("*",x,y));if(q===Z)out.delete(i+j);else out.set(i+j,q)}return out}
  function pow(a,n){let o=P(O);for(let i=0;i<n;i++)o=mul(o,a);return o}
  const env={A:P(v(0)),T:P(v(1)),z:P(v(2)),w:P(v(3)),s:term(1,0,O),r:term(0,1,O)};
  function parse(str,e=env){str=str.replace(/(?:PhysicalSource\.)?([A-Za-z]\w*)\s+[pb]\b/g,"$1").replace(/\b[pb]\.([ATzwsr])\b/g,"$1");if(/[^\w\s()+*^-]/.test(str))throw Error("unsupported scalar syntax: "+str);const toks=str.match(/\d+|[A-Za-z_]\w*|[()+*^-]/g)||[];let i=0;const prec={"+":10,"-":10,"*":20,"^":30};function exp(min=0){const t=toks[i++];let a;if(t==="-")a=neg(exp(25));else if(t==="("){a=exp();if(toks[i++]!==")")throw Error("paren "+str)}else if(/^\d+$/.test(t||""))a=P(c(t));else {a=e[t];if(!a)throw Error("unknown "+t+" in "+str)}while((prec[toks[i]]||-1)>=min){const k=toks[i++];if(k==="^"){const n=Number(toks[i++]);if(!Number.isSafeInteger(n)||n<0)throw Error("power");a=pow(a,n)}else{const b=exp(prec[k]+1);a=k==="+"?add(a,b):k==="-"?sub(a,b):mul(a,b)}}return a}const a=exp();if(i!==toks.length)throw Error("trailing "+toks.slice(i)+" "+str);return a}
  function body(f,name){const s=src[f],m=s.match(new RegExp("^def "+name+"\\b[^\\n]* :=[ \\t]*","m"));if(!m)throw Error("def "+name);const tail=s.slice(m.index+m[0].length);const end=tail.search(/\n(?:def |theorem |private |end |namespace |set_option |\/--|\/-!)/);return (end<0?tail:tail.slice(0,end)).trim()}
  function checkBody(f,name,expected){const compact=s=>s.replace(/\s/g,"");if(compact(body(f,name))!==compact(expected))throw Error("formula drift in "+f+"."+name+": "+body(f,name))}
  checkBody("DonorResolventSourcePolynomial","productQuotient","c 0*d 1+c 1*d 0+ x • (c 0*d 2+c 1*d 1+c 2*d 0)+ x^2 • (c 1*d 2+c 2*d 1)");
  checkBody("DonorResolventSourcePolynomial","quotient","productQuotient (jCoefficient p) (lCoefficient p d) p.r");
  checkBody("DonorResolventSourcePolynomial","lCoefficient","if d=0 then l0Coefficient p n else l1Coefficient p n");
  checkBody("PencilCoefficientData","smallH","if h=0 then smallH0 b else if h=1 then smallH1 b else fun i j => (if j=2 then 1 else -1) * (if h=2 then smallH0 (flipT b) else smallH1 (flipT b)) i j");
  checkBody("DonorPencilPolynomialData","P","fun i j => rowWeight b i*smallH b h i j-(if i=j then graphPoly b h i else 0)");
  checkBody("DonorEvenResolventData","residue","(p.A*p.w*cgDen p) • (quotient p 0*DonorPolynomial.P p 0)-(p.A*p.w*cgNum p) • (quotient p 0*DonorPolynomial.P p 1)-(p.A*(p.w+p.z)*cgDen p) • (quotient p 1*DonorPolynomial.P p 1)-reducedScale p • (etaDen p • DonorPolynomial.P p 1)");
  function lets(b,e){const out={...e},head=b.split(/!!\[|!\[/)[0],rx=/let\s+(\w+)\s*:=\s*([^]*?)(?=;\s*let\s+|\n\s*let\s+|\n\s*if\s+|$)/g;for(const m of head.matchAll(rx)){const str=m[2].trim().replace(/;$/,"");if(/^[pb]\.\w+$/.test(str))continue;out[m[1]]=parse(str,out)}return out}
  function matrices(b,e){const ex=lets(b,e);return [...b.matchAll(/!!\[([^]*?)\]/g)].map(m=>{const a=m[1].split(";").map(r=>r.split(",").map(x=>parse(x,ex)));if(a.length!==4||a.some(r=>r.length!==4))throw Error("matrix shape");return a})}
  function vectors(b,e){const ex=lets(b,e);return [...b.matchAll(/!\[([^]*?)\]/g)].map(m=>m[1].split(",").map(x=>parse(x,ex)))}
  for(const n of ["k","G0","G","f","W","L"])env[n]=parse(body("PhysicalSource",n));
  for(const n of ["j5","j6","j12","j13","commonQuadratic","denominatorPiece10","denominatorPiece16","denominatorPiece17","denominatorPiece18"])env[n]=parse(body("EtaPolynomialFactorization",n));
  const J=matrices(body("DonorResolventSourcePolynomial","jCoefficient"),env),L0=matrices(body("DonorResolventSourcePolynomial","l0Coefficient"),env),L1=matrices(body("DonorResolventSourcePolynomial","l1Coefficient"),env);
  if([J,L0,L1].some(x=>x.length!==3))throw Error("coefficient count");
  const H0=matrices(body("ReducedEvenPencil","smallH0"),env)[0],H1=matrices(body("ReducedEvenPencil","smallH1"),env)[0],weights=vectors(body("DonorPencilPolynomialData","rowWeight"),env)[0],diag=vectors(body("DonorPencilPolynomialData","graphPoly"),env);
  const P0=H0.map((row,i)=>row.map((x,j)=>sub(mul(weights[i],x),i===j?diag[0][i]:new Map()))),P1=H1.map((row,i)=>row.map((x,j)=>sub(mul(weights[i],x),i===j?diag[1][i]:new Map())));
  const ma=(a,b)=>a.map((row,i)=>row.map((x,j)=>add(x,b[i][j]))),ms=(a,b)=>a.map((row,i)=>row.map((x,j)=>sub(x,b[i][j]))),sm=(c,a)=>a.map(row=>row.map(x=>mul(c,x))),mm=(a,b)=>a.map(row=>row.map((_,j)=>row.reduce((acc,x,k)=>add(acc,mul(x,b[k][j])),new Map())));
  function Q(L){return ma(ma(mm(J[0],L[1]),mm(J[1],L[0])),ma(sm(env.r,ma(ma(mm(J[0],L[2]),mm(J[1],L[1])),mm(J[2],L[0]))),sm(pow(env.r,2),ma(mm(J[1],L[2]),mm(J[2],L[1])))))}
  const Q0=Q(L0),Q1=Q(L1);
  for(const n of ["cgNum","cgDen"])env[n]=parse(body("SourceGraphScalars",n));
  env.reducedScale=parse(body("DonorDivisionResidueQuotient","reducedScale"));
  const eta=src.DonorEvenResolventData.match(/theorem etaDen_source[^]*?etaDen \(sourceAt p s r\)=([^]*?) :=/);
  if(!eta)throw Error("eta binding missing");env.eta=parse(eta[1]);
  // Distribute the common right factor P1 only once. I4 absorbs the
  // scalar eta contribution, so no extra matrix product is required.
  const I=P1.map((row,i)=>row.map((_,j)=>i===j?P(O):new Map()));
  // Q is linear in the L coefficient array. Scale and add those arrays
  // before the products with J, rather than scaling all output coefficients.
  const R=compact
    ? ms(mm(Q(L0.map(M=>sm(parse("A*w*cgDen"),M))),P0),mm(ma(Q(L0.map((M,i)=>ma(sm(parse("A*w*cgNum"),M),sm(parse("A*(w+z)*cgDen"),L1[i])))),sm(parse("reducedScale*eta"),I)),P1))
    : factored ? ms(sm(parse("A*w*cgDen"),mm(Q0,P0)),mm(ma(ma(sm(parse("A*w*cgNum"),Q0),sm(parse("A*(w+z)*cgDen"),Q1)),sm(parse("reducedScale*eta"),I)),P1))
    : ms(ms(ms(sm(parse("A*w*cgDen"),mm(Q0,P0)),sm(parse("A*w*cgNum"),mm(Q0,P1))),sm(parse("A*(w+z)*cgDen"),mm(Q1,P1))),sm(parse("reducedScale*eta"),P1));
  const outs=R.flat().flatMap((m,i)=>[...m].map(([k,n])=>({entry:i,s:Math.floor(k/32),r:k%32,n})));
  const reached=new Set();function visit(n){if(reached.has(n.id))return;reached.add(n.id);if(n.typ!=="c"&&n.typ!=="v"){visit(n.a);visit(n.b)}}outs.forEach(o=>visit(o.n));
  return {nodes:nodes.filter(n=>reached.has(n.id)),outs,internProducts,internHits};
}
function exactPoint(model,coords){const values=new Map();for(const n of model.nodes){const a=values.get(n.a?.id),b=values.get(n.b?.id);values.set(n.id,n.typ==="c"?n.a:n.typ==="v"?coords[n.a]:n.typ==="+"?a+b:n.typ==="-"?a-b:a*b)}return model.outs.filter(o=>values.get(o.n.id)!==0n).length}
function evaluate(model,cap=160,useOffsets=true,useWidths=true,forcedOrder=null){
  const start=Date.now(),{nodes,outs}=model,deg=[0,1,2,3].map(i=>Math.max(...outs.map(o=>o.n.deg[i]))),sp=new Map(),L=new Map(),M=new Map(),C=new Map();
  const abs=x=>x<0n?-x:x;
  const min=(a,b)=>a<b?a:b;
  const max=(a,b)=>a>b?a:b;
  function gcd(a,b){a=abs(a);b=abs(b);while(b!==0n){const t=a%b;a=b;b=t}return a}
  function insert(m,k,v){const q=(m.get(k)||0n)+v;if(q===0n)m.delete(k);else m.set(k,q)}
  let smallProducts=0;
  for(const n of nodes){
    let p=null,l=n.L,m=n.L,c=n.typ==='c'?abs(n.a):1n;
    if(n.typ==="c")p=n.a===0n?new Map():new Map([[0,n.a]]);
    else if(n.typ==="v")p=new Map([[32**n.a,1n]]);
    else{
      const a=sp.get(n.a.id),b=sp.get(n.b.id);
      c=n.typ==='*'?C.get(n.a.id)*C.get(n.b.id):gcd(C.get(n.a.id),C.get(n.b.id));
      l=n.typ==="*"?L.get(n.a.id)*L.get(n.b.id):L.get(n.a.id)+L.get(n.b.id);
      // Every product coefficient is a convolution: |(fg)_e| <= min(||f||_1 ||g||_inf, ||f||_inf ||g||_1).
      m=n.typ==="*"?min(L.get(n.a.id)*M.get(n.b.id),M.get(n.a.id)*L.get(n.b.id)):M.get(n.a.id)+M.get(n.b.id);
      if(cap>0&&a&&b&&n.deg.every(x=>x<32)){
        if(n.typ==="*"&&a.size*b.size<=cap*16){p=new Map();for(const[i,x]of a)for(const[j,y]of b){insert(p,i+j,x*y);smallProducts++}}
        else if(n.typ!=="*"&&a.size+b.size<=cap*2){p=new Map(a);for(const[i,x]of b)insert(p,i,n.typ==="+"?x:-x)}
        if(p&&p.size>cap)p=null;
      }
    }
    if(p){sp.set(n.id,p);l=[...p.values()].reduce((s,x)=>s+abs(x),0n);m=[...p.values()].reduce((s,x)=>max(s,abs(x)),0n);c=[...p.values()].reduce(gcd,0n)}
    L.set(n.id,l);
    M.set(n.id,min(m,l)); C.set(n.id,c);
  }
  // Exact upper envelopes for each (z,w) slice in the remaining (A,T)
  // polynomial: L1 and Linf per slice. The mixed-radix keys are injective
  // because both degrees are strictly below 32 throughout this DAG.
  function sliceBound(){
    if(nodes.some(n=>n.deg[2]>=32||n.deg[3]>=32))throw Error("slice radix overflow");
    const slices=new Map(),ref=new Map();
    for(const n of nodes)if(!sp.has(n.id)&&n.typ!=="c"&&n.typ!=="v")for(const q of [n.a,n.b])ref.set(q.id,(ref.get(q.id)||0)+1);
    for(const o of outs)ref.set(o.n.id,(ref.get(o.n.id)||0)+1);
    let ops=0;
    for(const n of nodes){
      if(!ref.has(n.id))continue;
      const p=sp.get(n.id);const s=new Map();
      function put(k,l,m){const old=s.get(k);s.set(k,old?[old[0]+l,old[1]+m]:[l,m])}
      if(p){
        for(const [k,c] of p){const key=Math.floor(k/32**2)%32+32*(Math.floor(k/32**3)%32),a=abs(c),old=s.get(key);s.set(key,old?[old[0]+a,max(old[1],a)]:[a,a])}
      }else{
        const a=slices.get(n.a.id),b=slices.get(n.b.id);
        if(!a||!b)throw Error("slice reference missing");
        if(n.typ==="*"){
          for(const [i,x] of a)for(const [j,y] of b){put(i+j,x[0]*y[0],min(x[0]*y[1],x[1]*y[0]));ops++}
        }else{
          for(const [i,x]of a)put(i,x[0],x[1]);for(const [i,x]of b)put(i,x[0],x[1]);
        }
        for(const q of [n.a,n.b]){const left=ref.get(q.id)-1;ref.set(q.id,left);if(!left)slices.delete(q.id)}
      }
      slices.set(n.id,s);
    }
    return {bounds:outs.map(o=>[...slices.get(o.n.id).values()].reduce((a,x)=>max(a,x[1]),0n)),ops};
  }
  const l1Bound=outs.reduce((a,o)=>max(a,L.get(o.n.id)),0n);
  const oldLinfBound=outs.reduce((a,o)=>max(a,M.get(o.n.id)),0n);
  const sb=cap===0?{bounds:outs.map(o=>M.get(o.n.id)),ops:0}:sliceBound();
  const perOutput=outs.map((o,i)=>min(M.get(o.n.id),sb.bounds[i]));
  const unscaledBound=perOutput.reduce(max,0n);
  // C is a provable common divisor of every integer coefficient, obtained
  // by exact content at sparse leaves, gcd on +/- and multiplication on *.
  // Evaluate the original (unscaled) expression at the reduced radix.
  // Its integer value equals g times the value of the coefficientwise
  // quotient. Thus zero implies zero for the quotient since g != 0.
  const contentDivisors=outs.map(o=>C.get(o.n.id)||1n);
  const bound=cap===0?l1Bound:perOutput.reduce((a,b,i)=>max(a,b/contentDivisors[i]),0n);
  const bits=Math.max(1,bound.toString(2).length);
  const frontier=new Set(),vis=new Set();function visit(n){if(vis.has(n.id))return;vis.add(n.id);if(sp.has(n.id)){frontier.add(n.id);return}visit(n.a);visit(n.b)}outs.forEach(o=>visit(o.n));
  const active=nodes.filter(n=>vis.has(n.id)),perm=a=>a.length===0?[[]]:a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));
  // Bound each expression's support by an exponent box. Translating
  // an output's support by its lower corner preserves exponent
  // differences. Mixed-radix strides based on maximum output widths
  // are injective on every individual output, even if they are not
  // injective on the entire union of output boxes.
  // Intermediate collisions are harmless: evaluation remains a ring
  // homomorphism, and only the final support needs injectivity.
  const boxes=new Map();
  for(const n of nodes){
    const p=sp.get(n.id);let lo,hi;
    if(p){
      lo=[Infinity,Infinity,Infinity,Infinity];hi=[0,0,0,0];
      for(const k of p.keys()){
        for(let i=0;i<4;i++){
          const e=Math.floor(k/32**i)%32;
          if(e<lo[i])lo[i]=e;
          if(e>hi[i])hi[i]=e;
        }
      }
      if(!p.size)lo=[0,0,0,0];
    }else{
      const a=boxes.get(n.a.id),b=boxes.get(n.b.id);
      lo=a.lo.map((v,i)=>n.typ==="*"?v+b.lo[i]:Math.min(v,b.lo[i]));
      hi=a.hi.map((v,i)=>n.typ==="*"?v+b.hi[i]:Math.max(v,b.hi[i]));
    }
    boxes.set(n.id,{lo,hi});
  }
  const widths=useWidths?[0,1,2,3].map(i=>Math.max(...outs.map(o=>{const b=boxes.get(o.n.id);return b.hi[i]-b.lo[i]}))):deg.slice();
  function strideFor(order){const st=[0,0,0,0];let k=1;for(const i of order){st[i]=k;k*=widths[i]+1}return st}
  function score(st){const span=n=>{const b=boxes.get(n.id);return 1+b.hi.reduce((s,d,i)=>s+(useWidths?d-b.lo[i]:n.deg[i])*st[i],0)};return active.filter(n=>!frontier.has(n.id)&&n.typ==="*").reduce((s,n)=>s+span(n.a)*span(n.b),0)}
  // Empirically faster order for this particular donor certificate.
  // This is a performance choice only, not an assumption in the proof.
  const order=forcedOrder??(cap===0?[0,1,2,3]:perm([0,1,2,3]).sort((a,b)=>score(strideFor(a))-score(strideFor(b)))[0]),strides=strideFor(order);
  if(order.length!==4||new Set(order).size!==4||order.some(i=>!Number.isInteger(i)||i<0||i>3))throw Error("invalid variable order");
  // Check a sufficient injectivity inequality for each output box.
  for(const o of outs){
    const box=boxes.get(o.n.id);let lowerSpan=0;
    for(const i of order){
      if(strides[i]<=lowerSpan)throw Error("non-injective output encoding");
      lowerSpan+=(box.hi[i]-box.lo[i])*strides[i];
    }
  }
  const references=new Map();for(const n of active)if(!frontier.has(n.id))for(const a of [n.a,n.b])references.set(a.id,(references.get(a.id)||0)+1);for(const o of outs)references.set(o.n.id,(references.get(o.n.id)||0)+1);
  const setupMs=Date.now()-start,t=Date.now(),values=new Map();
  // Store the exact integer as mantissa * B^offset. This extracts only
  // powers of the radix, never divides by a physical graph parameter.
  // --no-offset retains the previous representation for A/B comparison.
  const offset=new Map();let shifts=0;
  function pack(p){
    const terms=[...p].map(([k,c])=>[strides.reduce((s,st,i)=>s+(Math.floor(k/32**i)%32)*st,0),c]).sort((a,b)=>b[0]-a[0]);
    let val=0n,last=terms[0]?.[0]||0;
    for(const [i,c]of terms){val=(val<<BigInt((last-i)*bits))+c;last=i}
    return useOffsets?[val,last]:[val<<BigInt(last*bits),0];
  }
  let mult=0,unitProducts=0;
  for(const n of active){
    if(frontier.has(n.id)){const [a,s]=pack(sp.get(n.id));values.set(n.id,a);offset.set(n.id,s)}
    else{
      let a=values.get(n.a.id),b=values.get(n.b.id),sa=offset.get(n.a.id),sb=offset.get(n.b.id),v,s;
      if(n.typ==="*"){
        s=sa+sb;mult++;
        if(a===0n||b===0n){v=0n;unitProducts++}
        else if(a===1n){v=b;unitProducts++}else if(b===1n){v=a;unitProducts++}
        else if(a===-1n){v=-b;unitProducts++}else if(b===-1n){v=-a;unitProducts++}
        else v=a*b;
      }else{
        s=Math.min(sa,sb);
        if(sa!==s){a<<=BigInt((sa-s)*bits);shifts++}
        if(sb!==s){b<<=BigInt((sb-s)*bits);shifts++}
        v=n.typ==="+"?a+b:a-b;
      }
      values.set(n.id,v);offset.set(n.id,v===0n?0:s);
      for(const x of [n.a,n.b]){const left=references.get(x.id)-1;references.set(x.id,left);if(left===0){values.delete(x.id);offset.delete(x.id)}}
    }
  }
  const failed=outs.filter(o=>values.get(o.n.id)!==0n).map(o=>[o.entry,o.s,o.r]),support=[...new Set(outs.map(o=>`${o.s},${o.r}`))].sort();
  return {cap,checks:outs.length,support,supportSize:support.length,graphDegrees:deg,widths,useWidths,bound:bound.toString(),l1Bound:l1Bound.toString(),oldLinfBound:oldLinfBound.toString(),unscaledBound:unscaledBound.toString(),sliceProducts:sb.ops,contentDivisors:[...new Set(contentDivisors.map(String))].sort(),bits,strides,variableOrder:order.map(i=>["A","T","z","w"][i]),encodedBitBound:bits*deg.reduce((a,d)=>a*(d+1),1),outputSpanBits:bits*widths.reduce((a,d)=>a*(d+1),1),dagNodes:nodes.length,packedDagNodes:active.length,internProducts:model.internProducts,internHits:model.internHits,smallProducts,packedMultiplications:mult,unitProducts,shifts,useOffsets,setupMs,evaluationMs:Date.now()-t,failed};
}
const root=fileURLToPath(new URL("../../",import.meta.url));
const src=Object.fromEntries(names.map(f=>[f,readFileSync(resolve(root,"lean/Brent/Paper2/Nonlinear/"+f+".lean"),"utf8")]));
const baseline=process.argv.includes("--baseline");
const factored=!baseline&&!process.argv.includes("--unfactored");
const capArg=process.argv.find(s=>s.startsWith("--cap="));
const cap=baseline?0:capArg?Number(capArg.slice(6)):(process.argv.includes("--full-box")?128:160);
if(!Number.isSafeInteger(cap)||cap<0||cap>2048||(!baseline&&cap===0))throw Error("invalid cap");
const compact=factored&&!process.argv.includes("--matrix-only");
const model=build(src,factored,compact);
const negative={...src,SourceGraphScalars:src.SourceGraphScalars.replace("-4*b.A*b.T*b.z","-3*b.A*b.T*b.z")};
if(negative.SourceGraphScalars===src.SourceGraphScalars||exactPoint(build(negative,factored,compact),[2n,3n,5n,7n])===0)throw Error("negative control failed");
const useOffsets=!baseline&&!process.argv.includes("--no-offset");
const useWidths=!baseline&&!process.argv.includes("--full-box");
const order=compact&&useWidths?[2,3,1,0]:null;
const result=evaluate(model,cap,useOffsets,useWidths,order);
const negResult=evaluate(build(negative,factored,compact),cap,useOffsets,useWidths,order);
console.log(JSON.stringify({...result,factored,compact,negativeControlFailures:negResult.failed.length},null,2));
if(result.failed.length||result.checks!==164||result.supportSize!==17||!negResult.failed.length||(!baseline&&cap>=128&&BigInt(result.bound)>=50000000n)||(factored&&cap>=128&&result.packedMultiplications>=2000)||(compact&&result.dagNodes>=3000))process.exitCode=1;
