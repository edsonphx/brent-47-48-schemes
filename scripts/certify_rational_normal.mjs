// Exact certificate discovery for the original RationalNormalData solve.
// This is a reproducible development helper, not a Lean trust extension.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

function rationalEngine(){
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b){const c=a%b;a=b;b=c;}return a;}
  function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d===0n){if(n===0n)return[0n,1n];throw Error("zero denominator");}if(d<0n){n=-n;d=-d;}if(n===0n)return[0n,1n];let g=gcd(n,d);return[n/g,d/g];}
  const zero=Q(0),one=Q(1);
  const add=(x,y)=>{if(!x[0])return y;if(!y[0])return x;const g=gcd(x[1],y[1]);return Q(x[0]*(y[1]/g)+y[0]*(x[1]/g),x[1]*(y[1]/g));};
  const neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y));
  const mul=(x,y)=>{if(!x[0]||!y[0])return zero;const a=gcd(x[0],y[1]),b=gcd(y[0],x[1]);return[x[0]/a*(y[0]/b),x[1]/b*(y[1]/a)];};
  const inv=x=>x[0]===0n?zero:Q(x[1],x[0]),div=(x,y)=>mul(x,inv(y));
  function pow(x,n){n=Number(n);if(n<0)return pow(inv(x),-n);let r=one;for(;n;n=Math.floor(n/2),x=mul(x,x))if(n%2)r=mul(r,x);return r;}
  const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const str=x=>x[1]===1n?String(x[0]):`${x[0]}/${x[1]}`;
  function parse(s,e={}){const t=s.match(/\d+|[A-Za-z_]\w*|[()+\-*/^]/g)||[];let i=0;function val(){const v=t[i++];if(v==="("){const r=sum();if(t[i++]!==")")throw Error("parenthesis "+s);return r;}if(/^\d+$/.test(v||""))return Q(v);if(e[v])return e[v];throw Error("unknown "+v+" in "+s);}function exp(){let x=val();if(t[i]==="^"){i++;const n=t[i++];if(!/^\d+$/.test(n))throw Error("exponent");x=pow(x,n);}return x;}function unary(){if(t[i]==="+"){i++;return unary();}if(t[i]==="-"){i++;return neg(unary());}return exp();}function prod(){let x=unary();while(t[i]==="*"||t[i]==="/"){const op=t[i++],y=unary();x=op==="*"?mul(x,y):div(x,y);}return x;}function sum(){let x=prod();while(t[i]==="+"||t[i]==="-"){const op=t[i++],y=prod();x=op==="+"?add(x,y):sub(x,y);}return x;}const r=sum();if(i!==t.length)throw Error("trailing "+t.slice(i).join(" "));return r;}
  function matrix(s,name,e={}){let start=s.indexOf("def "+name+" ");if(start<0)throw Error("def "+name);start=s.indexOf("!![",start);if(start<0)throw Error("matrix "+name);const end=s.indexOf("]",start);return s.slice(start+3,end).split(";").map(r=>r.split(",").map(x=>parse(x.trim().replace(/\b(f|G|W|L|k) b\b/g,"$1"),e)));}
  const Z=(n,m=n)=>Array.from({length:n},()=>Array.from({length:m},()=>zero));
  const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?one:zero));
  const mAdd=(a,b)=>a.map((r,i)=>r.map((v,j)=>add(v,b[i][j])));
  const mNeg=a=>a.map(r=>r.map(neg)),mSub=(a,b)=>mAdd(a,mNeg(b));
  const scale=(q,a)=>a.map(r=>r.map(v=>mul(q,v)));
  function mMul(a,b){const o=Z(a.length,b[0].length);for(let i=0;i<a.length;i++)for(let k=0;k<b.length;k++)if(a[i][k][0])for(let j=0;j<b[0].length;j++)if(b[k][j][0])o[i][j]=add(o[i][j],mul(a[i][k],b[k][j]));return o;}
  const mVec=(a,v)=>mMul(a,v.map(x=>[x])).map(r=>r[0]);
  const mEq=(a,b)=>a.length===b.length&&a.every((r,i)=>r.length===b[i].length&&r.every((v,j)=>eq(v,b[i][j])));
  function inverse(a){const n=a.length,m=a.map((r,i)=>r.concat(I(n)[i]));for(let k=0;k<n;k++){let p=k;while(p<n&&!m[p][k][0])p++;if(p===n)throw Error("singular "+k);[m[p],m[k]]=[m[k],m[p]];const h=inv(m[k][k]);for(let j=0;j<2*n;j++)m[k][j]=mul(m[k][j],h);for(let i=0;i<n;i++)if(i!==k&&m[i][k][0]){const v=m[i][k];for(let j=0;j<2*n;j++)m[i][j]=sub(m[i][j],mul(v,m[k][j]));}}return m.map(r=>r.slice(n));}
  const encode=a=>JSON.parse(JSON.stringify(a,(_,x)=>typeof x==="bigint"?String(x):x));
  const decode=a=>Array.isArray(a)?a.map(x=>typeof x==="string"?BigInt(x):decode(x)):a;
  return {Q,zero,one,add,neg,sub,mul,inv,div,pow,eq,str,parse,matrix,Z,I,mAdd,mSub,mNeg,scale,mMul,mVec,mEq,inverse,encode,decode,gcd};
}

function physicalFactory(E,physicalSource){
 const {Q,parse:P,matrix,div,mul,neg,sub,Z}=E;
 function context(b){const e={...b};e.k=P("A+T^2",e);e.G=P("(A-T)^2*z*(z+2)-4*A*T+(A+1)*k*w*(z+2)",e);e.f=P("((T+1)*z+2*T)*((T+1)*z+2)",e);e.W=P("((A-T)*z+2*A)*((A-T)*z-2*T)",e);e.L=P("(A-T)^2*(w+z)*(z+2)-4*A*T",e);return e;}
 const pair=[1,0,3,2];
 function four(b,h,receiving){const e=context(b),f=context({...b,T:neg(b.T)}),hr=receiving?pair[h]:h;const A=matrix(physicalSource,hr%2===0?"H0":"H1",hr<2?e:f);const den=P("A*T*(A+1)*k*(s+r)*(s*r+1)",e);const raw=matrix(physicalSource,"Eraw",e);
 const reflect=[P("-(A+1)/k",e),P("k/(A*(A+1))",e),P("k/(T*(A+1))",e),P("-T*(A+1)/(A*k)",e)];
 const erow=Array.from({length:4},(_,j)=>{
 if(!receiving)return mul(raw[hr][j],Q(hr<2||j<2?1:-1));
 return mul(mul(mul(mul(P("(z+2)/z",e),reflect[j]),hr%2===0?mul(neg(e.A),raw[pair[hr]][pair[j]]):raw[pair[hr]][pair[j]]),Q(hr<2?1:-1)),E.one);
 });
 return A.map((row,i)=>row.map((v,j)=>{
 let x=hr<2?v:mul(Q((i<3?-1:1)*(j===3?-1:1)*(j<2?1:-1)),v);
 x=div(x,den);if(i===j)x=sub(x,erow[j]);if(receiving&&h%2===1)x=mul(neg(E.inv(e.A)),x);return x;
 }));
 }
 function full(b,h,receiving){const up=four(b,h,receiving),lo=four({...b,s:neg(b.s),r:neg(b.r)},h,receiving);return Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>((Math.floor(i/4)+Math.floor(j/4))%2===Math.floor(h/2))?(i<4?up:lo)[i%4][j%4]:E.zero));}
 return {context,four,full};
}

function aggregateFactory(E,F,physicalSource,graphSource,anchorSource){
 const {Q,parse:P,matrix,mMul:MM,mAdd:MA,mSub:MS,scale:SM,inverse:IV,neg,add,sub,mul,div}=E;
 const b={A:Q(3),T:Q(5),s:Q(6),r:Q(3),z:Q(-6),w:Q(117,32)};
 const e={A:b.A,T:b.T,z:b.z,y:Q(-5,2),c:Q(-2275,5696),q:Q(64)};
 const rawSource=graphSource.replace(/\bq A T\b/g,"q");
 const rawQ=matrix(rawSource,"rawQ",e),rawP=matrix(rawSource,"rawP",e),Had=matrix(rawSource,"had",e);
 const Y=MA(SM(e.z,rawP),SM(e.y,rawQ)),B=MM(rawQ,IV(Y));
 const tr=M=>add(M[0][0],M[1][1]),det=M=>sub(mul(M[0][0],M[1][1]),mul(M[0][1],M[1][0]));
 const adj=M=>[[M[1][1],neg(M[0][1])],[neg(M[1][0]),M[0][0]]];
 Object.assign(e,{h:tr(B),d:det(B)});
 e.den=P("4*d*(z+1)^2-h*h*z*(z+2)",e);
 e.av=P("-2*d*(z+1)*(z+2)/den",e);e.bv=P("h*z*(z+2)/den",e);
 const V=MA(SM(P("1+av",e),E.I(2)),SM(e.bv,B)),J=[[Q(0),neg(e.A)],[Q(1),Q(0)]];
 e.e=P("av^2+h*av*bv+d*bv^2",e);e.ea=P("2*av+h*bv",e);e.eb=P("h*av+2*d*bv",e);e.ll=P("1+2*av+h*bv",e);
 e.fa=P("z*((1+ea)*ll+2*(av+e))+2*(ll+e)+2*av*(2+ea)",e);
 e.fb=P("z*(eb*ll+h*(av+e))+2*av*(h+eb)",e);
 const tg=MM(IV(MM(V,J)),MS(SM(e.fb,E.I(2)),SM(e.fa,B)));
 const had=M=>M.map((r,i)=>r.map((v,j)=>mul(v,Had[i][j])));
 const Bo=MM(had(rawQ),IV(had(Y)));
 e.lv=P("1+2*av+z*h*bv/(z+1)",e);
 const N=MS(SM(P("1+av+h*bv",e),E.I(2)),SM(P("(z+1)*bv",e),Bo));
 const Vo=SM(E.inv(e.lv),adj(N));
 const VJ=MM(V,J),VoJ=MM(Vo,J);
 const p0=Q("356855882442617781792","46778233683544375"),p1=Q("153361199990274918048","121623407577215375"),cg=Q(-4778,325);
 const input={u:Q(1),a:Q("172706241473318759298685749241737031","10054147900766366186364443907421250"),b:Q("637100704404095693124683239938735551","235267060877932968760927987433657250")};
 const eta=[Q("-408946648895","6072664811931"),Q("2694232544843","6747405346590"),Q("-39532699625","12145329623862")];
 function boundaryRow(i){
  if(i===1)return Array.from({length:4},()=>Q(0));
  const bv=i===0?[[Q(1),neg(cg)],[Q(0),Q(-1)]]:[[Q(0),neg(e.A)],[Q(1),Q(0)]];
  const YY=MM(VJ,bv),beta=div(YY[0][1],B[0][1]),alpha=sub(YY[0][0],mul(beta,B[0][0]));
  const ell=div(add(mul(Q(2),alpha),div(mul(mul(e.z,e.h),beta),add(e.z,Q(1)))),e.lv);
  const NN=MS(SM(add(alpha,mul(e.h,beta)),E.I(2)),SM(mul(add(e.z,Q(1)),beta),Bo));
  const Ao=MM(IV(VoJ),MS(SM(E.inv(e.lv),adj(NN)),SM(ell,Vo)));
  return [ell,Ao[0][0],Ao[0][1],Ao[1][0]];
 }
 const rows=Array.from({length:3},(_,i)=>boundaryRow(i)),xi=[cg,Q(1),e.A];
 const mp=rows.map((r,i)=>r.map((v,j)=>add(v,j===0?Q(0):mul(xi[i],eta[j-1]))));
 const mn=add(mul(input.a,sub(neg(cg),mul(input.u,p1))),mul(input.b,sub(mul(input.u,p0),e.A)));
 const w=Array.from({length:4},(_,j)=>add(add(mul(input.a,mp[0][j]),mul(mn,mp[1][j])),mul(input.b,mp[2][j]))),qo=add(Q(1),w[0]);
 const D=Array.from({length:4},(_,h)=>F.full(b,h,false)),R=Array.from({length:4},(_,h)=>F.full(b,h,true));
 const X=matrix(anchorSource,"anchorXMatrix"),Qm=matrix(anchorSource,"anchorQMatrix");
 const S=MA(Qm,SM(input.u,MS(SM(p0,E.I(8)),SM(p1,X))));
 const Si=matrix(anchorSource,"anchorSInverse"),literalS=matrix(anchorSource,"anchorSMatrix");
 if(!E.mEq(S,literalS)||!E.mEq(MM(Si,S),E.I(8)))throw Error("S certificate mismatch");
 const L=MM(Qm,Si);
 const receiving=R.map((Rh,h)=>{
 const rhs=h===0?MA(SM(input.a,D[0]),SM(mn,D[1])):h===1?MS(SM(input.b,D[0]),SM(input.a,D[1])):h===2?MA(SM(w[1],D[2]),SM(w[2],D[3])):MS(SM(w[3],D[2]),SM(w[1],D[3]));
 return MA(Rh,h<2?MM(L,rhs):SM(E.inv(qo),MM(L,rhs)));
 });
 const rawE=matrix(physicalSource,"Eraw",F.context(b));
 function shiftPhysical(h){return Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>j===(i+4*Math.floor(h/2))%8?mul(rawE[h][i%4],Q(h<2||i%4<2?1:-1)):Q(0)));}
 const shift=Array.from({length:4},(_,h)=>{const A=IV(h<2?VJ:VoJ);return MA(SM(A[h%2][0],shiftPhysical(2*Math.floor(h/2))),SM(A[h%2][1],shiftPhysical(2*Math.floor(h/2)+1)));});
 const T=Array.from({length:2},(_,g)=>Array.from({length:8},(_,h)=>g===0?(h<4?E.Z(8):receiving[h%4]):(h<4?D[h]:MS(shift[h%4],receiving[h%4]))));
 for(let g=0;g<2;g++)T[g][6]=MA(T[g][6],SM(Q(3),T[g][7]));
 return {T,D,R,B,Bo,V,Vo,J,tg,rows,mp,qo,S,L,p0,p1,cg,input,eta};
}

function cyclicFactory(E,T){
 const {Q,mMul:MM,mAdd:MA,scale:SM,inverse:IV,mVec}=E;
 const parity=k=>Math.floor(k/2)%2;
 const packed=(e,A)=>Array.from({length:32},(_,k)=>A[Math.floor(k/4)][k%4+4*((Math.floor(k/16)+e)%2)]);
 const ref=T.map(t=>t[4]),refInv=ref.map(IV),gen=T.map((t,g)=>MM(t[6],refInv[g]));
 const basis=gen.map((G,g)=>{const b=[ref[g]];for(let n=1;n<8;n++)b.push(MM(G,b[n-1]));return b;});
 const basisPacked=Array.from({length:2},(_,g)=>Array.from({length:2},(_,e)=>Array.from({length:32},(_,i)=>Array.from({length:4},(_,j)=>packed(e,basis[g][2*j+e])[i]))));
 const basisInv=basisPacked.map(g=>g.map(e=>IV(e.slice(0,4))));
 const coefficients=T.map((t,g)=>t.map((Tk,k)=>mVec(basisInv[g][parity(k)],packed(parity(k),Tk).slice(0,4))));
 const pairBasis=Array.from({length:2},(_,e)=>Array.from({length:32},(_,i)=>Array.from({length:8},(_,j)=>basisPacked[Math.floor(j/4)][e][i][j%4])));
 const pairInv=pairBasis.map(e=>IV(e.slice(0,8)));
 for(let g=0;g<2;g++)for(let k=0;k<8;k++){let v=E.Z(8);for(let j=0;j<4;j++)v=MA(v,SM(coefficients[g][k][j],basis[g][2*j+parity(k)]));if(!E.mEq(v,T[g][k]))throw Error("basis binding "+g+","+k);}
 return{ref,refInv,gen,basis,basisPacked,basisInv,coefficients,pairBasis,pairInv};
}

function commonMatrixEngine(E){
 const {gcd}=E;
 function N(M,D=1n){D=BigInt(D);if(D<0n){D=-D;M=M.map(r=>r.map(x=>-x));}let g=D;outer:for(const r of M)for(const x of r){g=gcd(g,x);if(g===1n)break outer;}if(g!==1n){D/=g;M=M.map(r=>r.map(x=>x/g));}return {M,D};}
 function fromQ(a){let D=1n;for(const r of a)for(const q of r)D=D/gcd(D,q[1])*q[1];return N(a.map(r=>r.map(q=>q[0]*(D/q[1]))),D);}
 const toQ=a=>a.M.map(r=>r.map(x=>E.Q(x,a.D)));
 const Z=(n,m=n)=>({M:Array.from({length:n},()=>Array.from({length:m},()=>0n)),D:1n});
 function add(a,b){const g=gcd(a.D,b.D),u=b.D/g,v=a.D/g;return N(a.M.map((r,i)=>r.map((x,j)=>u*x+v*b.M[i][j])),a.D*u);}
 const neg=a=>({M:a.M.map(r=>r.map(x=>-x)),D:a.D}),sub=(a,b)=>add(a,neg(b));
 const scale=(q,a)=>q[0]===0n?Z(a.M.length,a.M[0].length):N(a.M.map(r=>r.map(x=>x*q[0])),a.D*q[1]);
 function mul(a,b){const M=Z(a.M.length,b.M[0].length).M;for(let i=0;i<a.M.length;i++)for(let k=0;k<b.M.length;k++)if(a.M[i][k])for(let j=0;j<b.M[0].length;j++)if(b.M[k][j])M[i][j]+=a.M[i][k]*b.M[k][j];return N(M,a.D*b.D);}
 const entry=(a,i,j)=>E.Q(a.M[i][j],a.D);
 const enc=a=>({M:a.M.map(r=>r.map(String)),D:String(a.D)}),dec=a=>({M:a.M.map(r=>r.map(BigInt)),D:BigInt(a.D)});
 return{N,fromQ,toQ,Z,add,neg,sub,scale,mul,entry,enc,dec};
}

function normalCommonFactory(E,M,c){
 const cv=k=>c[k].map(M.fromQ);
 const gen=cv("gen"),ri=cv("refInv"),pair=c.pairBasis.map(M.fromQ),pairInv=c.pairInv.map(M.fromQ),basis=c.basis.map(g=>g.map(M.fromQ));
 const parity=k=>Math.floor(k/2)%2;
 const packed=(e,A)=>M.N(Array.from({length:32},(_,k)=>[A.M[Math.floor(k/4)][k%4+4*((Math.floor(k/16)+e)%2)]]),A.D);
 const unpack=(e,v)=>M.fromQ(Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>(Math.floor(i/4)+Math.floor(j/4))%2===e?v[4*i+j%4]:E.zero)));
 function evaluate(v,withVelocity=false){
 const dR=unpack(0,v.slice(0,32)),dG=unpack(1,v.slice(32));
 const db=Array.from({length:2},(_,g)=>{const sign=E.Q(g===0?1:-1),delta=M.scale(sign,M.mul(M.sub(dG,M.mul(gen[g],dR)),ri[g]));const B=[M.scale(sign,dR)];for(let n=1;n<8;n++)B.push(M.add(M.mul(delta,basis[g][n-1]),M.mul(gen[g],B[n-1])));return B;});
 const raw=Array.from({length:2},(_,g)=>Array.from({length:8},(_,k)=>{let a=M.Z(8);for(let j=0;j<4;j++)if(c.coefficients[g][k][j][0])a=M.add(a,M.scale(c.coefficients[g][k][j],db[g][2*j+parity(k)]));return a;}));
 const totals=Array.from({length:8},(_,k)=>packed(parity(k),M.add(raw[0][k],raw[1][k])));
 const corrections=Array.from({length:8},(_,k)=>M.mul(pairInv[parity(k)],M.neg(M.N(totals[k].M.slice(0,8),totals[k].D))));
 const retained=[0,1,2,3,5,7],residual=[];
 for(const k of retained){const corr=M.add(totals[k],M.mul(pair[parity(k)],corrections[k]));for(let j=8;j<32;j++)residual.push(M.entry(corr,j,0));}
 let velocity=null;
 if(withVelocity)velocity=raw.map((g,gg)=>g.map((mat,k)=>{if(k===4||k===6)return mat;let a=mat;for(let j=0;j<4;j++)a=M.add(a,M.scale(M.entry(corrections[k],4*gg+j,0),basis[gg][2*j+parity(k)]));return a;}));
 return{residual,velocity,raw,totals,corrections};
 }
 return{evaluate};
}

function modularEngine(prime){
 const p=Number(prime),P=BigInt(p);
 const norm=x=>{x%=p;return x<0?x+p:x;};
 const add=(x,y)=>{let z=x+y;return z>=p?z-p:z;},neg=x=>x===0?0:p-x,sub=(x,y)=>{let z=x-y;return z<0?z+p:z;},mul=(x,y)=>(x*y)%p;
 function inv(x){if(x===0)return 0;let a=p,b=x,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,norm(u-q*v)];}if(a!==1)throw Error("noninvertible");return u;}
 const div=(x,y)=>mul(x,inv(y));
 const Q=(n,d=1)=>{const a=Number(((BigInt(n)%P)+P)%P),b=Number(((BigInt(d)%P)+P)%P);return div(a,b);};
 const Z=(n,m=n)=>Array.from({length:n},()=>Array.from({length:m},()=>0));
 const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1:0));
 const mAdd=(a,b)=>a.map((r,i)=>r.map((v,j)=>add(v,b[i][j]))),mSub=(a,b)=>a.map((r,i)=>r.map((v,j)=>sub(v,b[i][j]))),mNeg=a=>a.map(r=>r.map(neg)),scale=(q,a)=>a.map(r=>r.map(v=>mul(q,v)));
 function mMul(a,b){const o=Z(a.length,b[0].length);for(let i=0;i<a.length;i++)for(let k=0;k<b.length;k++)if(a[i][k])for(let j=0;j<b[0].length;j++)if(b[k][j])o[i][j]=(o[i][j]+a[i][k]*b[k][j])%p;return o;}
 const mVec=(a,v)=>a.map(r=>r.reduce((s,x,j)=>(s+x*v[j])%p,0));
 const mEq=(a,b)=>a.length===b.length&&a.every((r,i)=>r.length===b[i].length&&r.every((v,j)=>v===b[i][j]));
 function inverse(a){const n=a.length,m=a.map((r,i)=>r.concat(I(n)[i]));for(let k=0;k<n;k++){let t=k;while(t<n&&!m[t][k])t++;if(t===n)throw Error("singular inverse "+k);[m[t],m[k]]=[m[k],m[t]];const s=inv(m[k][k]);for(let j=0;j<2*n;j++)m[k][j]=mul(m[k][j],s);for(let i=0;i<n;i++)if(i!==k&&m[i][k]){const v=m[i][k];for(let j=0;j<2*n;j++)m[i][j]=sub(m[i][j],mul(v,m[k][j]));}}return m.map(r=>r.slice(n));}
 function solve(a,b){const n=a.length,m=a.map((r,i)=>r.concat(b[i]));for(let k=0;k<n;k++){let t=k;while(t<n&&!m[t][k])t++;if(t===n)throw Error("singular solve "+k);[m[t],m[k]]=[m[k],m[t]];const s=inv(m[k][k]);for(let j=k;j<=n;j++)m[k][j]=mul(m[k][j],s);for(let i=0;i<n;i++)if(i!==k&&m[i][k]){const v=m[i][k];for(let j=k;j<=n;j++)m[i][j]=sub(m[i][j],mul(v,m[k][j]));}}return m.map(r=>r[n]);}
 return {p,P,Q,zero:0,one:1,add,sub,neg,mul,inv,div,Z,I,mAdd,mSub,mNeg,scale,mMul,mVec,mEq,inverse,solve};
}

function modularNormalMap(E,c){
 const {Q,add,neg,mMul:MM,mAdd:MA,mSub:MS,scale:SM,mVec}=E;
 const parity=k=>Math.floor(k/2)%2;
 const packed=(e,A)=>Array.from({length:32},(_,k)=>A[Math.floor(k/4)][k%4+4*((Math.floor(k/16)+e)%2)]);
 const unpack=(e,v)=>Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>(Math.floor(i/4)+Math.floor(j/4))%2===e?v[4*i+j%4]:0));
 function evaluate(v,withVelocity=false){
 const dR=unpack(0,v.slice(0,32)),dG=unpack(1,v.slice(32));
 const db=Array.from({length:2},(_,g)=>{const sign=Q(g===0?1:-1),delta=SM(sign,MM(MS(dG,MM(c.gen[g],dR)),c.refInv[g]));const B=[SM(sign,dR)];for(let n=1;n<8;n++)B.push(MA(MM(delta,c.basis[g][n-1]),MM(c.gen[g],B[n-1])));return B;});
 const raw=Array.from({length:2},(_,g)=>Array.from({length:8},(_,k)=>{let a=E.Z(8);for(let j=0;j<4;j++)if(c.coefficients[g][k][j])a=MA(a,SM(c.coefficients[g][k][j],db[g][2*j+parity(k)]));return a;}));
 const totals=Array.from({length:8},(_,k)=>packed(parity(k),MA(raw[0][k],raw[1][k])));
 const corrections=Array.from({length:8},(_,k)=>mVec(c.pairInv[parity(k)],totals[k].slice(0,8).map(neg)));
 const retained=[0,1,2,3,5,7],residual=[];
 for(const k of retained){const corr=mVec(c.pairBasis[parity(k)],corrections[k]);for(let j=8;j<32;j++)residual.push(add(totals[k][j],corr[j]));}
 let velocity=null;if(withVelocity)velocity=raw.map((g,gg)=>g.map((mat,k)=>{if(k===4||k===6)return mat;let a=mat;for(let j=0;j<4;j++)a=MA(a,SM(corrections[k][4*gg+j],c.basis[gg][2*j+parity(k)]));return a;}));
 return{residual,velocity};
 }
 return{evaluate};
}

function modularNormal(E,T,cyclicFactory,normalMapFactory,normalRows){
 const c=cyclicFactory(E,T),N=normalMapFactory(E,c),columns=[];
 for(let j=0;j<64;j++)columns.push(N.evaluate(Array.from({length:64},(_,i)=>i===j?1:0)).residual);
 const A=normalRows.map(i=>Array.from({length:60},(_,j)=>columns[j][i]));
 const free=[188,3668,1024,2418].map(x=>x%E.p);
 const rhs=normalRows.map(i=>E.neg(free.reduce((s,v,j)=>E.add(s,E.mul(v,columns[60+j][i])),0)));
 const vector=E.solve(A,rhs).concat(free),check=N.evaluate(vector,true);
 const residualErrors=check.residual.filter(x=>x!==0).length;
 let velocityErrors=0;for(let k=0;k<8;k++)for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(E.add(check.velocity[0][k][i][j],check.velocity[1][k][i][j]))velocityErrors++;
 if(residualErrors||velocityErrors)throw Error("normal residual "+residualErrors+" velocity "+velocityErrors);
 return {vector,A,columns,cyclic:c,residualErrors,velocityErrors};
}

function reconstructRationals(residues,modulus,E){
 function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
 const bound=isqrt(modulus/2n),abs=x=>x<0n?-x:x;
 return residues.map(a=>{
  a=((a%modulus)+modulus)%modulus;
  if(a===0n)return E.Q(0);
  let [r0,r1,t0,t1]=[modulus,a,0n,1n];
  while(abs(r1)>bound){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[t0,t1]=[t1,t0-q*t1];}
  if(t1===0n||abs(t1)>bound||E.gcd(r1,t1)!==1n)throw Error("rational reconstruction bound");
  const q=E.Q(r1,t1);
  if((q[0]-a*q[1])%modulus!==0n)throw Error("rational reconstruction congruence");
  return q;
 });
}

async function discoverNormal(args){
 const fs=args.fs,path=args.path,crypto=args.crypto,leanRoot=args.leanRoot,outputRoot=args.outputRoot;
 const sourcePaths=['Brent/Paper2/Nonlinear/PhysicalSource.lean','Brent/Paper2/GraphMatrixCoordinates.lean','Brent/Paper2/Nonlinear/ReceivingAnchorCertificates.lean','Brent/Paper2/Residual/ActualAnchorInputData.lean','Brent/Paper2/Residual/RationalAnchorCyclicData.lean','Brent/Paper2/Residual/RationalNormalData.lean'];
 const source=sourcePaths.map(p=>fs.readFileSync(path.join(leanRoot,p),'utf8'));
 const hashes=Object.fromEntries(sourcePaths.map((p,i)=>[p,crypto.createHash('sha256').update(source[i]).digest('hex')]));
 fs.mkdirSync(outputRoot,{recursive:true});
 const save=(name,x)=>fs.writeFileSync(path.join(outputRoot,name),JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v,null,2)+'\n');
 save('sources.json',hashes);
 const E=rationalEngine(),M=commonMatrixEngine(E),F=physicalFactory(E,source[0]);
 const a=aggregateFactory(E,F,source[0],source[1],source[2]);
 const normalRows=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,96,97,98,99,32,33,34,35,36,37,38,39,40,41,42,43,56,57,58,59,48,49,50,51,52,53,54,55,44,45,100,101];
 const rowBody=source[5].slice(source[5].indexOf('def normalRows'),source[5].indexOf('def normalCols'));
 const rowValues=rowBody.slice(rowBody.indexOf('![')+2,rowBody.indexOf(']')).split(',').map(Number);
 if(JSON.stringify(rowValues)!==JSON.stringify(normalRows))throw Error('original selected row order changed');
 const st=source[3].indexOf('#[',source[3].indexOf('def packedT')),en=source[3].indexOf('\ndef ',st);
 const literal=JSON.parse(source[3].slice(st,en).trim().replaceAll('#','')),E3943=modularEngine(3943);
 let entries=0;
 for(let g=0;g<2;g++)for(let h=0;h<8;h++)for(let i=0;i<8;i++)for(let j=0;j<8;j++){
  const parity=Math.floor(h/2)%2,want=(Math.floor(i/4)+Math.floor(j/4))%2===parity?literal[g][h][4*i+j%4]:0;
  if(E3943.Q(...a.T[g][h][i][j])!==want)throw Error('original modular slice mismatch');
  entries++;
 }
 save('aggregate.json',a.T);
 const redT=FF=>a.T.map(g=>g.map(m=>m.map(r=>r.map(x=>{if(x[1]%FF.P===0n)throw Error('bad prime denominator');return FF.Q(x[0],x[1]);}))));
 const test3943=modularNormal(E3943,redT(E3943),cyclicFactory,modularNormalMap,normalRows);
 save('mod3943.json',{vector:test3943.vector,pivot:test3943.A,inverse:E3943.inverse(test3943.A)});
 const prime=n=>{if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true;};
 let next=16777215,modulus=1n,residues=Array.from({length:64},()=>0n),primes=[];
 while(primes.length<128){
  while(!prime(next))next-=2;
  const p=next;next-=2;const FF=modularEngine(p);
  let out;try{out=modularNormal(FF,redT(FF),cyclicFactory,modularNormalMap,normalRows);}catch(err){console.log('skip prime',p,String(err));continue;}
  const mi=FF.inv(Number(modulus%FF.P));
  residues=residues.map((r,i)=>r+modulus*BigInt(FF.mul(FF.sub(out.vector[i],Number(r%FF.P)),mi)));
  modulus*=FF.P;primes.push(p);
  if(primes.length%16===0){save('crt.json',{modulus,residues,primes,next});console.log(JSON.stringify({primes:primes.length,modulusBits:modulus.toString(2).length}));}
 }
 const candidate=reconstructRationals(residues,modulus,E);save('candidate.json',candidate);
 const fresh=[];
 while(fresh.length<16){
  while(!prime(next))next-=2;
  const p=next;next-=2;const FF=modularEngine(p);
  let out;try{out=modularNormal(FF,redT(FF),cyclicFactory,modularNormalMap,normalRows);}catch(err){continue;}
  for(let i=0;i<64;i++)if(candidate[i][1]%FF.P===0n||FF.Q(...candidate[i])!==out.vector[i])throw Error('fresh prime mismatch');
  fresh.push(p);
 }
 const c=cyclicFactory(E,a.T),N=normalCommonFactory(E,M,c),out=N.evaluate(candidate,true);
 const residualErrors=out.residual.filter(x=>x[0]!==0n).length;
 let velocityErrors=0;for(let k=0;k<8;k++){const sum=M.add(out.velocity[0][k],out.velocity[1][k]);for(const row of sum.M)for(const x of row)if(x)velocityErrors++;}
 if(residualErrors||velocityErrors)throw Error('exact residual mismatch');
 save('receipt.json',{hashes,aggregateEntries:entries,freeValues:[188,3668,1024,2418],primes,fresh,exactResidualZeros:144,exactVelocityZeros:512,maxCandidateDigits:Math.max(...candidate.flat().map(x=>x.toString().length)),status:'exact symbolic discovery; no Lean compilation claim'});
 console.log(JSON.stringify({exactResidualZeros:144,exactVelocityZeros:512,outputRoot}));
}

await discoverNormal({fs,path,crypto,leanRoot:process.argv[2]??'lean',outputRoot:process.argv[3]??'/tmp/rational-normal-certificates'});
