// Exact seed replay, independent of the original archive generator.
// Run with Node.js from the repository root. No Lean or CI invocation.
import { readFileSync } from "node:fs";
const ref = "9c3b34faef23a20a515bafffd0e9da1ac144bb09";
function need(ok,msg){if(!ok)throw Error(msg)}

function decodeBase64(s){const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let out=new Uint8Array(Math.floor(s.length*3/4)),n=0,x=0,bits=0;for(const c of s){if(c==="=")break;const a=alphabet.indexOf(c);if(a<0){need(/\s/.test(c),"bad base64");continue}x=(x<<6)|a;bits+=6;if(bits>=8){bits-=8;out[n++]=(x>>>bits)&255}}return out.slice(0,n)}

function ascii(b){let s="";for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.subarray(i,i+8192));return s}

function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|n>>6,128|n&63);else if(n<65536)a.push(224|n>>12,128|(n>>6)&63,128|n&63);else a.push(240|n>>18,128|(n>>12)&63,128|(n>>6)&63,128|n&63)}return Uint8Array.from(a)}

function concat(a,b){const c=new Uint8Array(a.length+b.length);c.set(a);c.set(b,a.length);return c}

function digest(bytes,kind){
 const len=bytes.length,padded=new Uint8Array(Math.ceil((len+9)/64)*64);padded.set(bytes);padded[len]=128;const dv=new DataView(padded.buffer);dv.setUint32(padded.length-8,Math.floor(len/536870912),false);dv.setUint32(padded.length-4,(len*8)>>>0,false);
 const rol=(x,n)=>(x<<n)|(x>>>(32-n)),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const state=kind==="sha1"?[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]:[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const w=new Uint32Array(80);
 for(let off=0;off<padded.length;off+=64){
  for(let i=0;i<16;i++)w[i]=dv.getUint32(off+4*i,false);
  if(kind==="sha1"){
   for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
   let [a,b,c,d,e]=state;
   for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999}else if(i<40){f=b^c^d;k=0x6ed9eba1}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc}else{f=b^c^d;k=0xca62c1d6}const q=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30);b=a;a=q}
   [a,b,c,d,e].forEach((v,i)=>state[i]=(state[i]+v)>>>0)
  }else{
   for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=((ror(x,7)^ror(x,18)^(x>>>3))+w[i-16]+(ror(y,17)^ror(y,19)^(y>>>10))+w[i-7])>>>0}
   let [a,b,c,d,e,f,g,h]=state;
   for(let i=0;i<64;i++){let t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;let t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0}
   [a,b,c,d,e,f,g,h].forEach((v,i)=>state[i]=(state[i]+v)>>>0)
  }
 }
 return state.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("")
}

function inflateRaw(data,size){
 const out=new Uint8Array(size);let bit=0,pos=0;
 function read(n){let x=0;for(let i=0;i<n;i++){need(bit<data.length*8,"truncated deflate");x|=((data[bit>>3]>>(bit&7))&1)<<i;bit++}return x}
 function huff(lens){const count=Array(16).fill(0),next=Array(16).fill(0),m=new Map();let max=0;for(const n of lens){if(n){count[n]++;max=Math.max(max,n)}}let code=0;for(let n=1;n<=15;n++){code=(code+count[n-1])<<1;next[n]=code}lens.forEach((n,i)=>{if(n)m.set(n*65536+next[n]++,i)});return ()=>{let c=0;for(let n=1;n<=max;n++){c=(c<<1)|read(1);const v=m.get(n*65536+c);if(v!==undefined)return v}throw Error("invalid Huffman symbol")}}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=0;while(!final){final=read(1);const type=read(2);if(type===0){bit=(bit+7)&~7;const n=read(16),c=read(16);need((n^c)===65535,"stored block complement");for(let i=0;i<n;i++){need(pos<size,"inflate overflow");out[pos++]=read(8)}continue}
 let lit,dist;
 if(type===1){lit=huff(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=huff(Array(32).fill(5))}
 else if(type===2){const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[order[i]]=read(3);const ch=huff(cl),lens=[];while(lens.length<nl+nd){const x=ch();if(x<16)lens.push(x);else{need(x!==16||lens.length,"bad repeat");const n=x===16?read(2)+3:x===17?read(3)+3:read(7)+11;const v=x===16?lens[lens.length-1]:0;for(let i=0;i<n;i++)lens.push(v)}}need(lens.length===nl+nd,"code length overflow");lit=huff(lens.slice(0,nl));dist=huff(lens.slice(nl))}
 else throw Error("reserved deflate block");
 for(;;){const x=lit();if(x===256)break;if(x<256){need(pos<size,"inflate overflow");out[pos++]=x;continue}need(x<=285,"invalid length");const l=lb[x-257]+read(le[x-257]),d=dist();need(d<30,"invalid distance");const offset=db[d]+read(de[d]);need(offset<=pos&&pos+l<=size,"invalid back reference");for(let j=0;j<l;j++){out[pos]=out[pos-offset];pos++}}
 }
 need(pos===size,"uncompressed size mismatch");return out
}

function crc32(b){let c=-1;for(const x of b){c^=x;for(let j=0;j<8;j++)c=(c>>>1)^(0xedb88320&-(c&1))}return (~c)>>>0}

function unzip(b){
 const v=new DataView(b.buffer,b.byteOffset,b.byteLength),u16=p=>v.getUint16(p,true),u32=p=>v.getUint32(p,true);let e=b.length-22;while(e>=Math.max(0,b.length-65557)&&u32(e)!==0x06054b50)e--;need(e>=0&&u32(e)===0x06054b50,"zip directory missing");let p=u32(e+16),n=u16(e+10),out={};
 for(let i=0;i<n;i++){need(u32(p)===0x02014b50,"central signature");const method=u16(p+10),crc=u32(p+16),compressed=u32(p+20),size=u32(p+24),nl=u16(p+28),xl=u16(p+30),cl=u16(p+32),local=u32(p+42),name=ascii(b.subarray(p+46,p+46+nl));need(u32(local)===0x04034b50,"local signature");const start=local+30+u16(local+26)+u16(local+28),data=b.subarray(start,start+compressed);need(method===0||method===8,"unsupported zip compression");const raw=method===0?data.slice():inflateRaw(data,size);need(raw.length===size&&crc32(raw)===crc,"zip CRC or size mismatch "+name);need(!(name in out),"duplicate ZIP member");out[name]=raw;p+=46+nl+xl+cl}
 return out
}

function npy(b){
 need(b[0]===147&&ascii(b.subarray(1,6))==="NUMPY","bad numpy magic");const v=new DataView(b.buffer,b.byteOffset,b.byteLength),major=b[6],start=major===1?10:12,n=major===1?v.getUint16(8,true):v.getUint32(8,true),header=ascii(b.subarray(start,start+n)),dtype=header.match(/'descr'\s*:\s*'([^']+)'/)[1],fortran=header.match(/'fortran_order'\s*:\s*(True|False)/)[1]==="True",shape=header.match(/'shape'\s*:\s*\(([^)]*)\)/)[1].split(",").map(s=>s.trim()).filter(Boolean).map(Number);
 need(/^[<|][iu][1248]$/.test(dtype),"unsupported dtype "+dtype);const width=Number(dtype.slice(2)),signed=dtype[1]==="i",total=shape.reduce((a,x)=>a*x,1),out=new Int32Array(total);
 need(start+n+total*width===b.length,"numpy member size mismatch");
 for(let i=0;i<total;i++){let index=i;if(fortran){let j=i,stride=1;index=0;const coords=Array(shape.length);for(let k=shape.length-1;k>=0;k--){coords[k]=j%shape[k];j=Math.floor(j/shape[k])}for(let k=0;k<shape.length;k++){index+=coords[k]*stride;stride*=shape[k]}}const p=start+n+index*width;let x=width===1?(signed?v.getInt8(p):v.getUint8(p)):width===2?(signed?v.getInt16(p,true):v.getUint16(p,true)):width===4?(signed?v.getInt32(p,true):v.getUint32(p,true)):Number(signed?v.getBigInt64(p,true):v.getBigUint64(p,true));need(Number.isInteger(x)&&x>=-2147483648&&x<=2147483647,"unsupported wide coefficient");out[i]=x}
 return {shape,dtype,fortran,values:out}
}

function ints(s){return s.split(",").map(x=>{x=x.trim();need(/^(?:-?\d+|Int\.negSucc\s+\d+)$/.test(x),"bad literal");return x.startsWith("Int.negSucc")?-1-Number(x.split(/\s+/)[1]):Number(x)})}

function equal(a,b,label){need(a.length===b.length,label+" length");for(let i=0;i<a.length;i++)need(a[i]===b[i],`${label}: ${i}: ${a[i]} vs ${b[i]}`)}

function shape(a,expected,label){equal(a.shape,expected,label+" shape")}

function selection(point,kernel){
 const n=2304,pivots=new Map();const mod=x=>((x%3)+3)%3;
 function insert(row){const a=Int8Array.from(row,mod);for(let i=0;i<n;i++){const v=a[i];if(!v)continue;const p=pivots.get(i);if(!p){if(v===2)for(let j=i;j<n;j++)a[j]=a[j]*2%3;pivots.set(i,a);return true}for(let j=i;j<n;j++)a[j]=mod(a[j]-v*p[j])}return false}
 const index=(s,m,i,j)=>48*s+16*m+4*i+j;
 for(let s=0;s<48;s++)for(const leg of [1,2]){const row=new Int32Array(n);for(let k=0;k<16;k++){row[48*s+k]=point[48*s+k];row[48*s+16*leg+k]=-point[48*s+16*leg+k]}insert(row)}
 for(let group=0;group<3;group++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){const row=new Int32Array(n);for(let s=0;s<48;s++)for(let k=0;k<4;k++){
 if(group===0){row[index(s,0,j,k)]=point[index(s,0,i,k)];row[index(s,2,i,k)]=-point[index(s,2,j,k)]}
 else if(group===1){row[index(s,0,k,i)]=-point[index(s,0,k,j)];row[index(s,1,j,k)]=point[index(s,1,i,k)]}
 else{row[index(s,1,k,i)]=-point[index(s,1,k,j)];row[index(s,2,k,j)]=point[index(s,2,k,i)]}
 }insert(row)}
 need(pivots.size===141,"orbit rank "+pivots.size);const chosen=[];for(let i=0;i<151;i++)if(insert(kernel.subarray(i*n,(i+1)*n)))chosen.push(i);need(pivots.size===151&&chosen.length===10,"wrong selection");return chosen
}

function decodeRow(row,width){const vals=[];const words=row.split(",").map(x=>x.trim());need(words.length===6,"wrong packed row width");for(const w of words){need(/^0x[0-9a-f]+$/i.test(w),"nonliteral word");let x=BigInt(w),r=1n<<BigInt(width);for(let k=0;k<384;k++){const digit=x%r;x/=r;vals.push(Number(digit%2n===0n?digit/2n:-(digit/2n)-1n))}need(x===0n,"high bits remain")}return vals}

async function verifySeed(read){
 const manifest={};const files=["verification/inputs.npz","verification/rational-DPS48.npz","lean/Brent/Paper2/Data/DPS48.lean","lean/Brent/Paper2/JetCertificate/LinearData.lean","lean/Brent/Paper2/JetCertificate/ArchiveData.lean","lean/Brent/Paper2/JetCertificate/Data/BlockD02B000.lean",...Array.from({length:10},(_,i)=>`lean/Brent/Paper2/JetCertificate/LinearChunks/Row${i}.lean`)];
 const map={};for(const path of files){const x=await read(path);const b=x.bytes;const sha=digest(concat(utf8("blob "+b.length+"\0"),b),"sha1");need(!x.sha||sha===x.sha,"Git blob mismatch "+path);manifest[path]={bytes:b.length,git_blob:sha,sha256:digest(b,"sha256")};map[path]=b}
 need(manifest[files[0]].git_blob==="b00224274744026baf7c77c0269a24f91e623108","wrong original inputs");need(manifest[files[1]].git_blob==="4da1db440451524e82192d77f0eaf3348f9c8ec4","wrong original rational archive");
 const z=unzip(map[files[0]]),q=unzip(map[files[1]]),p=npy(z["DPS48.npy"]),k=npy(q["kernel.npy"]),pre=npy(q["preimages.npy"]),den=npy(q["denominators.npy"]);shape(p,[48,3,16],"point");shape(k,[151,2304],"kernel");shape(pre,[55,2304],"preimages");shape(den,[55],"denominator");need(den.values.every(x=>x===1),"nonintegral preimages");
 const point=ints(ascii(map[files[2]]).match(/def dps48Table\s*:\s*Array Int\s*:=\s*#\[([\s\S]*?)\]/)[1]);equal(point,p.values,"constant");
 const chosen=selection(p.values,k.values),linearData=ascii(map[files[3]]);const sourceNumbers=ints(linearData.match(/def archiveRowNumbers[\s\S]*?:=\s*!\[([\s\S]*?)\]/)[1]);equal(chosen,sourceNumbers,"linear row selection");
 for(let i=0;i<10;i++){const s=ascii(map[files[i+6]]);const chunks=[...s.matchAll(/private def linear(\d+)Chunk(\d+)\s*:\s*Array Int\s*:=\s*#\[([\s\S]*?)\]/g)];need(chunks.length===36,"linear chunks");const row=[];for(let j=0;j<36;j++){need(Number(chunks[j][1])===i&&Number(chunks[j][2])===j,"linear chunk order");const vals=ints(chunks[j][3]);need(vals.length===64,"linear chunk width");row.push(...vals)}equal(row,k.values.subarray(chosen[i]*2304,(chosen[i]+1)*2304),"linear "+i)}
 const idx=ascii(map[files[4]]);need(/\|\s*2,\s*0\s*=>\s*Data\.BlockD02B000/.test(idx)&&/\|\s*2\s*=>\s*12/.test(idx),"quadratic dispatch");
 const body=ascii(map[files[5]]).match(/def BlockD02B000\s*:\s*Array \(Array Nat\)\s*:=\s*#\[([\s\S]*?)\n\]/)[1],matches=[...body.matchAll(/#\[([^\[\]]+)\]/g)];need(matches.length===55,"quadratic rows");need(!body.replace(/#\[[^\[\]]+\]/g,"").replace(/[\s,]/g,""),"quadratic array contains nonliteral content");for(let i=0;i<55;i++)equal(decodeRow(matches[i][1],12),Int32Array.from(pre.values.subarray(i*2304,(i+1)*2304),x=>-x),"quadratic "+i);
 return {scope:"Independent exact retrieval and comparison of finite-jet seed literals (degrees 0, 1, 2)",source_revision:ref,source_files:manifest,original_point:{shape:p.shape,dtype:p.dtype,fortran_order:p.fortran},original_kernel:{shape:k.shape,dtype:k.dtype,fortran_order:k.fortran},original_quadratic_preimages:{shape:pre.shape,dtype:pre.dtype,fortran_order:pre.fortran},mod3_orbit_rank:141,mod3_combined_rank:151,selected_linear_rows:chosen,compared_coordinates_by_degree:{"0":2304,"1":23040,"2":126720},compared_coordinates:152064,quadratic_denominators_all_one:true,higher_degrees_checked:false,independent_higher_regeneration:false,lean_kernel_receipt:false}
}

need(digest(utf8("abc"),"sha1")==="a9993e364706816aba3e25717850c26c9cd0d89d","SHA1 self-test");
need(digest(utf8("abc"),"sha256")==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","SHA256 self-test");
// Pin every source file to the actual recorded run; a different checkout
// must not silently inherit the historical revision label.
const expected = {
  "verification/inputs.npz": "b00224274744026baf7c77c0269a24f91e623108",
  "verification/rational-DPS48.npz": "4da1db440451524e82192d77f0eaf3348f9c8ec4",
  "lean/Brent/Paper2/Data/DPS48.lean": "211fc73b00a3b21140962657e68ce1d72df1ae97",
  "lean/Brent/Paper2/JetCertificate/LinearData.lean": "b0d86d2bd8e5fb94b8f063283cd7f7d8a166841f",
  "lean/Brent/Paper2/JetCertificate/ArchiveData.lean": "778d430078d820e95954890b20ec1b2bc33a0a3d",
  "lean/Brent/Paper2/JetCertificate/Data/BlockD02B000.lean": "4433102389ff4ca6c4c4593eacccc081197eccba",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row0.lean": "b39d7269622237bdb71740e0a465d32f22df111d",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row1.lean": "a6840f260ffeb1cfcd33d3ffdc0f95d25c034e1e",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row2.lean": "29bad2da3038d9d71b615576d7c714b89d237d12",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row3.lean": "0cc727b56200eda8e4ddbde682279de44e3f47b8",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row4.lean": "60aa1db308d7803873ab8ff80f8093c05e5816f4",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row5.lean": "4823ba2999141b38ee0509c8905d2b4c6b172706",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row6.lean": "bcf89972a859d891ce30fb6d9b4a2a64de59355c",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row7.lean": "c77c4c636b05af74282904cfdafa90ea939d70d5",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row8.lean": "45443256ce866def089747f58a00489c1f9a017c",
  "lean/Brent/Paper2/JetCertificate/LinearChunks/Row9.lean": "2da167d2ec4661b3cc0c0c555c1efc81d13eeab0"
};
const result = await verifySeed(async path => {
  need(Object.prototype.hasOwnProperty.call(expected, path), "unexpected source " + path);
  return {bytes: new Uint8Array(readFileSync(path)), sha: expected[path]};
});
console.log(JSON.stringify(result,null,2));
