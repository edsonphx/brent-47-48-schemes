#!/usr/bin/env node
// Deterministic exact binary dual-obstruction generator. No Lean invocation.
import {readFileSync,writeFileSync,mkdirSync,existsSync} from "node:fs";
import {dirname} from "node:path";
function generate(name,tag,data){
 const bits=Array.from({length:4096},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((v,i)=>[v,i]));
 const src=[];
 for(let t=0;t<47;t++)for(let m=0;m<3;m++)for(let a=0;a<16;a++){let row=0n;
 for(let b=0;b<16;b++)for(let c=0;c<16;c++){
 const u=m===0?a:b,v=m===0?b:m===1?a:c,z=m===2?a:c;
 const q=m===0?data[t*48+16+b]*data[t*48+32+c]:m===1?data[t*48+b]*data[t*48+32+c]:data[t*48+b]*data[t*48+16+c];
 if(q%2!==0)row|=bits[256*u+16*v+z];
 }src.push(row)}
 let res=0n;
 for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++){
 let z=0;for(let t=0;t<47;t++)z+=data[t*48+a]*data[t*48+16+b]*data[t*48+32+c];
 z-=Number(a%4===Math.floor(b/4)&&Math.floor(a/4)===Math.floor(c/4)&&b%4===c%4);
 if(z%2!==0)throw Error("odd original residual "+name);
 if((z/2)%2!==0)res|=bits[256*a+16*b+c];
 }
 const piv=new Map();
 for(let v of src){while(v){const b=v&-v;if(piv.has(b))v^=piv.get(b);else{piv.set(b,v);break}}}
 if(piv.size!==2117)throw Error("rank "+name);
 const keys=[...piv.keys()].sort((a,b)=>idx.get(a)-idx.get(b));
 let r=res;for(const b of keys)if(r&b)r^=piv.get(b);
 if(!r)throw Error("missing obstruction "+name);
 const parity=x=>{let z=0;while(x){x&=x-1n;z^=1}return z};
 const count=x=>{let z=0;while(x){x&=x-1n;z++}return z};
 let best=0n,bestN=4097;
 for(let i=0;i<24&&r;i++){const b=r&-r;r^=b;let l=b;
 for(let j=keys.length-1;j>=0;j--){const k=keys[j];if(parity(piv.get(k)&l))l^=k}
 const n=count(l);if(n<bestN){best=l;bestN=n}
 }
 if(src.some(v=>parity(v&best)!==0)||parity(res&best)!==1)throw Error("dual mismatch "+name);
 const ns=`Brent.Paper2.BinaryLift.DualCertificates.${name}`,dir=`lean/Brent/Paper2/BinaryLift/DualCertificates/${name}`;
 const common=`namespace ${ns}\nopen Brent.PackedRank Brent.PackedRank.RightInverse\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\n`;
 const out=[];
 const put=(path,content)=>out.push({path,mode:"100644",type:"blob",content});
 put(`${dir}/Mask.lean`,`import Brent.Paper2.BinaryLift.DualCertificate\n\n${common}\ndef mask : Nat := 0x${best.toString(16)}\n\ntheorem residual_checked : residualCheck .${tag} mask = true := by\n  decide +kernel\n\nend ${ns}\n`);
 const checks=[];
 for(let b=0;b<18;b++){const m=`Check${String(b).padStart(2,"0")}`;checks.push(m);
 const statements=Array.from({length:16},(_,j)=>`private theorem check${j} : ∀ i : Fin 8,\n    dualCheck .${tag} mask (Fin.ofNat 2256 (${128*b}+(Fin.ofNat 128 (${8*j}+i.val)).val)) = true := by\n  decide +kernel`).join("\n\n");
 put(`${dir}/${m}.lean`,`import ${ns}.Mask\n\n${common}\n${statements}\n\ntheorem checkedBlock${b} : ∀ j : Fin 128,\n    dualCheck .${tag} mask (Fin.ofNat 2256 (${128*b}+j.val)) = true := by\n  apply RightInverse.all_of_blocks8 _ 16 (by decide)\n  intro k\n  fin_cases k\n${Array.from({length:16},(_,i)=>`  · exact check${i}`).join("\n")}\n\nend ${ns}\n`);
 }
 put(`${dir}.lean`,`${checks.map(m=>`import ${ns}.${m}`).join("\n")}\n\n${common}\ntheorem checked : ∀ i, dualCheck .${tag} mask i = true := by\n  apply RightInverse.all_of_blocks128 _ 18 (by decide)\n  intro b\n  fin_cases b\n${Array.from({length:18},(_,i)=>`  · exact checkedBlock${i}`).join("\n")}\n\nend ${ns}\n`);
 return {files:out,report:{name,support:bestN,checks:2257}};
}
const names=["AT47","KM47","C3","C4","C5","Gamma47B"], tags=["at47","km47","c3","c4","c5","gamma47B"];
const args=process.argv.slice(2),check=args.includes("--check");
const requested=args.filter(x=>x!=="--check");
if(requested.some(x=>!names.includes(x)))throw Error("Unknown table");
for(const name of requested.length?requested:names){
 const src=readFileSync("lean/Brent/Paper2/Data/"+name+".lean","utf8");
 const match=src.match(/def\s+\w+Table\s*:\s*Array Int\s*:=\s*#\[([\s\S]*?)\]/);
 if(!match)throw Error("Table missing "+name);
 const data=match[1].match(/-?\d+/g).map(Number);
 if(data.length!==2256)throw Error("Bad table size "+name);
 const result=generate(name,tags[names.indexOf(name)],data);
 for(const f of result.files){
   if(check||existsSync(f.path)){if(readFileSync(f.path,"utf8")!==f.content)throw Error("Mismatch "+f.path)}
   else{mkdirSync(dirname(f.path),{recursive:true});writeFileSync(f.path,f.content,{flag:"wx"})}
 }
 console.log(JSON.stringify(result.report));
}
