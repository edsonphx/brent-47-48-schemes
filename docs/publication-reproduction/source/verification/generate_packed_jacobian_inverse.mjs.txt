#!/usr/bin/env node
// Deterministic generator for the sparse packed Jacobian inverse witnesses.
// No Lean or CI invocation.  Each minor is inverted independently and
// both square products and the actual zero-padded right product are checked.
import { readFileSync, writeFileSync, mkdirSync, existsSync } from "node:fs";
import { dirname } from "node:path";

function generate(name,data){
 const r=name==="DPS48"?48:47,p=r===48?3:2,n=48*r,w=4096,expected=r===48?2153:2117;
 if(data.length!==n)throw Error("bad table size "+name);
 const bits=Array.from({length:w},(_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((b,i)=>[b,i]));
 const mod=x=>((x%p)+p)%p;
 function add(a,b){if(p===2)return [a[0]^b[0],0n];const x=a[0],y=a[1],u=b[0],v=b[1],am=x|y,bm=u|v;return [(x&~bm)|(u&~am)|(y&v),(y&~bm)|(v&~am)|(x&u)]}
 const scale=(a,c)=>c===1?a:c===2?[a[1],a[0]]:[0n,0n];
 const at=(a,b)=>a[0]&b?1:a[1]&b?2:0;
 const src=[];
 for(let t=0;t<r;t++)for(let m=0;m<3;m++)for(let a=0;a<16;a++){let row=[0n,0n];for(let b=0;b<16;b++)for(let c=0;c<16;c++){
   const u=m===0?a:b,v=m===0?b:m===1?a:c,z=m===2?a:c;
   const x=mod(m===0?data[t*48+16+b]*data[t*48+32+c]:m===1?data[t*48+b]*data[t*48+32+c]:data[t*48+b]*data[t*48+16+c]);if(x)row[x-1]|=bits[256*u+16*v+z];
 }src.push(row)}
 const pivot=new Map(),selected=[],cols=[];
 for(let i=0;i<src.length;i++){let v=src[i];while(v[0]|v[1]){const support=v[0]|v[1],b=support&-support,x=pivot.get(b),c=at(v,b);if(x===undefined){pivot.set(b,scale(v,c));selected.push(i);cols.push(idx.get(b));break}v=add(v,scale(x,p-c));}}
 const rank=selected.length;if(rank!==expected)throw Error("rank mismatch "+name+" "+rank);
 const A=selected.map(i=>{let a=[0n,0n];for(let j=0;j<rank;j++){const x=at(src[i],bits[cols[j]]);if(x)a[x-1]|=bits[j]}return a});
 const U=A.slice(),L=Array.from({length:rank},(_,i)=>[bits[i],0n]);
 for(let k=0;k<rank;k++){let i=k;while(i<rank&&!at(U[i],bits[k]))i++;if(i===rank)throw Error("singular "+name);[U[i],U[k]]=[U[k],U[i]];[L[i],L[k]]=[L[k],L[i]];const c=at(U[k],bits[k]);U[k]=scale(U[k],c);L[k]=scale(L[k],c);for(let j=0;j<rank;j++){if(j===k)continue;const x=at(U[j],bits[k]);if(x){U[j]=add(U[j],scale(U[k],p-x));L[j]=add(L[j],scale(L[k],p-x))}}}
 const full=Array.from({length:w},()=>[0n,0n]);cols.forEach((j,i)=>full[j]=L[i]);
 let nnzA=0,nnzL=0;
 function product(row,rows){let sum=[0n,0n],x=row[0]|row[1],count=0;while(x){const z=x&-x;sum=add(sum,scale(rows[idx.get(z)],at(row,z)));x^=z;count++}return [sum,count]}
 for(let i=0;i<rank;i++){if(U[i][0]!==bits[i]||U[i][1])throw Error("reduction "+name);const [a,na]=product(A[i],L),[b,nb]=product(L[i],A),[c]=product(src[selected[i]],full);if(a[0]!==bits[i]||a[1]||b[0]!==bits[i]||b[1]||c[0]!==bits[i]||c[1])throw Error("inverse mismatch "+name+" "+i);nnzA+=na;nnzL+=nb;}
 const ns=`Brent.Paper2.Rank.InverseCertificates.${name}`,dir=`lean/Brent/Paper2/Rank/InverseCertificates/${name}`,out=[];
 const put=(path,content)=>out.push({path,mode:"100644",type:"blob",content});
 const hex=x=>x===0n?"0":"0x"+x.toString(16);
 const source=r===48?"dpsOriginal":`(binaryOriginal .${({AT47:"at47",KM47:"km47",C3:"c3",C4:"c4",C5:"c5",Gamma47B:"gamma47B"})[name]})`;
 const common=`namespace ${ns}
open Brent.PackedRank Brent.PackedRank.RightInverse
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
`;
 const modules=[];
 for(let g=0;g<16;g++){
   const module=`Data${String(g).padStart(2,"0")}`;modules.push(module);
   const blocks=Array.from({length:4},(_,i)=>4*g+i);
   const defs=blocks.map(b=>`def inverseRows${b} : Array Row := #[\n  ${full.slice(64*b,64*(b+1)).map(a=>`⟨${hex(a[0])},${hex(a[1])}⟩`).join(",\n  ")}\n]`).join("\n\n");
   put(`${dir}/${module}.lean`,`import Brent.Paper2.PackedRightInverse

/-! Untrusted packed inverse rows at original equation indices. -/
${common}
${defs}

end ${ns}
`);
 }
 const sblocks=Array.from({length:Math.ceil(rank/64)},(_,i)=>selected.slice(64*i,64*(i+1)));
 const sdefs=sblocks.map((v,i)=>`private def selectRows${i} : Array Nat := #[${v.join(",")}]`).join("\n");
 const scases=sblocks.map((_,i)=>`  | ${i} => selectRows${i}.getD (j.val % 64) 0`).join("\n");
 const cases=Array.from({length:64},(_,i)=>`  | ${i} => inverseRows${i}.getD (j.val % 64) zero`).join("\n");
 put(`${dir}/Witness.lean`,`${modules.map(m=>`import ${ns}.${m}`).join("\n")}
import Brent.Paper2.Rank.Original

${common}
${sdefs}

private def selected (j : Fin ${rank}) : Nat :=
  match j.val / 64 with
${scases}
  | _ => 0

private def raw (j : Fin ${w}) : Row :=
  match j.val / 64 with
${cases}
  | _ => zero

def witness : Witness ${n} ${w} ${rank} :=
  ⟨fun i => Fin.ofNat ${n} (selected i),raw⟩

end ${ns}
`);
 const blocks=Math.ceil(rank/128),checks=[];
 for(let b=0;b<blocks;b++){
   const m=`Check${String(b).padStart(2,"0")}`;checks.push(m);
   const statements=Array.from({length:16},(_,j)=>`private theorem check${j} : ∀ i : Fin 8,
    checkRow ${p} ${source} witness
      (Fin.ofNat ${rank} (${128*b}+(Fin.ofNat 128 (${8*j}+i.val)).val)) = true := by
  decide +kernel`).join("\n\n");
   put(`${dir}/${m}.lean`,`import ${ns}.Witness

${common}
${statements}

theorem checkedBlock${b} : ∀ j : Fin 128,
    checkRow ${p} ${source} witness (Fin.ofNat ${rank} (${128*b}+j.val)) = true := by
  apply RightInverse.all_of_blocks8 _ 16 (by decide)
  intro k
  fin_cases k
${Array.from({length:16},(_,i)=>`  · exact check${i}`).join("\n")}

end ${ns}
`);
 }
 put(`${dir}.lean`,`${checks.map(m=>`import ${ns}.${m}`).join("\n")}

${common}
theorem checked : ∀ i, checkRow ${p} ${source} witness i = true := by
  apply RightInverse.all_of_blocks128 _ ${blocks} (by decide)
  intro b
  fin_cases b
${Array.from({length:blocks},(_,i)=>`  · exact checkedBlock${i}`).join("\n")}

theorem rank_lower :
    ${rank} ≤ Module.finrank (ZMod ${p}) (Submodule.span (ZMod ${p}) (Set.range
      (fun i : Fin ${n} => SparseRow.decode (K := ZMod ${p})
        (fun e : EquationIndex Vertex => (equationNumber e).val) (${source} i)))) :=
  RightInverse.rank_lower (p := ${p}) (by decide) equationNumber ${source} witness checked

end ${ns}
`);
 return {files:out,report:{name,field:p,rank,minorNonzeros:nnzA,inverseNonzeros:nnzL,identityEntries:3*rank*rank,files:out.length,sourceBytes:out.reduce((a,f)=>a+f.content.length,0)}};
}

const allowed=["AT47","KM47","C3","C4","C5","Gamma47B","DPS48"];
const args=process.argv.slice(2);
const check=args.includes("--check");
const names=args.filter(x=>x!=="--check");
if(names.some(x=>!allowed.includes(x)))throw Error("Unknown table");
for(const name of names.length?names:allowed){
 const src=readFileSync("lean/Brent/Paper2/Data/"+name+".lean","utf8");
 const match=src.match(/def\s+\w+Table\s*:\s*Array Int\s*:=\s*#\[([\s\S]*?)\]/);
 if(!match)throw Error("Table literal missing "+name);
 const data=match[1].match(/-?\d+/g).map(Number);
 const {files,report}=generate(name,data);
 for(const f of files){
   if(check){if(readFileSync(f.path,"utf8")!==f.content)throw Error("Mismatch "+f.path)}
   else if(existsSync(f.path)){if(readFileSync(f.path,"utf8")!==f.content)throw Error("Refusing to overwrite "+f.path)}
   else {mkdirSync(dirname(f.path),{recursive:true});writeFileSync(f.path,f.content,{flag:"wx"})}
 }
 console.log(JSON.stringify(report));
}
