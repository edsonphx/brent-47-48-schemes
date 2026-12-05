#!/usr/bin/env node
// Independent commutant and binary-equivalence replay.
import fs from 'node:fs';import path from 'node:path';import crypto from 'node:crypto';
const pins={
  "lean/Brent/Paper2/Data/AT47.lean": "04e9be7663d2a3ccddbb4c83e6ac0e8ec675ace2",
  "lean/Brent/Paper2/Data/KM47.lean": "20055198a985a458a202bb617d70accef92b7cc3",
  "lean/Brent/Paper2/Data/C3.lean": "e2d8d37db394dc67832732a3f5e0e621a9dccdea",
  "lean/Brent/Paper2/Data/C4.lean": "f7dc1ff711dec7030cf4f0f2c532273ef16b1400",
  "lean/Brent/Paper2/Data/C5.lean": "121637a1eb4844985a694d4f3056ac1d56c8816e",
  "lean/Brent/Paper2/Data/Gamma47B.lean": "bc1acf4ea9a80fe9823483cc7b4611d685d96e68",
  "verification/gamma-equivalence.json": "5ca0192e18c2080ff99a09afe4d6295cbb02c5c5"
};
function replay(tables,cert){
 const ck=(b,m)=>{if(!b)throw Error(m)},names=["AT47","KM47","C3","C4","C5","Gamma47B"];
 const mat=x=>x.reduce((a,b,i)=>a|(b<<i),0),trans=x=>{let y=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)y|=((x>>(4*i+j))&1)<<(4*j+i);return y};
 function mm(a,b){let out=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++){let x=0;for(let k=0;k<4;k++)x^=(a>>(4*i+k)&1)*(b>>(4*k+j)&1);out|=x<<(4*i+j)}return out}
 function rank(a){let p=new Map();for(let v of a){while(v){let k=v&-v;if(p.has(k))v^=p.get(k);else{p.set(k,v);break}}}return p.size}
 const I=0x8421,matrank=a=>rank(Array.from({length:4},(_,i)=>(a>>(4*i))&15));
 const comm={"AT47":[[2,15,12],[2,3,4,14],[2,15,6]],"KM47":[[2,10,8],[18,6,1],[2,10,4]],"C3":[[2,11,1],[2,1,3],[2,8,1]],"C4":[[4,1,9],[4,6,1],[4,1,2]],"C5":[[11,47],[11,47],[11,6,3]]},expected=[[3,7,0],[2,8,2],[2,6,5],[1,9,0],[1,9,6]];
 const T={};for(const n of names){let s=tables[n].match(/def \w+Table : Array Int := #\[([\s\S]*?)\]/);ck(s,"missing literal");let a=s[1].split(",").map(x=>x.trim()).filter(Boolean).map(Number);ck(a.length===2256&&a.every(x=>x===0||x===1),"table shape");T[n]=Array.from({length:47},(_,i)=>Array.from({length:3},(_,m)=>{let x=mat(a.slice(i*48+m*16,i*48+m*16+16));ck(x!==0,"zero factor");return m===2?trans(x):x}))}
 let results=[];for(let i=0;i<5;i++){let n=names[i],t=T[n],freq={};for(const term of t){let s=term.map(matrank).sort((a,b)=>a-b).join(",");freq[s]=(freq[s]||0)+1}let signature=["1,1,1","1,1,3","1,2,2"].map(s=>freq[s]||0);ck(JSON.stringify(signature)===JSON.stringify(expected[i]),"fingerprint");
 const ranks=comm[n].map((ids,m)=>{let loops=ids.map(s=>mm(mm(t[s-1][m],t[s-1][(m+1)%3]),t[s-1][(m+2)%3]));let rows=loops.flatMap(L=>Array.from({length:16},(_,q)=>mat(Array.from({length:16},(_,e)=>((mm(1<<e,L)^mm(L,1<<e))>>q)&1))));let r=rank(rows);ck(r===15,"commutant rank");ck(rows.every(v=>rank([v])===0||((v&I).toString(2).split("1").length-1)%2===0),"identity not in commutant");return r});results.push({name:n,rank_triple_signature:signature,full_rank_fingerprint:freq,commutant_terms:comm[n],commutant_ranks:ranks})}
 ck(cert.source==="Gamma47-B"&&cert.target==="C5"&&JSON.stringify(cert.mode_order)==="[2,0,1]"&&cert.transpose_all===false,"equivalence metadata");
 const G=cert.vertex_matrices.map(a=>mat(a.flat()));ck(G.every(g=>matrank(g)===4),"singular gauge");
 const inv=G.map(g=>{let found=[];for(let z=1;z<65536;z++)if(mm(g,z)===I){ck(mm(z,g)===I,"left inverse");found.push(z)}ck(found.length===1,"inverse");return found[0]});
 const moved=T.Gamma47B.map(t=>cert.mode_order.map((mode,m)=>mm(mm(G[m],t[mode]),inv[(m+1)%3])));
 const target=new Map;for(let i=0;i<47;i++){let key=T.C5[i].join(",");ck(!target.has(key),"duplicate triple");target.set(key,i)}
 const perm=moved.map(t=>target.get(t.join(",")));ck(perm.every(x=>x!==undefined)&&new Set(perm).size===47,"not equivalent");ck(JSON.stringify(perm)===JSON.stringify(cert.term_permutation),"original permutation mismatch");
 let count=0;for(let s=0;s<47;s++)for(let m=0;m<3;m++){ck(mm(G[m],T.Gamma47B[s][cert.mode_order[m]])===mm(T.C5[perm[s]][m],G[(m+1)%3]),"cross product");count++}
 return {representatives:results,commutant_rank_tests:15,gamma_permutation:perm,gamma_vertex_inverses:inv,gamma_matrix_equalities:count,gamma_scalar_equalities:16*count,original_permutation_regenerated_exactly:true,lean_kernel_receipt:false}
}
const root=process.argv[2]||'.';function load(p){const b=fs.readFileSync(path.join(root,p));if(crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==pins[p])throw Error('blob pin '+p);return b.toString()}
console.log(JSON.stringify(replay(Object.fromEntries(['AT47','KM47','C3','C4','C5','Gamma47B'].map(n=>[n,load('lean/Brent/Paper2/Data/'+n+'.lean')])),JSON.parse(load('verification/gamma-equivalence.json'))),null,2));
