#!/usr/bin/env node
// Independent integer modular arithmetic on the stored Lean witness tables.
// Does not independently regenerate the symbolic source or establish kernel acceptance.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const dir = path.join(root, 'Brent/Paper2/Residual');
const prime = 3943;
const mod = x => ((x % prime) + prime) % prime;
const requireThat = (b, m) => { if (!b) throw Error(m); };
function read(name) {
  const bytes = fs.readFileSync(path.join(dir,name));
  return {text:bytes.toString('utf8'),sha256:crypto.createHash('sha256').update(bytes).digest('hex')};
}
function parseRows(s,prefix,n) {
  const rows = [];
  for (let i=0;i<n;i++) {
    const m = s.match(new RegExp('(?:private )?def '+prefix+i+' : Array Nat := #\\[([^\\]]+)\\]'));
    requireThat(m, 'missing '+prefix+i);
    rows.push(m[1].split(',').map(x=>Number(x.trim())));
  }
  return rows;
}
function parsePacked(s,name,n) {
  const m = s.match(new RegExp('def '+name+' : Array Nat := #\\[([^\\]]+)\\]'));
  requireThat(m,'missing packed array '+name);
  return m[1].split(',').map(x=>x.trim()).filter(Boolean).map(x=>{
    const z=BigInt(x);
    requireThat(z>=0n && z < (1n << BigInt(12*n)), 'noncanonical packed row');
    return Array.from({length:n},(_,j)=>Number((z>>BigInt(12*j))&4095n));
  });
}
function check(A,B,n) {
  requireThat(A.length===n && B.length===n &&
    A.every(r=>r.length===n) && B.every(r=>r.length===n),'shape mismatch');
  requireThat([...A,...B].every(r=>r.every(x=>Number.isInteger(x)&&x>=0&&x<prime)),
    'invalid residue');
}
function inverse(a) {
  let b=1,n=prime-2;
  while(n>0) {
    if(n%2)b=mod(b*a);
    a=mod(a*a);
    n=Math.floor(n/2);
  }
  return b;
}
function det(A) {
  const a=A.map(r=>r.slice());
  let d=1,n=a.length;
  for(let j=0;j<n;j++) {
    let k=j;
    while(k<n&&!a[k][j])k++;
    if(k===n)return 0;
    if(k!==j){[a[k],a[j]]=[a[j],a[k]];d=mod(-d);}
    const v=a[j][j],w=inverse(v);
    requireThat(mod(v*w)===1,'pivot inverse failure');
    d=mod(d*v);
    for(let i=j+1;i<n;i++){
      if(!a[i][j])continue;
      const s=mod(a[i][j]*w);
      for(let l=j;l<n;l++)a[i][l]=mod(a[i][l]-s*a[j][l]);
    }
  }
  return d;
}
function leftInverse(A,B) {
  // Each sum is <= 172*3942^2 < 2^53; JS integers are exact in this range.
  const n=A.length;
  requireThat(n*(prime-1)**2 < Number.MAX_SAFE_INTEGER,'integer bound');
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    let t=0;
    for(let k=0;k<n;k++)t+=B[i][k]*A[k][j];
    requireThat(mod(t)===(i===j?1:0),'left-inverse mismatch '+i+','+j);
  }
}
function summarize(A,B,n,expected,sha256) {
  check(A,B,n);
  const d=det(A);
  requireThat(d===expected,'determinant mismatch');
  const transpose=Array.from({length:n},(_,i)=>A.map(row=>row[i]));
  const trans=det(transpose);
  requireThat(trans===expected,'transpose mismatch');
  const bad=A.map(r=>r.slice());bad[n-1]=bad[0].slice();
  const negative=det(bad);
  requireThat(negative===0,'duplicate-row control failed');
  leftInverse(A,B);
  return {sha256,order:n,det_mod_3943:d,transpose_det:trans,
    duplicate_row_det:negative,left_inverse_product:true};
}
for(let i=2;i*i<=prime;i++)requireThat(prime%i!==0,'modulus is not prime');
const r=read('ActualAnchorRank84Witness.lean');
const p=read('ActualAnchorPhysicalMinorPackedRows.lean');
const residual=summarize(parseRows(r.text,'residualRowsRow',84),
  parseRows(r.text,'residualLeftRowsRow',84),84,1785,r.sha256);
const physical=summarize(parsePacked(p.text,'minorRows',172),
  parsePacked(p.text,'inverseRows',172),172,2776,p.sha256);
console.log(JSON.stringify({scope:'stored Lean witnesses only',prime,residual,physical},null,2));
