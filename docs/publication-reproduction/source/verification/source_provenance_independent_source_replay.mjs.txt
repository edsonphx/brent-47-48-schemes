#!/usr/bin/env node
// Independent exact replay of the stored transport and recovered /47/ tables.
// No Lean invocation, original external archive authentication or CI.
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),"..");
const paths=[
  "lean/Brent/Paper2/Archive/Transport/Packed0.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed1.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed2.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed3.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed4.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed5.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed6.lean",
  "lean/Brent/Paper2/Archive/Transport/Packed7.lean",
  "lean/Brent/Paper2/Archive/Transport/TransportLineData.lean",
  "lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_0.lean",
  "lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_1.lean",
  "lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_2.lean",
  "lean/Brent/Paper2/SourceProvenance/Kauers/Directory47_3.lean",
  "verification/symmetry-classification-tomar-appendix-transcription.json"
];
function check(b,m){if(!b)throw Error(m)}
function replay(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 let code=s.slice(0,8).map((x,i)=>x.match(new RegExp(`def packed${i} : String := "([A-Za-z0-9+/=]+)"`))[1]).join("");
 check(/^[A-Za-z0-9+/]+={0,2}$/.test(code),"base64");
 let a=[],n=0,b=0;for(let c of code){if(c==="=")break;n=(n<<6)|alphabet.indexOf(c);b+=6;if(b>=8){b-=8;a.push((n>>b)&255);n&=(1<<b)-1}}check(a.length===12263&&n===0,"compressed size");
 let raw=[];for(let i=0;i<a.length;){let t=a[i++];if(t<128){check(i+t<=a.length,"literal");raw.push(...a.slice(i,i+t));i+=t}else{check(i+2<=a.length,"distance bytes");let d=256*a[i++]+a[i++];check(d>0&&d<=raw.length,"distance");for(let j=0;j<t-124;j++)raw.push(raw[raw.length-d])}check(raw.length<=32892,"output overflow")}
 let lines=String.fromCharCode(...raw).split("\n"),fields=[...s[8].matchAll(/def field(\d{3}) : Field 10 :=\s*⟨\[([0-9,\s]*)\], by decide \+kernel⟩/g)];
 check(raw.length===32892&&lines.length===981&&fields.length===981,"shape");for(let i=0;i<981;i++){let x=fields[i][2].trim()?fields[i][2].split(",").map(Number):[];check(x.every(v=>Number.isInteger(v)&&v>=0&&v<=255)&&+fields[i][1]===i&&String.fromCharCode(...x)===lines[i],"field "+i)}
 let digits="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz-_";function num(s){let n=0n;for(let c of s){let v=digits.indexOf(c);check(v>=0,"digit");n=n*64n+BigInt(v)}return n}
 let terms=0;for(let i=0;i<266;i++)for(let x of lines[i].split(".").filter(Boolean)){check(x.length>=4&&num(x.slice(0,3))<8n**6n,"monomial");num(x.slice(3));terms++}check(terms===4756,"monomials");
 function frac(s){let a=s.split(".");check(a.length===4&&num(a[1])>0n,"fraction");num(a[0]);function ids(s){check(s.length%2===0,"width");let a=[];for(let i=0;i<s.length;i+=2){let v=Number(num(s.slice(i,i+2)));check(v<266,"id");a.push(v)}return a}return [ids(a[2]),ids(a[3])]}
 function clear(s,x){check(!s[1].length,"scale");let a=[...s[0],...x[0]];for(let v of x[1]){let j=a.indexOf(v);check(j>=0,"denominator");a.splice(j,1)}}
 check([266,779,978].every(i=>lines[i]===""),"separators");let sc=frac(lines[979]),cl=frac(lines[980]);for(let i=267;i<779;i++)clear(sc,frac(lines[i]));for(let i=780;i<978;i++)clear(cl,frac(lines[i]));
 let p=JSON.parse(s[13]),rep={};check(p.rows.length===47&&p.rows.every((r,i)=>r.term===i&&r.masks.length===15),"representatives");p.table_columns.forEach((n,i)=>rep[n.toLowerCase()]=p.rows.map(r=>r.masks.slice(3*i,3*i+3)));
 function trans(a){let c=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)c|=((a>>(4*i+j))&1)<<(4*j+i);return c}
 function mul(a,b){let c=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++){let v=0;for(let k=0;k<4;k++)v^=((a>>(4*i+k))&1)*((b>>(4*k+j))&1);c|=v<<(4*i+j)}return c}
 let rows=[],parse=s=>s.split(",").map(Number);
 for(let i=9;i<13;i++)for(let m of s[i].matchAll(/namespace K(\d+)\n([\s\S]*?)\nend K\1/g)){let x=m[2];function val(r){let a=x.match(r);check(a,"missing "+r);return a[1]}let a=parse(val(/def rows : Array Nat := #\[([^\]]+)\]/)),g=parse(val(/def G .*?!\[([^\]]+)\]/)),gi=parse(val(/def Gi .*?!\[([^\]]+)\]/)),perm=parse(val(/def perm .*?#\[([^\]]+)\]/)),code=+val(/def code : Fin 6 := (\d+)/),r=val(/def representative : BinaryPoint := \.(\w+)/),filename=val(/def filename : String := "([^"]+)"/),sha=val(/def sourceSHA256 : String := "([^"]+)"/);
 let mask=x=>Number.isInteger(x)&&x>0&&x<65536;check(a.length===141&&a.every(mask)&&g.length===3&&g.every(mask)&&gi.length===3&&gi.every(mask),"masks");check(perm.length===47&&new Set(perm).size===47&&perm.every(x=>Number.isInteger(x)&&x>=0&&x<47),"perm");check(code>=0&&code<6&&rep[r]&&/^[A-Za-z0-9_./-]+$/.test(filename)&&filename.split("/").every(c=>c!==""&&c!==".."&&c!==".")&&/^[0-9a-f]{64}$/.test(sha),"metadata");
 for(let j=0;j<3;j++)check(mul(g[j],gi[j])===0x8421&&mul(gi[j],g[j])===0x8421,"inverse");for(let t=0;t<47;t++){let q=a.slice(3*t,3*t+3);if(code>=3)q=q.reverse().map(trans);let k=code%3;q=q.slice(k).concat(q.slice(0,k));for(let j=0;j<3;j++)check(mul(g[j],q[j])===mul(rep[r][perm[t]][j],g[(j+1)%3]),"cross "+m[1]+" "+t+" "+j)}rows.push({index:+m[1],filename,sha,representative:r,masks:a})}
 check(rows.length===19&&rows.every((r,i)=>r.index===i)&&new Set(rows.map(r=>r.filename)).size===19,"census");let classes=rows.reduce((s,r)=>(s[r.representative]=(s[r.representative]??0)+1,s),{});check(classes.at47===5&&classes.km47===13&&classes.c3===1,"class counts");
 return {rows,summary:{transport:{compressed_bytes:12263,decoded_bytes:32892,exact_lines:981,polynomials:266,monomials:4756,tensor_fractions:512,vector_fractions:198,clearing_checks:710},directory47:{recovered_tables:19,matrix_cross_identities:2679,two_sided_inverse_checks:114,permutations:19,classes},external_original_directory47_authenticated:false,external_x47_coverage:false,external_transport_archive_binding:false,lean_kernel_receipt:false}};
}
const result=replay(paths.map(p=>fs.readFileSync(path.join(root,p),"utf8")));
console.log(JSON.stringify(result.summary,null,2));
