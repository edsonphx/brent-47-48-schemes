// Generate independently replayable SYMMETRY_CLASSIFICATION catalogue gauge and orbit
// witnesses. The emitted Lean checks are on the original packed table.
export default function generate(name, source, target, gauge, scale, packedName, bindingName) {
  const mod=x=>((x%3)+3)%3, bit=Array.from({length:2304},(_,i)=>1n<<BigInt(i));
  function require(x,m){if(!x)throw Error(name+": "+m)}
  function matrix(raw,s,m,c){let x=raw.slice(48*s+16*m,48*s+16*m+16);return x.map((_,i)=>mod((m===2?x[4*(i%4)+(i>>2)]:x[i])*(m===2?mod(c):1)))}
  function mul(a,b){return Array.from({length:16},(_,i)=>mod(Array.from({length:4},(_,k)=>a[4*(i>>2)+k]*b[4*k+i%4]).reduce((x,y)=>x+y,0)))}
  function inverse(M){let a=Array.from({length:4},(_,i)=>Array.from({length:8},(_,j)=>j<4?mod(M[4*i+j]):Number(i===j-4)));for(let i=0;i<4;i++){let k=a.findIndex((x,j)=>j>=i&&x[i]!==0);require(k>=0,"singular matrix mod3");[a[k],a[i]]=[a[i],a[k]];let v=a[i][i];a[i]=a[i].map(x=>mod(x*v));for(let j=0;j<4;j++)if(j!==i){let u=a[j][i];a[j]=a[j].map((x,k)=>mod(x-u*a[i][k]));}}return a.flatMap(x=>x.slice(4))}
  let G=gauge.vertex_matrices.map(m=>m.flat().map(mod)),Gi=G.map(inverse),r=gauge.order[0],perm=gauge.term_permutation;
  const one=Array.from({length:16},(_,i)=>Number(i%5===0));
  require(G.every((x,m)=>JSON.stringify(mul(x,Gi[m]))===JSON.stringify(one)&&JSON.stringify(mul(Gi[m],x))===JSON.stringify(one)),"inverse");
  require(new Set(perm).size===48&&perm.every(x=>x>=0&&x<48),"permutation");
  let l=gauge.scalars.map(row=>row.map((v,m)=>{let [a,b="1"]=String(v).split("/");require(mod(Number(b))!==0,"denominator");return mod(Number(a)*mod(Number(b))*((m+r)%3===2?16:1)*(m===2?mod(scale):1))}));
  for(let s=0;s<48;s++){
    require(mod(l[s][0]*l[s][1]*l[s][2])===1,"product one");
    for(let m=0;m<3;m++){
      let a=matrix(source,s,(m+r)%3,16),b=matrix(target,perm[s],m,scale);
      require(mul(G[m],a).every((x,i)=>mod(l[s][m]*x)===mul(b,G[(m+1)%3])[i]),"gauge entry "+s+" "+m);
    }
  }
  function orbit(raw){const f=(s,m,k)=>raw[48*s+16*m+k],rows=[];
    for(let g=0;g<3;g++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){
      const z=new Int32Array(2304);
      for(let s=0;s<48;s++)for(let k=0;k<4;k++){
        if(g===0){z[48*s+j*4+k]=f(s,0,i*4+k);z[48*s+32+i*4+k]=-f(s,2,j*4+k)}
        if(g===1){z[48*s+k*4+i]=-f(s,0,k*4+j);z[48*s+16+j*4+k]=f(s,1,i*4+k)}
        if(g===2){z[48*s+16+k*4+i]=-f(s,1,k*4+j);z[48*s+32+k*4+j]=f(s,2,k*4+i)}
      }rows.push(z)
    }
    for(let s=0;s<48;s++)for(let m=0;m<2;m++){const z=new Int32Array(2304);for(let k=0;k<16;k++){z[48*s+16*m+k]=f(s,m,k);z[48*s+32+k]=-f(s,2,k)}rows.push(z)}
    return rows
  }
  function pack(v){let a=0n,b=0n;for(let i=0;i<v.length;i++){let x=mod(v[i]);if(x===1)a|=bit[i];if(x===2)b|=bit[i]}return[a,b]}
  function val(row,z){return row[0]&z?1:row[1]&z?2:0}
  function sub(a,b,c){let [x,y]=a,[u,v]=b;if(c===1)[u,v]=[v,u];const s=x|y,t=u|v;return[(x&~t)|(~s&u)|(y&v),(y&~t)|(~s&v)|(x&u)]}
  function build(rows){let piv=new Map(),reduced=[],ops=[];for(let i=0;i<rows.length;i++){let v=rows[i],ts=[];while(v[0]|v[1]){let p=(v[0]|v[1]).toString(2).length-1,z=bit[p];if(!piv.has(p)){piv.set(p,i);break}let k=piv.get(p),w=reduced[k],c=val(v,z)*val(w,z)%3;v=sub(v,w,c);ts.push([k,c])}reduced.push(v);ops.push(ts)}
    return {piv,reduced,ops}
  }
  const all=orbit(target).map(pack),first=build(all),dir=[...first.piv.values()].sort((a,b)=>a-b);
  require(dir.length===141,"orbit rank");let t=build(dir.map(i=>all[i]));require(t.piv.size===141,"selected orbit rank");
  const ordered=[...t.piv.entries()].sort((a,b)=>b[0]-a[0]),select=ordered.map(x=>x[1]),pivot=ordered.map(x=>x[0]),cover=Array(141).fill("none");select.forEach((i,j)=>cover[i]="some "+j);
  function encode(ops){let a=0n;for(let i=ops.length-1;i>=0;i--){let [k,c]=ops[i];a=(a<<14n)|BigInt(k+4096*c)}return "("+ops.length+", "+a+")"}
  const ns="Brent.Paper2.SymmetryClassification.Rank.CatalogueCert."+name,orig="Brent.Paper2.Early.Catalogue18."+name,dirpath="lean/Brent/Paper2/SymmetryClassification/Rank/CatalogueCert/"+name;
  const vec=a=>"!["+a.join(", ")+"]",arr=a=>" #["+a.join(", ")+"]";
  const mat=a=>"!!["+Array.from({length:4},(_,i)=>a.slice(4*i,4*i+4).join(", ")).join("; ")+"]";
  let data=[
    "import Brent.Paper2.SymmetryClassification.Rank.CatalogueBase",
    "import "+orig,"",
    "namespace "+ns,
    "open Brent.PackedRank Brent.Paper2.RankWitness Brent.Paper2.Orbit Brent.Paper2.BinaryScheme",
    "set_option maxRecDepth 1000000","set_option maxHeartbeats 0","set_option Elab.async false","",
    "def point : PInt := packedPoint8 "+orig+"."+packedName,
    "theorem point_binding : point = ofTable "+orig+".table := by",
    "  rw [point,packedPoint8_binding,← "+orig+"."+bindingName+"]","",
    "def G : Fin 3 → FieldAction.Mat (ZMod 3) := "+vec(G.map(mat)),
    "def Gi : Fin 3 → FieldAction.Mat (ZMod 3) := "+vec(Gi.map(mat)),
    "def lambda : Term48 → Fin 3 → ZMod 3 := ![","  "+l.map(vec).join(",\n  "),"]",
    "def perm : Term48 → Term48 := "+vec(perm),
    "theorem perm_binding : perm = "+orig+".perm := by rfl",
    "def dir : Fin 141 → Generator 48 := "+vec(dir),"",
    "def reduced : Array Row := #[","  "+t.reduced.map(x=>"⟨"+x[0]+", "+x[1]+"⟩").join(",\n  "),"]","",
    "def operations : Array (Nat × Nat) := #[","  "+t.ops.map(encode).join(",\n  "),"]","",
    "def selected : Array (Fin 141) :="+arr(select),
    "def pivots : Array (Fin 2304) :="+arr(pivot),
    "def coverage : Array (Option (Fin 141)) :="+arr(cover),
    "def trace : Trace 141 2304 141 where",
    "  reduced i := reduced.getD i.val zero",
    "  operations i := let v := operations.getD i.val (0,0); decodeOps v.1 v.2",
    "  select i := selected.getD i.val 0",
    "  pivot i := pivots.getD i.val 0",
    "  cover i := coverage.getD i.val none","",
    "end "+ns,""
  ].join("\n");
  let proof=["import "+ns+".Data","","namespace "+ns,
    "open Brent.PackedRank Brent.Paper2.RankWitness Brent.Paper2.Orbit Brent.Paper2.BinaryScheme",
    "set_option maxRecDepth 1000000","set_option maxHeartbeats 0","set_option Elab.async false","",
    "def src3 := normalPoint (ZMod 3) dps8 16","def dst3 := normalPoint (ZMod 3) point "+scale,"",
    "private theorem left_entries : ∀ (m : Fin 3) (i j : Vertex),",
    "    (Gi m * G m) i j = (1 : FieldAction.Mat (ZMod 3)) i j := by decide +kernel",
    "private theorem right_entries : ∀ (m : Fin 3) (i j : Vertex),",
    "    (G m * Gi m) i j = (1 : FieldAction.Mat (ZMod 3)) i j := by decide +kernel",
    "private theorem product_one : ∀ s, lambda s 0 * lambda s 1 * lambda s 2 = 1 := by decide +kernel","",
    "private def gaugeCheck (s : Term48) : Bool :=",
    "  decide (∀ (m : Fin 3) (i j : Vertex),",
    "    (lambda s m • (G m * FieldAction.cyc src3 s (m+"+r+"))) i j =",
    "      (FieldAction.cyc dst3 (perm s) m * G (m+1)) i j)",""];
  function blocks(kind,count,expr){
    let n=Math.ceil(count/8);
    for(let i=0;i<n;i++)proof.push("private theorem "+kind+"_"+i+" : ∀ j : Fin 8,",
      "    "+expr("(Fin.ofNat "+count+" ("+8*i+"+j.val))")+" = true := by decide +kernel","");
    proof.push("theorem "+kind+" : ∀ i : Fin "+count+", "+expr("i")+" = true := by",
      "  apply all_of_blocks8 _ "+n+" (by decide)","  intro b","  fin_cases b",
      ...Array.from({length:n},(_,i)=>"  · exact "+kind+"_"+i),"")
  }
  blocks("gauges",48,i=>"gaugeCheck "+i);
  proof.push("theorem ternary_equivalence : FieldAction.GaugeEquivalent src3 dst3 := by",
    "  apply FieldAction.equivalent_of_entries src3 dst3 "+r+" G Gi",
    "    (fun m => Matrix.ext (right_entries m)) (fun m => Matrix.ext (left_entries m))",
    "    lambda perm (by rw [perm_binding]; exact "+orig+".perm_injective) product_one",
    "  intro s m",
    "  apply Matrix.ext",
    "  exact of_decide_eq_true (gauges s) m","")
  blocks("steps",141,i=>"checkStep 3 (orbitOriginal point dir) trace "+i);
  blocks("pivot_checks",141,i=>"checkPivot 3 trace "+i);
  blocks("cover_checks",141,i=>"checkCover trace "+i);
  blocks("order_checks",140,i=>"checkOrder trace "+i);
  proof.push("theorem orbit_integral_mod3 :",
    "    ((orbitRows point dir).map (Int.castRingHom (ZMod 3))).rank = 141 :=",
    "  orbit_mod3_of_trace point dir trace steps pivot_checks cover_checks order_checks","",
    "theorem jac_rank_rat : FieldAction.jacRank (normalPoint Rat (ofTable "+orig+".table) "+scale+") = 2153 :=",
    "  rational_catalogue_rank _ "+scale+" "+r+" "+orig+".equivalent","",
    "theorem jac_rank_mod3 : FieldAction.jacRank (normalPoint (ZMod 3) (ofTable "+orig+".table) "+scale+") = 2153 := by",
    "  have h := ternary_catalogue_rank point "+scale+" ternary_equivalence",
    "  rwa [point_binding] at h","",
    "theorem orbit_rank_rat : Module.finrank Rat (LinearMap.range (orbitDifferential",
    "    (normalPoint Rat (ofTable "+orig+".table) "+scale+"))) = 141 := by",
    "  have h := orbitRank_of_rows point ("+scale+" : Rat) (by norm_num) dir",
    "    (orbit_rows_rat point dir orbit_integral_mod3)",
    "  rwa [point_binding] at h","",
    "theorem orbit_rank_mod3 : Module.finrank (ZMod 3) (LinearMap.range (orbitDifferential",
    "    (normalPoint (ZMod 3) (ofTable "+orig+".table) "+scale+"))) = 141 := by",
    "  have h := orbitRank_of_rows point ("+scale+" : ZMod 3) (by decide) dir orbit_integral_mod3",
    "  rwa [point_binding] at h","",
    "end "+ns,"");
  return {files:{[dirpath+"/Data.lean"]:data,[dirpath+"/Checks.lean"]:proof.join("\n")},
    receipt:{name,scale,rotation:r,mod3_gauge_scalar_equalities:2304,orbit_rank_mod3:141,orbit_operations:t.ops.reduce((x,y)=>x+y.length,0),selected_generators:dir}};
}
