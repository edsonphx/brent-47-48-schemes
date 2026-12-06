// Deterministic source generator for the SYMMETRY_CLASSIFICATION packed rank certificates.
// Inputs are the exact original stored 48*3*16 integer coefficients, and
// the saturated kernel witness record. No generated claim is trusted:
// the emitted Lean modules replay each source row, step, pivot and cover.
export default function generateSymmetryClassificationRank(name, raw, rec) {
  const scales = {LwhOne:512,AgarwalTwo:128,AgarwalReplacement:1024};
  const scale = scales[name];
  if (!scale || raw.length !== 2304 || rec.vectors.length !== 10) throw Error("input shape");
  const mod=x=>((x%3)+3)%3, bits=Array.from({length:4096},(_,i)=>1n<<BigInt(i));
  function assert(x,m){if(!x)throw Error(m)}
  function pack(v){let a=0n,b=0n;for(let i=0;i<v.length;i++){let x=mod(Number(v[i]));if(x===1)a|=bits[i];if(x===2)b|=bits[i]}return[a,b]}
  function val(row,z){return row[0]&z?1:row[1]&z?2:0}
  function sub(a,b,c){let [x,y]=a,[u,v]=b;if(c===1)[u,v]=[v,u];const s=x|y,t=u|v;return[(x&~t)|(~s&u)|(y&v),(y&~t)|(~s&v)|(x&u)]}
  function jac(){const cols=[],f=(s,m,k)=>raw[s*48+m*16+k];for(let s=0;s<48;s++)for(let m=0;m<3;m++)for(let k=0;k<16;k++){let a=0n,b=0n;for(let i=0;i<16;i++)for(let j=0;j<16;j++){let idx=m===0?k*256+i*16+j:m===1?i*256+k*16+j:i*256+j*16+k,z=mod(f(s,(m+1)%3,m===1?j:i)*f(s,(m+2)%3,m===1?i:j));if(z===1)a|=bits[idx];if(z===2)b|=bits[idx]}cols.push([a,b])}return cols}
  function orbit(){const f=(s,m,k)=>raw[48*s+16*m+k],rows=[];for(let g=0;g<3;g++)for(let i=0;i<4;i++)for(let j=0;j<4;j++){const z=new Int32Array(2304);for(let s=0;s<48;s++)for(let k=0;k<4;k++){if(g===0){z[s*48+j*4+k]=f(s,0,i*4+k);z[s*48+32+i*4+k]=-f(s,2,j*4+k)}if(g===1){z[s*48+k*4+i]=-f(s,0,k*4+j);z[s*48+16+j*4+k]=f(s,1,i*4+k)}if(g===2){z[s*48+16+k*4+i]=-f(s,1,k*4+j);z[s*48+32+k*4+j]=f(s,2,k*4+i)}}rows.push(z)}for(let s=0;s<48;s++)for(let leg=0;leg<2;leg++){const z=new Int32Array(2304);for(let k=0;k<16;k++){z[s*48+leg*16+k]=f(s,leg,k);z[s*48+32+k]=-f(s,2,k)}rows.push(z)}return rows}
  function build(source,expected){let owners=new Map(),rows=[],ops=[],total=0;for(let i=0;i<source.length;i++){let v=source[i],ts=[];while(v[0]|v[1]){let j=(v[0]|v[1]).toString(2).length-1,z=bits[j];if(!owners.has(j)){owners.set(j,i);break}let a=owners.get(j),u=rows[a],c=val(v,z)*val(u,z)%3;assert(c===1||c===2,"scale");v=sub(v,u,c);ts.push([a,c])}rows.push(v);ops.push(ts);total+=ts.length}assert(owners.size===expected,"rank "+owners.size);let pairs=[...owners.entries()].sort((a,b)=>b[0]-a[0]),cover=Array(source.length).fill("none");pairs.forEach(([p,i],k)=>cover[i]="some "+k);return{rows,ops,pivot:pairs.map(x=>x[0]),select:pairs.map(x=>x[1]),cover,total}}
  function chunks(a,n){let result=[];for(let i=0;i<a.length;i+=n)result.push(a.slice(i,i+n));return result}
  function encodeOps(ops){let c=0n;for(let i=ops.length-1;i>=0;i--){let [a,v]=ops[i];c=(c<<14n)|BigInt(a+4096*v)}return "("+ops.length+", "+c+")"}
  const arr=xs=>" #["+xs.join(", ")+"]",module="Brent.Paper2.SymmetryClassification.Rank."+name,dir="lean/Brent/Paper2/SymmetryClassification/Rank/"+name;
  const or=orbit(),j=build(jac(),2153),k=build(rec.orbit_generators.map(i=>pack(or[i])).concat(rec.vectors.map(v=>pack(v))),151);
  const dataFiles={},smallFiles={};
  const size=256;
  for(const [tag,data,n,w,rnk,orig] of [["Jac",j,2304,4096,2153,"jacOriginal"],["Ker",k,151,2304,151,"kerOriginal"]]){
    const bs=chunks(data.rows,size),os=chunks(data.ops,size);
    const ns=module+"."+tag+"Cert";
    bs.forEach((block,i)=>{
      const bns=module+"."+tag+"Data.B"+i;
      dataFiles[dir+"/"+tag+"Data/B"+i+".lean"]=[
        "import Brent.Paper2.Rank.WitnessData","","namespace "+bns,
        "open Brent.PackedRank","set_option maxRecDepth 1000000","set_option maxHeartbeats 0","",
        "def rows : Array Row := #[","  "+block.map(v=>"⟨"+v[0]+", "+v[1]+"⟩").join(",\n  "),"]","",
        "def ops : Array (Nat × Nat) := #[","  "+os[i].map(encodeOps).join(",\n  "),"]","","end "+bns,""
      ].join("\n");
    });
    smallFiles[dir+"/"+tag+"Trace.lean"]=[
      "import "+module+".Data",...bs.map((_,i)=>"import "+module+"."+tag+"Data.B"+i),
      "","namespace "+ns,"open Brent.PackedRank Brent.Paper2.RankWitness",
      "set_option maxRecDepth 1000000","set_option maxHeartbeats 0","",
      "def rowsAt (i : Nat) : Row :=","  let a := match i/"+size+" with",
      ...bs.map((_,i)=>"    | "+i+" => "+module+"."+tag+"Data.B"+i+".rows"),
      "    | _ => #[]","  a.getD (i%"+size+") zero","",
      "def opsAt (i : Nat) : Nat × Nat :=","  let a := match i/"+size+" with",
      ...bs.map((_,i)=>"    | "+i+" => "+module+"."+tag+"Data.B"+i+".ops"),
      "    | _ => #[]","  a.getD (i%"+size+") (0,0)","",
      "def selected : Array (Fin "+n+") :="+arr(data.select),
      "def pivots : Array (Fin "+w+") :="+arr(data.pivot),
      "def coverage : Array (Option (Fin "+rnk+")) :="+arr(data.cover),"",
      "def trace : Trace "+n+" "+w+" "+rnk+" where",
      "  reduced i := rowsAt i.val",
      "  operations i := let v := opsAt i.val; decodeOps v.1 v.2",
      "  select i := selected.getD i.val 0","  pivot i := pivots.getD i.val 0","  cover i := coverage.getD i.val none","","end "+ns,""
    ].join("\n");
    const blockCount=Math.ceil(n/64);
    for(let b=0;b<blockCount;b+=4){
      let lines=["import "+module+"."+tag+"Trace","import Brent.Paper2.Rank.CheckBlocks","","namespace "+ns,"open Brent.PackedRank","set_option Elab.async false","set_option maxRecDepth 1000000","set_option maxHeartbeats 0"];
      for(let c=b;c<Math.min(b+4,blockCount);c++){
        for(let z=0;z<8;z++)lines.push("","private theorem step_"+c+"_"+z+" : ∀ j : Fin 8,","    checkStep 3 "+module+"."+orig+" trace (Fin.ofNat "+n+" ("+(c*64+z*8)+"+j.val)) = true := by decide +kernel");
        lines.push("","theorem step_block_"+c+" : ∀ j : Fin 64,","    checkStep 3 "+module+"."+orig+" trace (Fin.ofNat "+n+" ("+(c*64)+"+j.val)) = true := by","  apply RankWitness.all_of_blocks8 _ 8 (by decide)","  intro k","  fin_cases k");
        for(let z=0;z<8;z++)lines.push("  · intro j","    have hj : (Fin.ofNat 64 ("+(z*8)+"+j.val)).val = "+(z*8)+"+j.val := by","      change ("+(z*8)+"+j.val)%64 = "+(z*8)+"+j.val","      exact Nat.mod_eq_of_lt (by omega)","    rw [hj]","    simpa only [← Nat.add_assoc] using step_"+c+"_"+z+" j");
      }
      smallFiles[dir+"/"+tag+"Steps/B"+b+".lean"]=lines.concat(["","end "+ns,""]).join("\n");
    }
    function checks(kind,count,expr){
      let num=Math.ceil(count/64),lines=[];
      for(let i=0;i<num;i++)lines.push("","private theorem "+kind+"_"+i+" : ∀ j : Fin 64,","    "+expr("(Fin.ofNat "+count+" ("+(64*i)+"+j.val))")+" = true := by decide +kernel");
      lines.push("","theorem "+kind+" : ∀ i : Fin "+count+", "+expr("i")+" = true := by","  apply RankWitness.all_of_blocks _ "+num+" (by decide)","  intro b","  fin_cases b",...Array.from({length:num},(_,i)=>"  · exact "+kind+"_"+i));
      return lines.join("\n")
    }
    smallFiles[dir+"/"+tag+"Checks.lean"]=[
      ...Array.from({length:Math.ceil(blockCount/4)},(_,i)=>"import "+module+"."+tag+"Steps.B"+4*i),
      "","namespace "+ns,"open Brent.PackedRank","set_option Elab.async false","set_option maxRecDepth 1000000","set_option maxHeartbeats 0","",
      "theorem steps : ∀ i : Fin "+n+", checkStep 3 "+module+"."+orig+" trace i = true := by",
      "  apply RankWitness.all_of_blocks _ "+blockCount+" (by decide)","  intro b","  fin_cases b",
      ...Array.from({length:blockCount},(_,i)=>"  · exact step_block_"+i),
      checks("pivot_checks",rnk,i=>"checkPivot 3 trace "+i),
      checks("cover_checks",n,i=>"checkCover trace "+i),
      checks("order_checks",rnk-1,i=>"checkOrder trace "+i),"","end "+ns,""
    ].join("\n");
  }
  smallFiles[dir+"/ExactRank.lean"]=[
    "import "+module+".JacChecks","import "+module+".KerChecks","import "+module+".Products",
    "","namespace "+module,"open Brent.PackedRank Brent.Paper2.Orbit","",
    "theorem jac_rank_mod3 :","    ((integralJac point).map (Int.castRingHom (ZMod 3))).rank = 2153 := by",
    "  rw [Matrix.rank_eq_finrank_span_cols]","  have h := rank_of_sparse_trace point",
    "    (rank_of_checks (p:=3) (by decide) equationNumber jacOriginal JacCert.trace",
    "      JacCert.steps JacCert.pivot_checks JacCert.cover_checks","      (order_of_checks _ JacCert.order_checks))",
    "  have he : ((integralJac point).map (Int.castRingHom (ZMod 3))).col =",
    "      (fun x : V48 => fun e : E48 =>",
    "        (point.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by",
    "    funext x e","    exact (jacobianColumn_cast point x e).symm","  rw [he]","  exact h","",
    "theorem ker_rank_mod3 :","    ((kernelMatrix point dir tail).map (Int.castRingHom (ZMod 3))).rank = 151 := by",
    "  rw [Matrix.rank_eq_finrank_span_row]",
    "  have h := rank_of_checks (p:=3) (by decide) (variableNumber 48)",
    "    kerOriginal KerCert.trace KerCert.steps KerCert.pivot_checks KerCert.cover_checks",
    "    (order_of_checks _ KerCert.order_checks)",
    "  have he : (fun i : Fin 151 => SparseRow.decode (K:=ZMod 3)",
    "      (fun x : V48 => (variableNumber 48 x).val) (kerOriginal i)) =",
    "      fun i x => (kernelRow point dir tail i x : ZMod 3) := by",
    "    funext i x","    rw [SparseRow.decode,kerOriginal,kernelOriginal_entry]","  rw [he] at h","  exact h","",
    "theorem jac_rank_rat :","    ((integralJac point).map (Int.castRingHom Rat)).rank = 2153 :=",
    "  integral_jacobian_rank_rat point dir tail jac_rank_mod3 ker_rank_mod3 exact_kernel","",
    "theorem actual_rank_rat :","    Module.finrank Rat (Submodule.span Rat (Set.range (fun x : V48 => fun e : E48 =>",
    "      (normalPoint Rat point "+scale+").jacobianColumn x e.1 e.2.1 e.2.2))) = 2153 := by",
    "  rw [normalized_jacobian_rank point ("+scale+" : Rat) (by norm_num)]","  exact jac_rank_rat","",
    "theorem actual_rank_mod3 :","    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range",
    "      (fun x : V48 => fun e : E48 =>",
    "        (normalPoint (ZMod 3) point "+scale+").jacobianColumn x e.1 e.2.1 e.2.2))) = 2153 := by",
    "  rw [normalized_jacobian_rank point ("+scale+" : ZMod 3) (by decide)]","  exact jac_rank_mod3","",
    "end "+module,""
  ].join("\n");
  return {dataFiles,smallFiles,stats:{jacRank:2153,kernelRank:151,jacOps:j.total,kernelOps:k.total}};
}
