import Brent.Paper2.Geometry.AbsoluteDivisorBinding
import Brent.Paper2.Geometry.GenericCubicLocal

/-! Naturality of the actual receiving cubic and all raw output
coordinates. The checked inverse remains natural even on the
singular locus, so no field-extension denominator assumption is
silently introduced here. -/
namespace Brent.Paper2.Geometry.GenericReceivingNaturality
open scoped BigOperators
open Nonlinear Residual RelativeTargetBinding AbsoluteDivisorBinding
open Receiving PhysicalSource
open RelativeTransport RelativeFrame AbsoluteRawDescent AbsoluteGraphDescent
noncomputable section
variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
  [DecidableEq F] [DecidableEq E] (f : F →+* E)

theorem full_gauge_natural (b : Receiving.GraphBase F) :
    let g := Receiving.gauge b
    let g' := Receiving.gauge (mapBase f b)
    g.B.map f=g'.B ∧ g.Bo.map f=g'.Bo ∧ g.V.map f=g'.V ∧
      g.Vo.map f=g'.Vo ∧ g.J.map f=g'.J ∧ g.tg.map f=g'.tg ∧
      f g.h=g'.h ∧ f g.d=g'.d ∧ f g.av=g'.av ∧ f g.bv=g'.bv ∧ f g.lv=g'.lv := by
  let b' := mapBase f b
  let Y := Receiving.cache (b.z • MarkedGraph.rawP b.A b.T b.c+
    b.y • MarkedGraph.rawQ b.A b.T)
  let Y' := Receiving.cache (b'.z • MarkedGraph.rawP b'.A b'.T b'.c+
    b'.y • MarkedGraph.rawQ b'.A b'.T)
  have hY : Y.map f=Y' := by
    dsimp only [Y,Y']
    rw [map_cache,map_add_mat,map_smul_mat,map_smul_mat,rawP_natural,rawQ_natural]
    rfl
  let B := Receiving.cache (MarkedGraph.rawQ b.A b.T*Receiving.inv Y)
  let B' := Receiving.cache (MarkedGraph.rawQ b'.A b'.T*Receiving.inv Y')
  have hB : B.map f=B' := by
    dsimp only [B,B']
    rw [map_cache,map_mul_mat,rawQ_natural,map_inv_mat,hY]
  let h := Receiving.tr B
  let h' := Receiving.tr B'
  let d := Receiving.det B
  let d' := Receiving.det B'
  have hh : f h=h' := by
    dsimp only [h,h']
    rw [tr_natural,hB]
  have hd : f d=d' := by
    dsimp only [d,d']
    rw [det_natural,hB]
  let den := 4*d*(b.z+1)^2-h*h*b.z*(b.z+2)
  let den' := 4*d'*(b'.z+1)^2-h'*h'*b'.z*(b'.z+2)
  have hden : f den=den' := by
    simp [den,den',hh,hd,b',mapBase]
  let av := -2*d*(b.z+1)*(b.z+2)/den
  let av' := -2*d'*(b'.z+1)*(b'.z+2)/den'
  let bv := h*b.z*(b.z+2)/den
  let bv' := h'*b'.z*(b'.z+2)/den'
  have ha : f av=av' := by simp [av,av',hd,hden,b',mapBase,map_div₀]
  have hb : f bv=bv' := by simp [bv,bv',hh,hden,b',mapBase,map_div₀]
  let Had := MarkedGraph.had b.A b.T
  let Had' := MarkedGraph.had b'.A b'.T
  let Bo := Receiving.cache (hadMul (MarkedGraph.rawQ b.A b.T) Had*
    Receiving.inv (hadMul Y Had))
  let Bo' := Receiving.cache (hadMul (MarkedGraph.rawQ b'.A b'.T) Had'*
    Receiving.inv (hadMul Y' Had'))
  have hBo : Bo.map f=Bo' := by
    dsimp only [Bo,Bo',Had,Had']
    rw [map_cache,map_mul_mat,map_inv_mat,hadMul_natural,hadMul_natural,
      rawQ_natural,had_natural,hY]
  let lv := 1+2*av+b.z*h*bv/(b.z+1)
  let lv' := 1+2*av'+b'.z*h'*bv'/(b'.z+1)
  have hlv : f lv=lv' := by simp [lv,lv',ha,hb,hh,b',mapBase,map_div₀]
  let N := Receiving.cache ((1+av+h*bv) • (1 : Matrix (Fin 2) (Fin 2) F)-
    ((b.z+1)*bv) • Bo)
  let N' := Receiving.cache ((1+av'+h'*bv') • (1 : Matrix (Fin 2) (Fin 2) E)-
    ((b'.z+1)*bv') • Bo')
  have hN : N.map f=N' := by
    dsimp only [N,N']
    rw [map_cache,map_sub_mat,map_smul_mat,map_smul_mat,map_one_mat,hBo]
    simp [ha,hb,hh,b',mapBase]
  obtain ⟨hV,hVo,hJ⟩ := gauge_natural f b
  have ht : (Receiving.gauge b).tg.map f=(Receiving.gauge b').tg := by
    let e := av*av+h*av*bv+d*bv*bv
    let e' := av'*av'+h'*av'*bv'+d'*bv'*bv'
    let ea := 2*av+h*bv
    let ea' := 2*av'+h'*bv'
    let eb := h*av+2*d*bv
    let eb' := h'*av'+2*d'*bv'
    let ll := 1+2*av+h*bv
    let ll' := 1+2*av'+h'*bv'
    let fa := b.z*((1+ea)*ll+2*(av+e))+2*(ll+e)+2*av*(2+ea)
    let fa' := b'.z*((1+ea')*ll'+2*(av'+e'))+2*(ll'+e')+2*av'*(2+ea')
    let fb := b.z*(eb*ll+h*(av+e))+2*av*(h+eb)
    let fb' := b'.z*(eb'*ll'+h'*(av'+e'))+2*av'*(h'+eb')
    have hfa : f fa=fa' := by simp [fa,fa',e,e',ea,ea',ll,ll',ha,hb,hh,hd,b',mapBase]
    have hfb : f fb=fb' := by simp [fb,fb',e,e',eb,eb',ll,ll',ha,hb,hh,hd,b',mapBase]
    change (Receiving.cache (Receiving.inv ((Receiving.gauge b).V*(Receiving.gauge b).J)*
      (fb • (1 : Receiving.M2 (K:=F))-fa • B))).map f=_
    rw [map_cache,map_mul_mat,map_inv_mat,map_mul_mat,hV,hJ,map_sub_mat,
      map_smul_mat,map_smul_mat,map_one_mat,hB,hfa,hfb]
    rfl
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hh,hd,ha,hb,hlv⟩


def mapGauge (g : Receiving.Gauge F) : Receiving.Gauge E :=
  ⟨g.B.map f,g.Bo.map f,g.V.map f,g.Vo.map f,g.J.map f,g.tg.map f,
    f g.h,f g.d,f g.av,f g.bv,f g.lv⟩

theorem gauge_map (b : Receiving.GraphBase F) :
    mapGauge f (gauge b)=gauge (mapBase f b) := by
  obtain ⟨hB,hBo,hV,hVo,hJ,ht,hh,hd,ha,hb,hlv⟩ := full_gauge_natural f b
  cases h : gauge b
  cases h' : gauge (mapBase f b)
  simp_all [mapGauge]

theorem cg_natural (b : PhysicalSource.Base F) :
    f (PhysicalSource.cg b)=PhysicalSource.cg (mapPhysical f b) := by
  simp [PhysicalSource.cg,mapPhysical,map_div₀]

theorem receiver_natural (b : PhysicalSource.Base F) (h : Fin 4) :
    (PhysicalSource.R b h).map f=PhysicalSource.R (mapPhysical f b) h := by
  ext i j
  unfold PhysicalSource.R PhysicalSource.graded
  split
  · fin_cases h <;> fin_cases i <;> fin_cases j <;>
      simp [mapPhysical,PhysicalSource.receiver,PhysicalSource.diag,
        PhysicalSource.H,PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
        PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,PhysicalSource.flipT,
        PhysicalSource.oddSign,PhysicalSource.columnSign,PhysicalSource.Eprime,
        PhysicalSource.Eraw,PhysicalSource.reflectScale,PhysicalSource.pair,PhysicalSource.G,
        PhysicalSource.G0,PhysicalSource.f,PhysicalSource.W,PhysicalSource.L,map_div₀,
        map_inv₀,Matrix.smul_apply,smul_eq_mul]
  · exact map_zero f

theorem X_map (b : GraphBase F) :
    (Receiving.X b).map f=Receiving.X (mapBase f b) := by
  simp only [Receiving.X,map_cache,map_mul_mat,map_inv_mat,donor_natural,physical_natural]

theorem Q_map (b : GraphBase F) :
    (Receiving.Q b).map f=Receiving.Q (mapBase f b) := by
  simp only [Receiving.Q,map_cache,map_sub_mat,map_mul_mat,map_smul_mat,map_one_mat,
    X_map,cg_natural,physical_natural]
  rfl

theorem powers_map (A c : F) (n : Nat) :
    (f (powers A c n).1,f (powers A c n).2)=powers (f A) (f c) n := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    have h0 := congrArg Prod.fst ih
    have h1 := congrArg Prod.snd ih
    simp only [Prod.fst,Prod.snd] at h0 h1
    simp [powers,map_mul,map_sub,h0,h1]

theorem coeff_map (M : Matrix (Fin 4) (Fin 4) F) (i : Fin 5) :
    f (SmallDet.coeff M i.val)=SmallDet.coeff (M.map f) i.val := by
  fin_cases i <;> simp [SmallDet.coeff,SmallDet.det4,SmallDet.det3,SmallDet.c1,
    SmallDet.c2,SmallDet.c3,SmallDet.principal2,map_sum,map_mul,map_pow,
    Matrix.map_apply,Matrix.submatrix_apply]

theorem remainder_map (b : GraphBase F) (j : Fin 2) :
    f (quarticRemainder b j)=quarticRemainder (mapBase f b) j := by
  have h : (-block (Receiving.X b) 0).map f=(-block (Receiving.X (mapBase f b)) 0) := by
    ext i k
    rw [Matrix.map_apply,Matrix.neg_apply,map_neg,Matrix.neg_apply]
    exact congrFun (congrFun (X_map f b) _) _
  unfold quarticRemainder
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,coeff_map,h]
  have hp := powers_map f b.A (PhysicalSource.cg b.physical) i.val
  rw [← cg_natural f b.physical,physical_natural] at hp
  split
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

theorem ruling_map (b : GraphBase F) (g : Gauge F) (i : Fin 2) :
    f (ruling b g i)=ruling (mapBase f b) (mapGauge f g) i := by
  let p := g.tg 1 1
  let q := -g.tg 1 0
  let M : Receiving.M2 (K:=F) := !![p,b.A*q;q,p-PhysicalSource.cg b.physical*q]
  let M' : Receiving.M2 (K:=E) := !![f p,f b.A*f q;f q,f p-f (PhysicalSource.cg b.physical)*f q]
  have hm : M.map f=M' := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [M,M']
  unfold ruling
  change f ((Receiving.inv M).mulVec (quarticRemainder b) i)=_
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,remainder_map]
  rw [← show (Receiving.inv M).map f=Receiving.inv M' by rw [map_inv_mat,hm]]
  rw [show f (PhysicalSource.cg b.physical)=PhysicalSource.cg (mapBase f b).physical by
    rw [physical_natural,cg_natural]] at M'
  simp [M',p,q,mapGauge,mapBase,map_neg,Matrix.map_apply]

theorem boundaryRow_map (b : GraphBase F) (g : Gauge F) (i : Fin 3) (j : Fin 4) :
    f (boundaryRow b g i j)=boundaryRow (mapBase f b) (mapGauge f g) i j := by
  have hv : (boundaryVector b i).map f=boundaryVector (mapBase f b) i := by
    ext a d
    fin_cases i <;> fin_cases a <;> fin_cases d <;>
      simp [boundaryVector,mapBase,physical_natural,cg_natural]
  let Y := cache (g.V*g.J*boundaryVector b i)
  let Y' := cache ((mapGauge f g).V*(mapGauge f g).J*boundaryVector (mapBase f b) i)
  have hY : Y.map f=Y' := by
    simp only [Y,Y',map_cache,map_mul_mat,hv,mapGauge]
  let beta := Y 0 1/g.B 0 1
  let beta' := Y' 0 1/(mapGauge f g).B 0 1
  have hb : f beta=beta' := by
    simp only [beta,beta',map_div₀,← Matrix.map_apply,hY,mapGauge]
  let alpha := Y 0 0-beta*g.B 0 0
  let alpha' := Y' 0 0-beta'*(mapGauge f g).B 0 0
  have ha : f alpha=alpha' := by
    simp only [alpha,alpha',map_sub,map_mul,hb,← Matrix.map_apply,hY,mapGauge]
  let ell := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
  let ell' := (2*alpha'+(mapBase f b).z*(mapGauge f g).h*beta'/((mapBase f b).z+1))/(mapGauge f g).lv
  have he : f ell=ell' := by simp [ell,ell',ha,hb,mapBase,mapGauge,map_div₀]
  let N := (alpha+g.h*beta) • (1 : Receiving.M2 (K:=F))-((b.z+1)*beta) • g.Bo
  let N' := (alpha'+(mapGauge f g).h*beta') • (1 : Receiving.M2 (K:=E))-
    (((mapBase f b).z+1)*beta') • (mapGauge f g).Bo
  have hn : N.map f=N' := by
    simp [N,N',map_sub_mat,map_smul_mat,map_one_mat,ha,hb,mapBase,mapGauge]
  let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo))
  let Ao' := cache (inv ((mapGauge f g).Vo*(mapGauge f g).J)*
    ((mapGauge f g).lv⁻¹ • adj N'-ell' • (mapGauge f g).Vo))
  have hao : Ao.map f=Ao' := by
    simp only [Ao,Ao',map_cache,map_mul_mat,map_inv_mat,map_sub_mat,map_smul_mat,
      map_inv₀,adj_natural,hn,he,mapGauge]
  by_cases hi : i=1
  · simp [boundaryRow,hi]
  · change f ((![ell,Ao 0 0,Ao 0 1,Ao 1 0] : Fin 4 → F) j)=
      (![ell',Ao' 0 0,Ao' 0 1,Ao' 1 0] : Fin 4 → E) j
    fin_cases j <;> simp [he,← Matrix.map_apply,hao]

def mapSource (s : Receiving.Source F) : Receiving.Source E :=
  ⟨mapBase f s.base,f ∘ s.eta⟩
def mapInput (v : Receiving.Input F) : Receiving.Input E := ⟨f v.u,f v.a,f v.b⟩

theorem mixing_map (b : GraphBase F) (g : Gauge F) (e : Fin 3 → F) (i : Fin 3) (j : Fin 4) :
    f (mixing b g e i j)=mixing (mapBase f b) (mapGauge f g) (f ∘ e) i j := by
  have hxi : f (xi b i)=xi (mapBase f b) i := by
    fin_cases i <;> simp [xi,mapBase,physical_natural,cg_natural]
  unfold mixing
  rw [map_add,map_mul,boundaryRow_map,hxi]
  fin_cases j <;> simp

theorem S_map (s : Receiving.Source F) (v : Receiving.Input F) :
    (Receiving.S s v).map f=Receiving.S (mapSource f s) (mapInput f v) := by
  simp only [Receiving.S,map_cache,map_add_mat,map_sub_mat,map_smul_mat,map_one_mat,
    X_map,Q_map,ruling_map,gauge_map]
  rfl

theorem L_map (s : Receiving.Source F) (v : Receiving.Input F) :
    (Receiving.L s v).map f=Receiving.L (mapSource f s) (mapInput f v) := by
  simp only [Receiving.L,map_cache,map_mul_mat,map_inv_mat,Q_map,S_map]
  rfl

theorem mn_map (s : Receiving.Source F) (v : Receiving.Input F) :
    f (Receiving.mn s v)=Receiving.mn (mapSource f s) (mapInput f v) := by
  simp [Receiving.mn,mapSource,mapInput,mapBase,physical_natural,cg_natural,ruling_map,gauge_map]

theorem oddMix_map (s : Receiving.Source F) (v : Receiving.Input F) (j : Fin 4) :
    f (oddMix s v j)=oddMix (mapSource f s) (mapInput f v) j := by
  simp [oddMix,mapSource,mapInput,mn_map,mixing_map,gauge_map]

theorem receiving_map (s : Receiving.Source F) (v : Receiving.Input F) (h : Fin 4) :
    (receiving s v h).map f=receiving (mapSource f s) (mapInput f v) h := by
  fin_cases h <;>
    simp [receiving,map_cache,map_add_mat,map_sub_mat,map_smul_mat,map_mul_mat,
      map_inv₀,L_map,receiver_natural,donor_natural,physical_natural,mn_map,
      oddMix_map,qo,mapSource,mapInput]

theorem aggregate_map (s : Receiving.Source F) (v : Receiving.Input F) (g : Fin 2) (h : Fin 8) :
    (Receiving.aggregate s v g h).map f=Receiving.aggregate (mapSource f s) (mapInput f v) g h := by
  fin_cases g <;> by_cases hh : h.val<4 <;>
    simp [Receiving.aggregate,hh,mapSource,mapInput,donor_natural,physical_natural,
      receiving_map,shifted_natural,map_sub_mat]

theorem offset_map (s : Receiving.Source F) (u a : F) :
    (RelativeReceivingRoot.offset s u a).map f=
      RelativeReceivingRoot.offset (mapSource f s) (f u) (f a) := by
  simp [RelativeReceivingRoot.offset,map_sub_mat,map_mul_mat,map_smul_mat,
    S_map,Q_map,receiver_natural,donor_natural,physical_natural,mapSource,mapInput]

theorem slope_map (s : Receiving.Source F) :
    (RelativeReceivingRoot.slope s).map f=RelativeReceivingRoot.slope (mapSource f s) := by
  simp [RelativeReceivingRoot.slope,map_mul_mat,Q_map,donor_natural,physical_natural,mapSource]

theorem cubic_source_independent (s t : Receiving.Source F) (h : s.base=t.base) (v : Receiving.Input F) :
    Receiving.cubic s v=Receiving.cubic t v := by
  simp [Receiving.cubic,Receiving.cubicMatrix,Receiving.S,h]

open Receiving.EtaArchive in
theorem term_map {n : Nat} (x : Fin n → F) (w : String) :
    f (term x w)=term (f ∘ x) w := by
  simp [term,map_mul,map_intCast,map_prod,map_pow,Function.comp_apply]

open Receiving.EtaArchive in
theorem eval_map {n : Nat} (x : Fin n → F) (w : String) :
    f (eval x w)=eval (f ∘ x) w := by
  unfold eval
  induction w.splitOn "." with
  | nil => simp
  | cons a l ih => simp [term_map,ih]

open Receiving.EtaArchive in
theorem factors_map (A T z w : F) (i : Fin 19) :
    f (factors A T z w i)=factors (f A) (f T) (f z) (f w) i := by
  have h : f ∘ (![A,T,z,w] : Fin 4 → F)=![f A,f T,f z,f w] := by
    funext j; fin_cases j <;> rfl
  fin_cases i <;> simp [factors,eval_map,h]

open Receiving.EtaArchive in
theorem slot_map (A T z w : F) (i j : Fin 4) :
    f (slot A T z w i j)=slot (f A) (f T) (f z) (f w) i j := by
  fin_cases i <;> fin_cases j <;> simp [slot,map_div₀,factors_map]

open Receiving.EtaArchive in
theorem correction_map (b : GraphBase F) (j : Fin 3) :
    f (correction b j)=correction (mapBase f b) j := by
  have h : f ∘ (![b.s,b.r,b.A,b.T,b.z,b.physical.w] : Fin 6 → F)=
      ![(mapBase f b).s,(mapBase f b).r,(mapBase f b).A,(mapBase f b).T,
        (mapBase f b).z,(mapBase f b).physical.w] := by
    funext i; fin_cases i <;> simp [mapBase,physical_natural,mapPhysical]
  simp [correction,denominator,map_div₀,map_sum,map_mul,slot_map,eval_map,h,
    Fin.sum_univ_four,mapBase,physical_natural,mapPhysical]

theorem actualSource_map (b : GraphBase F) :
    mapSource f (EtaArchive.actualSource b)=EtaArchive.actualSource (mapBase f b) := by
  unfold mapSource EtaArchive.actualSource
  congr 1
  exact funext (correction_map f b)

theorem undo_map (b : GraphBase F) (T : RelativeTransport.Full (R:=F)) :
    (undoField b T).map f=undoField (mapBase f b) (T.map f) := by
  have hs (A B : RelativeTransport.Half (R:=F)) :
      (stack A B).map f=stack (A.map f) (B.map f) := by
    ext i j; unfold stack; split <;> rfl
  unfold undoField
  dsimp only
  rw [hs,map_add_mat,map_mul_mat,map_mul_mat,graph_natural,map_inv_mat,lowerGraph_natural]
  rfl

theorem raw_map (b : GraphBase F) (T : RelativeTransport.Full (R:=F)) :
    (raw b.A b.T b.s b.r b.c T).map f=
      raw (mapBase f b).A (mapBase f b).T (mapBase f b).s
        (mapBase f b).r (mapBase f b).c (T.map f) := by
  have hd : (Matrix.diagonal (weight b.A b.T b.s b.r b.c)).map f=
      Matrix.diagonal (weight (mapBase f b).A (mapBase f b).T (mapBase f b).s
        (mapBase f b).r (mapBase f b).c) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h,weight_natural f b]
  simp only [raw,ungauge,map_mul_mat,frame0_natural,rightFrame_natural,hd]

theorem output_map (b : GraphBase F) (v : Receiving.Input F) :
    f ∘ entries b.A b.T b.s b.r b.c
      (fun g => undoField b (full (Receiving.aggregate (EtaArchive.actualSource b) v g)))=
      entries (mapBase f b).A (mapBase f b).T (mapBase f b).s (mapBase f b).r (mapBase f b).c
        (fun g => undoField (mapBase f b)
          (full (Receiving.aggregate (EtaArchive.actualSource (mapBase f b)) (mapInput f v) g))) := by
  funext p
  have hf (g : Fin 2) :
      (full (Receiving.aggregate (EtaArchive.actualSource b) v g)).map f=
        full (Receiving.aggregate (EtaArchive.actualSource (mapBase f b)) (mapInput f v) g) := by
    ext i j
    change f (Receiving.aggregate (EtaArchive.actualSource b) v g i _ _)=_
    rw [← Matrix.map_apply,aggregate_map,actualSource_map]
  simp only [Function.comp_apply,entries,← Matrix.map_apply,raw_map,undo_map,hf]

end
end Brent.Paper2.Geometry.GenericReceivingNaturality
