import Brent.Paper2.Nonlinear.CrossPolynomialPhysicalData
import Brent.Paper2.Nonlinear.SpectralRows
import Brent.Paper2.Nonlinear.CrossBoundaryRows
import Brent.Paper2.Nonlinear.OddInteriorPacking

/-! Matrix-to-polynomial binding of the GENERIC 48 cross rows.
The two absent axis blocks will be provided by C195-G. In contrast
with the first-jet system, no graph-only equation is imposed here. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualGenericCrossRows
open PhysicalSource ActualNumerators ActualCubic ActualCrossReduction
open ActualCrossQuotient CrossProjectorBinding
open CrossBoundary (column columnsEquiv column_ch column_mon column_entry)
open scoped BigOperators

section Ring
variable {A : Type*} [CommRing A]
local notation "Mat" => Matrix (Fin 8) (Fin 8) A

def pack (B : Fin 2 → Fin 5 → Mat) (g : Fin 2) : Fin 160 → A :=
  fun j => let t := columnsEquiv.symm j
    vec (offBlock (B t.1 t.2.1) g) t.2.2

@[simp] theorem pack_at (B : Fin 2 → Fin 5 → Mat) (g s : Fin 2)
    (k : Fin 5) (e : Fin 16) :
    pack B g (column s k e)=vec (offBlock (B s k) g) e := by
  change (let t := columnsEquiv.symm (columnsEquiv (s,k,e))
    ; vec (offBlock (B t.1 t.2.1) g) t.2.2)=_
  rw [Equiv.symm_apply_apply]

def rowWeight (s : CrossCoefficient.Sample A) (i : Fin 48)
    (ch : Fin 2) (e : Fin 16) : A :=
  let t := Fin.ofNat 16 i.val
  if i.val/16=0 then
    if ch=0 then if e=t then s.q else 0 else s.K t e
  else if i.val/16=1 then
    if ch=0 then s.P t e else 0
  else if ch=1 then s.Q t e else 0

theorem point_column (s : CrossCoefficient.Sample A) (i : Fin 48)
    (ch : Fin 2) (k : Fin 5) (e : Fin 16) :
    CrossCoefficient.pointRow s i (column ch k e)=
      rowWeight s i ch e*CrossCoefficient.mon s.c s.d k := by
  have he : Fin.ofNat 16 (column ch k e).val=e := by
    apply Fin.ext
    simpa only [Fin.val_ofNat] using column_entry ch k e
  rw [CrossCoefficient.pointRow]
  simp only [column_ch,column_mon,he,rowWeight]
  fin_cases ch <;> split_ifs <;> simp_all <;> ring

def evalEntries (s : CrossCoefficient.Sample A) (w : Fin 160 → A)
    (ch : Fin 2) (e : Fin 16) : A :=
  ∑ k : Fin 5,CrossCoefficient.mon s.c s.d k*w (column ch k e)

theorem contraction (s : CrossCoefficient.Sample A) (w : Fin 160 → A)
    (i : Fin 48) :
    (∑ j,CrossCoefficient.pointRow s i j*w j)=
      ∑ ch : Fin 2,∑ e : Fin 16,rowWeight s i ch e*evalEntries s w ch e := by
  calc
    _ = ∑ x : Fin 2 × Fin 5 × Fin 16,
        CrossCoefficient.pointRow s i (columnsEquiv x)*w (columnsEquiv x) :=
      (Equiv.sum_comp columnsEquiv _).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      change (∑ ch : Fin 2,∑ k : Fin 5,∑ e : Fin 16,
        CrossCoefficient.pointRow s i (column ch k e)*w (column ch k e))=_
      apply Finset.sum_congr rfl
      intro ch _
      simp_rw [point_column]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [evalEntries,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

def evalFiveRing (s : CrossCoefficient.Sample A) (B : Fin 2 → Fin 5 → Mat)
    (ch : Fin 2) : Mat :=
  ∑ k : Fin 5,CrossCoefficient.mon s.c s.d k • B ch k

theorem eval_pack (s : CrossCoefficient.Sample A) (B : Fin 2 → Fin 5 → Mat)
    (g ch : Fin 2) (e : Fin 16) :
    evalEntries s (pack B g) ch e=vec (offBlock (evalFiveRing s B ch) g) e := by
  simp [evalEntries,evalFiveRing,vec,offBlock,blockAt8,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

def rowAction (s : CrossCoefficient.Sample A) (P : Fin 2 → Fin 16 → A)
    (i : Fin 48) : A :=
  ∑ ch : Fin 2,∑ e : Fin 16,rowWeight s i ch e*P ch e

def index (ty : Fin 3) (t : Fin 16) : Fin 48 :=
  ⟨16*ty.val+t.val,by have ht := ty.isLt; have he := t.isLt; omega⟩

theorem swap_action (s : CrossCoefficient.Sample A) (P : Fin 2 → Fin 16 → A)
    (t : Fin 16) :
    rowAction s P (index 0 t)=(s.q • P 0+s.K.mulVec (P 1)) t := by
  fin_cases t <;>
    simp [rowAction,rowWeight,index,Fin.sum_univ_succ,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul] <;> ring

theorem left_action (s : CrossCoefficient.Sample A) (P : Fin 2 → Fin 16 → A)
    (t : Fin 16) :
    rowAction s P (index 1 t)=(s.P.mulVec (P 0)) t := by
  fin_cases t <;>
    simp [rowAction,rowWeight,index,Fin.sum_univ_succ,Matrix.mulVec,dotProduct]

theorem right_action (s : CrossCoefficient.Sample A) (P : Fin 2 → Fin 16 → A)
    (t : Fin 16) :
    rowAction s P (index 2 t)=(s.Q.mulVec (P 1)) t := by
  fin_cases t <;>
    simp [rowAction,rowWeight,index,Fin.sum_univ_succ,Matrix.mulVec,dotProduct]

/-- All 48 scalar equations follow from the actual swap and two
spectral matrix equations. The coefficients are not assumed even;
the off-diagonal extraction is part of the operator. -/
theorem all_rows (s : CrossCoefficient.Sample A) (B : Fin 2 → Fin 5 → Mat)
    (g : Fin 2)
    (hSwap : s.q • vec (offBlock (evalFiveRing s B 0) g)+
      s.K.mulVec (vec (offBlock (evalFiveRing s B 1) g))=0)
    (hL : s.P.mulVec (vec (offBlock (evalFiveRing s B 0) g))=0)
    (hR : s.Q.mulVec (vec (offBlock (evalFiveRing s B 1) g))=0)
    (i : Fin 48) : (∑ j,CrossCoefficient.pointRow s i j*pack B g j)=0 := by
  rw [contraction]
  simp_rw [eval_pack]
  change rowAction s (fun ch => vec (offBlock (evalFiveRing s B ch) g)) i=0
  let ty : Fin 3 := ⟨i.val/16,by have hi := i.isLt; omega⟩
  let t : Fin 16 := Fin.ofNat 16 i.val
  have hi : index ty t=i := by
    apply Fin.ext
    simp [index,ty,t,Fin.val_ofNat] <;> omega
  rw [← hi]
  have hty : ty=0 ∨ ty=1 ∨ ty=2 := by fin_cases ty <;> simp
  rcases hty with h | h | h
  · rw [h,swap_action,hSwap]; rfl
  · rw [h,left_action,hL]; rfl
  · rw [h,right_action,hR]; rfl

end Ring

section Physical
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def coefficients (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) :
    Fin 2 → Fin 5 → M8 (K:=K) :=
  fun ch => if ch=0 then leftMatrix b v l m h else rightMatrix b v l m h

def actualVector (b : GraphBase K) (v : Input K) (l m : K) (h g : Fin 2) :
    Fin 160 → K := pack (coefficients b v l m h) g

theorem polyCubic_binding {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    CrossPolynomialOperator.polyCubic (CrossPolynomialOperator.physicalData b l m)=
      cubicPoly K (chartCoeff b l m) := by
  have h := SpectralDescent.free_cubic o
  simpa [CrossPolynomialOperator.polyCubic,CrossPolynomialOperator.cubic,
    SpectralDescent.detGap,CrossPolynomialOperator.H,
    CrossPolynomialOperator.physicalData,CrossPolynomialOperator.Data.map,
    CrossPolynomialOperator.physicalRef,CrossPolynomialOperator.Ref.map,
    ActualCrossSpectralRows.referenceH,SmallDet.det4_eq] using h

/-- The complete generic interior constraints, in polynomial
divisibility form. This consumes the finished spectral theorem
and the exact root-swap identity, and has no rank premise. -/
theorem interior_divisibility {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h g : Fin 2) (i : Fin 48) :
    CrossPolynomialOperator.polyCubic (CrossPolynomialOperator.physicalData b l m)∣
      ∑ j : Fin 160,actualVector b v l m h g j •
        CrossPolynomialOperator.polyRow (CrossPolynomialOperator.physicalData b l m)
          g ⟨i.val,by omega⟩ j := by
  let p := chartCoeff b l m
  let f := constants K p
  let e := Ideal.Quotient.mk (cubicIdeal K p)
  let c := coord K p 0
  let d := coord K p 1
  let a := CrossPolynomialOperator.physicalData b l m
  let s := CrossPolynomialOperator.sample (a.map f) g c d
  let B := fun ch k => (coefficients b v l m h ch k).map f
  have hL : evalFiveRing s B 0=liftFive f (leftMatrix b v l m h) c d := by
    simp [evalFiveRing,s,CrossPolynomialOperator.sample,B,coefficients,liftFive]
  have hM : evalFiveRing s B 1=liftFive f (rightMatrix b v l m h) c d := by
    simp [evalFiveRing,s,CrossPolynomialOperator.sample,B,coefficients,liftFive]
  have hs := quotient_swap_rows o hp hR hO h g
  obtain ⟨hl,hm⟩ := SpectralRows.quotient_spectral_rows o hp hR hO h g
  have hz := all_rows s B g (by rw [hL,hM]; exact hs)
    (by rw [hL]; exact hl) (by rw [hM]; exact hm) i
  have hpack (j : Fin 160) : pack B g j=f (actualVector b v l m h g j) := rfl
  have hrow (j : Fin 160) :
      e (CrossPolynomialOperator.polyRow a g ⟨i.val,by omega⟩ j)=
        CrossCoefficient.pointRow s i j := by
    rw [CrossPolynomialOperator.polyRow,CrossPolynomialOperator.row_map,
      CrossPolynomialOperator.map_map_data]
    change CrossPolynomialOperator.row (a.map f) g c d ⟨i.val,by omega⟩ j=_
    rw [CrossPolynomialOperator.row,if_pos i.isLt]
    congr 1
    apply Fin.ext
    simp [Fin.val_ofNat,Nat.mod_eq_of_lt i.isLt]
  rw [polyCubic_binding o]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change e (∑ j : Fin 160,actualVector b v l m h g j •
    CrossPolynomialOperator.polyRow a g ⟨i.val,by omega⟩ j)=0
  simp only [MvPolynomial.smul_eq_C_mul,map_sum,map_mul,hrow]
  simpa only [hpack,constants,RingHom.comp_apply,mul_comm] using hz

/-- The parity of every individual reduced cross coefficient:
even-even-odd and odd-even-even products are odd. -/
theorem reduced_diag_zero (A J N : Fin 3 → M8 (K:=K))
    (ha : ∀ k,CubicBalance.even (A k)) (hj : ∀ k,CubicBalance.even (J k))
    (hn : ∀ k,PhysicalParityTransport.odd (N k)) (q : CubicReduction.Coeff K)
    (k : Fin 5) (i j : Fin 8) (hij : i.val/4=j.val/4) :
    fiveVector (CubicReduction.reduce (commCoeff A J N i j) q) k=0 := by
  have h1 (a b c : Fin 3) : (A a*J b*N c) i j=0 :=
    (PhysicalParityTransport.odd_support _).mp
      (PhysicalParityTransport.even_odd (CubicBalance.even_mul (ha a) (hj b)) (hn c)) i j hij
  have h2 (a b c : Fin 3) : (N a*J b*A c) i j=0 :=
    (PhysicalParityTransport.odd_support _).mp
      (PhysicalParityTransport.odd_even (PhysicalParityTransport.odd_even (hn a) (hj b)) (ha c)) i j hij
  fin_cases k <;> simp [fiveVector,CubicReduction.reduce,CubicReduction.subtractMultiple,
    commCoeff,ActualCubic.difference,tripleCoeff,h1,h2]

theorem evenSlots (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (right : Bool) (hd : (D b.physical 1).det≠0)
    (hl : (ActualAffineInverse.Lfull b x).det≠0) (k : Fin 3) :
    CubicBalance.even (evenAffine b x right k) := by
  cases right <;> fin_cases k <;> simp [evenAffine] <;>
    first | exact SourceAffineBinding.reference_even b x
      | exact PhysicalParityTransport.refU_even b u x hd hl | intro i j h; rfl

theorem actual_diag_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h ch : Fin 2) (k : Fin 5)
    (i j : Fin 8) (hij : i.val/4=j.val/4) :
    coefficients b v l m h ch k i j=0 := by
  let s := EtaArchive.actualSource b
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hs := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  fin_cases ch
  · exact reduced_diag_zero _ _ _
      (evenSlots b o.graph.physical m true hd o.gramR)
      (OddInterior.inverseSlots_even b o.graph.physical l false hd o.refL o.gramL)
      (OddInterior.oddSlots_odd s v l m h hd hs) _ k i j hij
  · exact reduced_diag_zero _ _ _
      (evenSlots b o.graph.physical l false hd o.gramL)
      (OddInterior.inverseSlots_even b o.graph.physical m true hd o.refR o.gramR)
      (OddInterior.oddSlots_odd s v l m h hd hs) _ k i j hij

theorem zero_of_packed {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hz : ∀ g : Fin 2,actualVector b v l m h g=0) :
    ∀ ch k, coefficients b v l m h ch k=0 := by
  intro ch k
  ext i j
  by_cases hij : i.val/4=j.val/4
  · exact actual_diag_zero o h ch k i j hij
  · have e (g : Fin 2) : offBlock (coefficients b v l m h ch k) g=0 := by
      apply vec_injective
      funext t
      have ht := congrFun (hz g) (column ch k t)
      simpa only [actualVector,pack_at,Pi.zero_apply,vec_zero] using ht
    -- Only 32 off-diagonal entries remain; exact finite indexing.
    let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    have he := congrFun (congrFun (e g) (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
    have hi := i.isLt
    have hj := j.isLt
    have ei : Fin.ofNat 8 (4*g.val+(Fin.ofNat 4 i.val).val)=i := by
      apply Fin.ext
      simp [g,Fin.val_ofNat] <;> omega
    have ej : Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+
        (Fin.ofNat 4 j.val).val)=j := by
      apply Fin.ext
      simp [g,CrossPolynomialOperator.other,Fin.val_ofNat]
      split_ifs <;> omega
    simpa only [offBlock,blockAt8,ei,ej,Matrix.zero_apply] using he

end Physical
end Brent.Paper2.Nonlinear.Receiving.ActualGenericCrossRows
