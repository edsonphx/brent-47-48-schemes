import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Residual.ActualTargetAlgebra

/-! Recover the actual three coefficients for each of the remaining
target words using the marked three-row unit. The full-field word
factorization is used to prove every row of the recovered identity.
The resulting series coefficients are then mapped through the actual
graph sections, not evaluated at the rational anchor. -/
namespace Brent.Paper2.Residual.ActualTargetSpanDescent
open scoped BigOperators
open MvPowerSeries Spectral
open RelativeSourceSubstitution (Source K ctx)
open RelativeSourceSections (graphSection)
open RelativePivotHull (Hull)
open ActualGroupReferences (M PType)
open ActualTargetBinding
open ActualTargetAlgebra (physical_field_good)
open ActualTargetWordAlgebra (Good norm span3)
open RationalAnchor (I group)
noncomputable section

variable (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)

def Q (g : Fin 9) (k : Fin 4) : M Source := sourceA P s hs e he g k

theorem Q_emb (g : Fin 9) (k : Fin 4) :
    (Q P s hs e he g k).map ctx.emb=norm (fieldY g) k :=
  sourceA_emb P s hs e he g k

theorem Q_section (g : Fin 9) (k : Fin 4) :
    (Q P s hs e he g k).map (graphSection s (sectionIndex g))=
      ActualGroupData.A s e he g k :=
  sourceA_section P s hs e he g k

theorem Q_mark (g : Fin 9) (k : Fin 4) :
    (Q P s hs e he g k).map constantCoeff=
      (group g).Y k*(group g).Yinv := by
  ext i j
  have h := congrFun (congrFun (Q_section P s hs e he g k) i) j
  have hm := congrArg constantCoeff h
  rw [RelativeSourceSections.section_mark] at hm
  exact hm.trans (congrFun (congrFun (ActualGroupData.A_mark s e he g k) i) j)

theorem Q_commute (g : Fin 9) (i j : Fin 4) :
    Commute (Q P s hs e he g i) (Q P s hs e he g j) := by
  show Q P s hs e he g i*Q P s hs e he g j=
    Q P s hs e he g j*Q P s hs e he g i
  apply TargetSpanDescent.injective_matrix ctx.emb ctx.inj
  rw [Matrix.map_mul,Matrix.map_mul,Q_emb,Q_emb]
  exact (physical_field_good P s hs e he g).comm i j |>.eq

theorem A_commute (g : Fin 9) (i j : Fin 4) :
    Commute (ActualGroupData.A s e he g i) (ActualGroupData.A s e he g j) := by
  have h := congrArg (fun A : M Source =>
    A.map (graphSection s (sectionIndex g))) (Q_commute P s hs e he g i j).eq
  rw [Matrix.map_mul,Matrix.map_mul,Q_section,Q_section] at h
  exact h

def baseWords {R : Type*} [Ring R] (Q : Fin 4 → M R) : Fin 3 → M R :=
  ![Q 1,1,Q 3*Q 3]

def extraWords {R : Type*} [Ring R] (Q : Fin 4 → M R) : Fin 3 → M R :=
  ![-(Q 1*Q 1),Q 2*Q 3,Q 2*Q 2]

def entry {R : Type*} (A : M R) (i : Fin 64) : R :=
  A (Fin.ofNat 8 (i.val/8)) (Fin.ofNat 8 i.val)

def base (g : Fin 9) : Matrix (Fin 64) (Fin 3) Source :=
  fun i j => entry (baseWords (Q P s hs e he g) j) i

def extra (g : Fin 9) : Matrix (Fin 64) (Fin 3) Source :=
  fun i j => entry (extraWords (Q P s hs e he g) j) i

def rows := QuadricPlane.Anchor.sel

theorem pivot_mark (g : Fin 9) :
    ((base P s hs e he g).submatrix (rows g) id).map constantCoeff=
      RationalAnchor.targetMinor g := by
  rw [← QuadricPlane.Anchor.pivot_binding]
  have ha : (Q P s hs e he g 1).map constantCoeff=(group g).a := by
    simpa [group,Nonlinear.Receiving.cache_eq] using Q_mark P s hs e he g 1
  have hc : (Q P s hs e he g 3).map constantCoeff=(group g).c := by
    simpa [group,Nonlinear.Receiving.cache_eq] using Q_mark P s hs e he g 3
  ext i j
  fin_cases j <;>
    simp [base,baseWords,entry,rows,QuadricPlane.Anchor.base,
      RationalAnchor.quadMatrix,RationalAnchor.quadWords,RationalAnchor.quadIndex,
      ← Matrix.map_apply,← Matrix.map_mul,ha,hc]

theorem pivot_unit (g : Fin 9) :
    IsUnit ((base P s hs e he g).submatrix (rows g) id).det := by
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply,pivot_mark]
  exact (RationalAnchor.target_minor_nonzero g).isUnit

theorem norm_zero (g : Fin 9) : norm (fieldY g) 0=1 :=
  Nonlinear.Receiving.inv_right _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (fieldY_unit P s hs e he g)).ne_zero

/-- The six full field columns factor through the *same* three
matrices. This is the characteristic-zero rank upper bound, not a
bound deduced from the nonzero marked pivot. -/
theorem field_factor (g : Fin 9) :
    ∃ U : Matrix (Fin 64) (Fin 3) K,
      ∃ V : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) K,
      (fun i j => match j with
        | Sum.inl k => (base P s hs e he g).map ctx.emb i k
        | Sum.inr k => (extra P s hs e he g).map ctx.emb i k)=U*V := by
  let T := norm (fieldY g)
  obtain ⟨B,hB⟩ := (physical_field_good P s hs e he g).words
  have h0 : T 0=1 := norm_zero P s hs e he g
  have hb (k : Fin 3) : baseWords T k∈span3 B := by
    fin_cases k
    · simpa [baseWords,h0] using hB 0 1 rfl
    · simpa [baseWords,h0] using hB 0 0 rfl
    · exact hB 3 3 rfl
  have hx (k : Fin 3) : extraWords T k∈span3 B := by
    fin_cases k
    · exact (span3 B).neg_mem (hB 1 1 rfl)
    · exact hB 2 3 rfl
    · exact hB 2 2 rfl
  choose c hc using hb
  choose d hd using hx
  refine ⟨fun i j => entry (B j) i,
    fun i j => match j with | Sum.inl k => c k i | Sum.inr k => d k i,?_⟩
  ext i j
  rcases j with j|j
  · have hh := congrArg (fun A : M K => entry A i) (hc j)
    have hm : (baseWords (Q P s hs e he g) j).map ctx.emb=baseWords T j := by
      fin_cases j <;> simp [baseWords,T,Matrix.map_mul,Matrix.map_one,Q_emb]
    change ctx.emb (entry (baseWords (Q P s hs e he g) j) i)=_
    rw [show ctx.emb (entry (baseWords (Q P s hs e he g) j) i)=
      entry (baseWords T j) i by rw [← hm]; rfl]
    simpa [entry,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mul_comm] using hh
  · have hh := congrArg (fun A : M K => entry A i) (hd j)
    have hm : (extraWords (Q P s hs e he g) j).map ctx.emb=extraWords T j := by
      fin_cases j <;> simp [extraWords,T,Matrix.map_mul,MatrixScalarMap.map_neg,Q_emb]
    change ctx.emb (entry (extraWords (Q P s hs e he g) j) i)=_
    rw [show ctx.emb (entry (extraWords (Q P s hs e he g) j) i)=
      entry (extraWords T j) i by rw [← hm]; rfl]
    simpa [entry,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mul_comm] using hh

/-- This is the actual regular coefficient matrix. The first column
expresses -a², and the other two express bc and b². -/
def coefficients (g : Fin 9) : Matrix (Fin 3) (Fin 3) Source :=
  ((base P s hs e he g).submatrix (rows g) id)⁻¹*
    (extra P s hs e he g).submatrix (rows g) id

theorem coefficient_identity (g : Fin 9) :
    base P s hs e he g*coefficients P s hs e he g=extra P s hs e he g := by
  obtain ⟨U,V,hUV⟩ := field_factor P s hs e he g
  obtain ⟨C,hC⟩ := TargetSpanDescent.exists_span ctx.emb ctx.inj
    (base P s hs e he g) (extra P s hs e he g) (rows g)
    (pivot_unit P s hs e he g) U V hUV
  have hP : (base P s hs e he g).submatrix (rows g) id*C=
      (extra P s hs e he g).submatrix (rows g) id := by
    ext i j
    exact congrFun (congrFun hC (rows g i)) j
  have hcoeff : coefficients P s hs e he g=C := by
    unfold coefficients
    rw [← hP,← mul_assoc,Matrix.nonsing_inv_mul _ (pivot_unit P s hs e he g),one_mul]
  rw [hcoeff]
  exact hC

def liftedMap (g : Fin 9) : Source →+* RelativeMovingFamily.S (K:=AlgebraicClosure Rat) :=
  (RelativeMovingFamily.liftBase (K:=AlgebraicClosure Rat)).comp
    (graphSection s (sectionIndex g))

theorem lifted_Q (g : Fin 9) (k : Fin 4) :
    (Q P s hs e he g k).map (liftedMap s g)=
      (ActualGroupData.A s e he g k).map (RelativeMovingFamily.liftBase (K:=AlgebraicClosure Rat)) := by
  rw [← Q_section P s hs e he g k,Matrix.map_map]
  rfl

/-- The precise target-plane premises of RelativeChartAssembly.
They now use the regular, marked-pivot coefficients of the
actual varying physical source and its actual graph section. -/
theorem formal_span (g : Fin 9) :
    ∃ v : Fin 3 → RelativeMovingFamily.S (K:=AlgebraicClosure Rat),
      ∃ L : Matrix (Fin 3) (Fin 2) (RelativeMovingFamily.S (K:=AlgebraicClosure Rat)),
      let a := (ActualGroupData.A s e he g 1).map (RelativeMovingFamily.liftBase (K:=AlgebraicClosure Rat))
      let b := (ActualGroupData.A s e he g 2).map (RelativeMovingFamily.liftBase (K:=AlgebraicClosure Rat))
      let c := (ActualGroupData.A s e he g 3).map (RelativeMovingFamily.liftBase (K:=AlgebraicClosure Rat))
      (FormalTargetPlane.base a c).mulVec v=FormalTargetPlane.rhs a ∧
      FormalTargetPlane.base a c*L=FormalTargetPlane.extra b c := by
  let f := liftedMap s g
  let W := (coefficients P s hs e he g).map f
  refine ⟨fun i => W i 0,fun i j => W i j.succ,?_⟩
  dsimp only
  have hh := congrArg (fun A : Matrix (Fin 64) (Fin 3) Source => A.map f)
    (coefficient_identity P s hs e he g)
  rw [Matrix.map_mul] at hh
  have hb : (base P s hs e he g).map f=
      FormalTargetPlane.base
        ((ActualGroupData.A s e he g 1).map RelativeMovingFamily.liftBase)
        ((ActualGroupData.A s e he g 3).map RelativeMovingFamily.liftBase) := by
    ext i j
    fin_cases j <;>
      simp [base,baseWords,entry,FormalTargetPlane.base,FormalTargetPlane.baseWords,
        FormalTargetPlane.rowIndex,← Matrix.map_apply,← Matrix.map_mul,f,lifted_Q]
  constructor
  · funext i
    have h := congrFun (congrFun hh i) (0 : Fin 3)
    simpa [hb,W,extra,extraWords,entry,FormalTargetPlane.rhs,
      FormalTargetPlane.rowIndex,Matrix.mulVec,dotProduct,Matrix.mul_apply,
      ← Matrix.map_apply,← Matrix.map_mul,← MatrixScalarMap.map_neg,f,lifted_Q] using h
  · ext i j
    have h := congrFun (congrFun hh i) j.succ
    fin_cases j <;> simpa [hb,W,extra,extraWords,entry,FormalTargetPlane.extra,
      FormalTargetPlane.extraWords,FormalTargetPlane.rowIndex,Matrix.mul_apply,
      ← Matrix.map_apply,← Matrix.map_mul,f,lifted_Q] using h

end
end Brent.Paper2.Residual.ActualTargetSpanDescent
