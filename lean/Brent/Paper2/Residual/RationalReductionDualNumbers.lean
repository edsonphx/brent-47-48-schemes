import Brent.Paper2.Residual.RationalReductionArithmetic
import Mathlib.Algebra.DualNumber

/-! Determinant transport for dual numbers with admissible rational
constant and derivative coefficients. The ring homomorphisms are defined
on dual numbers over the exact good-denominator subring, never on all
rational dual numbers. -/
namespace Brent.Paper2.Residual.RationalReduction

private def dualMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun x := ⟨f x.fst,f x.snd⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f x.fst y.fst) (map_add f x.snd y.snd)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul f x.fst y.fst) ?_
    change f (x.fst*y.snd+x.snd*y.fst)=f x.fst*f y.snd+f x.snd*f y.fst
    simp only [map_add,map_mul]

variable {p : Nat} [Fact (Nat.Prime p)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def liftDualMatrix (A : Matrix ι ι (DualNumber Rat))
    (h₀ : ∀ i j, good (p:=p) (A i j).fst)
    (h₁ : ∀ i j, good (p:=p) (A i j).snd) :
    Matrix ι ι (DualNumber (goodSubring p)) :=
  fun i j => ⟨⟨(A i j).fst,h₀ i j⟩,⟨(A i j).snd,h₁ i j⟩⟩

private theorem liftDualMatrix_map (A : Matrix ι ι (DualNumber Rat))
    (h₀ : ∀ i j, good (p:=p) (A i j).fst)
    (h₁ : ∀ i j, good (p:=p) (A i j).snd) :
    (liftDualMatrix A h₀ h₁).map (dualMap (goodSubring p).subtype)=A := by
  apply Matrix.ext
  intro i j
  exact TrivSqZeroExt.ext rfl rfl

private theorem liftDualMatrix_det (A : Matrix ι ι (DualNumber Rat))
    (h₀ : ∀ i j, good (p:=p) (A i j).fst)
    (h₁ : ∀ i j, good (p:=p) (A i j).snd) :
    dualMap (goodSubring p).subtype (liftDualMatrix A h₀ h₁).det=A.det := by
  calc
    _ = ((liftDualMatrix A h₀ h₁).map (dualMap (goodSubring p).subtype)).det :=
      (dualMap (goodSubring p).subtype).map_det _
    _ = _ := congrArg Matrix.det (liftDualMatrix_map A h₀ h₁)

/-- The complete original determinant jet has admissible coefficients
and reduces to the determinant of the prescribed finite-field jet. -/
theorem dual_det_binding (A : Matrix ι ι (DualNumber Rat))
    (B : Matrix ι ι (DualNumber (ZMod p)))
    (h : ∀ i j,
      good (p:=p) (A i j).fst ∧ good (p:=p) (A i j).snd ∧
      red (p:=p) (A i j).fst=(B i j).fst ∧
      red (p:=p) (A i j).snd=(B i j).snd) :
    good (p:=p) A.det.fst ∧ good (p:=p) A.det.snd ∧
      red (p:=p) A.det.fst=B.det.fst ∧ red (p:=p) A.det.snd=B.det.snd := by
  let M := liftDualMatrix A (fun i j => (h i j).1) (fun i j => (h i j).2.1)
  have hQ : dualMap (goodSubring p).subtype M.det=A.det :=
    liftDualMatrix_det A (fun i j => (h i j).1) (fun i j => (h i j).2.1)
  have hm : M.map (dualMap (reductionHom p))=B := by
    apply Matrix.ext
    intro i j
    exact TrivSqZeroExt.ext (h i j).2.2.1 (h i j).2.2.2
  have hP : dualMap (reductionHom p) M.det=B.det := by
    calc
      _ = (M.map (dualMap (reductionHom p))).det :=
        (dualMap (reductionHom p)).map_det _
      _ = _ := congrArg Matrix.det hm
  have hQ₀ := congrArg TrivSqZeroExt.fst hQ
  have hQ₁ := congrArg TrivSqZeroExt.snd hQ
  change (((M.det).fst : goodSubring p) : Rat)=A.det.fst at hQ₀
  change (((M.det).snd : goodSubring p) : Rat)=A.det.snd at hQ₁
  have hP₀ := congrArg TrivSqZeroExt.fst hP
  have hP₁ := congrArg TrivSqZeroExt.snd hP
  change red (p:=p) (((M.det).fst : goodSubring p) : Rat)=B.det.fst at hP₀
  change red (p:=p) (((M.det).snd : goodSubring p) : Rat)=B.det.snd at hP₁
  rw [hQ₀] at hP₀
  rw [hQ₁] at hP₁
  refine ⟨?_,?_,hP₀,hP₁⟩
  · rw [← hQ₀]
    exact ((M.det).fst).property
  · rw [← hQ₁]
    exact ((M.det).snd).property

theorem dual_det_snd_binding (A : Matrix ι ι (DualNumber Rat))
    (B : Matrix ι ι (DualNumber (ZMod p)))
    (h : ∀ i j,
      good (p:=p) (A i j).fst ∧ good (p:=p) (A i j).snd ∧
      red (p:=p) (A i j).fst=(B i j).fst ∧
      red (p:=p) (A i j).snd=(B i j).snd) :
    good (p:=p) A.det.snd ∧ red (p:=p) A.det.snd=B.det.snd :=
  ⟨(dual_det_binding A B h).2.1,(dual_det_binding A B h).2.2.2⟩

end Brent.Paper2.Residual.RationalReduction
