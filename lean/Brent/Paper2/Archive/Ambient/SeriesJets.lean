import Brent.Paper2.Archive.SparseRat
import Brent.FamilyTangents
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! First coefficients in an arbitrary finite multivariate formal ring.
These are exact identities, also when the coefficient ring is nonreduced. -/
namespace Brent.Paper2.Archive.AmbientChart.SeriesJets
open MvPowerSeries Finsupp
open scoped BigOperators

variable {I : Type*} [DecidableEq I] {R : Type*} [CommRing R]
abbrev PS := MvPowerSeries I R

noncomputable def first (i : I) : PS (I:=I) (R:=R) → R :=
  coeff (single i 1)

theorem first_mul (i : I) (f g : PS (I:=I) (R:=R)) :
    first i (f*g)=constantCoeff f*first i g+first i f*constantCoeff g := by
  classical
  unfold first
  rw [coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map]
  have h : Finset.antidiagonal (1 : Nat) = {(0,1),(1,0)} := by decide
  rw [h]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem first_C (i : I) (a : R) : first i (C a)=0 := by
  simp [first,coeff_C,Finsupp.single_eq_zero]

theorem first_X (i j : I) : first i (X j : PS (I:=I) (R:=R))=if i=j then 1 else 0 :=
  coeff_index_single_X j i

noncomputable def jet (i : I) : PS (I:=I) (R:=R) →+* DualNumber R where
  toFun f := ⟨constantCoeff f,first i f⟩
  map_zero' := by ext <;> simp [first]
  map_one' := by ext <;> simp [first,coeff_one,Finsupp.single_eq_zero]
  map_add' f g := by ext <;> simp [first]
  map_mul' f g := by ext <;> simp [first_mul,DualNumber.snd_mul,mul_comm,add_comm]

@[simp] theorem jet_C (i : I) (a : R) :
    jet i (C a : PS (I:=I) (R:=R))=Brent.Jets.constant R a := by
  ext <;> simp [jet,Brent.Jets.constant,first_C]

@[simp] theorem jet_fst (i : I) (a : PS (I:=I) (R:=R)) :
    (jet i a).fst=constantCoeff a := rfl

@[simp] theorem jet_snd (i : I) (a : PS (I:=I) (R:=R)) :
    (jet i a).snd=first i a := rfl

theorem first_eq_of_fraction {K : Type*} [Field K]
    (i : I) (n d a : MvPowerSeries I K) (h : d*a=n)
    (hd : constantCoeff d≠0) :
    first i a=(first i n*constantCoeff d-constantCoeff n*first i d)/(constantCoeff d)^2 := by
  have hc := congrArg constantCoeff h
  have hj := congrArg (first i) h
  rw [map_mul] at hc
  rw [first_mul] at hj
  field_simp [hd]
  linear_combination constantCoeff d*hj-first i d*hc

/-- A polynomial map whose input jets are constant has constant output jet. -/
theorem jet_eval_constant {n : Nat} (i : I) (x : Fin n → MvPowerSeries I Rat)
    (hx : ∀ j, first i (x j)=0) (p : MvPolynomial (Fin n) Rat) :
    first i (MvPolynomial.eval₂Hom C x p)=0 := by
  have h : (jet i).comp (MvPolynomial.eval₂Hom C x)=
      (Brent.Jets.constant Rat).comp (MvPolynomial.eval (fun j => constantCoeff (x j))) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp
    · intro j
      simp only [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
      apply TrivSqZeroExt.ext
      · rfl
      · exact hx j
  have hh := congrArg (fun f : MvPolynomial (Fin n) Rat →+* DualNumber Rat => (f p).snd) h
  exact hh

end Brent.Paper2.Archive.AmbientChart.SeriesJets
