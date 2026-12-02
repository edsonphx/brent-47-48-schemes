import Brent.Paper2.Archive.Ambient.SeriesJets

/-! First derivatives of polynomial evaluation and rational fractions.
The equality is algebraic, so it also applies to the original
sparse polynomial data without differentiating a numerical sample. -/
namespace Brent.Paper2.Archive.AmbientChart.SeriesJets
open MvPowerSeries Finsupp
open scoped BigOperators

variable {I : Type*} [DecidableEq I]
abbrev RSeries := MvPowerSeries I Rat

theorem first_eval (i : I) {n : Nat} (x : Fin n → RSeries (I:=I))
    (p : MvPolynomial (Fin n) Rat) :
    first i (MvPolynomial.eval₂Hom C x p)=
      ∑ j : Fin n, MvPolynomial.eval (fun k => constantCoeff (x k))
        (MvPolynomial.pderiv j p)*first i (x j) := by
  classical
  let E : MvPolynomial (Fin n) Rat →+* RSeries (I:=I) := MvPolynomial.eval₂Hom C x
  let ev : MvPolynomial (Fin n) Rat →+* Rat :=
    MvPolynomial.eval (fun k => constantCoeff (x k))
  have hc : constantCoeff.comp E=ev := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [E,ev]
    · intro j; simp [E,ev]
  have hconst (p : MvPolynomial (Fin n) Rat) : constantCoeff (E p)=ev p :=
    DFunLike.congr_fun hc p
  change first i (E p)=∑ j : Fin n, ev (MvPolynomial.pderiv j p)*first i (x j)
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [E,ev,first_C,MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add,first,Finset.sum_add_distrib,add_mul] at hp hq ⊢
    rw [hp,hq]
  | mul_X p j hp =>
    have hX : E (MvPolynomial.X j)=x j := by simp [E]
    have hv : ev (MvPolynomial.X j)=constantCoeff (x j) := by simp [ev]
    have hs : (∑ l : Fin n,ev (MvPolynomial.pderiv l (MvPolynomial.X j))*first i (x l))=
        first i (x j) := by
      rw [Finset.sum_eq_single j]
      · simp [ev]
      · intro l _ hl
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hl)]
      · simp
    simp only [map_mul,hX,first_mul,hconst,hp,MvPolynomial.pderiv_mul,map_add,map_mul,hv,
      add_mul,Finset.sum_add_distrib]
    rw [show (∑ l : Fin n,ev (MvPolynomial.pderiv l p)*constantCoeff (x j)*first i (x l))=
        (∑ l : Fin n,ev (MvPolynomial.pderiv l p)*first i (x l))*constantCoeff (x j) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun l _ => by ring)]
    rw [show (∑ l : Fin n,ev p*ev (MvPolynomial.pderiv l (MvPolynomial.X j))*first i (x l))=
        ev p*first i (x j) by
      rw [← hs,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun l _ => by ring)]
    ring

end Brent.Paper2.Archive.AmbientChart.SeriesJets
