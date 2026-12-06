import Brent.Paper2.Nonlinear.RegularOrderedRootJet
import Brent.Paper2.Nonlinear.RegularPolynomialTransport

/-! Exact fixed-coefficient polynomial evaluation through the existing
ordered-root localization. No coefficientwise residue conditions or
new coefficient ring are needed. -/
namespace Brent.Paper2.Nonlinear.RegularOrderedRootJet
open RankSource RankGraph CrossRigidityFixedField
open GraphRankLocal (L)
open Receiving Receiving.CrossBoundary
open Receiving.CrossRulingJet (constantHom)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- One regular lift of a polynomial evaluation transports its entire
first jet, even if a chosen coefficient denominator vanishes at the mark. -/
theorem localJet_fixed_polynomial (a x : Local o) (p : Polynomial F6)
    (h : emb o a=p.eval₂ intoK (emb o x)) :
    localJet o a=p.eval₂ (constantHom.comp (intoGraph o)) (localJet o x) := by
  apply RegularPolynomialTransport.polynomial_evaluation
    ((algebraMap P (Local o)).comp includePoly) (emb o) (localJet o)
    intoK (constantHom.comp (intoGraph o))
  · intro d
    rw [RingHom.comp_apply,emb_of_poly,intoK,IsFractionRing.lift_algebraMap]
    rfl
  · intro d
    exact localJet_fixed_poly o d
  · exact emb_inj o
  · exact h

/-- The actual archived common polynomial is defined over the fixed
six-variable field. Its full regular evaluation suffices; no separate
regularity premises for the complementary coefficients remain. -/
theorem localJet_common_polynomial (a x : Local o) (h g k : Fin 2) (i j : Fin 4)
    (ha : emb o a=(Receiving.CrossComplement.actualCommonPoly
      base h g k i j).eval (emb o x)) :
    localJet o a=(Receiving.CrossComplement.actualCommonPoly
      (GraphRankPhysical.physicalBase o) h g k i j).eval₂ constantHom (localJet o x) := by
  have he : emb o a=(Receiving.CrossComplement.actualCommonPoly
      fixedBase h g k i j).eval₂ intoK (emb o x) := by
    rw [← Polynomial.eval_map,fixedPolynomial]
    exact ha
  rw [← graphPolynomial o h g k i j,Polynomial.eval₂_map]
  exact localJet_fixed_polynomial o a x _ he

end
end Brent.Paper2.Nonlinear.RegularOrderedRootJet
