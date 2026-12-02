import Brent.Paper2.ActualGraph
import Mathlib

/-! Exact Bezout certificate for the graph quartic at the rational
specialization A=3, T=5, c=-2275/5696. The cleared quartic and Bezout
polynomials are explicit, so the proof can be checked without a gcd
algorithm or a numerical root solver.

This proves coprimality at the specialization. The generic squarefree
and geometric-integrality transfer (including the function field of
the five common moduli) still requires a separate argument. -/

namespace Brent.Paper2.GraphQuartic
open Polynomial

noncomputable def D : Polynomial Rat :=
  13554441*X^4+54217764*X^3+26449764*X^2-55536000*X

noncomputable def Dprime : Polynomial Rat :=
  54217764*X^3+162653292*X^2+52899528*X-55536000

noncomputable def bezA : Polynomial Rat :=
  -165294546518436*X^2-330589093036872*X-79621010518436

noncomputable def bezB : Polynomial Rat :=
  41323636629609*X^3+123970909888827*X^2+
    18900520943218*X-63746752316000

theorem derivative_D : D.derivative=Dprime := by
  have h2 : C (2 : Rat) = (2 : Polynomial Rat) := by simp only [map_ofNat]
  have h3 : C (3 : Rat) = (3 : Polynomial Rat) := by simp only [map_ofNat]
  have h4 : C (4 : Rat) = (4 : Polynomial Rat) := by simp only [map_ofNat]
  simp [D,Dprime,Polynomial.derivative_add,Polynomial.derivative_sub,
    Polynomial.derivative_mul,Polynomial.derivative_pow,h2,h3,h4] <;> ring

/-- This is an integer polynomial identity, checked by ring arithmetic. -/
theorem bezout : bezA*D+bezB*Dprime=3540239636621376000000 := by
  unfold bezA bezB D Dprime
  ring

theorem anchor_coprime : IsCoprime D D.derivative := by
  let u : Polynomial Rat := Polynomial.C (1/3540239636621376000000 : Rat)
  refine ⟨u*bezA,u*bezB,?_⟩
  rw [derivative_D]
  calc
    _ = u*(bezA*D+bezB*Dprime) := by ring
    _ = u*3540239636621376000000 := by rw [bezout]
    _ = 1 := by
      dsimp [u]
      have hC : C (3540239636621376000000 : Rat) =
          (3540239636621376000000 : Polynomial Rat) := by simp only [map_ofNat]
      rw [← hC,← map_mul]
      norm_num

/-- Binding the cleared quartic to the actual discriminant, pointwise
in the remaining graph variable z, not at finitely many sampled z. -/
theorem anchor_discriminant (z : Rat) :
    (32444416 : Rat)*ActualGraph.delta 3 5 z (-2275/5696)=D.eval z := by
  norm_num [ActualGraph.delta,ActualGraph.κbase,ActualGraph.pencil,D,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow] <;> ring

theorem anchor_discriminant_graph (z : Rat) :
    (32444416 : Rat)*ActualGraph.delta 3 5 z
        (ActualGraph.cgraph 3 5 (-6) (-5/2))=D.eval z := by
  rw [ActualGraph.relative_c]
  exact anchor_discriminant z

end Brent.Paper2.GraphQuartic
