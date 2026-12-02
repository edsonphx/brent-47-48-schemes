import Brent.Paper2.Nonlinear.Agent104DerivativeClosureRank

/-! Agent 107: exact cubic-degree obligations for the moving reduction.
The pure terms of the raw cross numerator vanish before any specialization.
The opposite mixed term is reduced to a denominator-free dual identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
open PhysicalSource FirstJetPath Agent26CrossBoundary
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem moving_raw_pure_zero (b : GraphBase K) (p l m : K)
    (h s : Fin 2) (i j : Fin 8) :
    (movingRaw b p l m h s i j).ccc = 0 ∧
    (movingRaw b p l m h s i j).ddd = 0 := by
  fin_cases s <;>
    simp [movingRaw,ringComm,ringDiff,ringTriple,movingEvenAffine,movingInverseAffine]

/-- The opposite mixed term vanishes exactly when the two mixed
coefficients are proportional with the actual common pivot. -/
theorem reduceJet_cdd_iff (n q : CubicReduction.Coeff (DualNumber K))
    (hq : q.ccd.fst ≠ 0) :
    (reduceJet n q).cdd = 0 ↔ n.cdd*q.ccd = n.ccd*q.cdd := by
  let k := scalarJetInv q.ccd.fst q.ccd.snd
  have hi : q.ccd*k = 1 := by
    have he : q.ccd=(⟨q.ccd.fst,q.ccd.snd⟩ : DualNumber K) := by
      apply TrivSqZeroExt.ext <;> rfl
    change q.ccd*scalarJetInv q.ccd.fst q.ccd.snd=1
    conv_lhs => rw [he]
    exact scalarJetInv_mul _ _ hq
  change n.cdd-(n.ccd*k)*q.cdd=0 ↔ n.cdd*q.ccd=n.ccd*q.cdd
  constructor
  · intro hz
    have hh := sub_eq_zero.mp hz
    calc
      n.cdd*q.ccd = ((n.ccd*k)*q.cdd)*q.ccd := by rw [hh]
      _ = (n.ccd*q.cdd)*(q.ccd*k) := by ring
      _ = n.ccd*q.cdd := by rw [hi,mul_one]
  · intro hz
    apply sub_eq_zero.mpr
    calc
      n.cdd = (n.cdd*q.ccd)*k := by rw [mul_assoc,hi,mul_one]
      _ = (n.ccd*k)*q.cdd := by rw [hz]; ring

/-- Precisely the remaining degree obligations after the physical
pivot unit and raw pure terms have been established. No field
specialization is used to infer dual vanishing. -/
theorem moving_reduced_degree_of_cubic_and_mixed (b : GraphBase K) (p l m : K)
    (h s : Fin 2) (i j : Fin 8)
    (hq : (ActualCubic.chartCoeff b l m).ccd ≠ 0)
    (hp : (movingCubic b p l m).ccc=0 ∧ (movingCubic b p l m).ddd=0)
    (hm : (movingRaw b p l m h s i j).cdd*(movingCubic b p l m).ccd =
      (movingRaw b p l m h s i j).ccd*(movingCubic b p l m).cdd) :
    let n := movingReduced b p l m h s i j
    n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 := by
  have hr := moving_raw_pure_zero b p l m h s i j
  have he := congrArg CubicReduction.Coeff.ccd (movingCubic_fst b p l m)
  change (movingCubic b p l m).ccd.fst=(ActualCubic.chartCoeff b l m).ccd at he
  have hu : (movingCubic b p l m).ccd.fst ≠ 0 := he.symm ▸ hq
  refine ⟨?_, movingReduced_ccd_zero b p l m h s i j hq, ?_, ?_⟩
  · simp [movingReduced,reduceJet,CubicReduction.subtractMultiple,hr.1,hp.1]
  · exact (reduceJet_cdd_iff _ _ hu).mpr hm
  · simp [movingReduced,reduceJet,CubicReduction.subtractMultiple,hr.2,hp.2]

end
end Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
