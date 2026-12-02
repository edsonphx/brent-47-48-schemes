import Brent.Paper2.Nonlinear.FirstJetCoefficient

/-! The original eta-weight binding, independent of physical jet transport. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetPhysical
open PhysicalSource GraphReflection DonorDivisionPolynomial
open FirstJetSlots FirstJetCoefficient
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem Ytotal_binding (p : Base K) (i : Fin 4) (h : Fin 2) :
    Ytotal p i h=6*(
      graphEntry p 3 i*(adj (NN p)*Jgraph p*etaNumer p) 0 h-
      graphEntry p 2 i*(adj (NN p)*Jgraph p*etaNumer p) 1 h) := by
  have hE:=eta_slots p
  have he : ∑ j : Fin 4,slot p j •
      (adj (NN p)*Jgraph p*etaSlot p j)=
      (6 : K) • (adj (NN p)*Jgraph p*etaNumer p) := by
    calc
      _ = (adj (NN p)*Jgraph p)*(∑ j : Fin 4,slot p j • etaSlot p j) := by
        simp [Matrix.mul_sum,Matrix.mul_smul]
      _ = _ := by rw [← hE,Matrix.mul_smul]
  have a:=congrFun (congrFun he 0) h
  have d:=congrFun (congrFun he 1) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at a d
  simp [Ytotal,etaWeight,Fin.sum_univ_succ] at a d ⊢
  linear_combination graphEntry p 3 i*a-graphEntry p 2 i*d

end Brent.Paper2.Nonlinear.Receiving.FirstJetPhysical
