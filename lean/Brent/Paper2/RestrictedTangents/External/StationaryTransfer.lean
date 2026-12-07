import Brent.Paper2.RestrictedTangents.External.MarkedLower
import Brent.Paper2.Residual.ModularMinor

/-! Characteristic-zero transfer for the stationary-quartet obstruction.
Four common core pivots remove the residual four-dimensional kernel of
each gauge-fixed modular system. The augmented integer matrix is then
injective over Q by its nonzero modular minor. No large additional rank
certificate and no reduction map from Q to F_3 is used. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent
open scoped BigOperators
noncomputable section

def corePivot : Fin 4 → Fin 2304 := ![144,160,176,384]

def constrained (g : Gauge) (F : Finset (Fin 48)) (x : Fin 2304) : Prop :=
  coordinateTerm x ∈ F ∨ (∃ z, gaugeCoord g z = x) ∨ (∃ j, corePivot j = x)

local instance (g : Gauge) (F : Finset (Fin 48)) (x : Fin 2304) :
    Decidable (constrained g F x) := by
  unfold constrained
  infer_instance

def constrainedMatrix (p : IntPoint) (g : Gauge) (F : Finset (Fin 48)) :
    Matrix (Fin 4096 ⊕ Fin 2304) (Fin 2304) Int := by
  classical
  exact fun e x => match e with
    | .inl k => ambientJacobian p k x
    | .inr y => if constrained g F y ∧ y = x then 1 else 0

section Field
variable {K : Type*} [Field K]

theorem constrained_left (p : IntPoint) (g : Gauge) (F : Finset (Fin 48))
    (v : Fin 2304 → K) (e : Fin 4096) :
    ((constrainedMatrix p g F).map (Int.castRingHom K)).mulVecLin v (.inl e) =
      ((ambientJacobian p).map (Int.castRingHom K)).mulVecLin v e := rfl

theorem constrained_right (p : IntPoint) (g : Gauge) (F : Finset (Fin 48))
    (v : Fin 2304 → K) (x : Fin 2304) :
    ((constrainedMatrix p g F).map (Int.castRingHom K)).mulVecLin v (.inr x) =
      if constrained g F x then v x else 0 := by
  classical
  by_cases h : constrained g F x <;>
    simp [constrainedMatrix,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,h,
      ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem mem_constrained_kernel (p : IntPoint) (g : Gauge)
    (F : Finset (Fin 48)) (v : Fin 2304 → K) :
    v ∈ LinearMap.ker ((constrainedMatrix p g F).map (Int.castRingHom K)).mulVecLin ↔
      v ∈ LinearMap.ker ((ambientJacobian p).map (Int.castRingHom K)).mulVecLin ∧
      ∀ x, constrained g F x → v x = 0 := by
  classical
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · funext e
      simpa only [constrained_left,Pi.zero_apply] using congrFun h (Sum.inl e)
    · intro x hx
      simpa only [constrained_right,if_pos hx,Pi.zero_apply] using
        congrFun h (Sum.inr x)
  · rintro ⟨hJ,hx⟩
    funext e
    cases e with
    | inl k => simpa only [constrained_left,Pi.zero_apply] using congrFun hJ k
    | inr x =>
      rw [constrained_right,Pi.zero_apply]
      by_cases h : constrained g F x
      · simp only [if_pos h,hx x h]
      · simp only [if_neg h]

end Field

/-- The four certified core directions are the entire coefficient
kernel once a stationary quartet of rank at least 51 is imposed. -/
theorem quartet_coefficient_span (B : Basis55) (F : Finset (Fin 48))
    (hF : F ⊆ externalTerms) (hr : 51 ≤ (projection B F).rank)
    (d : Fin 4 → Fin 55 → F3) (hd : LinearIndependent F3 d)
    (hz : ∀ j x, coordinateTerm x ∈ externalTerms → expand B (d j) x = 0) :
    Submodule.span F3 (Set.range d) =
      LinearMap.ker (projection B F).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_projection_kernel B F _).mpr (fun x hx => hz j x (hF hx))
  · rw [finrank_span_eq_card hd,Fintype.card_fin]
    have h := projection_rank_add_nullity B F
    omega

def corePivotMatrix (B : Basis55) (d : Fin 4 → Fin 55 → F3) :
    Matrix (Fin 4) (Fin 4) F3 := fun j k => expand B (d j) (corePivot k)

theorem modular_constrained_zero (p : IntPoint) (g : Gauge) (B : Basis55)
    (F : Finset (Fin 48)) (hF : F ⊆ externalTerms)
    (hr : 51 ≤ (projection B F).rank)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ j z, basisVector B j (gaugeCoord g z) = 0)
    (hspan : Submodule.span F3 (Set.range (fullVector p g B)) = actualKernel p)
    (d : Fin 4 → Fin 55 → F3) (hd : LinearIndependent F3 d)
    (hz : ∀ j x, coordinateTerm x ∈ externalTerms → expand B (d j) x = 0)
    (hp : (corePivotMatrix B d).det ≠ 0)
    (v : Ambient)
    (hv : v ∈ LinearMap.ker
      ((constrainedMatrix p g F).map (Int.castRingHom F3)).mulVecLin) :
    v = 0 := by
  classical
  obtain ⟨hJ,hcoords⟩ := (mem_constrained_kernel p g F v).mp hv
  obtain ⟨a,ha⟩ := gauge_fixed_expand p g B hg hb hspan v hJ
    (fun z => hcoords _ (Or.inr (Or.inl ⟨z,rfl⟩)))
  have hstat : a ∈ LinearMap.ker (projection B F).mulVecLin := by
    apply (mem_projection_kernel B F a).mpr
    intro x hx
    rw [← ha]
    exact hcoords x (Or.inl hx)
  let N : Matrix (Fin 55) (Fin 4) F3 := fun k j => d j k
  have hrange : LinearMap.range N.mulVecLin =
      LinearMap.ker (projection B F).mulVecLin := by
    rw [Matrix.range_mulVecLin]
    exact quartet_coefficient_span B F hF hr d hd hz
  have hmem : a ∈ LinearMap.range N.mulVecLin := by rwa [hrange]
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp hmem
  have hc' (k : Fin 55) : a k = ∑ j : Fin 4, d j k * c j := by
    exact (congrFun hc k).symm
  have hsum (x : Fin 2304) : expand B a x =
      ∑ j : Fin 4, c j * expand B (d j) x := by
    simp only [expand,hc',Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hrel : (∑ j : Fin 4, c j • (corePivotMatrix B d).row j) = 0 := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.row,corePivotMatrix,
      Pi.zero_apply]
    rw [← hsum,← ha]
    exact hcoords _ (Or.inr (Or.inr ⟨k,rfl⟩))
  have hc0 : ∀ j, c j = 0 :=
    Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_det_ne_zero hp) c hrel
  funext x
  rw [ha,hsum]
  simp [hc0]

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Each of these determinants is only 4 by 4. Their entries are obtained
-- from the existing packed coefficient directions, not from a new minor.
theorem quarter_core_pivots :
    (corePivotMatrix QuarterBasis.vector QuarterCore.directions).det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.det_fin_three]
  decide +kernel

theorem two_core_pivots :
    (corePivotMatrix TwoBasis.vector TwoCore.directions).det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.det_fin_three]
  decide +kernel

theorem quarter_modular_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (v : Ambient)
    (hv : v ∈ LinearMap.ker ((constrainedMatrix QuarterKernel.source
      QuarterBasis.gauge F).map (Int.castRingHom F3)).mulVecLin) : v = 0 :=
  modular_constrained_zero QuarterKernel.source QuarterBasis.gauge QuarterBasis.vector F
    ((quartet_shape i F hF).2.trans (line_external i))
    (QuarterCover.rank_of_mem i F hF) QuarterLower.nonzero_gauge
    QuarterLower.zero_gauge QuarterLower.kernel_span QuarterCore.directions
    QuarterCore.independent QuarterCore.zero_external quarter_core_pivots v hv

theorem two_modular_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (v : Ambient)
    (hv : v ∈ LinearMap.ker ((constrainedMatrix TwoKernel.source
      TwoBasis.gauge F).map (Int.castRingHom F3)).mulVecLin) : v = 0 :=
  modular_constrained_zero TwoKernel.source TwoBasis.gauge TwoBasis.vector F
    ((quartet_shape i F hF).2.trans (line_external i))
    (TwoCover.rank_of_mem i F hF) TwoLower.nonzero_gauge
    TwoLower.zero_gauge TwoLower.kernel_span TwoCore.directions
    TwoCore.independent TwoCore.zero_external two_core_pivots v hv

/-- Injectivity modulo 3 implies injectivity over Q for the same integer
matrix. Only the existence of a nonzero full-column minor is used. -/
theorem int_kernel_zero_rat {m : Type*} [Fintype m]
    (M : Matrix m (Fin 2304) Int)
    (hm : ∀ v, v ∈ LinearMap.ker (M.map (Int.castRingHom F3)).mulVecLin → v = 0)
    (v : Fin 2304 → Rat)
    (hv : v ∈ LinearMap.ker (M.map (Int.castRingHom Rat)).mulVecLin) : v = 0 := by
  classical
  let A := M.map (Int.castRingHom F3)
  let Q := M.map (Int.castRingHom Rat)
  have hk : LinearMap.ker A.mulVecLin = ⊥ := by
    apply le_antisymm
    · intro w hw
      exact (Submodule.mem_bot F3).mpr (hm w hw)
    · exact bot_le
  have h3 := A.mulVecLin.finrank_range_add_finrank_ker
  have hr3 : 2304 ≤ A.rank := by
    rw [hk,finrank_bot,add_zero] at h3
    simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using h3.ge
  obtain ⟨f,g,hfg⟩ := Census.Minors.exists_minor_ne_zero A (n:=2304) hr3
  have hi : ((M.submatrix f g).map (Int.castRingHom F3)).det ≠ 0 := hfg
  have hq : (Q.submatrix f g).det ≠ 0 :=
    Residual.ModularMinor.det_rat_ne_zero_of_int _
      (Residual.ModularMinor.det_int_ne_zero_of_modular _ hi)
  have hrq : 2304 ≤ Q.rank := by
    by_contra h
    exact hq (Census.Minors.det_submatrix_eq_zero Q f g (by omega))
  have hnull : Q.rank + Module.finrank Rat (LinearMap.ker Q.mulVecLin) = 2304 := by
    simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      Q.mulVecLin.finrank_range_add_finrank_ker
  have hzero : Module.finrank Rat (LinearMap.ker Q.mulVecLin) = 0 := by omega
  have hbot : LinearMap.ker Q.mulVecLin = ⊥ := by
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [finrank_bot,hzero]
  change v ∈ LinearMap.ker Q.mulVecLin at hv
  rw [hbot] at hv
  exact (Submodule.mem_bot Rat).mp hv

theorem quarter_rational_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (v : Fin 2304 → Rat)
    (hv : v ∈ LinearMap.ker ((constrainedMatrix QuarterKernel.source
      QuarterBasis.gauge F).map (Int.castRingHom Rat)).mulVecLin) : v = 0 :=
  int_kernel_zero_rat _ (quarter_modular_zero i F hF) v hv

theorem two_rational_zero (i : Fin 4) (F : Finset (Fin 48))
    (hF : F ∈ quartets i) (v : Fin 2304 → Rat)
    (hv : v ∈ LinearMap.ker ((constrainedMatrix TwoKernel.source
      TwoBasis.gauge F).map (Int.castRingHom Rat)).mulVecLin) : v = 0 :=
  int_kernel_zero_rat _ (two_modular_zero i F hF) v hv

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.quarter_rational_zero
#print axioms Brent.Paper2.RestrictedTangents.External.two_rational_zero
