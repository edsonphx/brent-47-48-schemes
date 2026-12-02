import Brent.Paper2.Nonlinear.CubicIdentityNormalized

/-! Physical normalization for C195-E.  The matrices used here are
the original receiving R1, the actual normalized donor shift, and
the skew product fixedK * Omega; no new free physical variables. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicIdentity
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualMixedCubic ActualPureCubic
open ActualCrossReduction CrossComplement
open FixedRulingPolarization CubicHomogeneousPolarization ActualCubic
open PhysicalReference (refR refU refB)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def axisH (b : GraphBase K) (g : Fin 2) : M4 (K:=K) := block (R b.physical 1) g
def axisF (b : GraphBase K) (g : Fin 2) : M4 (K:=K) :=
  block (fixedK b) g*block (Om b.physical) g
def axisShift (b : GraphBase K) (x : K) (g : Fin 2) : M4 (K:=K) :=
  block (shift (X b) x) g
def axisSigma (b : GraphBase K) (g : Fin 2) : K :=
  SkewProduct.s (entries (block (fixedK b) g)) (entries (block (Om b.physical) g))

theorem axisH_unit (b : GraphBase K) (hR : (R b.physical 1).det ≠ 0)
    (g : Fin 2) : (axisH b g).det ≠ 0 :=
  block_det_ne _ (receiver_even _ _ (by decide)) hR g

theorem axisH_common (b : GraphBase K) (u : UnitOpen b.physical) :
    (axisH b 0).det=(axisH b 1).det := by
  have h : balanced (R b.physical 1) := by
    simpa using balanced_receiver_pencil b.physical u 0 1
  exact h

theorem axisShift_unit (b : GraphBase K) (hd : (D b.physical 1).det ≠ 0)
    (x : K) (hx : (shift (X b) x).det ≠ 0) (g : Fin 2) :
    (axisShift b x g).det ≠ 0 :=
  block_det_ne _ (shift_even b hd x) hx g

theorem axisShift_difference (b : GraphBase K) (l m : K) (g : Fin 2) :
    axisShift b m g=axisShift b l g+(m-l) • (1 : M4 (K:=K)) := by
  unfold axisShift
  rw [shifted_block,shifted_block]
  module

theorem axisF_unit (b : GraphBase K)
    (hd : (D b.physical 1).det ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (g : Fin 2) : (axisF b g).det ≠ 0 := by
  unfold axisF
  rw [Matrix.det_mul]
  exact mul_ne_zero
    (block_det_ne _ (fixedK_even b hd hR hO) (fixedK_unit b hd hQ hR hO) g)
    (block_det_ne _ (omega_even _) hO g)

theorem axisF_quadratic (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (g : Fin 2) :
    physicalRho b g • inv (axisF b g)=
        axisSigma b g • (1 : M4 (K:=K))-axisF b g ∧
      Matrix.trace (axisF b g)=2*axisSigma b g ∧
      (axisF b g).det=(physicalRho b g)^2 := by
  have hOs : (block (Om b.physical) g).transpose= -block (Om b.physical) g := by
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  exact skew_product_trace_inverse (block (fixedK b) g) (block (Om b.physical) g)
    (fixedK_block_skew b u hd hc hr hR hO g) hOs (axisF_unit b hd hQ hR hO g)

theorem refU_normalized_full (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hL : (Lfull b x).det ≠ 0) (hx : (shift (X b) x).det ≠ 0) :
    refU b x=inv (shift (X b) x)*(fixedK b*Om b.physical)*R b.physical 1 := by
  have hg : fixedGauge b*Om b.physical*R b.physical 1=1 := by
    unfold fixedGauge
    rw [mul_assoc (inv (R b.physical 1)) (inv (Om b.physical)),
      inv_left _ hO,mul_one,inv_left _ hR]
  calc
    _ = refU b x*(fixedGauge b*Om b.physical*R b.physical 1) := by rw [hg,mul_one]
    _ = (refU b x*fixedGauge b)*(Om b.physical*R b.physical 1) := by noncomm_ring
    _ = _ := by rw [refU_fixed_gauge b u hd x hL hx]; noncomm_ring

theorem refU_normalized_block (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hL : (Lfull b x).det ≠ 0) (hx : (shift (X b) x).det ≠ 0)
    (g : Fin 2) :
    block (refU b x) g=inv (axisShift b x g)*axisF b g*axisH b g := by
  have he := even_inv (shift_even b hd x) hx
  have hk := fixedK_even b hd hR hO
  unfold axisShift axisF axisH
  rw [refU_normalized_full b u hd hR hO x hL hx,
    block_mul _ _ (even_mul he (even_mul hk (omega_even _))),
    block_mul _ _ he,block_mul _ _ hk,← block_inv _ (shift_even b hd x) hx g]

theorem normalized_det (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hx : (shift (X b) x).det ≠ 0) (g : Fin 2) :
    (inv (axisShift b x g)*axisF b g).det*(axisShift b x g).det=
      (physicalRho b g)^2 := by
  have ht := axisShift_unit b hd x hx g
  have h := congrArg Matrix.det (inv_left (axisShift b x g) ht)
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [Matrix.det_mul,(axisF_quadratic b u hd hc hr hQ hR hO g).2.2]
  linear_combination (physicalRho b g)^2*h

theorem normalized_det_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hx : (shift (X b) x).det ≠ 0) (hRx : (refR b x).det ≠ 0) :
    (inv (axisShift b x 0)*axisF b 0).det=
      (inv (axisShift b x 1)*axisF b 1).det := by
  have h0 := normalized_det b u hd hc hr hQ hR hO x hx 0
  have h1 := normalized_det b u hd hc hr hQ hR hO x hx 1
  have hs : (axisShift b x 0).det=(axisShift b x 1).det :=
    blockF_common b u hd hR hO x
  rw [hs,rho_common b u hd hc hr hR hO x hRx] at h0
  exact mul_right_cancel₀ (axisShift_unit b hd x hx 1) (h0.trans h1.symm)

theorem normalized_det_refB (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hx : (shift (X b) x).det ≠ 0)
    (hRx : (refR b x).det ≠ 0) (hLx : (Lfull b x).det ≠ 0) (g : Fin 2) :
    (inv (axisShift b x g)*axisF b g).det=physicalRho b g*refB b x := by
  have h := normalized_det b u hd hc hr hQ hR hO x hx g
  have hb := rho_refB b u x hd hc hr hR hO hRx hLx g
  change (axisShift b x g).det*refB b x=physicalRho b g at hb
  apply mul_right_cancel₀ (axisShift_unit b hd x hx g)
  linear_combination h-physicalRho b g*hb

theorem trace_intertwiner (A N : M8 (K:=K)) (he : even A)
    (hN : (blockAt N 0 1).det ≠ 0) (hc : Commute A N) :
    Matrix.trace (block A 0)=Matrix.trace (block A 1) := by
  have hw := congrArg (fun M : M8 => blockAt M 0 1) hc.eq
  rw [blockAt_mul,blockAt_mul,off_zero A he 0 1 (by decide),
    zero_mul,mul_zero,add_zero,zero_add] at hw
  let E := blockAt N 0 1
  change block A 0*E=E*block A 1 at hw
  calc
    _ = Matrix.trace ((block A 0*E)*inv E) := by rw [mul_assoc,inv_right _ hN,mul_one]
    _ = Matrix.trace ((E*block A 1)*inv E) := by rw [hw]
    _ = Matrix.trace (inv E*(E*block A 1)) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← mul_assoc,inv_left _ hN,one_mul]

theorem axisShift_inverse_trace_common {b : GraphBase K} {v : Input K}
    {l m : K} (o : OpenChart b v l m) (x : K)
    (hx : (shift (X b) x).det ≠ 0) :
    Matrix.trace (inv (axisShift b x 0))=Matrix.trace (inv (axisShift b x 1)) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hX := X_commutes b o.graph.physical o.donor
  have hS : Commute (intertwiner b) (shift (X b) x) := by
    unfold shift
    exact hX.add_right (DonorCompatibility.commute_smul _ _ _
      (DonorCompatibility.commute_one _))
  have hI := DonorCompatibility.commute_inverse _ _ hx hS
  have h := trace_intertwiner _ _ (even_inv (shift_even b hd x) hx) o.intertwiner hI.symm
  unfold axisShift
  rw [block_inv _ (shift_even b hd x) hx 0,block_inv _ (shift_even b hd x) hx 1]
  exact h

theorem normalized_pure_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det ≠ 0) (hc : cgDen b.physical ≠ 0)
    (hr : b.r ≠ 0) (hQ : (Q b).det ≠ 0)
    (hR : (R b.physical 1).det ≠ 0) (hO : (Om b.physical).det ≠ 0)
    (x : K) (hx : (shift (X b) x).det ≠ 0)
    (hRx : (refR b x).det ≠ 0) (hLx : (Lfull b x).det ≠ 0) :
    Matrix.trace (inv (axisF b 0)*axisShift b x 0)=
      Matrix.trace (inv (axisF b 1)*axisShift b x 1) := by
  let C (g : Fin 2) := inv (axisShift b x g)*axisF b g
  have hC (g : Fin 2) : (C g).det ≠ 0 := by
    dsimp [C]
    rw [Matrix.det_mul]
    exact mul_ne_zero (inv_det_ne _ (axisShift_unit b hd x hx g))
      (axisF_unit b hd hQ hR hO g)
  have hcoeff (g : Fin 2) :
      homogeneous (axisH b g) (block (refU b x) g)=
        (axisH b g).det*((C g).det*Matrix.trace (inv (axisF b g)*axisShift b x g)) := by
    have hU : block (refU b x) g=C g*axisH b g :=
      refU_normalized_block b u hd hR hO x hLx hx g
    have h := homogeneous_right_mul (1 : M4 (K:=K)) (C g) (axisH b g)
    rw [one_mul,← hU] at h
    have ht := homogeneous_trace (1 : M4 (K:=K)) (C g) (hC g)
    have hi : inv (C g)=inv (axisF b g)*axisShift b x g := by
      apply inv_of_right
      dsimp [C]
      calc
        _ = inv (axisShift b x g)*(axisF b g*inv (axisF b g))*axisShift b x g := by noncomm_ring
        _ = _ := by rw [inv_right _ (axisF_unit b hd hQ hR hO g),mul_one,
          inv_left _ (axisShift_unit b hd x hx g)]
    rw [mul_one,hi] at ht
    rw [ht] at h
    exact h
  have hp := pure_polarization b u hd hc hr x hRx hLx
  change homogeneous (axisH b 0) (block (refU b x) 0)=
    homogeneous (axisH b 1) (block (refU b x) 1) at hp
  rw [hcoeff 0,hcoeff 1,axisH_common b u,
    show (C 0).det=(C 1).det from normalized_det_common b u hd hc hr hQ hR hO x hx hRx] at hp
  exact mul_left_cancel₀ (hC 1) (mul_left_cancel₀ (axisH_unit b hR 1) hp)

end
end Brent.Paper2.Nonlinear.Receiving.CubicIdentity
