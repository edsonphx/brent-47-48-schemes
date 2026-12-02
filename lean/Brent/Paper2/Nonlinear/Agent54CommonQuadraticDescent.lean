import Brent.Paper2.Nonlinear.Agent38ComplementBindingClearing
import Brent.Paper2.Nonlinear.Agent35CrossComplementJet

/-! Final descent for the actual C195-G common quadratic.

A single nonstationary graph-root jet suffices after the two graph
zeros. The full polynomial vanishes, not merely its value on the
graph. Both original pure-axis matrices are then recovered by
canceling the actual fixed gauge, block by block. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating
open ActualDonorCancellation ActualCrossReduction
open Agent26CrossBoundary FirstJetPath
open PhysicalReference (refB rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Exact reconstruction of the actual quadratic from one graph jet.
The graph roots and the later moving roots need not be the same. -/
theorem agent54_entry_reconstruct (b : GraphBase K)
    (h g k : Fin 2) (i j : Fin 4) (a d : K)
    (hne : a ≠ d) (hs : a+d = -cg b.physical)
    (ha : qscalar b a=0) (hd : qscalar b d=0)
    (hfa : (actualCommonPoly b h g k i j).eval a=0)
    (hfd : (actualCommonPoly b h g k i j).eval d=0)
    (hu : 1+rulingRatio b*a ≠ 0) :
    actualCommonPoly b h g k i j =
      graphPoly b * Polynomial.C
        (-(rootDot (rulingRatio b) a d *
          (actualCommonPoly b h g k i j).derivative.eval a) /
          (1+rulingRatio b*a)) := by
  let f := actualCommonPoly b h g k i j
  obtain ⟨c,hc⟩ := graph_factor b f a d hne ha hd
    (actualCommonPoly_degree b h g k i j) hfa hfd
  have he := graph_factor_derivative b f c (rulingRatio b) a d hc hne hs
  change f = graphPoly b * Polynomial.C
    (-(rootDot (rulingRatio b) a d * f.derivative.eval a) /
      (1+rulingRatio b*a))
  rw [he]
  have hcoeff : (- (-(1+rulingRatio b*a)*c)) /
      (1+rulingRatio b*a) = c := by
    field_simp [hu] <;> ring
  rw [hcoeff]
  exact hc

/-- One actual graph jet kills the proportionality constant in every
entry. No second derivative or generic diagonal condition is needed. -/
theorem agent54_commonPoly_zero_of_one_jet (b : GraphBase K)
    (h g k : Fin 2) (a d : K)
    (hne : a ≠ d) (hs : a+d = -cg b.physical)
    (ha : qscalar b a=0) (hd : qscalar b d=0)
    (hu : 1+rulingRatio b*a ≠ 0)
    (hfa : ∀ i j, (actualCommonPoly b h g k i j).eval a=0)
    (hfd : ∀ i j, (actualCommonPoly b h g k i j).eval d=0)
    (hjet : ∀ i j, (commonJet (actualAxisData b h g k) (rulingRatio b)
      (-(cg b.physical+b.A*rulingRatio b)) a
      (rootDot (rulingRatio b) a d) i j).snd=0) :
    actualCommonPoly b h g k=0 := by
  ext i j
  have hj := hjet i j
  rw [commonJet_exact] at hj
  change rootDot (rulingRatio b) a d *
    (actualCommonPoly b h g k i j).derivative.eval a=0 at hj
  rw [agent54_entry_reconstruct b h g k i j a d hne hs ha hd
    (hfa i j) (hfd i j) hu, hj]
  simp

/-- The four 4x4 blocks determine the original 8x8 matrix. -/
theorem agent54_blocks_zero (T : M8 (K:=K))
    (hz : ∀ g k : Fin 2, blockAt T g k=0) : T=0 := by
  ext i j
  have he := congrFun (congrFun
    (hz (Fin.ofNat 2 (i.val/4)) (Fin.ofNat 2 (j.val/4)))
    (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  fin_cases i <;> fin_cases j <;> exact he

/-- Cancel the actual fixed gauge and each nonzero ruling scalar,
without assuming a cancellation rule in a quotient ring. -/
theorem agent54_gauged_blocks_zero (b : GraphBase K) (T : M8 (K:=K))
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (w : Fin 2 → K) (hw : ∀ g, w g≠0)
    (hz : ∀ g k : Fin 2, w g •
      blockAt (Om b.physical*(T*fixedGauge b)) g k=0) : T=0 := by
  have H : Om b.physical*(T*fixedGauge b)=0 := by
    apply agent54_blocks_zero
    intro g k
    ext i j
    have he := congrFun (congrFun (hz g k) i) j
    change w g * blockAt (Om b.physical*(T*fixedGauge b)) g k i j=0 at he
    exact (mul_eq_zero.mp he).resolve_left (hw g)
  have HL : T*fixedGauge b=0 := by
    have he := congrArg (fun M : M8 (K:=K) => inv (Om b.physical)*M) H
    rw [← mul_assoc,inv_left _ hO,one_mul,mul_zero] at he
    exact he
  have he := congrArg (fun M : M8 (K:=K) => M*inv (fixedGauge b)) HL
  rw [mul_assoc,inv_right _ (fixedGauge_unit b hR hO),mul_one,zero_mul] at he
  exact he

/-- Exact reverse direction of the physical complementary-minor
binding. This removes both pure-axis premises once the common
polynomial has been killed, at arbitrary regular moving roots. -/
theorem agent54_axes_of_commonPoly_zero
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hE : (ActualCubic.chartCoeff b l m).cdd =
      refB b m*(ActualCubic.chartCoeff b l m).c)
    (hEs : (ActualCubic.chartCoeff b m l).cdd =
      refB b l*(ActualCubic.chartCoeff b m l).c)
    (hz : ∀ g k : Fin 2, actualCommonPoly b h g k=0) :
    leftMatrix b v l m h 0=0 ∧ rightMatrix b v l m h 1=0 := by
  constructor
  · apply agent54_gauged_blocks_zero b _ hR hO
      (fun g => actualAxisFactor b l g) (actualAxisFactor_unit o)
    intro g k
    rw [← actualCommonPoly_eval_left o h g k hR hO he hq hE,hz g k]
    simp
  · apply agent54_gauged_blocks_zero b _ hR hO
      (fun g => actualAxisFactor b m g) (actualAxisFactor_unit o.swapped)
    intro g k
    rw [← actualCommonPoly_eval_right o h g k hR hO he hq hEs,hz g k]
    simp

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
