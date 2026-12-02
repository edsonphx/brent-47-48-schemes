import Brent.Paper2.Nonlinear.Agent39GraphZerosChart
import Brent.Paper2.Nonlinear.ActualOddRulingDegree

/-! Both ordered graph-diagonal numerator evaluations, using the
same cubic reduction as the coefficient kernel. These are physical
evaluation rows, not assertions that the pure-axis coefficients vanish. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
open PhysicalSource CubicBalance ActualCubic ActualCrossReduction
open FirstJetPath (diagonalInput)
open PhysicalReference (refR refU refJ0 refJ1)
open ActualNumerators
open ActualOddRulingDegree (oddRightCoeff)
open Agent26CrossBoundary (cross_smul_middle cross_smul_last)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem diagonal_right_reduced {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b m).det≠0)
    (hq : (chartCoeff b l m).ccd≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h : Fin 2) :
    evalFive (rightMatrix b (diagonalInput b) l m h) (coord b l) (coord b m)=0 := by
  rw [← right_eval o hq hR hO h _ _ (diagonal_chart_cubic o)]
  rw [diagonal_chart_even o,diagonal_chart_inverse o.swapped hx,
    diagonal_chart_odd_affine o h,cross_smul_middle,cross_smul_last,
    diagonal_cross b o.graph o.Qunit m l hx (oddIndex h)]
  simp

theorem diagonal_odd_left_reduced {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b l).det≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (i j : Fin 8) :
    CubicReduction.eval
      (CubicReduction.reduce (oddOddCoeff (EtaArchive.actualSource b)
        (diagonalInput b) l m i j) (chartCoeff b l m))
      (coord b l) (coord b m)=0 := by
  rw [← CubicReduction.eval_reduce _ _ _ _ (diagonal_chart_cubic o),
    ← actual_odd_expansion _ _ _ _ _ _ o.graph.physical o.donor hR hO o.refL i j,
    affine_inv_left,diagonal_raw_odd o hx]
  rfl

theorem diagonal_raw_odd_right {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b m).det≠0) :
    CommutatorIdentities.odd
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 0)
        (coord b l) (coord b m))
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 1)
        (coord b l) (coord b m))
      (refJ0 b m+coord b m • refJ1 b m)=0 := by
  rw [diagonal_chart_odd_affine o 0,diagonal_chart_odd_affine o 1,
    diagonal_chart_inverse o.swapped hx]
  change CommutatorIdentities.cross
    (qo (EtaArchive.actualSource b) (diagonalInput b) • slice b 2)
    (_ • inv (pencil b m))
    (qo (EtaArchive.actualSource b) (diagonalInput b) • slice b 3)=0
  rw [cross_smul_first,cross_smul_middle,cross_smul_last]
  change _ • (_ • (_ • CommutatorIdentities.odd (slice b 2) (slice b 3)
    (inv (pencil b m))))=0
  rw [diagonal_odd b o.graph o.Qunit m hx]
  simp

theorem diagonal_odd_right_reduced {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b m).det≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (i j : Fin 8) :
    CubicReduction.eval
      (CubicReduction.reduce (oddRightCoeff b (diagonalInput b) l m i j)
        (chartCoeff b l m)) (coord b l) (coord b m)=0 := by
  rw [← CubicReduction.eval_reduce _ _ _ _ (diagonal_chart_cubic o)]
  have h0 := SourceReceiverBaseline.constant_odd b o.graph.physical
    o.donor hR hO m o.refR 2 3
  have h := comm_expand
    (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 0)
    (inverseAffine b m true)
    (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 1)
    (coord b l) (coord b m) h0 i j
  change _ = CubicReduction.eval
    (oddRightCoeff b (diagonalInput b) l m i j) (coord b l) (coord b m) at h
  rw [← h,affine_inv_right]
  change (CommutatorIdentities.odd _ _ _) i j=0
  rw [diagonal_raw_odd_right o hx]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
