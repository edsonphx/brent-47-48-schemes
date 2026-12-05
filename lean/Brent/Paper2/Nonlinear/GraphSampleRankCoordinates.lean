import Brent.Paper2.Nonlinear.GraphFivePointInterpolation
import Brent.Paper2.Nonlinear.GraphSecantRankCenter

/-! Bind the intrinsic sample-rank center certificate to the unchanged
physical gauge and its original ordered-root coordinates. The central
sample needs only the existing six-point rank certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open PhysicalSource

noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

/-- The original sample rank alone identifies the physical gauge center. -/
theorem initial_sample_center_of_rank (b : GraphBase K)
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0) :
    p4 b.z (gauge b).h (gauge b).d=((gauge b).av,(gauge b).bv) :=
  (initial_chord_center_of_sample_det_ne_zero _ _ _ hr).trans (gauge_center b)

variable [CharZero K]

/-- Every original root coordinate vanishes at the central sample,
without a separate physical graph-open or trace-unit premise. -/
theorem central_coord_zero_of_rank (b : GraphBase K)
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0) (l : K) :
    let p := samples b.z (gauge b).h (gauge b).d 2
    coord b l p.1 p.2=0 := by
  change coord b l (p4 b.z (gauge b).h (gauge b).d).1
    (p4 b.z (gauge b).h (gauge b).d).2=0
  rw [initial_sample_center_of_rank b hr]
  exact center_coord_zero b l

/-- At the central sample, a reference-pencil unit is exactly the
original reference unit; no separate finite matrix replay is needed. -/
theorem central_reference_det_ne_of_rank (b : GraphBase K)
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0)
    (l : K) (R U : M8 (K:=K)) (hR : R.det≠0) :
    let p := samples b.z (gauge b).h (gauge b).d 2
    (R+coord b l p.1 p.2 • U).det≠0 := by
  dsimp only
  rw [central_coord_zero_of_rank b hr l,zero_smul,add_zero]
  exact hR

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
