import Brent.Paper2.Nonlinear.GraphGaugeCore
import Brent.Paper2.Nonlinear.GraphCenterCurve

/-! The first original graph chord lands at the center of the original
physical gauge. Its translated input and its original inverse-frame
image vanish exactly, before choosing either ordered graph root.
-/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open PhysicalSource

noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]

/-- The polynomial center has exactly the original physical gauge
denominator and normalization. -/
theorem gauge_center (b : GraphBase K) :
    center b.z (gauge b).h (gauge b).d = ((gauge b).av,(gauge b).bv) := by
  apply Prod.ext <;> simp only [center,centerDen,pow_two (gauge b).h] <;> rfl

/-- The original physical gauge center lies on the graph cubic over
every field, including when its original denominator vanishes. -/
theorem gauge_onCurve (b : GraphBase K) :
    onCurve b.z (gauge b).h (gauge b).d ((gauge b).av,(gauge b).bv) := by
  rw [← gauge_center b]
  exact center_onCurve _ _ _

/-- The original third chord point is the physical gauge center in
every field where two and the original denominators are nonzero. -/
theorem initial_sample_center_of_two_ne_zero (b : GraphBase K)
    (h2 : (2 : K)≠0)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) :
    p4 b.z (gauge b).h (gauge b).d = ((gauge b).av,(gauge b).bv) :=
  (initial_chord_center_of_two_ne_zero _ _ _ h2 hz hh hd).trans (gauge_center b)

/-- The unchanged physical inverse frame sends the central sample to
zero. This identity needs no additional inverse-frame unit hypothesis. -/
theorem initial_sample_frame_zero_of_two_ne_zero (b : GraphBase K)
    (h2 : (2 : K)≠0)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) :
    inv ((gauge b).V*(gauge b).J) *
      (((p4 b.z (gauge b).h (gauge b).d).1-(gauge b).av) • (1 : M2 (K:=K))+
       ((p4 b.z (gauge b).h (gauge b).d).2-(gauge b).bv) • (gauge b).B)=0 := by
  rw [initial_sample_center_of_two_ne_zero b h2 hz hh hd]
  simp

/-- Both ordered-root coordinates vanish, and in fact the same
original frame expression vanishes at every value of the root parameter. -/
theorem initial_sample_root_coordinate_zero_of_two_ne_zero (b : GraphBase K)
    (h2 : (2 : K)≠0)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) (l : K) :
    let v : M2 (K:=K) := inv ((gauge b).V*(gauge b).J) *
      (((p4 b.z (gauge b).h (gauge b).d).1-(gauge b).av) • (1 : M2 (K:=K))+
       ((p4 b.z (gauge b).h (gauge b).d).2-(gauge b).bv) • (gauge b).B)
    v 0 0+v 1 0*l=0 := by
  dsimp only
  rw [initial_sample_frame_zero_of_two_ne_zero b h2 hz hh hd]
  simp

variable [CharZero K]

/-- Characteristic-zero specialization on the original denominator open. -/
theorem initial_sample_center_of_denominator (b : GraphBase K)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) :
    p4 b.z (gauge b).h (gauge b).d = ((gauge b).av,(gauge b).bv) :=
  initial_sample_center_of_two_ne_zero b two_ne_zero hz hh hd

/-- The characteristic-zero frame certificate retains its original interface. -/
theorem initial_sample_frame_zero (b : GraphBase K)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) :
    inv ((gauge b).V*(gauge b).J) *
      (((p4 b.z (gauge b).h (gauge b).d).1-(gauge b).av) • (1 : M2 (K:=K))+
       ((p4 b.z (gauge b).h (gauge b).d).2-(gauge b).bv) • (gauge b).B)=0 :=
  initial_sample_frame_zero_of_two_ne_zero b two_ne_zero hz hh hd

/-- The same original frame has zero coordinate at every selected root. -/
theorem initial_sample_root_coordinate_zero (b : GraphBase K)
    (hz : b.z+1≠0) (hh : (gauge b).h≠0)
    (hd : centerDen b.z (gauge b).h (gauge b).d≠0) (l : K) :
    let v : M2 (K:=K) := inv ((gauge b).V*(gauge b).J) *
      (((p4 b.z (gauge b).h (gauge b).d).1-(gauge b).av) • (1 : M2 (K:=K))+
       ((p4 b.z (gauge b).h (gauge b).d).2-(gauge b).bv) • (gauge b).B)
    v 0 0+v 1 0*l=0 :=
  initial_sample_root_coordinate_zero_of_two_ne_zero b two_ne_zero hz hh hd l

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
