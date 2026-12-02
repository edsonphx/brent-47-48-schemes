import Brent.Paper2.Nonlinear.GraphReflection

/-! C192, full-field graph boundary: the odd graph transition is
controlled by the SAME cubic as the even transition.  This is an
exact coefficient calculation in the physical BN/ON source, not a
specialization of the independent ruling variable. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
open PhysicalSource
open GraphReflection
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem odd_trace_numerator (p : Base K) :
    tr (ON p) = hn p := by
  simp [tr, ON, hn, BN, PhysicalSource.L]
  <;> ring

theorem odd_det_numerator (p : Base K) :
    det (ON p) = (p.z+1)^2 * dn p := by
  simp [det, ON, dn, BN, PhysicalSource.L]
  <;> ring

theorem graph_odd_trace (b : GraphBase K) (u : GraphOpen b) :
    tr (gauge b).Bo = (gauge b).h/(b.z+1)^2 := by
  rw [gaugeBo_binding b u, gauge_h b u]
  have ht (s : K) (O : M2 (K:=K)) :
      tr (s • O) = s * tr O := by
    simp [tr, Matrix.smul_apply, smul_eq_mul]
    <;> ring
  rw [ht, odd_trace_numerator]
  have hD := denB_ne b.physical u.physical u.plus
  have hz : b.z+1 ≠ 0 := u.physical.z1
  field_simp [hD,hz] <;> ring

theorem graph_odd_det (b : GraphBase K) (u : GraphOpen b) :
    det (gauge b).Bo = (gauge b).d/(b.z+1)^2 := by
  rw [gaugeBo_binding b u, gauge_d b u]
  have hd (s : K) (O : M2 (K:=K)) :
      det (s • O) = s^2 * det O := by
    simp [det, Matrix.smul_apply, smul_eq_mul]
    <;> ring
  rw [hd, odd_det_numerator]
  have hD := denB_ne b.physical u.physical u.plus
  have hz : b.z+1 ≠ 0 := u.physical.z1
  change (denB b.physical * (b.z+1)^2)⁻¹ ^ 2 *
    ((b.z+1)^2 * dn b.physical) =
      dn b.physical / denB b.physical ^ 2 / (b.z+1)^2
  field_simp [hD,hz] <;> ring

def graphE (h d a t : K) : K := a^2+h*a*t+d*t^2
def graphD (h d a t : K) : K := 1+2*a+h*t+graphE h d a t
def graphPhi (z h d a t : K) : K :=
  z*(a+graphE h d a t)*(1+2*a+h*t)+2*a*graphD h d a t
def graphDt (z h d a t : K) : K :=
  graphD h d a t+z*(a+graphE h d a t)
def graphLg (z h a t : K) : K := 1+2*a+z*h*t/(z+1)
def graphN (b : GraphBase K) (a t : K) : M2 :=
  (1+a+(gauge b).h*t) • (1 : M2) -
    ((b.z+1)*t) • (gauge b).Bo

/-- The C192 determinant identity is a polynomial identity after
multiplying by z+1. It holds before imposing the graph cubic. -/
theorem odd_transition_det (b : GraphBase K) (u : GraphOpen b)
    (a t : K) :
    det (graphN b a t) =
      graphLg b.z (gauge b).h a t *
        graphDt b.z (gauge b).h (gauge b).d a t -
      graphPhi b.z (gauge b).h (gauge b).d a t := by
  have ht := graph_odd_trace b u
  have hd := graph_odd_det b u
  let O := (gauge b).Bo
  let h := (gauge b).h
  let d := (gauge b).d
  have hz : b.z+1 ≠ 0 := u.physical.z1
  change tr O = h/(b.z+1)^2 at ht
  change det O = d/(b.z+1)^2 at hd
  have hex :
      det ((1+a+h*t) • (1 : M2) - ((b.z+1)*t) • O) =
        (1+a+h*t)^2-(1+a+h*t)*((b.z+1)*t)*tr O+
          ((b.z+1)*t)^2*det O := by
    simp [det,tr,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    <;> ring
  change det ((1+a+h*t) • (1 : M2) - ((b.z+1)*t) • O) =
    graphLg b.z h a t * graphDt b.z h d a t - graphPhi b.z h d a t
  rw [hex,ht,hd]
  unfold graphLg graphDt graphPhi graphD graphE
  field_simp [hz]
  <;> ring

/-- Exact denominator-cleared odd transition on the physical graph
cubic. The only assumptions here are the original graph-open units
and the actual cubic equation in the two intrinsic plane coordinates. -/
theorem odd_transition_on_cubic (b : GraphBase K) (u : GraphOpen b)
    (a t : K) (hc : graphPhi b.z (gauge b).h (gauge b).d a t = 0) :
    det (graphN b a t) =
      graphLg b.z (gauge b).h a t *
      graphDt b.z (gauge b).h (gauge b).d a t := by
  rw [odd_transition_det b u a t,hc,sub_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
