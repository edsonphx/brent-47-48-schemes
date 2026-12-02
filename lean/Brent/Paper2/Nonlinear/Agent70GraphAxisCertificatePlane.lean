import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificate

/-! C161: exact graph-plane pullback, with the graph scalar c held
fixed. No compatibility or cross-coefficient hypothesis is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
open PhysicalSource
open GraphReflection
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def kappa (A T c : K) : K := c*(A+T^2)/(T*(A+1))

/-- The determinant equation is an exact syzygy with independent c. -/
theorem graph_det_syzygy (A T z y c : K)
    (hT : T≠0) (hA : A+1≠0) (hq : ActualGraph.q A T≠0) :
    (z+2)*det (graphY A T z y c)-kappa A T c*z =
      -(A+T^2)*(c*ActualGraph.g1 A T z y+ActualGraph.g0 A T z y)/
        (4*T^2*(A+1)*(ActualGraph.q A T)^2) := by
  simp [graphY,det,kappa,MarkedGraph.rawP,MarkedGraph.rawQ,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    ActualGraph.g1,ActualGraph.g0,ActualGraph.pencil,ActualGraph.κbase]
  field_simp [hT,hA,hq] <;> ring

theorem graph_det_relation (b : GraphBase K) (u : GraphOpen b) :
    (b.z+2)*det (graphY b.A b.T b.z b.y b.c)=kappa b.A b.T b.c*b.z := by
  have h := graph_det_syzygy b.A b.T b.z b.y b.c u.physical.T
    u.physical.A1 (pow_ne_zero 2 u.plus)
  rw [show b.c*ActualGraph.g1 b.A b.T b.z b.y+
      ActualGraph.g0 b.A b.T b.z b.y=0 from
      ActualGraph.graph_relation _ _ _ _ u.g1,mul_zero,zero_div] at h
  exact sub_eq_zero.mp h

def planeE (b : GraphBase K) (a t : K) : K :=
  graphE (gauge b).h (gauge b).d a t
def planeD (b : GraphBase K) (a t : K) : K :=
  graphD (gauge b).h (gauge b).d a t
def planePhi (b : GraphBase K) (a t : K) : K :=
  graphPhi b.z (gauge b).h (gauge b).d a t
def newZ (b : GraphBase K) (a t : K) : K :=
  b.z*(a+planeE b a t)/planeD b a t
def newY (b : GraphBase K) (a t : K) : K :=
  (b.y*(a+planeE b a t)+t)/planeD b a t
def evenW (b : GraphBase K) (a t : K) : M2 :=
  (planeD b a t)⁻¹ • ((a+planeE b a t) • (1 : M2)+t • (gauge b).B)

theorem graph_B_mul_Y (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B * graphY b.A b.T b.z b.y b.c =
      MarkedGraph.rawQ b.A b.T := by
  rw [gaugeB_binding b u,physicalY_binding b u]
  exact BN_binding b.physical u.physical u.plus

theorem graph_even_pullback (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    graphY b.A b.T (newZ b a t) (newY b a t) b.c =
      evenW b a t * graphY b.A b.T b.z b.y b.c := by
  unfold evenW
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,graph_B_mul_Y b u]
  ext i j
  simp [newZ,newY,graphY,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv] <;> ring

theorem det_smul_two (s : K) (M : M2 (K:=K)) :
    det (s • M) = s^2 * det M := by
  simp [det,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem det_linear_two (x t : K) (M : M2 (K:=K)) :
    det (x • (1 : M2)+t • M)=x^2+x*t*tr M+t^2*det M := by
  simp [det,tr,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring

theorem evenW_det (b : GraphBase K) (a t : K)
    (hu : planeD b a t≠0) :
    det (evenW b a t)=planeE b a t/planeD b a t := by
  unfold evenW
  rw [det_smul_two,det_linear_two]
  have he :
      (a+planeE b a t)^2+(a+planeE b a t)*t*(gauge b).h+
        t^2*(gauge b).d=planeE b a t*planeD b a t := by
    unfold planeE planeD graphE graphD
    ring
  change (planeD b a t)⁻¹ ^ 2 *
    ((a+planeE b a t)^2+(a+planeE b a t)*t*(gauge b).h+
        t^2*(gauge b).d)=_
  rw [he]
  field_simp [hu] <;> ring

theorem moving_graph_det (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) :
    det (graphY b.A b.T (newZ b a t) (newY b a t) b.c) =
      (planeE b a t/planeD b a t)*det (graphY b.A b.T b.z b.y b.c) := by
  rw [graph_even_pullback b u,det_eq,Matrix.det_mul,
    ← det_eq (evenW b a t),evenW_det b a t hu,
    ← det_eq (graphY b.A b.T b.z b.y b.c)]

/-- Pullback of the physical graph equation. The residual equals
minus Phi times det Y after clearing D^2. -/
theorem graph_plane_syzygy (b : GraphBase K) (u : GraphOpen b)
    (a t : K) (hu : planeD b a t≠0) :
    (planeD b a t)^2 *
      ((newZ b a t+2)*det (graphY b.A b.T (newZ b a t) (newY b a t) b.c)
        -kappa b.A b.T b.c*newZ b a t) =
      -planePhi b a t*det (graphY b.A b.T b.z b.y b.c) := by
  rw [moving_graph_det b u a t hu]
  let e := planeE b a t
  let d := planeD b a t
  let Y := det (graphY b.A b.T b.z b.y b.c)
  let k := kappa b.A b.T b.c
  have h : (b.z+2)*Y=k*b.z := graph_det_relation b u
  change d^2*((b.z*(a+e)/d+2)*(e/d*Y)-k*(b.z*(a+e)/d))=_
  calc
    _ = (b.z*(a+e)+2*d)*e*Y-(k*b.z)*(a+e)*d := by
      have hd : d≠0 := hu
      field_simp [hd] <;> ring
    _ = -planePhi b a t*Y := by
      rw [← h]
      dsimp [e,d]
      unfold planePhi planeD planeE graphPhi graphD graphE
      ring

/-- The second point has precisely the original scalar c on Phi=0. -/
theorem moving_graph_c (b : GraphBase K) (u : GraphOpen b)
    (a t : K) (hu : planeD b a t≠0)
    (hp : planePhi b a t=0)
    (hg : ActualGraph.g1 b.A b.T (newZ b a t) (newY b a t)≠0) :
    ActualGraph.cgraph b.A b.T (newZ b a t) (newY b a t)=b.c := by
  have h := graph_plane_syzygy b u a t hu
  rw [hp,neg_zero,zero_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hu)
  rw [graph_det_syzygy b.A b.T _ _ b.c u.physical.T
    u.physical.A1 (pow_ne_zero 2 u.plus)] at hz
  have hk : b.A+b.T^2≠0 := u.physical.k
  have hden : 4*b.T^2*(b.A+1)*(ActualGraph.q b.A b.T)^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 u.physical.T))
      u.physical.A1) (pow_ne_zero 2 (pow_ne_zero 2 u.plus))
  have hh := (div_eq_iff hden).mp hz
  rw [zero_mul] at hh
  have hr := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hk)
  unfold ActualGraph.cgraph
  apply (div_eq_iff hg).2
  linear_combination -hr

end
end Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
