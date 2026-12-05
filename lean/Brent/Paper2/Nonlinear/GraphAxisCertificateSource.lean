import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.GraphAxisCertificateTransport
import Brent.Paper2.Nonlinear.ActualDonorCompatibility

/-! C161 transport of the actual donor source along the graph plane.
The five moduli stay fixed because the graph scalar c stays fixed.
The moving donor is evaluated at the genuine second graph point,
not at the original diagonal or a residue-field point. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
open PhysicalSource
open GraphReflection
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def movedBase (b : GraphBase K) (a t : K) : GraphBase K :=
  {b with z := newZ b a t, y := newY b a t}

theorem moved_c (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t)) :
    (movedBase b a t).c=b.c :=
  moving_graph_c b u a t hu hp hg.g1

theorem graph_y_ne (b : GraphBase K) (u : GraphOpen b) : b.y≠0 := by
  rw [physical_y b u]
  exact div_ne_zero (mul_ne_zero u.physical.wz (pow_ne_zero 2 u.plus))
    (mul_ne_zero (mul_ne_zero (by norm_num) u.physical.A) u.physical.T)

theorem graph_c_ne (b : GraphBase K) (u : GraphOpen b) : b.c≠0 := by
  rw [physical_c b u]
  unfold graphC
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr u.physical.w) u.physical.A1)
      u.physical.k) u.physical.wz) u.physical.z2)
    (mul_ne_zero u.physical.z u.physical.G)

theorem physical_shift_graph (b : GraphBase K) (u : GraphOpen b) (h : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c b.z b.y h=
      OriginalTotal.shiftFromPhysical b.physical h :=
  OriginalTotal.graph_shift_binding b.A b.T b.s b.r b.z b.y
    u.physical.A u.physical.T u.physical.A1 u.minus u.plus u.Tp
    u.physical.k u.physical.z u.physical.z1 u.physical.z2
    (graph_y_ne b u) u.physical.w u.physical.wz u.physical.G
    (graph_c_ne b u) u.g1 h

def transitionW (b : GraphBase K) (a t : K) (h : Fin 4) : M2 (K:=K) :=
  if h.val<2 then evenW b a t else oddW b a t
def transitionS (b : GraphBase K) (a t : K) (h : Fin 4) : M2 (K:=K) :=
  if h.val<2 then evenS b a t else oddS b a t

/-- The moving graph shift, before any donor normalization. Both
parity blocks are transported using the same graph coordinates. -/
theorem graph_shift_pullback (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (h : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c (newZ b a t) (newY b a t) h =
      mix2 (transitionW b a t h)
        (fun k => OriginalTotal.graphShift b.A b.T b.c b.z b.y k) h := by
  have he := graph_even_pullback b u a t
  change OriginalTotal.graphEven b.A b.T b.c (newZ b a t) (newY b a t)=
    evenW b a t*OriginalTotal.graphEven b.A b.T b.c b.z b.y at he
  have ho := graph_odd_pullback b u a t hu ht
  fin_cases h <;>
    simp [OriginalTotal.graphShift,OriginalTotal.mix,OriginalTotal.graph,
      transitionW,mix2,he,ho,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_two,Fin.ofNat,smul_add,add_smul,smul_smul] <;> module

theorem moved_shift (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    OriginalTotal.shiftFromPhysical (movedBase b a t).physical h =
      mix2 (transitionW b a t h) (OriginalTotal.shiftFromPhysical b.physical) h := by
  rw [← physical_shift_graph (movedBase b a t) hg h, moved_c b u a t hu hp hg]
  change OriginalTotal.graphShift b.A b.T b.c (newZ b a t) (newY b a t) h=_
  rw [graph_shift_pullback b u a t hu ht h]
  simp_rw [physical_shift_graph b u]

theorem moved_upper (b : GraphBase K) (a t : K) (h : Fin 4) :
    OriginalTotal.upper (movedBase b a t).physical h =
      OriginalTotal.upper b.physical h := by
  ext i j
  rfl

theorem donor_upper_shift (p : Base K) (h : Fin 4) :
    D p h=OriginalTotal.upper p h-OriginalTotal.shiftFromPhysical p h := by
  ext i j
  by_cases e : (i.val/4+j.val/4)%2=h.val/2 <;>
    simp [D,OriginalTotal.upper,OriginalTotal.shiftFromPhysical,graded,
      donor,e,Matrix.sub_apply]

theorem moved_donor (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hp : planePhi b a t=0)
    (hg : GraphOpen (movedBase b a t)) (h : Fin 4) :
    D (movedBase b a t).physical h=OriginalTotal.upper b.physical h-
      mix2 (transitionW b a t h) (OriginalTotal.shiftFromPhysical b.physical) h := by
  rw [donor_upper_shift,moved_upper,moved_shift b u a t hu ht hp hg]

def transported (b : GraphBase K) (a t : K) (h : Fin 4) : M8 (K:=K) :=
  mix2 (transitionS b a t h) (D (movedBase b a t).physical) h

theorem mix2_right_mul (M : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (R : M8 (K:=K)) (h : Fin 4) :
    mix2 M f h*R=mix2 M (fun k => f k*R) h := by
  simp [mix2,Fin.sum_univ_two,Matrix.add_mul,Matrix.smul_mul]

theorem commute_mix2 (M : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (A : M8 (K:=K)) (ha : ∀ k, Commute A (f k)) (h : Fin 4) :
    Commute A (mix2 M f h) := by
  unfold mix2
  rw [Fin.sum_univ_two]
  exact (DonorCompatibility.commute_smul A _ _ (ha _)).add_right
    (DonorCompatibility.commute_smul A _ _ (ha _))

/-- The genuinely moved physical graph donor has compatible slices
after the exact C161 transitions. The reference is the actual donor
at the second graph point. No receiving commutator is a hypothesis.
The next step is to identify these slices with the root-free receiver
using the C192 boundaryRow coefficients. -/
theorem transported_compatible (b : GraphBase K) (a t : K)
    (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (h k : Fin 4) :
    Commute (transported b a t h*inv (D (movedBase b a t).physical 1))
      (transported b a t k*inv (D (movedBase b a t).physical 1)) := by
  unfold transported
  rw [mix2_right_mul,mix2_right_mul]
  apply commute_mix2
  intro j
  apply Commute.symm
  apply commute_mix2
  intro i
  exact DonorAlgebra.physical_commutes _ hg.physical hd j i

end
end Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
