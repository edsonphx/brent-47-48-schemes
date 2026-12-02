import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.SkewDet

/-! The generic open of the original physical source. All exclusions
are denominators explicitly visible in its factored expressions. The
lower grade is obtained by simultaneous sign reversal of s and r. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

structure UnitOpen (b : Base K) : Prop where
  A : b.A≠0
  T : b.T≠0
  A1 : b.A+1≠0
  k : b.A+b.T^2≠0
  sr : b.s+b.r≠0
  sr1 : b.s*b.r+1≠0
  z : b.z≠0
  z1 : b.z+1≠0
  z2 : b.z+2≠0
  w : b.w≠0
  wz : b.w+b.z≠0
  G : G b≠0

theorem flip_twice (b : Base K) : flip (flip b)=b := by
  cases b
  simp [flip]

theorem G_flip (b : Base K) : G (flip b)=G b := rfl

theorem UnitOpen.flip {b : Base K} (u : UnitOpen b) : UnitOpen (flip b) := by
  refine ⟨u.A,u.T,u.A1,u.k,?_,?_,u.z,u.z1,u.z2,u.w,u.wz,u.G⟩
  · change -b.s + -b.r ≠ 0
    rw [← neg_add]
    exact neg_ne_zero.mpr u.sr
  · simpa [PhysicalSource.flip] using u.sr1

theorem sourceDen_ne_zero (b : Base K) (u : UnitOpen b) :
    sourceDen b≠0 := by
  unfold sourceDen k
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero u.A u.T) u.A1) u.k) u.sr) u.sr1

theorem omega_pf (b : Base K) :
    SkewProduct.pf (![0,b.s*b.T*(b.r+1),-b.r*(b.s-1),
      (b.A+1)*b.r*b.T*(b.s-1),(b.A+1)*b.r*(b.r+1),0])=
      -b.T*b.r*(b.A+1)*(b.s+b.r)*(b.s*b.r+1) := by
  simp [SkewProduct.pf]
  ring

theorem omega_det (b : Base K) :
    (omega b).det=(-b.T*b.r*(b.A+1)*(b.s+b.r)*(b.s*b.r+1))^2 := by
  let k : Fin 6 → K := ![0,b.s*b.T*(b.r+1),-b.r*(b.s-1),
    (b.A+1)*b.r*b.T*(b.s-1),(b.A+1)*b.r*(b.r+1),0]
  have hk : omega b=SkewProduct.skew k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [omega,SkewProduct.skew,k] <;> ring
  rw [hk,← SmallDet.det4_eq,SkewProduct.pfaffian_square]
  change _ = _
  rw [show SkewProduct.pf k=-b.T*b.r*(b.A+1)*(b.s+b.r)*(b.s*b.r+1) from omega_pf b]
  ring

theorem omega_unit (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    (omega b).det≠0 := by
  rw [omega_det]
  exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr u.T) hr) u.A1) u.sr) u.sr1)

def leftBase (b : Base K) (h : Fin 4) : Base K :=
  if h.val<2 then b else flip b

def lhs (b : Base K) (h : Fin 4) : M4 (K := K) :=
  let x := leftBase b h
  (donor x h).transpose*omega x*receiver x 1

def rhs (b : Base K) (h : Fin 4) : M4 (K := K) :=
  (donor b 1).transpose*omega b*receiver b h

end Brent.Paper2.Nonlinear.PhysicalSource
