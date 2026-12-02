import Brent.Paper2.Nonlinear.Agent26CrossBoundaryAxis
import Brent.Paper2.Nonlinear.FirstJetPath

/-! Normalized moving-root jet. The parameter here is t=u*p0,
not the original unnormalized u. All statements are exact over K. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
open PhysicalSource ActualDonorCancellation FirstJetPath
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rootDot (p x y : K) : K := -(1+p*x)/(x-y)
def rootJet (p x y : K) : DualNumber K := ⟨x,rootDot p x y⟩
def constantJet (x : K) : DualNumber K := ⟨x,0⟩

theorem rootDot_sum (p l m : K) (hne : l≠m) :
    rootDot p l m+rootDot p m l= -p := by
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

theorem rootDot_prod (p l m : K) (hne : l≠m) :
    l*rootDot p m l+m*rootDot p l m=1 := by
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

theorem rootDot_equation (p cg l m : K) (hne : l≠m)
    (hs : l+m= -cg) :
    (2*l+cg)*rootDot p l m+1+p*l=0 := by
  have hf : 2*l+cg=l-m := by linear_combination hs
  rw [hf]
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne] <;> ring

theorem rootJet_sum (p cg l m : K) (hne : l≠m) (hs : l+m= -cg) :
    rootJet p l m+rootJet p m l=(⟨-cg,-p⟩ : DualNumber K) := by
  apply TrivSqZeroExt.ext
  · exact hs
  · exact rootDot_sum p l m hne

theorem rootJet_prod (p A l m : K) (hne : l≠m) (hp : l*m= -A) :
    rootJet p l m*rootJet p m l=(⟨-A,1⟩ : DualNumber K) := by
  apply TrivSqZeroExt.ext
  · exact hp
  · simpa [rootJet,DualNumber.snd_mul,smul_eq_mul,add_comm,mul_comm,mul_left_comm]
      using rootDot_prod p l m hne

/-- The moving chart coordinates of the actual trace-selector path.
The physical a-coordinate is identically zero; the b-coordinate is
the one in FirstJetPath. The root velocities are not omitted. -/
def diagonalChartJet (b : GraphBase K) (l m : K) : DualNumber K :=
  epsB b (slope b (PhysicalReference.rulingRatio b)) *
    rootJet (PhysicalReference.rulingRatio b) l m

theorem diagonalChartJet_fst (b : GraphBase K) (l m : K) :
    (diagonalChartJet b l m).fst=l/b.A := by
  simp [diagonalChartJet,epsB,rootJet,TrivSqZeroExt.fst_mul,div_eq_mul_inv,mul_comm]

theorem diagonalChartJet_snd (b : GraphBase K) (l m : K) :
    (diagonalChartJet b l m).snd=
      b.A⁻¹*rootDot (PhysicalReference.rulingRatio b) l m+
      (slope b (PhysicalReference.rulingRatio b)/b.A)*l := by
  simp [diagonalChartJet,epsB,rootJet,DualNumber.snd_mul,smul_eq_mul,
    mul_comm,add_comm,mul_left_comm]

/-- The inverse of a dual scalar, with the denominator derivative
retained. This uses no inverse operation on the dual-number ring. -/
def scalarJetInv (a da : K) : DualNumber K :=
  ⟨a⁻¹,-da/(a*a)⟩

theorem scalarJetInv_mul (a da : K) (ha : a≠0) :
    (⟨a,da⟩ : DualNumber K)*scalarJetInv a da=1 := by
  apply TrivSqZeroExt.ext <;>
    simp [scalarJetInv,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,ha] <;>
    field_simp [ha] <;> ring

/-- Explicit inverse jet for a matrix with a known two-sided inverse. -/
theorem inverseJet_right (A B Ainv : M8 (K:=K)) (h : A*Ainv=1) :
    dj A B*dj Ainv (-(Ainv*B*Ainv))=dj 1 0 := by
  rw [dj_mul,h]
  congr 1
  rw [mul_neg,← mul_assoc A (Ainv*B) Ainv,← mul_assoc A Ainv B,
    h,one_mul,neg_add_cancel]

theorem inverseJet_left (A B Ainv : M8 (K:=K)) (h : Ainv*A=1) :
    dj Ainv (-(Ainv*B*Ainv))*dj A B=dj 1 0 := by
  rw [dj_mul,h]
  congr 1
  rw [neg_mul,mul_assoc (Ainv*B) Ainv A,h,mul_one,add_neg_cancel]

/-- Chain rule for a degree-two residual at the moving diagonal.
If all constant coefficients vanish, there are no hidden terms
from the moving chart coordinates. -/
theorem residualJet_eval (n : CubicReduction.Coeff (DualNumber K))
    (c d : DualNumber K)
    (hc : n.c.fst=0) (hd : n.d.fst=0)
    (hcc : n.cc.fst=0) (hcd : n.cd.fst=0) (hdd : n.dd.fst=0)
    (h3 : n.ccc=0) (h21 : n.ccd=0) (h12 : n.cdd=0) (h03 : n.ddd=0) :
    (CubicReduction.eval n c d).snd=
      n.c.snd*c.fst+n.d.snd*d.fst+n.cc.snd*c.fst^2+
      n.cd.snd*c.fst*d.fst+n.dd.snd*d.fst^2 := by
  simp [CubicReduction.eval,hc,hd,hcc,hcd,hdd,h3,h21,h12,h03,
    pow_succ,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul] <;> ring

/-- Cubic subtraction is harmless on an actual first jet of the
cubic, even when the subtracted multiple itself varies. -/
theorem residualJet_subtract (n q : CubicReduction.Coeff (DualNumber K))
    (k c d : DualNumber K) (hq : CubicReduction.eval q c d=0) :
    (CubicReduction.eval (CubicReduction.subtractMultiple n q k) c d).snd=
      (CubicReduction.eval n c d).snd := by
  rw [CubicReduction.on_cubic n q k c d hq]

/-- A varying nonzero clearing factor cannot introduce a derivative
when the original constant numerator is zero. -/
theorem clearJet_cancel (a z : DualNumber K) (ha : a.fst≠0)
    (hz : z.fst=0) (h : (a*z).snd=0) : z.snd=0 := by
  have h' : a.fst*z.snd=0 := by
    simpa [DualNumber.snd_mul,smul_eq_mul,hz,mul_comm] using h
  exact (mul_eq_zero.mp h').resolve_left ha

end
end Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
