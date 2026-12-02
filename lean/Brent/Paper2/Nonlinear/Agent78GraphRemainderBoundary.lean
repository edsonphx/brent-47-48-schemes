import Brent.Paper2.Nonlinear.Agent35CrossComplementDonor
import Brent.Paper2.Nonlinear.Agent49CrossRigidityQuadratic
import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen

/-! Graph remainder in a boundary-only coefficient basis.
The two matrices below are the remainder before multiplication by
the Mobius denominator. The eta correction is removed from V0,V1
using the actual donor-division theorem, not a sampled identity.
No assertion that either remaining matrix vanishes is made here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent78GraphRemainder
open PhysicalSource ActualDonorCancellation Agent35CrossComplement
open ActualDonorDivision CubicBalance ActualCrossReduction
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The two normalized donor coefficients in terms of boundary rows
alone. In particular neither expression contains etaMatrix. -/
def boundaryV0 (b : GraphBase K) (h : Fin 2) : M8 :=
  inv (Q b)*(X b*(-Bc b h)+cg b.physical • Bc b h-b.A • Ba b h)*
    inv (D b.physical 1)

def boundaryV1 (b : GraphBase K) (h : Fin 2) : M8 :=
  inv (Q b)*(X b*Ba b h+Bc b h)*inv (D b.physical 1)

theorem boundaryV0_exact (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hl : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    fixedV b 0 h=boundaryV0 b h := by
  have hv : Q b*V b 0 h=
      X b*(-Bc b h)+cg b.physical • Bc b h-b.A • Ba b h := by
    simpa only [zero_smul,zero_sub,zero_add] using Q_V b u hd hl hr he 0 h
  unfold boundaryV0 fixedV
  rw [← hv,← mul_assoc,inv_left _ hQ,one_mul]

theorem boundaryV1_exact (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hl : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    E b h*inv (D b.physical 1)=boundaryV1 b h := by
  have hv : Q b*E b h=X b*Ba b h+Bc b h :=
    actual_division b u hd hl hr he h
  unfold boundaryV1
  rw [← hv,← mul_assoc,inv_left _ hQ,one_mul]

def boundaryData (b : GraphBase K) (h g k : Fin 2) : AxisData K :=
  { actualAxisData b h g k with
      V0 := blockAt (boundaryV0 b h) g k
      V1 := blockAt (boundaryV1 b h) g k }

theorem boundaryData_exact (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hl : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (hQ : (Q b).det≠0) (h g k : Fin 2) :
    boundaryData b h g k=actualAxisData b h g k := by
  unfold boundaryData
  rw [← boundaryV0_exact b u hd hl hr he hQ h,
    ← boundaryV1_exact b u hd hl hr he hQ h]
  rfl

/-- Companion-root substitution y=-s-x, x²=A-sx, in the adjugate
quadratic. This removes the Mobius substitution from the remainder. -/
def graphAdj0 (d : AxisData K) (s A : K) : M4 :=
  c0 d-s • c1 d+(s^2+A) • c2 d

def graphAdj1 (d : AxisData K) (s : K) : M4 :=
  -c1 d+s • c2 d

def graphR0 (d : AxisData K) (s A : K) : M4 :=
  b00 d-s • b01 d-A • b11 d+
    d.ec • graphAdj0 d s A-(A*d.ea) • graphAdj1 d s

def graphR1 (d : AxisData K) (s : K) (A : K) : M4 :=
  b10 d-b01 d+d.ec • graphAdj1 d s-
    d.ea • graphAdj0 d s A+(s*d.ea) • graphAdj1 d s

/-- Literal coefficient comparison in K[x]/(x²+s*x-A).
The original remainder is (1+p*x) times the boundary remainder. -/
theorem remainder_change_basis (d : AxisData K) (s A p : K)
    (he : d.ea+p*d.ec=0) :
    coeff0 d (-(s+A*p))+A • coeff2 d p=
      graphR0 d s A+(A*p) • graphR1 d s A ∧
    coeff1 d p (-(s+A*p))-s • coeff2 d p=
      p • graphR0 d s A+(1-s*p) • graphR1 d s A := by
  have hea : d.ea= -p*d.ec := by linear_combination he
  constructor <;> ext i j <;>
    simp only [coeff0,coeff1,coeff2,graphR0,graphR1,graphAdj0,graphAdj1,hea,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul] <;> ring

/-- Multiplication by the Mobius denominator is invertible on
the two-dimensional graph quotient, with determinant 1-s*p-A*p². -/
theorem remainder_zero_iff (d : AxisData K) (s A p : K)
    (he : d.ea+p*d.ec=0) (hu : p*s+A*p^2-1≠0) :
    (coeff0 d (-(s+A*p))+A • coeff2 d p=0 ∧
      coeff1 d p (-(s+A*p))-s • coeff2 d p=0) ↔
    (graphR0 d s A=0 ∧ graphR1 d s A=0) := by
  obtain ⟨h0,h1⟩ := remainder_change_basis d s A p he
  rw [h0,h1]
  constructor
  · rintro ⟨ha,hb⟩
    have hz : 1-s*p-A*p^2≠0 := by
      intro hz
      apply hu
      linear_combination -hz
    have h1z : graphR1 d s A=0 := by
      ext i j
      have ea := congrFun (congrFun ha i) j
      have eb := congrFun (congrFun hb i) j
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul] at ea eb ⊢
      exact (mul_eq_zero.mp (show (1-s*p-A*p^2)*graphR1 d s A i j=0 by
        linear_combination eb-p*ea)).resolve_left hz
    have h0z : graphR0 d s A=0 := by
      simpa [h1z] using ha
    exact ⟨h0z,h1z⟩
  · rintro ⟨ha,hb⟩
    simp [ha,hb]

/-- On the actual open chart the reduction has no additional
scalar assumptions: both the boundary ratio and the quotient
determinant are already physical theorems/units. -/
theorem actual_remainder_zero_iff {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0) :
    let d := actualAxisData b h g k
    let p := rulingRatio b
    let s := cg b.physical
    (coeff0 d (-(s+b.A*p))+b.A • coeff2 d p=0 ∧
      coeff1 d p (-(s+b.A*p))-s • coeff2 d p=0) ↔
    (graphR0 (boundaryData b h g k) s b.A=0 ∧
      graphR1 (boundaryData b h g k) s b.A=0) := by
  dsimp only
  have hl : (Lrow b 1).det≠0 := by
    rw [Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  rw [boundaryData_exact b o.graph (donorRefUnit b o.graph.physical o.donor)
    hl o.r he o.Qunit h g k]
  apply remainder_zero_iff
  · exact actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  · exact o.mobius

end
end Brent.Paper2.Nonlinear.Receiving.Agent78GraphRemainder
