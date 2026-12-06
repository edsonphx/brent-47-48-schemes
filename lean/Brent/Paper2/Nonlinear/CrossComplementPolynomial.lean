import Brent.Paper2.Nonlinear.CrossComplementCompound
import Brent.Paper2.Nonlinear.RulingDegree

/-! The archived equation (5), reduced coefficient by coefficient.
The inputs are the fixed matrices in that gauge. The polynomial
uses no root evaluations or division by a root-dependent factor. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossComplement
open PhysicalSource SourceAlternating SpectralCofactorSource
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

structure AxisData (K : Type*) where
  A : Matrix (Fin 4) (Fin 4) K
  Ar : Matrix (Fin 4) (Fin 4) K
  O : Matrix (Fin 4) (Fin 4) K
  Z : Matrix (Fin 4) (Fin 4) K
  Oi : Matrix (Fin 4) (Fin 4) K
  Zi : Matrix (Fin 4) (Fin 4) K
  Or : Matrix (Fin 4) (Fin 4) K
  Zr : Matrix (Fin 4) (Fin 4) K
  Oir : Matrix (Fin 4) (Fin 4) K
  Zir : Matrix (Fin 4) (Fin 4) K
  Y : Matrix (Fin 4) (Fin 4) K
  V0 : Matrix (Fin 4) (Fin 4) K
  V1 : Matrix (Fin 4) (Fin 4) K
  rho : K
  ea : K
  ec : K

def shifted (d : AxisData K) (x : K) : M4 (K:=K) := d.A+x • (1 : M4)

def shiftedR (d : AxisData K) (x : K) : M4 (K:=K) := d.Ar+x • (1 : M4)

def mixV (d : AxisData K) (y : K) : M4 (K:=K) := d.V0+y • d.V1

def first (d : AxisData K) (A B Ar Br : M4 (K:=K)) : M4 (K:=K) :=
  d.rho • (B*d.Zi*A*d.Oi*d.Y-d.Y*d.Zir*Ar*d.Oir*Br)

def pair0 (d : AxisData K) (V : M4 (K:=K)) : M4 (K:=K) :=
  compound0 d.A.transpose d.O*V*d.Zr-d.O*V*compound0 d.Ar d.Zr

def pair1 (d : AxisData K) (V : M4 (K:=K)) : M4 (K:=K) :=
  compound1 d.A.transpose d.O*V*d.Zr-d.O*V*compound1 d.Ar d.Zr

def adjDiff (d : AxisData K) (B Br : M4 (K:=K)) : M4 (K:=K) :=
  d.O*B*d.Oi*d.Y-d.Y*d.Zir*Br*d.Zr

def b00 (d : AxisData K) : M4 (K:=K) :=
  first d d.A d.A.transpose d.Ar d.Ar.transpose+pair0 d d.V0
def b10 (d : AxisData K) : M4 (K:=K) :=
  first d 1 d.A.transpose 1 d.Ar.transpose+pair1 d d.V0
def b01 (d : AxisData K) : M4 (K:=K) :=
  first d d.A 1 d.Ar 1+pair0 d d.V1
def b11 (d : AxisData K) : M4 (K:=K) :=
  first d 1 1 1 1+pair1 d d.V1

def c0 (d : AxisData K) : M4 (K:=K) := adjDiff d (adjCoeff d.A 1 0) (adjCoeff d.Ar 1 0)
def c1 (d : AxisData K) : M4 (K:=K) := adjDiff d (adjCoeff d.A 1 1) (adjCoeff d.Ar 1 1)
def c2 (d : AxisData K) : M4 (K:=K) := adjDiff d (adjCoeff d.A 1 2) (adjCoeff d.Ar 1 2)

def bilinear (d : AxisData K) (x y : K) : M4 (K:=K) :=
  b00 d+x • b10 d+y • b01 d+(x*y) • b11 d

def adjQuadratic (d : AxisData K) (y : K) : M4 (K:=K) :=
  c0 d+y • c1 d+y^2 • c2 d

/-- The quadratic leading compounds cancel identically, including
the term containing x²y. No commutativity of V with Omega is used. -/
theorem pair_expand (d : AxisData K) (x y : K)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr) :
    padj (shifted d x*padj d.O*(shifted d x).transpose)*mixV d y*d.Zr-
      d.O*mixV d y*padj ((shiftedR d x).transpose*padj d.Zr*shiftedR d x) =
    pair0 d d.V0+x • pair1 d d.V0+
      y • pair0 d d.V1+(x*y) • pair1 d d.V1 := by
  unfold shifted shiftedR
  rw [compound_transpose_expand d.A d.O hO x, compound_expand d.Ar d.Zr hZ x]
  simp only [mixV,pair0,pair1,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,mul_assoc]
  module

theorem first_expand (d : AxisData K) (x y : K) :
    first d (shifted d x) (shifted d y).transpose
      (shiftedR d x) (shiftedR d y).transpose =
      first d d.A d.A.transpose d.Ar d.Ar.transpose+x • first d 1 d.A.transpose 1 d.Ar.transpose+
      y • first d d.A 1 d.Ar 1+(x*y) • first d 1 1 1 1 := by
  simp only [first,shifted,shiftedR,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
    smul_smul,mul_assoc,mul_one,one_mul]
  module

/-- Both cubic adjugate contributions are Y; they cancel before
the companion-root substitution. -/
theorem adjDiff_one (d : AxisData K)
    (hO : d.O*d.Oi=1) (hZ : d.Zir*d.Zr=1) : adjDiff d 1 1=0 := by
  unfold adjDiff
  simp only [mul_one,one_mul]
  rw [hO,one_mul,mul_assoc,hZ,mul_one,sub_self]

theorem adjDiff_expand (d : AxisData K) (y : K)
    (hO : d.O*d.Oi=1) (hZ : d.Zir*d.Zr=1) :
    adjDiff d (adj4 (shifted d y)) (adj4 (shiftedR d y))=
      adjQuadratic d y := by
  unfold shifted shiftedR
  rw [adj_shift,adj_shift]
  have hlead : d.O*d.Oi*d.Y=d.Y*d.Zir*d.Zr := by
    rw [hO,one_mul,mul_assoc,hZ,mul_one]
  simp only [adjDiff,adjQuadratic,c0,c1,c2,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,mul_one,one_mul,← mul_assoc]
  rw [hlead]
  module

/-- Equation (5) with the determinant f(x)=det(A+xI), in its
literal archived gauge. In particular rho is the Pfaffian product,
not the ruling slope p. -/
def archiveExpression (d : AxisData K) (x y : K) : M4 (K:=K) :=
  let U := shifted d x
  let Ur := shiftedR d x
  first d U (shifted d y).transpose Ur (shiftedR d y).transpose+
    (U.det • ((inv U).transpose*d.O*inv U))*mixV d y*d.Zr-
    d.O*mixV d y*(Ur.det • (inv Ur*d.Zr*(inv Ur).transpose))+
    (d.ec-x*d.ea) • adjDiff d (adj4 (shifted d y)) (adj4 (shiftedR d y))

theorem archive_reduced (d : AxisData K) (x y : K)
    (hx : (shifted d x).det≠0) (hxr : (shiftedR d x).det≠0)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr)
    (hiO : d.O*d.Oi=1) (hiZ : d.Zir*d.Zr=1) :
    archiveExpression d x y =
      bilinear d x y+(d.ec-x*d.ea) • adjQuadratic d y := by
  unfold archiveExpression
  dsimp only
  rw [inverse_compound_transpose _ _ hx hO,inverse_compound _ _ hxr hZ,
    adjDiff_expand d y hiO hiZ]
  have hp := pair_expand d x y hO hZ
  have hf := first_expand d x y
  rw [hf]
  rw [show
    (first d d.A d.A.transpose d.Ar d.Ar.transpose+x • first d 1 d.A.transpose 1 d.Ar.transpose+
      y • first d d.A 1 d.Ar 1+(x*y) • first d 1 1 1 1)+
      padj (shifted d x*padj d.O*(shifted d x).transpose)*mixV d y*d.Zr-
      d.O*mixV d y*padj ((shiftedR d x).transpose*padj d.Zr*shiftedR d x) =
    (first d d.A d.A.transpose d.Ar d.Ar.transpose+x • first d 1 d.A.transpose 1 d.Ar.transpose+
      y • first d d.A 1 d.Ar 1+(x*y) • first d 1 1 1 1)+
    (padj (shifted d x*padj d.O*(shifted d x).transpose)*mixV d y*d.Zr-
      d.O*mixV d y*padj ((shiftedR d x).transpose*padj d.Zr*shiftedR d x)) by abel, hp]
  simp only [bilinear,b00,b10,b01,b11,smul_add]
  abel

/-- n is -(cg+A*p). The companion root is (n-x)/(1+p*x).
The following are the exact coefficients of D(x) times (5). -/
def coeff0 (d : AxisData K) (n : K) : M4 (K:=K) :=
  b00 d+n • b01 d+d.ec • (c0 d+n • c1 d+n^2 • c2 d)

def coeff1 (d : AxisData K) (p n : K) : M4 (K:=K) :=
  p • b00 d+b10 d-b01 d+n • b11 d+
    d.ec • ((2*p) • c0 d+(p*n-1) • c1 d-(2*n) • c2 d)

def coeff2 (d : AxisData K) (p : K) : M4 (K:=K) :=
  p • b10 d-b11 d+d.ec • (p^2 • c0 d-p • c1 d+c2 d)

def commonPoly (d : AxisData K) (p n : K) : Matrix (Fin 4) (Fin 4) (Polynomial K) :=
  fun i j => Polynomial.C (coeff0 d n i j)+
    Polynomial.C (coeff1 d p n i j)*Polynomial.X+
    Polynomial.C (coeff2 d p i j)*Polynomial.X^2

theorem commonPoly_degree (d : AxisData K) (p n : K) (i j : Fin 4) :
    (commonPoly d p n i j).natDegree≤2 := by
  unfold commonPoly
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_mul_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_mul_le _ _).trans (by simp)

theorem commonPoly_eval (d : AxisData K) (p n x : K) :
    (commonPoly d p n).map (Polynomial.evalRingHom x)=
      coeff0 d n+x • coeff1 d p n+x^2 • coeff2 d p := by
  ext i j
  simp [commonPoly,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- Eliminate the companion root without imposing Q(x)=0.
The same polynomial works in either root order. -/
theorem commonPoly_mobius (d : AxisData K) (p n x y : K)
    (hy : (1+p*x)*y=n-x) (hea : d.ea+p*d.ec=0) :
    (commonPoly d p n).map (Polynomial.evalRingHom x)=
      (1+p*x) • (bilinear d x y+(d.ec-x*d.ea) • adjQuadratic d y) := by
  have he : d.ea= -p*d.ec := by linear_combination hea
  have hyy : (1+p*x)^2*y^2=(n-x)^2 := by
    rw [← hy]; ring
  rw [commonPoly_eval]
  simp only [coeff0,coeff1,coeff2,bilinear,adjQuadratic,he,
    smul_add,smul_sub,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  -- Coefficients are arbitrary fixed entries; only the two scalar
  -- Mobius equations are used.
  linear_combination
    -(b01 d i j+x*b11 d i j+d.ec*(1+p*x)*c1 d i j)*hy-
    d.ec*c2 d i j*hyy

theorem commonPoly_archive (d : AxisData K) (p n x y : K)
    (hy : (1+p*x)*y=n-x) (hea : d.ea+p*d.ec=0)
    (hx : (shifted d x).det≠0) (hxr : (shiftedR d x).det≠0)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr)
    (hiO : d.O*d.Oi=1) (hiZ : d.Zir*d.Zr=1) :
    (commonPoly d p n).map (Polynomial.evalRingHom x)=
      (1+p*x) • archiveExpression d x y := by
  rw [archive_reduced d x y hx hxr hO hZ hiO hiZ]
  exact commonPoly_mobius d p n x y hy hea

end
end Brent.Paper2.Nonlinear.Receiving.CrossComplement
