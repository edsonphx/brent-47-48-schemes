import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Port of the explicit scalar graph formulas from
certificates/dps48/verify_graph.py and marked-transfer.md.
The denominators are kept as hypotheses in the generic identities.
The marked and relative anchor values below are computed over Rat,
not treated as axioms or imported logs.

The full eight-entry original graph-table binding, quartic squarefree
certificate and remaining reflected odd trace relation are still open. -/
namespace Brent.Paper2.ActualGraph

section Generic
variable {F : Type*} [Field F]

def q (A T : F) : F := (A+T)^2
def κbase (A T : F) : F := (A+1)*(A+T^2)
def pencil (T z : F) : F := ((T+1)*z+2*T)*((T+1)*z+2)

def g1 (A T z y : F) : F :=
  q A T*q A T*z*pencil T z-4*T*κbase A T*q A T*z*y*(z+2)

def g0 (A T z y : F) : F :=
  4*T*κbase A T*q A T*z*y*(z+2)-16*A*T*T*κbase A T*y*y*(z+2)

def cgraph (A T z y : F) : F := -g0 A T z y/g1 A T z y

def ydisc (A T z y c : F) : F :=
  8*A*T*(z+2)*y/q A T-z*(1-c)*(z+2)

def delta (A T z c : F) : F :=
  z*(z+2)*(z*(z+2)*(1-c)^2+4*A*c*pencil T z/κbase A T)

theorem discriminant_identity (A T z y c : F)
    (hq : q A T≠0) (hK : κbase A T≠0) :
    ydisc A T z y c^2-delta A T z c+
      4*A*(z+2)*(c*g1 A T z y+g0 A T z y)/
        (κbase A T*q A T*q A T)=0 := by
  unfold ydisc delta g1 g0
  field_simp [hq,hK] <;> ring

theorem graph_relation (A T z y : F) (hg : g1 A T z y≠0) :
    cgraph A T z y*g1 A T z y+g0 A T z y=0 := by
  unfold cgraph
  field_simp [hg] <;> ring

theorem discriminant_on_graph (A T z y : F)
    (hq : q A T≠0) (hK : κbase A T≠0) (hg : g1 A T z y≠0) :
    ydisc A T z y (cgraph A T z y)^2 =
      delta A T z (cgraph A T z y) := by
  have h := discriminant_identity A T z y (cgraph A T z y) hq hK
  rw [graph_relation A T z y hg,mul_zero,zero_div,add_zero] at h
  exact sub_eq_zero.mp h

theorem recover_y (A T z y c : F)
    (hq : q A T≠0) (h : 8*A*T*(z+2)≠0) :
    (ydisc A T z y c+z*(1-c)*(z+2))*q A T/
      (8*A*T*(z+2))=y := by
  unfold ydisc
  have h' : (8 : F)≠0 := by
    intro hz
    apply h
    simp [hz]
  have hA : A≠0 := by intro hz; apply h; simp [hz]
  have hT : T≠0 := by intro hz; apply h; simp [hz]
  have hz : z+2≠0 := by intro hz; apply h; simp [hz]
  field_simp [hq,h',hA,hT,hz] <;> ring

/-- The marked reciprocal chart has no negative powers of v. -/
def regZ (v k : F) : F := -2+v^2*k

def regG1 (A T v k : F) : F :=
  let z := regZ v k
  q A T*q A T*z*pencil T z-
    4*T*κbase A T*q A T*z*(z+1)*v*k

def regG0 (A T v k : F) : F :=
  let z := regZ v k
  4*T*κbase A T*q A T*z*(z+1)*v*k-
    16*A*T*T*κbase A T*(z+1)^2*k

def regC (A T v k : F) : F := -regG0 A T v k/regG1 A T v k

theorem reciprocal_g1 (A T v k : F) (hv : v≠0) :
    g1 A T (regZ v k) ((regZ v k+1)/v)=regG1 A T v k := by
  simp only [g1,regG1,regZ]
  field_simp [hv] <;> ring

theorem reciprocal_g0 (A T v k : F) (hv : v≠0) :
    g0 A T (regZ v k) ((regZ v k+1)/v)=regG0 A T v k := by
  simp only [g0,regG0,regZ]
  field_simp [hv] <;> ring

theorem reciprocal_c (A T v k : F) (hv : v≠0) :
    cgraph A T (regZ v k) ((regZ v k+1)/v)=regC A T v k := by
  unfold cgraph regC
  rw [reciprocal_g0 A T v k hv,reciprocal_g1 A T v k hv]

/-- Raw five base coordinates plus the graph parameter. -/
def rawBase (A T t r v k : F) : Fin 6 → F :=
  ![2*A/(1+A),A*(1+t*r*r)/(1+A),regC A T v k,r,
    2*A*T*t/(1+A),v]

end Generic

section RationalAnchors

theorem marked_denominator : regG1 (1 : Rat) 1 0 (-2) = -128 := by
  norm_num [regG1,regZ,q,κbase,pencil]

theorem marked_c : regC (1 : Rat) 1 0 (-2) = 1 := by
  norm_num [regC,regG0,regG1,regZ,q,κbase,pencil]

theorem marked_base :
    rawBase (1 : Rat) 1 1 1 0 (-2) = ![1,1,1,1,1,0] := by
  funext i
  fin_cases i <;> norm_num [rawBase,marked_c]

theorem relative_c : cgraph (3 : Rat) 5 (-6) (-5/2) = -2275/5696 := by
  norm_num [cgraph,g1,g0,q,κbase,pencil]

theorem relative_g1_ne : g1 (3 : Rat) 5 (-6) (-5/2) ≠ 0 := by
  norm_num [g1,q,κbase,pencil]

end RationalAnchors

section Reflection
variable {F : Type*} [Field F]

def reflDen (d h z : F) : F := 4*d*(z+1)^2-h*h*z*(z+2)
def reflA (d h z : F) : F := -2*d*(z+1)*(z+2)/reflDen d h z
def reflB (d h z : F) : F := h*z*(z+2)/reflDen d h z

def evenV (d h z : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1+reflA d h z,-d*reflB d h z;
     reflB d h z,1+reflA d h z+h*reflB d h z]

def evenW (d h z : F) : Matrix (Fin 2) (Fin 2) F :=
  !![-(z+2)/z,-(z+2)*h/z;
     (z+2)*h/(d*z),-(z+2)/z+(z+2)*h*h/(d*z)]

theorem even_inverse (d h z : F) (hd : d≠0) (hz : z≠0)
    (he : reflDen d h z≠0) :
    evenV d h z*(1-evenW d h z)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.one_apply,Matrix.sub_apply,
      Fin.sum_univ_two,evenV,evenW,reflA,reflB] <;>
    field_simp [hd,hz,he] <;>
    unfold reflDen <;> ring

theorem evenW_det (d h z : F) (hd : d≠0) (hz : z≠0) :
    (evenW d h z).det=((z+2)/z)^2 := by
  rw [Matrix.det_fin_two]
  simp [evenW]
  field_simp [hd,hz] <;> ring

def reflKappa (d h z : F) : F := d*z*z*(z+1)/reflDen d h z

/-- The odd reflected identity reduces to two scalar coefficients, so
it holds for the formal odd matrix rather than only for a chosen pencil. -/
theorem odd_scalar_coeffs (d h z : F) (hd : d≠0) (hz : z≠0)
    (he : reflDen d h z≠0) :
    1+reflA d h z+h*reflB d h z+
      reflKappa d h z*(1-(z+2)/z)=0 ∧
    -(z+1)*reflB d h z+
      reflKappa d h z*((z+2)*h/(d*z))=0 := by
  constructor <;> simp only [reflA,reflB,reflKappa] <;>
    field_simp [hd,hz,he] <;> unfold reflDen <;> ring

theorem odd_reflection (d h z : F) (Bo : Matrix (Fin 2) (Fin 2) F)
    (hd : d≠0) (hz : z≠0) (he : reflDen d h z≠0) :
    let N := (1+reflA d h z+h*reflB d h z) • (1 : Matrix (Fin 2) (Fin 2) F) -
      ((z+1)*reflB d h z) • Bo
    let W := ((z+2)/z) • (1 : Matrix (Fin 2) (Fin 2) F) -
      ((z+2)*h/(d*z)) • Bo
    N+reflKappa d h z • (1-W)=0 := by
  obtain ⟨hI,hB⟩ := odd_scalar_coeffs d h z hd hz he
  dsimp
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.zero_apply,smul_eq_mul]
  calc
    _ = (1+reflA d h z+h*reflB d h z+
          reflKappa d h z*(1-(z+2)/z))*(1 : Matrix (Fin 2) (Fin 2) F) i j+
        (-(z+1)*reflB d h z+
          reflKappa d h z*((z+2)*h/(d*z)))*Bo i j := by ring
    _ = 0 := by simp only [hI,hB,zero_mul,add_zero]

end Reflection
end Brent.Paper2.ActualGraph
