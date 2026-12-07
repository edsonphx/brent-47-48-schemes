import Brent.Paper2.Nonlinear.CyclicAlternatingForms
import Mathlib.Tactic.Module

/-! Tracefree quadratic division produces exact linear pull-through
identities for alternating contractions. The cyclic basis is used only
to kill a skew intertwiner; neither the quadratic nor a shifted operator
is inverted. -/
namespace Brent.Paper2.Nonlinear.TracefreeQuadraticDivision

open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]
abbrev M := Matrix (Fin 4) (Fin 4) K
abbrev Mixing := Matrix (Fin 2) (Fin 2) K

def mix (N : Fin 2 → M (K:=K)) (T : Mixing (K:=K)) (h : Fin 2) : M (K:=K) :=
  T h 0 • N 0+T h 1 • N 1

def rightForm (O : M (K:=K)) (N : Fin 2 → M (K:=K))
    (T : Mixing (K:=K)) : M (K:=K) :=
  (N 0).transpose*O*mix N T 1-(N 1).transpose*O*mix N T 0

def leftForm (O : M (K:=K)) (N : Fin 2 → M (K:=K))
    (T : Mixing (K:=K)) : M (K:=K) :=
  mix N T 0*O*(N 1).transpose-mix N T 1*O*(N 0).transpose

theorem rightForm_skew (O : M (K:=K)) (N : Fin 2 → M (K:=K))
    (T : Mixing (K:=K)) (hO : O.transpose= -O) (hT : T 1 1= -T 0 0) :
    (rightForm O N T).transpose= -rightForm O N T := by
  simp only [rightForm,mix,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_transpose,
    Matrix.transpose_neg,hO,hT,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_neg,neg_smul,neg_mul,mul_neg,mul_assoc]
  module

theorem leftForm_skew (O : M (K:=K)) (N : Fin 2 → M (K:=K))
    (T : Mixing (K:=K)) (hO : O.transpose= -O) (hT : T 1 1= -T 0 0) :
    (leftForm O N T).transpose= -leftForm O N T := by
  simp only [leftForm,mix,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_transpose,
    Matrix.transpose_neg,hO,hT,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_neg,neg_smul,neg_mul,mul_neg,mul_assoc]
  module

theorem rightForm_division (O X Q : M (K:=K)) (N : Fin 2 → M (K:=K))
    (E A C : Mixing (K:=K))
    (h : ∀ i, mix N E i*Q=mix N A i*X+mix N C i) :
    rightForm O N E*Q=rightForm O N A*X+rightForm O N C := by
  calc
    _ = (N 0).transpose*O*(mix N E 1*Q)-
        (N 1).transpose*O*(mix N E 0*Q) := by
      unfold rightForm
      noncomm_ring
    _ = _ := by
      rw [h 1,h 0]
      unfold rightForm
      noncomm_ring

theorem leftForm_division (O X Q : M (K:=K)) (N : Fin 2 → M (K:=K))
    (E A C : Mixing (K:=K))
    (h : ∀ i, Q*mix N E i=X*mix N A i+mix N C i) :
    Q*leftForm O N E=X*leftForm O N A+leftForm O N C := by
  calc
    _ = (Q*mix N E 0)*O*(N 1).transpose-
        (Q*mix N E 1)*O*(N 0).transpose := by
      unfold leftForm
      noncomm_ring
    _ = _ := by
      rw [h 0,h 1]
      unfold leftForm
      noncomm_ring

def quadratic (X : M (K:=K)) (c a : K) : M (K:=K) :=
  X*X-c • X-a • (1 : M (K:=K))

theorem quadratic_transpose (X : M (K:=K)) (c a : K) :
    (quadratic X c a).transpose=quadratic X.transpose c a := by
  simp only [quadratic,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_smul,Matrix.transpose_one]

def rightDefect (X E A : M (K:=K)) (c : K) : M (K:=K) :=
  A+c • E-X.transpose*E-E*X

theorem rightDefect_skew (X E A : M (K:=K)) (c : K)
    (hE : E.transpose= -E) (hA : A.transpose= -A) :
    (rightDefect X E A c).transpose= -rightDefect X E A c := by
  simp only [rightDefect,Matrix.transpose_sub,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,
    hE,hA,neg_mul,mul_neg,smul_neg]
  module

theorem transpose_division (X Q E A C : M (K:=K))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : E*Q=A*X+C) : Q.transpose*E=X.transpose*A+C := by
  have ht := congrArg Matrix.transpose h
  simp only [Matrix.transpose_mul,Matrix.transpose_add,hE,hA,hC,
    neg_mul,mul_neg] at ht
  exact neg_injective (ht.trans (neg_add _ _).symm)

/-- The quadratic division relation forces the remaining defect to
intertwine X with its transpose. -/
theorem rightDefect_intertwines (X E A C : M (K:=K)) (c a : K)
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : E*quadratic X c a=A*X+C) :
    rightDefect X E A c*X=X.transpose*rightDefect X E A c := by
  have ht := transpose_division X (quadratic X c a) E A C hE hA hC h
  apply sub_eq_zero.mp
  calc
    _ = (A*X+C-E*quadratic X c a)+
        ((quadratic X c a).transpose*E-X.transpose*A-C) := by
      simp only [rightDefect,quadratic,Matrix.transpose_sub,Matrix.transpose_mul,
        Matrix.transpose_smul,Matrix.transpose_one,
        Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,
        one_mul,mul_one,mul_assoc]
      module
    _ = 0 := by rw [h,ht]; abel

theorem right_linear (X E A C : M (K:=K)) (c a : K) (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : E*quadratic X c a=A*X+C) :
    A+c • E=X.transpose*E+E*X := by
  have hz := CyclicAlternatingForms.right_zero_of_cyclic X (rightDefect X E A c) v
    hv (rightDefect_skew X E A c hE hA)
    (rightDefect_intertwines X E A C c a hE hA hC h)
  unfold rightDefect at hz
  calc
    _ = (A+c • E-X.transpose*E-E*X)+(X.transpose*E+E*X) := by module
    _ = _ := by rw [hz,zero_add]

theorem left_linear (X E A C : M (K:=K)) (c a : K) (v : Fin 4 → K)
    (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : quadratic X c a*E=X*A+C) :
    A+c • E=X*E+E*X.transpose := by
  have ht : E*(quadratic X c a).transpose=A*X.transpose+C := by
    have hh := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul,Matrix.transpose_add,hE,hA,hC,
      neg_mul,mul_neg] at hh
    exact neg_injective (hh.trans (neg_add _ _).symm)
  rw [quadratic_transpose] at ht
  have hi := rightDefect_intertwines X.transpose E A C c a hE hA hC ht
  have his : X*rightDefect X.transpose E A c=
      rightDefect X.transpose E A c*X.transpose := by
    simpa only [Matrix.transpose_transpose] using hi.symm
  have hz := CyclicAlternatingForms.left_zero_of_cyclic X
    (rightDefect X.transpose E A c) v hv
    (rightDefect_skew X.transpose E A c hE hA) his
  simp only [rightDefect,Matrix.transpose_transpose] at hz
  calc
    _ = (A+c • E-X*E-E*X.transpose)+(X*E+E*X.transpose) := by module
    _ = _ := by rw [hz,zero_add]

theorem right_shift_factor (X E A C : M (K:=K)) (c a x : K)
    (v : Fin 4 → K) (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : E*quadratic X c a=A*X+C) :
    (x+c) • E-E*X+A=(X+x • (1 : M (K:=K))).transpose*E := by
  have hl := right_linear X E A C c a v hv hE hA hC h
  have hz : A+c • E-E*X=X.transpose*E := by rw [hl]; module
  calc
    _ = x • E+(A+c • E-E*X) := by module
    _ = x • E+X.transpose*E := by rw [hz]
    _ = _ := by
      simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,
        Matrix.add_mul,Matrix.smul_mul,one_mul]
      module

theorem left_shift_factor (X E A C : M (K:=K)) (c a x : K)
    (v : Fin 4 → K) (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : quadratic X c a*E=X*A+C) :
    (x+c) • E-X*E+A=E*(X+x • (1 : M (K:=K))).transpose := by
  have hl := left_linear X E A C c a v hv hE hA hC h
  have hz : A+c • E-X*E=E*X.transpose := by rw [hl]; module
  calc
    _ = x • E+(A+c • E-X*E) := by module
    _ = x • E+E*X.transpose := by rw [hz]
    _ = _ := by
      simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,
        Matrix.mul_add,Matrix.mul_smul,mul_one]
      module

/-- The original affine donor numerator has the transposed reference
shift as an exact polynomial factor. All factors remain visible. -/
theorem right_quadratic_factor (X E A C : M (K:=K)) (c a x : K)
    (v : Fin 4 → K) (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : E*quadratic X c a=A*X+C) :
    A*(x • X-a • (1 : M (K:=K)))+C*((x+c) • (1 : M (K:=K))-X)=
      (X+x • (1 : M (K:=K))).transpose*E*quadratic X c a := by
  have hc : C=E*quadratic X c a-A*X := by rw [h]; abel
  calc
    _ = ((x+c) • E-E*X+A)*quadratic X c a := by
      rw [hc]
      simp only [quadratic,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
        Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,
        smul_smul,add_smul,sub_smul,one_mul,mul_one,mul_assoc]
      module
    _ = _ := by rw [right_shift_factor X E A C c a x v hv hE hA hC h]

theorem left_quadratic_factor (X E A C : M (K:=K)) (c a x : K)
    (v : Fin 4 → K) (hv : IsUnit (CyclicAlternatingForms.cyclic X v))
    (hE : E.transpose= -E) (hA : A.transpose= -A) (hC : C.transpose= -C)
    (h : quadratic X c a*E=X*A+C) :
    (x • X-a • (1 : M (K:=K)))*A+((x+c) • (1 : M (K:=K))-X)*C=
      quadratic X c a*E*(X+x • (1 : M (K:=K))).transpose := by
  have hc : C=quadratic X c a*E-X*A := by rw [h]; abel
  calc
    _ = quadratic X c a*((x+c) • E-X*E+A) := by
      rw [hc]
      simp only [quadratic,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,
        Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,
        smul_smul,add_smul,sub_smul,one_mul,mul_one,mul_assoc]
      module
    _ = _ := by rw [left_shift_factor X E A C c a x v hv hE hA hC h,mul_assoc]

end Brent.Paper2.Nonlinear.TracefreeQuadraticDivision
