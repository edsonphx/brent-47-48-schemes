import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.CharZero.Infinite

/-! Extend polynomial matrix identities from a punctured scalar line.
The represented functions are the original functions supplied by callers;
the polynomial witnesses are used only to prove the extension. -/
namespace Brent.Paper2.Nonlinear.PolynomialMatrixExtension
noncomputable section
variable {R : Type*} [CommRing R]

def Represented (f : R → R) : Prop :=
  ∃ p : Polynomial R,∀ x,p.eval x=f x

theorem constant (a : R) : Represented (fun _ => a) :=
  ⟨Polynomial.C a,fun _ => Polynomial.eval_C⟩

theorem coordinate : Represented (fun x : R => x) :=
  ⟨Polynomial.X,fun _ => Polynomial.eval_X⟩

theorem add {f g : R → R} (hf : Represented f) (hg : Represented g) :
    Represented (fun x => f x+g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,?_⟩
  intro x
  simp only [Polynomial.eval_add,hp,hq]

theorem subtract {f g : R → R} (hf : Represented f) (hg : Represented g) :
    Represented (fun x => f x-g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p-q,?_⟩
  intro x
  simp only [Polynomial.eval_sub,hp,hq]

theorem multiply {f g : R → R} (hf : Represented f) (hg : Represented g) :
    Represented (fun x => f x*g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p*q,?_⟩
  intro x
  simp only [Polynomial.eval_mul,hp,hq]

theorem negate {f : R → R} (hf : Represented f) :
    Represented (fun x => -f x) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨-p,?_⟩
  intro x
  simp only [Polynomial.eval_neg,hp]

theorem power {f : R → R} (hf : Represented f) (n : ℕ) :
    Represented (fun x => (f x)^n) := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p^n,?_⟩
  intro x
  simp only [Polynomial.eval_pow,hp]

variable {ι : Type*}

def MatrixRepresented (F : R → Matrix ι ι R) : Prop :=
  ∃ P : Matrix ι ι (Polynomial R),
    ∀ x,P.map (Polynomial.evalRingHom x)=F x

theorem matrix_of_entries (F : R → Matrix ι ι R)
    (h : ∀ i j,Represented (fun x => F x i j)) : MatrixRepresented F := by
  classical
  let P : Matrix ι ι (Polynomial R) := fun i j => Classical.choose (h i j)
  refine ⟨P,?_⟩
  intro x
  ext i j
  exact Classical.choose_spec (h i j) x

theorem matrix_entry {F : R → Matrix ι ι R} (h : MatrixRepresented F) (i j : ι) :
    Represented (fun x => F x i j) := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P i j,?_⟩
  intro x
  exact congrArg (fun M : Matrix ι ι R => M i j) (hP x)

variable [Fintype ι] [DecidableEq ι]

theorem matrix_multiply {F G : R → Matrix ι ι R}
    (hF : MatrixRepresented F) (hG : MatrixRepresented G) :
    MatrixRepresented (fun x => F x*G x) := by
  obtain ⟨P,hP⟩ := hF
  obtain ⟨Q,hQ⟩ := hG
  refine ⟨P*Q,?_⟩
  intro x
  rw [Matrix.map_mul,hP,hQ]

theorem matrix_adjugate {F : R → Matrix ι ι R} (hF : MatrixRepresented F) :
    MatrixRepresented (fun x => (F x).adjugate) := by
  obtain ⟨P,hP⟩ := hF
  refine ⟨P.adjugate,?_⟩
  intro x
  exact ((Polynomial.evalRingHom x).map_adjugate P).trans
    (congrArg Matrix.adjugate (hP x))

variable [IsDomain R] [Infinite R]

/-- Multiplication by X supplies the omitted value at zero before
polynomial extensionality is used. No value of the function is changed. -/
theorem zero_of_nonzero {f : R → R} (hf : Represented f)
    (h : ∀ x,x≠0 → f x=0) (x : R) : f x=0 := by
  obtain ⟨p,hp⟩ := hf
  have hz : Polynomial.X*p=0 := Polynomial.funext fun y => by
    simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero,hp]
    by_cases hy : y=0
    · simp only [hy,zero_mul]
    · rw [h y hy,mul_zero]
  have hp0 : p=0 :=
    (mul_eq_zero.mp hz).resolve_left Polynomial.X_ne_zero
  rw [← hp,hp0,Polynomial.eval_zero]

theorem matrix_eq_of_nonzero {F G : R → Matrix ι ι R}
    (hF : MatrixRepresented F) (hG : MatrixRepresented G)
    (h : ∀ x,x≠0 → F x=G x) (x : R) : F x=G x := by
  ext i j
  apply sub_eq_zero.mp
  apply zero_of_nonzero (subtract (matrix_entry hF i j) (matrix_entry hG i j))
  intro y hy
  rw [h y hy,sub_self]

end
end Brent.Paper2.Nonlinear.PolynomialMatrixExtension
