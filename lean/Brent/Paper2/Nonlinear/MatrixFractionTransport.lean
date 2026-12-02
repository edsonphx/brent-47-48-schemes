import Brent.Paper2.Nonlinear.RegularFractionTransport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Entrywise fraction transport respects finite products, determinants,
and polynomial evaluation. Only unit images of the denominators are
needed; the target need not be a field or an integral domain. -/
namespace Brent.Paper2.Nonlinear.RegularFractionTransport

variable {R F S : Type*} [CommRing R] [Field F] [CommRing S]
variable (e : R →+* F) (f : R →+* S)

theorem prod {I : Type*} (s : Finset I) (x : I → F) (y : I → S)
    (h : ∀ i ∈ s, Compatible e f (x i) (y i)) :
    Compatible e f (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one e f
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact mul e f (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem intCast (z : ℤ) : Compatible e f (z : F) (z : S) := by
  simpa only [map_intCast] using of_ring e f (z : R)

theorem matrix_add {I J : Type*}
    {A B : Matrix I J F} {A' B' : Matrix I J S}
    (hA : MatrixCompatible e f A A') (hB : MatrixCompatible e f B B') :
    MatrixCompatible e f (A+B) (A'+B') :=
  fun i j => add e f (hA i j) (hB i j)

theorem matrix_neg {I J : Type*}
    {A : Matrix I J F} {A' : Matrix I J S}
    (hA : MatrixCompatible e f A A') :
    MatrixCompatible e f (-A) (-A') :=
  fun i j => neg e f (hA i j)

theorem matrix_sub {I J : Type*}
    {A B : Matrix I J F} {A' B' : Matrix I J S}
    (hA : MatrixCompatible e f A A') (hB : MatrixCompatible e f B B') :
    MatrixCompatible e f (A-B) (A'-B') :=
  fun i j => sub e f (hA i j) (hB i j)

theorem matrix_smul {I J : Type*} {x : F} {y : S}
    {A : Matrix I J F} {B : Matrix I J S}
    (hx : Compatible e f x y) (hA : MatrixCompatible e f A B) :
    MatrixCompatible e f (x • A) (y • B) :=
  fun i j => mul e f hx (hA i j)

theorem matrix_one {I : Type*} [DecidableEq I] :
    MatrixCompatible e f (1 : Matrix I I F) (1 : Matrix I I S) := by
  intro i j
  by_cases h : i=j
  · subst j
    simpa using one e f
  · simpa [Matrix.one_apply,h] using zero e f

theorem matrix_det {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I F} {B : Matrix I I S}
    (hA : MatrixCompatible e f A B) : Compatible e f A.det B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply sum e f Finset.univ
  intro σ _
  exact mul e f (intCast e f (Equiv.Perm.sign σ))
    (prod e f Finset.univ _ _ (fun i _ => hA (σ i) i))

theorem polynomial_eval₂ {C : Type*} [CommRing C]
    (g : C →+* F) (h : C →+* S)
    (hc : ∀ a : C, Compatible e f (g a) (h a))
    {x : F} {y : S} (hx : Compatible e f x y) (p : Polynomial C) :
    Compatible e f (p.eval₂ g x) (p.eval₂ h y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval₂_add] using add e f hp hq
  | monomial n a =>
    simpa only [Polynomial.eval₂_monomial] using mul e f (hc a) (pow e f hx n)

end Brent.Paper2.Nonlinear.RegularFractionTransport
