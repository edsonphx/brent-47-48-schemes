import Brent.Paper2.RestrictedOrbits.PivotOpen
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.FinitePresentation

/-! A finite-type algebraic torus over K, represented by the localization
of a polynomial ring at the product of its 2*|S| variables. This is the
coordinate ring of the actual scaling group, not its formal germ. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial
open scoped BigOperators
noncomputable section

variable (K : Type*) [Field K] (S : Finset Term)

abbrev TorusVar := S × Fin 2
abbrev TorusPoly := MvPolynomial (TorusVar S) K

def torusProduct : TorusPoly K S := ∏ i : TorusVar S, X i

abbrev TorusRing := Localization.Away (torusProduct K S)

def torusVariable (i : TorusVar S) : TorusRing K S :=
  algebraMap (TorusPoly K S) (TorusRing K S) (X i)

def torusConstants : K →+* TorusRing K S :=
  (algebraMap (TorusPoly K S) (TorusRing K S)).comp C

theorem torusVariable_unit (i : TorusVar S) :
    IsUnit (torusVariable K S i) := by
  have h : IsUnit (∏ j : TorusVar S, torusVariable K S j) := by
    simpa only [torusProduct,map_prod,torusVariable]
      using away_unit (torusProduct K S)
  exact unit_of_finset_prod Finset.univ (torusVariable K S) h i (Finset.mem_univ i)

def torusUnit (i : TorusVar S) : (TorusRing K S)ˣ :=
  (torusVariable_unit K S i).unit

@[simp] theorem torusUnit_val (i : TorusVar S) :
    (torusUnit K S i : TorusRing K S) = torusVariable K S i :=
  (torusVariable_unit K S i).unit_spec

def torusScale : Scale S (TorusRing K S) :=
  (fun s => torusUnit K S (s,0),fun s => torusUnit K S (s,1))

instance torus_finiteType : Algebra.FiniteType K (TorusRing K S) := by
  infer_instance

theorem torus_variable_count : Fintype.card (TorusVar S) = 2 * S.card := by
  simp [TorusVar,Fintype.card_prod,Nat.mul_comm]

section Evaluation
variable {R : Type*} [CommRing R]

def scaleCoordinate (g : Scale S R) (i : TorusVar S) : Rˣ :=
  if i.2 = 0 then g.1 i.1 else g.2 i.1

@[simp] theorem scaleCoordinate_zero (g : Scale S R) (s : S) :
    scaleCoordinate S g (s,0) = g.1 s := by
  simp [scaleCoordinate]

@[simp] theorem scaleCoordinate_one (g : Scale S R) (s : S) :
    scaleCoordinate S g (s,1) = g.2 s := by
  simp [scaleCoordinate]

theorem eval_torusProduct_unit (f : K →+* R) (g : Scale S R) :
    IsUnit (eval₂Hom f (fun i => (scaleCoordinate S g i : R)) (torusProduct K S)) := by
  rw [torusProduct,map_prod]
  simp only [eval₂Hom_X']
  let a : (TorusVar S) → Rˣ := scaleCoordinate S g
  have h := (∏ i : TorusVar S, a i).isUnit
  simpa only [Units.val_prod,a] using h

def torusEvaluate (f : K →+* R) (g : Scale S R) : TorusRing K S →+* R :=
  awayLift (eval₂Hom f (fun i => (scaleCoordinate S g i : R)))
    (torusProduct K S) (eval_torusProduct_unit K S f g)

@[simp] theorem torusEvaluate_variable (f : K →+* R) (g : Scale S R)
    (i : TorusVar S) :
    torusEvaluate K S f g (torusVariable K S i) = (scaleCoordinate S g i : R) := by
  rw [torusEvaluate,torusVariable,awayLift_base,eval₂Hom_X']

@[simp] theorem torusEvaluate_constant (f : K →+* R) (g : Scale S R) (c : K) :
    torusEvaluate K S f g (torusConstants K S c) = f c := by
  change torusEvaluate K S f g
    (algebraMap (TorusPoly K S) (TorusRing K S) (C c)) = f c
  rw [torusEvaluate,awayLift_base,eval₂Hom_C]

theorem torus_hom_ext (f g : TorusRing K S →+* R)
    (hc : ∀ c, f (torusConstants K S c) = g (torusConstants K S c))
    (hv : ∀ i, f (torusVariable K S i) = g (torusVariable K S i)) : f = g := by
  apply away_hom_ext
  have he : f.comp (algebraMap (TorusPoly K S) (TorusRing K S)) =
      g.comp (algebraMap (TorusPoly K S) (TorusRing K S)) := by
    apply MvPolynomial.ringHom_ext
    · exact hc
    · exact hv
  intro a
  exact DFunLike.congr_fun he a

theorem torusEvaluate_scale (f : K →+* R) (g : Scale S R) :
    mapScale (torusEvaluate K S f g) (torusScale K S) = g := by
  apply Prod.ext
  · funext s
    apply Units.ext
    change torusEvaluate K S f g (torusUnit K S (s,0) : TorusRing K S) = _
    rw [torusUnit_val,torusEvaluate_variable,scaleCoordinate_zero]
  · funext s
    apply Units.ext
    change torusEvaluate K S f g (torusUnit K S (s,1) : TorusRing K S) = _
    rw [torusUnit_val,torusEvaluate_variable,scaleCoordinate_one]

/-- A morphism out of the torus coordinate ring is uniquely determined
by its constants and its images of the universal scaling units. -/
theorem torusEvaluate_unique (f : K →+* R) (g : Scale S R)
    (z : TorusRing K S →+* R)
    (hc : z.comp (torusConstants K S) = f)
    (hg : mapScale z (torusScale K S) = g) :
    z = torusEvaluate K S f g := by
  apply torus_hom_ext
  · intro c
    rw [torusEvaluate_constant]
    exact DFunLike.congr_fun hc c
  · rintro ⟨s,i⟩
    fin_cases i
    · have h := congrArg (fun a : Scale S R => (a.1 s : R)) hg
      change z (torusUnit K S (s,0) : TorusRing K S) = (g.1 s : R) at h
      rw [torusUnit_val] at h
      simpa only [torusEvaluate_variable,scaleCoordinate_zero] using h
    · have h := congrArg (fun a : Scale S R => (a.2 s : R)) hg
      change z (torusUnit K S (s,1) : TorusRing K S) = (g.2 s : R) at h
      rw [torusUnit_val] at h
      simpa only [torusEvaluate_variable,scaleCoordinate_one] using h

end Evaluation
end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.torusVariable_unit
#print axioms Brent.Paper2.RestrictedOrbits.torusEvaluate_scale
#print axioms Brent.Paper2.RestrictedOrbits.torusEvaluate_unique
