import Brent.Paper2.Residual.PhysicalCoefficientMark
import Brent.Paper2.Spectral.GraphFamilyMembership
import Brent.Paper2.Spectral.FormalQuadricMark

/-! Compose the genuine formal graph family with the actual rational
pivot certificate, without assuming normal coordinates or an exact
membership matrix. Descent from the splitting field is coefficientwise.
The final theorem uses the physical coefficient operator, not an
arbitrary H and a supplied hform identity. -/
namespace Brent.Paper2.Residual.ClosureFromGraphFamilies
open scoped BigOperators
open MvPowerSeries
open Spectral.GraphFamilyMembership
open Spectral.ActualRelativeMembership
open RationalAnchor (spectralRows spectralCols group pivot pivot_nonzero moving)
open PhysicalGroupPullback (Data AtMark f H da db dc)

variable {K σ : Type} [Field K] [Algebra Rat K]
  [Fintype σ] [DecidableEq σ]

abbrev Vars (σ : Type) := σ ⊕ Fin 46
abbrev Series (σ K : Type) := MvPowerSeries (Vars σ) K

def liftF (F : Fin 64 → Series σ Rat) : Fin 64 → Series σ K :=
  fun i => MvPowerSeries.map (algebraMap Rat K) (F i)

theorem selected_lift (g : Fin 9) :
    ((selectedJac g).map (algebraMap Rat K)).submatrix spectralRows id=
      (pivot (group g)).map (algebraMap Rat K) := by
  rw [← selected_pivot]
  rfl

theorem marked_product (g : Fin 9) :
    markedL g*pivot (group g)=selectedJac g := by
  rw [markedL_eq,selected_pivot,mul_assoc,
    Matrix.nonsing_inv_mul _ (pivot_nonzero g).isUnit,mul_one]

/-- A recovered actual graph family implies all 64 equations belong
to the selected ideal over Q, with the correct marked L. -/
theorem membership (g : Fin 9)
    (F : Fin 64 → Series σ Rat)
    (family : Vars σ → MvPowerSeries σ K)
    (recover : σ → Series σ K)
    (C : Matrix (Vars σ) (Fin 46) K)
    (hf : ∀ i, constantCoeff (family i)=0)
    (hr : ∀ i, subst family (recover i)=X i)
    (hz : ∀ i, subst family (liftF (K:=K) F i)=0)
    (hJ : jac (liftF (K:=K) F)*C=(selectedJac g).map (algebraMap Rat K)) :
    ∃ L : Matrix (Fin 64) (Fin 46) (Series σ Rat),
      (∀ i, F i=L.mulVec (F ∘ spectralRows) i) ∧
      L.map constantCoeff=markedL g := by
  have hP : ((jac (liftF (K:=K) F)).submatrix spectralRows id)*C=
      (pivot (group g)).map (algebraMap Rat K) := by
    have h := congrArg (fun m : Matrix (Fin 64) (Fin 46) K =>
      m.submatrix spectralRows id) hJ
    rw [selected_lift] at h
    exact h
  have hu : IsUnit ((pivot (group g)).map (algebraMap Rat K)).det := by
    change IsUnit ((algebraMap Rat K).mapMatrix (pivot (group g))).det
    rw [← RingHom.map_det]
    exact (pivot_nonzero g).isUnit.map (algebraMap Rat K)
  obtain ⟨L,hL,hm⟩ := exact_membership family recover (liftF (K:=K) F)
    spectralRows C hf hr hz (by rw [hP]; exact hu)
  rw [hP,hJ] at hm
  have hM := congrArg (fun m : Matrix (Fin 64) (Fin 46) Rat =>
    m.map (algebraMap Rat K)) (marked_product g)
  rw [Matrix.map_mul] at hM
  have he : L.map constantCoeff=(markedL g).map (algebraMap Rat K) := by
    have h := congrArg (fun m : Matrix (Fin 64) (Fin 46) K =>
      m*((pivot (group g)).map (algebraMap Rat K))⁻¹) (hm.trans hM.symm)
    simpa only [mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one] using h
  obtain ⟨Lr,hLr,hmark⟩ := Spectral.CoefficientDescent.matrix_membership
    F spectralRows L (markedL g) (fun i => congrFun hL i)
    (fun i j => congrFun (congrFun he i) j)
  exact ⟨Lr,hLr,hmark⟩

section Physical
variable {R : Type} [CommRing R] [IsDomain R]

/-- Physical equations needed before applying the rank-84 argument.
These are the two exact block commutations and the ordinary/divided
bottom-left block, not the conclusion that the 84 omissions vanish. -/
structure BlockEquations (g : Fin 9) (d : Data R) (h : R)
    (e : Fin 84 → R) where
  ab : Commute d.a d.b
  ac : Commute d.a d.c
  bc : Commute d.b d.c
  Cact : PhysicalGroupPullback.M R
  Cbinding : Cact=if moving g then h • (d.C : PhysicalGroupPullback.M R) else ↑d.C
  first : Spectral.bracket (d.a+h • da g d e) (d.c+h • dc g d e)+
    Spectral.bracket d.X d.Z*Cact-
    d.X*Spectral.bracket (d.b+h • db g d e) (d.c+h • dc g d e)+
    d.Z*Spectral.bracket (d.b+h • db g d e) (d.a+h • da g d e)=0
  second : CommutatorVariation.transfer (d.a+h • da g d e)
    (d.b+h • db g d e) (d.c+h • dc g d e) d.X d.Z+
    Spectral.bracket d.X d.Z*d.D=0

/-- Full rank-84 composition, in the original transfer coordinates.
The marked H and L, the exact nonlinear pullback, and the unit
minor are derived here. The remaining geometric inputs are the
actual recovered graph charts and their physical specialization. -/
theorem close84
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (h : R) (hh : h≠0) (h0 : mark h=0)
    (g e : Fin 84 → R) (hg : ∀ i, g i=h*e i)
    (d : Fin 9 → Data R) (hd : ∀ a, AtMark mark a (d a))
    (eqs : ∀ a, BlockEquations a (d a) h e)
    (F : Fin 9 → Fin 64 → Series σ Rat)
    (φ : Fin 9 → Series σ Rat →+* R)
    (hmark : ∀ a, mark.comp (φ a)=constantCoeff)
    (hphysical : ∀ a i, φ a (F a i)=f (d a) i)
    (family : Fin 9 → Vars σ → MvPowerSeries σ K)
    (recover : Fin 9 → σ → Series σ K)
    (C : Fin 9 → Matrix (Vars σ) (Fin 46) K)
    (hf : ∀ a i, constantCoeff (family a i)=0)
    (hr : ∀ a i, subst (family a) (recover a i)=X i)
    (hz : ∀ a i, subst (family a) (liftF (K:=K) (F a) i)=0)
    (hJ : ∀ a, jac (liftF (K:=K) (F a))*C a=
      (selectedJac a).map (algebraMap Rat K)) :
    e=0 ∧ g=0 := by
  classical
  have hm := fun a => membership a (F a) (family a) (recover a) (C a)
    (hf a) (hr a) (hz a) (hJ a)
  choose L hL hLm using hm
  let Lr : Fin 9 → Matrix (Fin 64) (Fin 46) R := fun a => (L a).map (φ a)
  have hLr : ∀ a, (Lr a).map mark=markedL a := by
    intro a
    ext i j
    change mark (φ a (L a i j))=markedL a i j
    rw [show mark (φ a (L a i j))=constantCoeff (L a i j)
      from DFunLike.congr_fun (hmark a) _]
    exact congrFun (congrFun (hLm a) i) j
  have hmem : ∀ a i, f (d a) i=(Lr a).mulVec (fun j => f (d a) (spectralRows j)) i := by
    intro a i
    have h := congrArg (φ a) (hL a i)
    simpa [Lr,Matrix.mulVec,dotProduct,Matrix.map_apply,
      Function.comp_apply,map_sum,map_mul,hphysical] using h
  let Hr := fun a => H a (d a) h e
  have hHr : ∀ a, (Hr a).map mark=RationalAnchor.H a (group a) :=
    fun a => PhysicalCoefficientMark.H_mark mark a (d a) (hd a) h h0 e
  have hform : ∀ a i, f (d a) i=MixedStack.scaleFor h moving a*(Hr a).mulVec e i := by
    intro a
    let v := eqs a
    exact PhysicalGroupPullback.pullback a (d a) h hh e v.ab v.ac v.bc
      v.Cact v.Cbinding v.first v.second
  exact MixedStack.close h hh moving g e (fun a => f (d a)) Hr Lr
    (fun _ => spectralRows) ActualRelativeClosure.stackRows hg hform hmem
    (ActualRelativeClosure.stack_unit mark reflect Hr Lr hHr hLr)

end Physical
end Brent.Paper2.Residual.ClosureFromGraphFamilies
