import Brent.Paper2.JetCertificate.ArchivePublication
import Brent.Paper2.RationalUpper
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Exact degree-by-degree reconstruction for the original ordered DPS48 jets.

The forcing term reads strictly lower homogeneous degrees. The current
degree is recovered by solving the original integral Jacobian on a
specified nonsingular minor, with explicitly supplied off-pivot gauge
coordinates. No archived coefficient of the degree being solved occurs
in the reconstruction formula.

The archive equality below follows from the existing exact full tensor
certificate. The original greedy pivot ordering and the zero gauge
outside that particular minor are separate data-correspondence obligations:
the zero-gauge corollary does not silently assume either of them.
No dense inverse or coefficient regeneration is evaluated by these proofs.
-/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

/-- Only terms of degrees strictly smaller than the requested degree. -/
def lowerForcing (v : Degree → V → Int) (d : Degree) (e : E) : Int :=
  ∑ s : Term48, ∑ p : Powers,
    if weight p = d.val ∧ p.1.val < d.val ∧
        p.2.1.val < d.val ∧ p.2.2.val < d.val
    then nodeTerm v p s e else 0

/-- No access to the current or a higher degree affects the forcing. -/
theorem lowerForcing_congr (v w : Degree → V → Int) (d : Degree)
    (h : ∀ k : Degree, k.val < d.val → ∀ x : V, v k x = w k x)
    (e : E) : lowerForcing v d e = lowerForcing w d e := by
  unfold lowerForcing
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · simp only [nodeTerm, h _ hp.2.1, h _ hp.2.2.1, h _ hp.2.2.2]
  · rfl

private theorem degree_term_split (v : Degree → V → Int) (d : Degree)
    (hd : 0 < d.val) (p : Powers) (s : Term48) (e : E) :
    (if weight p = d.val then nodeTerm v p s e else 0) =
      (if weight p = d.val ∧ p.1.val < d.val ∧
          p.2.1.val < d.val ∧ p.2.2.val < d.val
        then nodeTerm v p s e else 0) +
      (if p = (d,0,0) then nodeTerm v p s e else 0) +
      (if p = (0,d,0) then nodeTerm v p s e else 0) +
      (if p = (0,0,d) then nodeTerm v p s e else 0) := by
  have hnv : d.val ≠ 0 := Nat.ne_of_gt hd
  have hn : d ≠ 0 := by
    intro h
    exact hnv (congrArg Fin.val h)
  by_cases h1 : p = (d,0,0)
  · subst p
    simp [weight, hn, Ne.symm hn, hnv]
  by_cases h2 : p = (0,d,0)
  · subst p
    simp [weight, hn, Ne.symm hn, hnv]
  by_cases h3 : p = (0,0,d)
  · subst p
    simp [weight, hn, Ne.symm hn, hnv]
  by_cases hw : weight p = d.val
  · obtain ⟨a,b,c⟩ := p
    change a.val + b.val + c.val = d.val at hw
    have ha : a.val < d.val := by
      by_contra h
      have hA : a = d := Fin.ext (by omega)
      have hB : b = 0 := Fin.ext (by change b.val = 0; omega)
      have hC : c = 0 := Fin.ext (by change c.val = 0; omega)
      exact h1 (by rw [hA,hB,hC])
    have hb : b.val < d.val := by
      by_contra h
      have hA : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hB : b = d := Fin.ext (by omega)
      have hC : c = 0 := Fin.ext (by change c.val = 0; omega)
      exact h2 (by rw [hA,hB,hC])
    have hc : c.val < d.val := by
      by_contra h
      have hA : a = 0 := Fin.ext (by change a.val = 0; omega)
      have hB : b = 0 := Fin.ext (by change b.val = 0; omega)
      have hC : c = d := Fin.ext (by omega)
      exact h3 (by rw [hA,hB,hC])
    simp [weight,hw,ha,hb,hc,h1,h2,h3]
  · simp [hw,h1,h2,h3]

private theorem jacobian_mulVec_expanded (v : V → Int) (e : E) :
    JInt.mulVec v e =
      ∑ s : Term48,
        (dps48Int.v s e.2.1 * dps48Int.w s e.2.2 * v (s,.u,e.1) +
         dps48Int.u s e.1 * dps48Int.w s e.2.2 * v (s,.v,e.2.1) +
         dps48Int.u s e.1 * dps48Int.v s e.2.1 * v (s,.w,e.2.2)) := by
  classical
  change (∑ x : Fin 48 × (Mode × MatEntry), JInt e x * v x) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type, ActualJacobianKernel.sum_modes]
  simp [JInt, Decomposition.jacobianColumn_eq, ite_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq]

/-- The exact homogeneous cubic recurrence, before any normalization.
Every degree-d unknown occurs linearly through the original Jacobian. -/
theorem tensorValue_degree_split (v : Degree → V → Int) (d : Degree)
    (hd : 0 < d.val) (hc : ∀ x : V, v 0 x = dps48Int.coordinates x)
    (e : E) :
    tensorValue v d.val e = lowerForcing v d e + JInt.mulVec (v d) e := by
  classical
  rw [jacobian_mulVec_expanded]
  unfold tensorValue lowerForcing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  calc
    _ = ∑ p : Powers,
        ((if weight p = d.val ∧ p.1.val < d.val ∧
            p.2.1.val < d.val ∧ p.2.2.val < d.val
          then nodeTerm v p s e else 0) +
         (if p = (d,0,0) then nodeTerm v p s e else 0) +
         (if p = (0,d,0) then nodeTerm v p s e else 0) +
         (if p = (0,0,d) then nodeTerm v p s e else 0)) := by
      apply Finset.sum_congr rfl
      intro p _
      exact degree_term_split v d hd p s e
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, nodeTerm, hc, Decomposition.coordinates]
      ring

theorem archived_factor_constant (z : Transverse → Int) (x : V) :
    factorValue archivedRows z 0 x = dps48Int.coordinates x := by
  rw [← eval_homogeneousFactor, archived_constant_factor]
  simp

/-- The archive solves the exact inhomogeneous linear system at every
integer argument, not just the interpolation nodes. -/
theorem archived_degree_equation (z : Transverse → Int) (d : Degree)
    (hd : 0 < d.val) (e : E) :
    JInt.mulVec (factorValue archivedRows z d) e =
      -lowerForcing (factorValue archivedRows z) d e := by
  have hz : tensorValue (factorValue archivedRows z) d.val e = 0 := by
    rw [← eval_residual, archived_positive_residual d hd e, map_zero]
  rw [tensorValue_degree_split _ d hd (archived_factor_constant z)] at hz
  omega

noncomputable section

abbrev Pivot := Fin 2153

def rationalJacobian : Matrix E V Rat := JInt.map (Int.castRingHom Rat)

def integralPivot (eqn : Pivot → E) (col : Pivot → V) :
    Matrix Pivot Pivot Int := JInt.submatrix eqn col

def rationalPivot (eqn : Pivot → E) (col : Pivot → V) :
    Matrix Pivot Pivot Rat := rationalJacobian.submatrix eqn col

/-- A certified choice exists on the original integral ordered point. -/
theorem original_pivot_exists :
    ∃ (eqn : Pivot → E) (col : Pivot → V),
      Function.Injective eqn ∧ Function.Injective col ∧
      (rationalPivot eqn col).det ≠ 0 := by
  obtain ⟨eqn,col,he,hc,hm⟩ := exists_integral_minor
  have hn : (integralPivot eqn col).det ≠ 0 := by
    intro h
    apply hm
    change (3 : Int) ∣ (integralPivot eqn col).det
    rw [h]
    exact dvd_zero 3
  exact ⟨eqn,col,he,hc,Residual.ModularMinor.det_rat_ne_zero_of_int _ hn⟩

/-- Put solved entries back into their original ordered coordinates. -/
def scatter (col : Pivot → V) (p : Pivot → Rat) : V → Rat :=
  fun x => ∑ j : Pivot, if col j = x then p j else 0

def offPivot (col : Pivot → V) (v : V → Rat) : V → Rat :=
  fun x => if x ∈ Set.range col then 0 else v x

theorem scatter_at (col : Pivot → V) (hc : Function.Injective col)
    (p : Pivot → Rat) (i : Pivot) : scatter col p (col i) = p i := by
  classical
  unfold scatter
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show col j ≠ col i from fun h => hj (hc h)]
  · simp

theorem split_coordinates (col : Pivot → V) (hc : Function.Injective col)
    (v : V → Rat) :
    v = offPivot col v + scatter col (fun j => v (col j)) := by
  classical
  funext x
  by_cases hx : x ∈ Set.range col
  · obtain ⟨i,rfl⟩ := hx
    have hmem : col i ∈ Set.range col := ⟨i,rfl⟩
    simp [Pi.add_apply, offPivot, hmem, scatter_at col hc]
  · have hnone : ∀ j : Pivot, col j ≠ x := fun j h => hx ⟨j,h⟩
    simp [Pi.add_apply, offPivot, hx, scatter, hnone]

theorem selected_scatter (eqn : Pivot → E) (col : Pivot → V)
    (p : Pivot → Rat) (i : Pivot) :
    rationalJacobian.mulVec (scatter col p) (eqn i) =
      (rationalPivot eqn col).mulVec p i := by
  classical
  simp only [Matrix.mulVec, dotProduct, scatter, rationalPivot,
    Matrix.submatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (col j)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- The reconstruction formula receives only the lower-degree values,
the selected minor and the explicit gauge vector. -/
def regenerate (eqn : Pivot → E) (col : Pivot → V)
    (v : Degree → V → Int) (d : Degree) (g : V → Rat) : V → Rat :=
  let rhs : Pivot → Rat := fun i =>
    -(lowerForcing v d (eqn i) : Rat) - rationalJacobian.mulVec g (eqn i)
  g + scatter col ((rationalPivot eqn col)⁻¹.mulVec rhs)

theorem regenerate_congr_lower (eqn : Pivot → E) (col : Pivot → V)
    (v w : Degree → V → Int) (d : Degree) (g : V → Rat)
    (h : ∀ k : Degree, k.val < d.val → ∀ x : V, v k x = w k x) :
    regenerate eqn col v d g = regenerate eqn col w d g := by
  have he : lowerForcing v d = lowerForcing w d :=
    funext (lowerForcing_congr v w d h)
  simp only [regenerate, he]

/-- An exact residual solution with fixed gauge is recovered by one
application of the inverse. Neither the witness nor the output is used
to calculate the right-hand side. -/
theorem regenerate_of_exact_equations (eqn : Pivot → E) (col : Pivot → V)
    (hc : Function.Injective col) (hm : (rationalPivot eqn col).det ≠ 0)
    (v : Degree → V → Int) (d : Degree) (x g : V → Rat)
    (hg : g = offPivot col x)
    (hr : ∀ i : Pivot, rationalJacobian.mulVec x (eqn i) =
      -(lowerForcing v d (eqn i) : Rat)) :
    regenerate eqn col v d g = x := by
  let p : Pivot → Rat := fun i => x (col i)
  let rhs : Pivot → Rat := fun i =>
    -(lowerForcing v d (eqn i) : Rat) - rationalJacobian.mulVec g (eqn i)
  have hx : x = g + scatter col p := by
    rw [hg]
    exact split_coordinates col hc x
  have hmul : rationalJacobian.mulVec x =
      rationalJacobian.mulVec g + rationalJacobian.mulVec (scatter col p) := by
    rw [← Matrix.mulVec_add, ← hx]
  have hp : (rationalPivot eqn col).mulVec p = rhs := by
    funext i
    have hi := congrFun hmul (eqn i)
    rw [hr i, Pi.add_apply, selected_scatter eqn col p i] at hi
    change _ = -(lowerForcing v d (eqn i) : Rat) -
      rationalJacobian.mulVec g (eqn i)
    linarith
  have hi : (rationalPivot eqn col)⁻¹ * rationalPivot eqn col = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm)
  have hsolve : (rationalPivot eqn col)⁻¹.mulVec rhs = p := by
    rw [← hp, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  change g + scatter col ((rationalPivot eqn col)⁻¹.mulVec rhs) = x
  rw [hsolve]
  exact hx.symm

theorem archived_rational_degree_equation (z : Transverse → Int)
    (d : Degree) (hd : 0 < d.val) (e : E) :
    rationalJacobian.mulVec (fun x => (factorValue archivedRows z d x : Rat)) e =
      -(lowerForcing (factorValue archivedRows z) d e : Rat) := by
  have h := congrArg (fun n : Int => (n : Rat)) (archived_degree_equation z d hd e)
  simpa only [rationalJacobian, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.castRingHom_apply] using h

/-- Exact recovery of the archived degree with its off-pivot coordinates
as the explicitly declared gauge. Choosing a different minor can change
these gauge coordinates; the following statement makes that dependence
visible instead of declaring them to vanish without proof. -/
theorem archived_degree_regenerated (eqn : Pivot → E) (col : Pivot → V)
    (hc : Function.Injective col) (hm : (rationalPivot eqn col).det ≠ 0)
    (z : Transverse → Int) (d : Degree) (hd : 0 < d.val) :
    regenerate eqn col (factorValue archivedRows z) d
      (offPivot col (fun x => (factorValue archivedRows z d x : Rat))) =
      fun x => (factorValue archivedRows z d x : Rat) := by
  apply regenerate_of_exact_equations eqn col hc hm _ d _ _ rfl
  intro i
  exact archived_rational_degree_equation z d hd (eqn i)

/-- With the manuscript's zero-free-coordinate normalization supplied,
no coefficient of the degree being solved is an input to regeneration.
This statement applies to each positive degree, in particular 2--6. -/
theorem archived_zero_gauge_regenerated (eqn : Pivot → E) (col : Pivot → V)
    (hc : Function.Injective col) (hm : (rationalPivot eqn col).det ≠ 0)
    (z : Transverse → Int) (d : Degree) (hd : 0 < d.val)
    (hzero : ∀ x : V, x ∉ Set.range col → factorValue archivedRows z d x = 0) :
    regenerate eqn col (factorValue archivedRows z) d 0 =
      fun x => (factorValue archivedRows z d x : Rat) := by
  have hg : offPivot col (fun x => (factorValue archivedRows z d x : Rat)) = 0 := by
    funext x
    by_cases hx : x ∈ Set.range col
    · simp [offPivot,hx]
    · simp [offPivot,hx,hzero x hx]
  rw [← hg]
  exact archived_degree_regenerated eqn col hc hm z d hd

end
end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.lowerForcing_congr
#print axioms Brent.Paper2.JetCertificate.tensorValue_degree_split
#print axioms Brent.Paper2.JetCertificate.original_pivot_exists
#print axioms Brent.Paper2.JetCertificate.regenerate_congr_lower
#print axioms Brent.Paper2.JetCertificate.regenerate_of_exact_equations
#print axioms Brent.Paper2.JetCertificate.archived_degree_regenerated
#print axioms Brent.Paper2.JetCertificate.archived_zero_gauge_regenerated
