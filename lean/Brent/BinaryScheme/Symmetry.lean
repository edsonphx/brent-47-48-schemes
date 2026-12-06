import Brent.CoordinateRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Ring

/-! Finite symmetries of the ordered equation scheme, over arbitrary
commutative coefficient rings. The third factor is in direct-output
coordinates. In particular, these are equation-ideal automorphisms,
not just permutations of field-valued solutions. -/
namespace Brent.BinaryScheme
open scoped BigOperators
open MvPolynomial

variable {R α ι : Type*} [CommRing R] [DecidableEq α] [Fintype ι]

def rotationVars : Variable α ι ≃ Variable α ι where
  toFun
    | (s, .u, a) => (s, .v, a)
    | (s, .v, (i,j)) => (s, .w, (j,i))
    | (s, .w, (i,j)) => (s, .u, (j,i))
  invFun
    | (s, .u, (i,j)) => (s, .w, (j,i))
    | (s, .v, a) => (s, .u, a)
    | (s, .w, (i,j)) => (s, .v, (j,i))
  left_inv := by rintro ⟨s,m,i,j⟩; cases m <;> rfl
  right_inv := by rintro ⟨s,m,i,j⟩; cases m <;> rfl

def rotationEqs : EquationIndex α ≃ EquationIndex α where
  toFun := fun (a,b,c) => ((c.2,c.1),a,(b.2,b.1))
  invFun := fun (a,b,c) => (b,(c.2,c.1),(a.2,a.1))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; rfl

def reversalVars : Variable α ι ≃ Variable α ι where
  toFun
    | (s, .u, (i,j)) => (s, .v, (j,i))
    | (s, .v, (i,j)) => (s, .u, (j,i))
    | (s, .w, (i,j)) => (s, .w, (j,i))
  invFun
    | (s, .u, (i,j)) => (s, .v, (j,i))
    | (s, .v, (i,j)) => (s, .u, (j,i))
    | (s, .w, (i,j)) => (s, .w, (j,i))
  left_inv := by rintro ⟨s,m,i,j⟩; cases m <;> rfl
  right_inv := by rintro ⟨s,m,i,j⟩; cases m <;> rfl

def reversalEqs : EquationIndex α ≃ EquationIndex α where
  toFun := fun (a,b,c) => ((b.2,b.1),(a.2,a.1),(c.2,c.1))
  invFun := fun (a,b,c) => ((b.2,b.1),(a.2,a.1),(c.2,c.1))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩; rfl

def termVars (s : Equiv.Perm ι) : Variable α ι ≃ Variable α ι :=
  Equiv.prodCongr s (Equiv.refl _)

private theorem rotation_target (a b c : α × α) :
    matrixMultiplicationEntry R (c.2,c.1) a (b.2,b.1) =
      matrixMultiplicationEntry R a b c := by
  simp only [matrixMultiplicationEntry]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨h.2.2,h.1.symm,h.2.1.symm⟩
  · intro h
    exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

private theorem reversal_target (a b c : α × α) :
    matrixMultiplicationEntry R (b.2,b.1) (a.2,a.1) (c.2,c.1) =
      matrixMultiplicationEntry R a b c := by
  simp only [matrixMultiplicationEntry]
  congr 1
  apply propext
  constructor <;> intro h <;> exact ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem rotationVars_u (s : ι) (a : α × α) :
    rotationVars (s,.u,a) = (s,.v,a) := rfl
private theorem rotationVars_v (s : ι) (a : α × α) :
    rotationVars (s,.v,a) = (s,.w,(a.2,a.1)) := by cases a; rfl
private theorem rotationVars_w (s : ι) (a : α × α) :
    rotationVars (s,.w,a) = (s,.u,(a.2,a.1)) := by cases a; rfl

private theorem reversalVars_u (s : ι) (a : α × α) :
    reversalVars (s,.u,a) = (s,.v,(a.2,a.1)) := by cases a; rfl
private theorem reversalVars_v (s : ι) (a : α × α) :
    reversalVars (s,.v,a) = (s,.u,(a.2,a.1)) := by cases a; rfl
private theorem reversalVars_w (s : ι) (a : α × α) :
    reversalVars (s,.w,a) = (s,.w,(a.2,a.1)) := by cases a; rfl

/-- An exact permutation of the actual defining polynomials. -/
structure EquationSymmetry (R α ι : Type*) [CommRing R] [DecidableEq α] [Fintype ι] where
  vars : Variable α ι ≃ Variable α ι
  eqs : EquationIndex α ≃ EquationIndex α
  preserves : ∀ e : EquationIndex α,
    rename vars (equation R α ι e.1 e.2.1 e.2.2) =
      equation R α ι (eqs e).1 (eqs e).2.1 (eqs e).2.2

noncomputable def rotation : EquationSymmetry R α ι where
  vars := rotationVars
  eqs := rotationEqs
  preserves := by
    rintro ⟨a,b,c⟩
    change rename rotationVars (equation R α ι a b c) =
      equation R α ι (c.2,c.1) a (b.2,b.1)
    simp only [equation, map_sub, map_sum, map_mul, rename_X, rename_C,
      rotationVars_u, rotationVars_v, rotationVars_w, rotation_target]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

noncomputable def reversal : EquationSymmetry R α ι where
  vars := reversalVars
  eqs := reversalEqs
  preserves := by
    rintro ⟨a,b,c⟩
    change rename reversalVars (equation R α ι a b c) =
      equation R α ι (b.2,b.1) (a.2,a.1) (c.2,c.1)
    simp only [equation, map_sub, map_sum, map_mul, rename_X, rename_C,
      reversalVars_u, reversalVars_v, reversalVars_w, reversal_target]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    ring

noncomputable def termPermutation (σ : Equiv.Perm ι) : EquationSymmetry R α ι where
  vars := termVars σ
  eqs := Equiv.refl _
  preserves := by
    rintro ⟨a,b,c⟩
    simp only [equation, map_sub, map_sum, map_mul, rename_X, rename_C,
      termVars, Equiv.prodCongr_apply, Equiv.refl_apply]
    congr 1
    exact Equiv.sum_comp σ (fun s =>
      (X (s, Mode.u, a) : MvPolynomial (Variable α ι) R) *
        X (s, Mode.v, b) * X (s, Mode.w, c))

namespace EquationSymmetry
variable (g : EquationSymmetry R α ι)

/-- Equality of ideals, rather than an equality merely on rational points. -/
theorem ideal_map :
    (brentIdeal R α ι).map (renameEquiv R g.vars).toRingEquiv.toRingHom =
      brentIdeal R α ι := by
  simp only [brentIdeal, Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨e,rfl⟩, rfl⟩
    exact ⟨g.eqs e, (g.preserves e).symm⟩
  · rintro ⟨e,rfl⟩
    refine ⟨equation R α ι (g.eqs.symm e).1
      (g.eqs.symm e).2.1 (g.eqs.symm e).2.2, ⟨g.eqs.symm e,rfl⟩, ?_⟩
    change rename g.vars _ = _
    rw [g.preserves, Equiv.apply_symm_apply]

noncomputable def coordinateEquiv : CoordinateRing R α ι ≃+* CoordinateRing R α ι :=
  Ideal.quotientEquiv _ _ (renameEquiv R g.vars).toRingEquiv g.ideal_map.symm

theorem coordinateEquiv_mk (x : MvPolynomial (Variable α ι) R) :
    g.coordinateEquiv (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (rename g.vars x) := rfl

/-- Transport any decomposition along the variable permutation. -/
def pullPoint (d : Decomposition R α ι) : Decomposition R α ι :=
  ⟨fun s a => d.coordinates (g.vars (s,.u,a)),
   fun s a => d.coordinates (g.vars (s,.v,a)),
   fun s a => d.coordinates (g.vars (s,.w,a))⟩

theorem pullPoint_coordinates (d : Decomposition R α ι) :
    (g.pullPoint d).coordinates = d.coordinates ∘ g.vars := by
  funext x
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem pullPoint_solves (d : Decomposition R α ι) (hd : d.Solves) :
    (g.pullPoint d).Solves := by
  intro a b c
  have h := eval_equation (g.pullPoint d) a b c
  rw [g.pullPoint_coordinates, ← eval_rename, g.preserves (a,b,c),
    eval_equation, hd, sub_self] at h
  exact sub_eq_zero.mp h.symm

theorem evaluation_comp (d : Decomposition R α ι) (hd : d.Solves) :
    (pointEvaluation d hd).comp g.coordinateEquiv.toRingHom =
      pointEvaluation (g.pullPoint d) (g.pullPoint_solves d hd) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [RingHom.comp_apply, coordinateEquiv_mk, pointEvaluation]
  · intro x
    simp [RingHom.comp_apply, coordinateEquiv_mk, pointEvaluation, pullPoint_coordinates]

end EquationSymmetry

/-- The kernel of a field-valued mark is prime. Supply that proof at
the type boundary instead of relying on a tactic-local instance. -/
noncomputable abbrev ResidueMarkedRing {A k : Type*} [CommRing A] [Field k]
    (r : A →+* k) :=
  @Localization.AtPrime A _ (RingHom.ker r) (RingHom.ker_isPrime r)

/-- Localization at the actual residue marks. The formulation also
applies to integral points with residue characteristic different
from the coefficient ring. -/
noncomputable def markedLocalEquiv
    {A B k : Type*} [CommRing A] [CommRing B] [Field k]
    (e : A ≃+* B) (ra : A →+* k) (rb : B →+* k)
    (h : rb.comp e.toRingHom = ra) :
    ResidueMarkedRing ra ≃+* ResidueMarkedRing rb := by
  letI : (RingHom.ker ra).IsPrime := RingHom.ker_isPrime _
  letI : (RingHom.ker rb).IsPrime := RingHom.ker_isPrime _
  apply IsLocalization.ringEquivOfRingEquiv (M := (RingHom.ker ra).primeCompl)
    (T := (RingHom.ker rb).primeCompl) (ResidueMarkedRing ra) (ResidueMarkedRing rb) e
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change rb (e x) ≠ 0
    change ra x ≠ 0 at hx
    have he : rb (e x) = ra x := RingHom.congr_fun h x
    rwa [he]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change ra (e.symm y) ≠ 0
    change rb y ≠ 0 at hy
    have he : rb (e (e.symm y)) = ra (e.symm y) := RingHom.congr_fun h (e.symm y)
    rw [e.apply_symm_apply] at he
    rwa [← he]

noncomputable def EquationSymmetry.pointLocalEquiv
    {k : Type*} [Field k] (g : EquationSymmetry k α ι)
    (d : Decomposition k α ι) (hd : d.Solves) :
    PointLocalRing (g.pullPoint d) (g.pullPoint_solves d hd) ≃+* PointLocalRing d hd :=
  markedLocalEquiv g.coordinateEquiv
    (pointEvaluation (g.pullPoint d) (g.pullPoint_solves d hd))
    (pointEvaluation d hd) (g.evaluation_comp d hd)

end Brent.BinaryScheme
