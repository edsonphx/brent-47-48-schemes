import Brent.Paper2.Early.FamilyDegeneration.ParameterField
import Mathlib.Algebra.MvPolynomial.Rename

/-! Publication-level boundary statements on the affine Zariski closure
of the actual symmetry-saturated families, expressed by vanishing
polynomials in the original ordered Brent coordinates. -/
namespace Brent.Paper2.Early.FamilyDegeneration.BoundaryClosure
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.Invariants
open Brent.Paper2.Early.FamilyDegeneration.ValuationFrame (Mat Integral)
open Brent.Paper2.Early.FamilyDegeneration.Residue
open Brent.Paper2.Early.FamilyDegeneration.GaugeArc
open Brent.Paper2.Early.FamilyDegeneration.ProjectiveBoundary
open Brent.Paper2.Early.FamilyDegeneration.ClosureValuation
open Brent.Paper2.Early.FamilyDegeneration.ParameterField
open scoped BigOperators

abbrev Index := Fin 48 × Fin 3 × Fin 16

def coordinates {F : Type*} (Y : Table F) (i : Index) : F :=
  Y i.1 i.2.1 i.2.2

/-- The actual bad locus: a zero factor or a collision in two distinct
modes of two distinct terms. Good uses nonzero scalar proportionality;
on nonzero vectors it is equivalent to the coordinate-wedge test. -/
theorem good_of_arc {F P : Type*} [Field F] (X : P → Table F) (Y : Table F)
    (A : Arc (fun p => coordinates (X p)) (coordinates Y))
    (Z : Table (k A.ring))
    (hAt : ∀ s m a, At A.ring (A.map (fun p => X p s m a)) (Z s m a))
    (hGood : Good Z) : Good Y := by
  constructor
  · intro s m h
    apply hGood.nonzero s m
    funext a
    have e : coordinates Y (s,m,a) = 0 := by
      change Y s m a = 0
      rw [h]
      rfl
    exact (at_nonunit_iff A.ring (hAt s m a)).mp (coordinate_zero A (s,m,a) e)
  · intro s r hsr m n hmn h
    have w (j : Fin 3) (e : Rel (Y s j) (Y r j)) :
        ChartResidue.WedgeZero (Z s j) (Z r j) := by
      intro a b
      have he := wedge_zero A (s,j,a) (r,j,b) (s,j,b) (r,j,a)
        (rel_wedge e a b)
      change A.map ((fun p => X p s j a)*(fun p => X p r j b) -
        (fun p => X p s j b)*(fun p => X p r j a)) ∈ A.ring.nonunits at he
      rw [map_sub,map_mul,map_mul] at he
      exact (at_nonunit_iff A.ring (at_sub A.ring
        (at_mul A.ring (hAt s j a) (hAt r j b))
        (at_mul A.ring (hAt s j b) (hAt r j a)))).mp he
    exact hGood.separate s r hsr m n hmn
      ⟨wedge_rel (hGood.nonzero s m) (hGood.nonzero r m) (w m h.1),
       wedge_rel (hGood.nonzero s n) (hGood.nonzero r n) (w n h.2)⟩

theorem integral_of_flat {K : Type*} [Field K] (R : ValuationSubring K)
    (m : Fin 3) (M : Mat K) (h : ∀ a, flat m M a ∈ R) : Integral R.toSubring M := by
  intro i j
  by_cases hm : m=2
  · simpa [flat,hm,Frames.entry_index] using h (Frames.index j i)
  · simpa [flat,hm,Frames.entry_index] using h (Frames.index i j)

/-- Every parameter is an actual field-valued point of the connected
symmetry group, not an arbitrary ambient linear transformation. -/
structure LwhParameters (F : Type*) [Field F] where
  t : F
  t_ne : t ≠ 0
  G : Fin 3 → (Mat F)ˣ
  l : Fin 48 → Fin 3 → F
  product : ∀ s, ∏ m, l s m=1

def lwhMoved {F : Type*} [Field F] (p : LwhParameters F) : Cyclic F :=
  act p.G p.l (cyclicPoint Frames.family p.t)

def lwhImage {F : Type*} [Field F] (p : LwhParameters F) : Table F :=
  flatTable (lwhMoved p)

/-- The LWH affine closure has no zero term and no two-mode collision,
over characteristic zero, characteristic three, and in fact any field
of characteristic different from two. -/
theorem lwh_closure {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (Y : Table F)
    (hy : InClosure (fun p : LwhParameters F => coordinates (lwhImage p))
      (coordinates Y)) : Good Y := by
  obtain ⟨A⟩ := exists_arc _ _ hy
  let φ := A.map
  let t := φ (fun p : LwhParameters F => p.t)
  let G := fun m => gaugeValue φ (fun p : LwhParameters F => p.G m)
  let l := fun s m => φ (fun p : LwhParameters F => p.l s m)
  have ht : t ≠ 0 := value_ne φ _ (fun p => p.t_ne)
  have hl : ∀ s, ∏ m, l s m=1 := value_product φ (fun p => p.l) (fun p => p.product)
  have hx : (fun s m => matrixValue φ (fun p : LwhParameters F =>
      cyclicPoint Frames.family p.t s m)) = cyclicPoint Frames.family t := by
    funext s m
    exact value_cyclic φ Frames.family (fun p => p.t)
      (fun p => Frames.denominator_ne p.t p.t_ne h2) s m
  have hCoord (s : Fin 48) (m : Fin 3) (a : Fin 16) :
      A.map (fun p : LwhParameters F => lwhImage p s m a) =
      flat m (act G l (cyclicPoint Frames.family t) s m) a := by
    change φ (fun p : LwhParameters F => flat m (lwhMoved p s m) a) = _
    rw [← value_flat φ]
    unfold lwhMoved
    rw [value_act,hx]
    rfl
  have hI (s : Fin 48) (m : Fin 3) :
      Integral A.ring.toSubring (act G l (cyclicPoint Frames.family t) s m) := by
    apply integral_of_flat A.ring m
    intro a
    rw [← hCoord]
    exact coordinate_integral A (s,m,a)
  have h2r : (2:k A.ring) ≠ 0 := by
    intro he
    apply h2
    apply (constantResidue A).injective
    simpa using he
  obtain ⟨Z,hZ,hGood⟩ := lwh_arc A.ring t ht h2r G l hl hI
  apply good_of_arc lwhImage Y A (flatTable Z) _ hGood
  intro s m a
  rw [hCoord]
  exact flat_at A.ring (hZ s m) m a

structure SurfaceParameters (F : Type*) [Field F] (c : Fin 4) extends LwhParameters F where
  h : F
  h_ne : eval h (SurfaceArc.data c).chart.family.den ≠ 0

def surfaceMoved {F : Type*} [Field F] [CharZero F] (c : Fin 4)
    (p : SurfaceParameters F c) : Cyclic F :=
  act p.G p.l (SurfaceArc.table c p.t p.h)

def surfaceImage {F : Type*} [Field F] [CharZero F] (c : Fin 4)
    (p : SurfaceParameters F c) : Table F :=
  flatTable (surfaceMoved c p)

/-- Every affine closure point of each of the four actual rational
surfaces is good. The valuation field is constructed from the actual
parametric image, and the arc hypotheses are discharged here. -/
theorem surface_closure {F : Type*} [Field F] [CharZero F] (c : Fin 4) (Y : Table F)
    (hy : InClosure (fun p : SurfaceParameters F c => coordinates (surfaceImage c p))
      (coordinates Y)) : Good Y := by
  obtain ⟨A⟩ := exists_arc _ _ hy
  let φ := A.map
  let const := φ.comp (constHom (SurfaceParameters F c))
  letI : CharZero A.K := CharZero.of_injective const const.injective
  letI : CharZero (k A.ring) := CharZero.of_injective (constantResidue A) (constantResidue_injective A)
  let t := φ (fun p : SurfaceParameters F c => p.t)
  let h := φ (fun p : SurfaceParameters F c => p.h)
  let G := fun m => gaugeValue φ (fun p : SurfaceParameters F c => p.G m)
  let l := fun s m => φ (fun p : SurfaceParameters F c => p.l s m)
  have ht : t ≠ 0 := value_ne φ _ (fun p => p.t_ne)
  have hh : eval h (SurfaceArc.data c).chart.family.den ≠ 0 := by
    rw [← value_eval φ]
    exact value_ne φ _ (fun p => p.h_ne)
  have hl : ∀ s, ∏ m, l s m=1 := value_product φ (fun p => p.l) (fun p => p.product)
  have hx : (fun s m => matrixValue φ (fun p : SurfaceParameters F c =>
      SurfaceArc.table c p.t p.h s m)) = SurfaceArc.table c t h := by
    funext s m
    exact value_surface φ c (fun p => p.t) (fun p => p.h)
      (fun p => p.t_ne) (fun p => p.h_ne) s m
  have hCoord (s : Fin 48) (m : Fin 3) (a : Fin 16) :
      A.map (fun p : SurfaceParameters F c => surfaceImage c p s m a) =
      flat m (act G l (SurfaceArc.table c t h) s m) a := by
    change φ (fun p : SurfaceParameters F c => flat m (surfaceMoved c p s m) a) = _
    rw [← value_flat φ]
    unfold surfaceMoved
    rw [value_act,hx]
    rfl
  have hI (s : Fin 48) (m : Fin 3) :
      Integral A.ring.toSubring (act G l (SurfaceArc.table c t h) s m) := by
    apply integral_of_flat A.ring m
    intro a
    rw [← hCoord]
    exact coordinate_integral A (s,m,a)
  obtain ⟨Z,hZ,hGood⟩ := SurfaceArc.surface_arc A.ring c t h ht hh G l hl hI
  apply good_of_arc (surfaceImage c) Y A (flatTable Z) _ hGood
  intro s m a
  rw [hCoord]
  exact flat_at A.ring (hZ s m) m a

/-! Finite discrete symmetry actions. Term permutations, cyclic mode
permutations, and the transpositions accompanying reversal are all
instances of this coordinate reindexing. -/
structure Relabeling where
  term : Equiv.Perm (Fin 48)
  mode : Equiv.Perm (Fin 3)
  entry : Fin 3 → Equiv.Perm (Fin 16)

def Relabeling.index (d : Relabeling) : Index ≃ Index where
  toFun i := (d.term i.1,d.mode i.2.1,d.entry i.2.1 i.2.2)
  invFun i := (d.term.symm i.1,d.mode.symm i.2.1,(d.entry (d.mode.symm i.2.1)).symm i.2.2)
  left_inv := by
    rintro ⟨s,m,a⟩
    simp
  right_inv := by
    rintro ⟨s,m,a⟩
    simp

def Relabeling.apply {F : Type*} (d : Relabeling) (Y : Table F) : Table F :=
  fun s m a => Y (d.term s) (d.mode m) (d.entry m a)

def Relabeling.undo {F : Type*} (d : Relabeling) (Y : Table F) : Table F :=
  fun s m a => Y (d.term.symm s) (d.mode.symm m)
    ((d.entry (d.mode.symm m)).symm a)

theorem Relabeling.apply_undo {F : Type*} (d : Relabeling) (Y : Table F) :
    d.apply (d.undo Y)=Y := by
  funext s m a
  simp [Relabeling.apply,Relabeling.undo]

theorem Relabeling.good {F : Type*} [Field F] (d : Relabeling) (Y : Table F)
    (h : Good Y) : Good (d.apply Y) := by
  constructor
  · intro s m e
    apply h.nonzero (d.term s) (d.mode m)
    funext a
    have he := congrFun e ((d.entry m).symm a)
    simpa [Relabeling.apply] using he
  · intro s r hsr m n hmn e
    have convert (j : Fin 3) (h' : Rel (d.apply Y s j) (d.apply Y r j)) :
        Rel (Y (d.term s) (d.mode j)) (Y (d.term r) (d.mode j)) := by
      obtain ⟨z,hz,hz'⟩ := h'
      refine ⟨z,hz,?_⟩
      funext a
      have he := congrFun hz' ((d.entry j).symm a)
      simpa [Relabeling.apply,Pi.smul_apply] using he
    exact h.separate (d.term s) (d.term r) (d.term.injective.ne hsr)
      (d.mode m) (d.mode n) (d.mode.injective.ne hmn) ⟨convert m e.1,convert n e.2⟩

theorem closure_relabel {F P : Type*} [Field F] (d : Relabeling)
    (X : P → Table F) (Y : Table F)
    (h : InClosure (fun p => coordinates (d.apply (X p))) (coordinates Y)) :
    InClosure (fun p => coordinates (X p)) (coordinates (d.undo Y)) := by
  intro f hf
  let g := MvPolynomial.rename d.index.symm f
  have hz (p : P) : MvPolynomial.eval (coordinates (d.apply (X p))) g = 0 := by
    rw [MvPolynomial.eval_rename]
    have e : (coordinates (d.apply (X p))) ∘ d.index.symm = coordinates (X p) := by
      funext i
      change coordinates (X p) (d.index (d.index.symm i))=_
      rw [Equiv.apply_symm_apply]
    rw [e]
    exact hf p
  have he := h g hz
  rw [MvPolynomial.eval_rename] at he
  exact he

/-- Closure of a finite union is the union of the closures, proved
directly by multiplying separating polynomials. -/
theorem finite_union_closure {F P J : Type*} [Field F] [Fintype J]
    (X : J → P → Table F) (Y : Table F)
    (h : InClosure (fun p : J × P => coordinates (X p.1 p.2)) (coordinates Y)) :
    ∃ j, InClosure (fun p => coordinates (X j p)) (coordinates Y) := by
  classical
  by_contra! hn
  have hSep (j : J) : ∃ f : MvPolynomial Index F,
      (∀ p, MvPolynomial.eval (coordinates (X j p)) f=0) ∧
      MvPolynomial.eval (coordinates Y) f ≠ 0 := by
    have e := hn j
    unfold InClosure at e
    push_neg at e
    exact e
  choose f hz hnz using hSep
  let q := ∏ j, f j
  have hq (p : J × P) : MvPolynomial.eval (coordinates (X p.1 p.2)) q=0 := by
    unfold q
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ p.1) (hz p.1 p.2)
  have e := h q hq
  unfold q at e
  rw [map_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hnz j)) e

theorem finite_discrete_good {F P J : Type*} [Field F] [Fintype J]
    (d : J → Relabeling) (X : P → Table F)
    (hX : ∀ Y, InClosure (fun p => coordinates (X p)) (coordinates Y) → Good Y)
    (Y : Table F)
    (hy : InClosure (fun p : J × P => coordinates ((d p.1).apply (X p.2)))
      (coordinates Y)) : Good Y := by
  obtain ⟨j,hj⟩ := finite_union_closure (fun j p => (d j).apply (X p)) Y hy
  have hgood := (d j).good ((d j).undo Y) (hX _ (closure_relabel (d j) X Y hj))
  rwa [(d j).apply_undo] at hgood

theorem lwh_full_closure {F J : Type*} [Field F] [Fintype J]
    (h2 : (2:F) ≠ 0) (d : J → Relabeling) (Y : Table F)
    (hy : InClosure (fun p : J × LwhParameters F =>
      coordinates ((d p.1).apply (lwhImage p.2))) (coordinates Y)) : Good Y :=
  finite_discrete_good d lwhImage (lwh_closure h2) Y hy

theorem surfaces_full_closure {F J : Type*} [Field F] [CharZero F] [Fintype J]
    (c : Fin 4) (d : J → Relabeling) (Y : Table F)
    (hy : InClosure (fun p : J × SurfaceParameters F c =>
      coordinates ((d p.1).apply (surfaceImage c p.2))) (coordinates Y)) : Good Y :=
  finite_discrete_good d (surfaceImage c) (surface_closure c) Y hy

end Brent.Paper2.Early.FamilyDegeneration.BoundaryClosure
