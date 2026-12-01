import Brent.Paper2.Geometry.AffinePrimeImage
import Brent.Paper2.Geometry.ActualReceiverMinor
import Brent.Paper2.Residual.RelativeTarget
import Brent.Paper2.Spectral.Marked.Bindings
import Brent.Paper2.CoreData.Chart

/-! Absolute aggregate space, in the original raw five-base
coordinates and the two ordered eight-term tensors. All 1024
entries are retained. The receiver five-minor is a polynomial in
these actual absolute coordinates, not in the relative parameters.

The image ideals below are actual prime kernels of the coordinate
maps. Descent must still construct those maps on the compatible
source and the transverse relative hull. -/
namespace Brent.Paper2.Geometry.AbsoluteAggregates
open scoped BigOperators
open MvPolynomial
open Core
open MarkedSpectral

abbrev Entry := Fin 8
abbrev AggregateIndex := Fin 2 × CoreEquation
abbrev Vars := Core.Base ⊕ AggregateIndex
abbrev P := MvPolynomial Vars Rat

def slot (g : Fin 2) (s : Fin 8) (m : Mode) (i : Entry) : FactorSlot :=
  (orderedLabel g s,m,i)

def aggregate {R : Type*} [CommRing R]
    (x : FactorSlot → R) (g : Fin 2) (e : CoreEquation) : R :=
  ∑ s : Fin 8, x (slot g s .u e.1)*x (slot g s .v e.2.1)*
    x (slot g s .w e.2.2)

theorem label_bijective : Function.Bijective
    (fun x : Fin 2 × Fin 8 => orderedLabel x.1 x.2) := by
  constructor
  · rintro ⟨g,i⟩ ⟨h,j⟩ he
    obtain ⟨rfl,rfl⟩ := label_unique g h i j he
    rfl
  · intro s
    obtain ⟨g,i,h⟩ := label_partition s
    exact ⟨(g,i),h⟩

def labelEquiv : Fin 2 × Fin 8 ≃ Fin 16 :=
  Equiv.ofBijective _ label_bijective

theorem total_eq {R : Type*} [CommRing R] (x : FactorSlot → R)
    (e : CoreEquation) :
    aggregate x 0 e+aggregate x 1 e =
      ∑ s : Fin 16,x (s,.u,e.1)*x (s,.v,e.2.1)*x (s,.w,e.2.2) := by
  have h : (∑ p : Fin 2 × Fin 8,
      x (slot p.1 p.2 .u e.1)*
      x (slot p.1 p.2 .v e.2.1)*x (slot p.1 p.2 .w e.2.2)) =
      ∑ s : Fin 16,x (s,.u,e.1)*x (s,.v,e.2.1)*x (s,.w,e.2.2) := by
    apply Fintype.sum_equiv labelEquiv
    intro p
    rfl
  simpa only [Fintype.sum_prod_type,Fin.sum_univ_two,aggregate] using h

def marked : Vars → Rat :=
  Sum.elim ActualCore.markBase
    (fun p => aggregate ActualCore.markFactor p.1 p.2)

noncomputable def point : P →ₐ[Rat] Rat := MvPolynomial.aeval marked

noncomputable def outputs {R : Type*} [CommRing R]
    (b : Core.Base → R) (T : AggregateIndex → R) : Vars → R :=
  Sum.elim b T

noncomputable def evaluation {R : Type*} [CommRing R] [Algebra Rat R]
    (b : Core.Base → R) (T : AggregateIndex → R) : P →ₐ[Rat] R :=
  MvPolynomial.aeval (outputs b T)

theorem evaluation_natural {R S : Type*} [CommRing R] [CommRing S]
    [Algebra Rat R] [Algebra Rat S] (f : R →ₐ[Rat] S)
    (b : Core.Base → R) (T : AggregateIndex → R) :
    f.comp (evaluation b T)=evaluation (f ∘ b) (f ∘ T) := by
  ext i
  cases i <;> simp [evaluation,outputs]

noncomputable def imageIdeal {R : Type*} [CommRing R] [Algebra Rat R]
    (b : Core.Base → R) (T : AggregateIndex → R) : Ideal P :=
  RingHom.ker (evaluation b T).toRingHom

instance image_prime {R : Type*} [CommRing R] [IsDomain R] [Algebra Rat R]
    (b : Core.Base → R) (T : AggregateIndex → R) : (imageIdeal b T).IsPrime :=
  RingHom.ker_isPrime _

noncomputable abbrev Image {R : Type*} [CommRing R] [Algebra Rat R]
    (b : Core.Base → R) (T : AggregateIndex → R) := P ⧸ imageIdeal b T

/-- A specialization in any coefficient ring on which the compatible
image remains injective establishes the actual inclusion of affine
image ideals. No identification of unrelated marked completions. -/
theorem image_inclusion {R S D : Type*} [CommRing R] [CommRing S] [CommRing D]
    [Algebra Rat R] [Algebra Rat S] [Algebra Rat D]
    (bB : Core.Base → R) (TB : AggregateIndex → R)
    (bC : Core.Base → S) (TC : AggregateIndex → S)
    (j : R →ₐ[Rat] D) (r : S →ₐ[Rat] D)
    (hj : Function.Injective j)
    (hb : r ∘ bC=j ∘ bB) (hT : r ∘ TC=j ∘ TB) :
    imageIdeal bC TC ≤ imageIdeal bB TB := by
  intro p hp
  change evaluation bC TC p=0 at hp
  change evaluation bB TB p=0
  apply hj
  have he : r.comp (evaluation bC TC)=j.comp (evaluation bB TB) := by
    rw [evaluation_natural,evaluation_natural,hb,hT]
  have hh := DFunLike.congr_fun he p
  change r (evaluation bC TC p)=j (evaluation bB TB p) at hh
  rw [hp,map_zero] at hh
  simpa using hh.symm

/-- Every polynomial vanishing identically on the compatible image
vanishes at the original raw mark if a regular marked specialization
of that image is available. The specialization may be constructed
on a different regular open from the relative anchor. -/
theorem mark_in_image {R S : Type*} [CommRing R] [CommRing S]
    [Algebra Rat R] [Algebra Rat S]
    (b : Core.Base → R) (T : AggregateIndex → R)
    (b' : Core.Base → S) (T' : AggregateIndex → S)
    (ρ : S →ₐ[Rat] Rat)
    (hk : imageIdeal b T ≤ imageIdeal b' T')
    (hb : ∀ i, ρ (b' i)=ActualCore.markBase i)
    (hT : ∀ i, ρ (T' i)=aggregate ActualCore.markFactor i.1 i.2) :
    imageIdeal b T ≤ AffinePrimeImage.mark point := by
  intro p hp
  have hz : evaluation b' T' p=0 := hk hp
  have he : ρ.comp (evaluation b' T')=point := by
    ext i
    cases i <;> simp [evaluation,outputs,point,marked,hb,hT]
  change point p=0
  rw [← he]
  exact (congrArg ρ hz).trans (map_zero ρ)

def flatten {R : Type*} (T : AggregateIndex → R) :
    Matrix (Fin 8) (Fin 64) R :=
  fun i j => T (0,i,Fin.ofNat 8 (j.val/8),Fin.ofNat 8 j.val)

noncomputable def fiveMinor (rows : Fin 5 → Fin 8) (cols : Fin 5 → Fin 64) : P :=
  ((flatten (fun i => X (Sum.inr i))).submatrix rows cols).det

theorem eval_fiveMinor {R : Type*} [CommRing R] [Algebra Rat R]
    (b : Core.Base → R) (T : AggregateIndex → R)
    (rows : Fin 5 → Fin 8) (cols : Fin 5 → Fin 64) :
    evaluation b T (fiveMinor rows cols)=((flatten T).submatrix rows cols).det := by
  rw [fiveMinor,RingHom.map_det]
  congr 1
  ext i j
  simp [flatten,evaluation,outputs]

theorem strict_of_minor {R S : Type*} [CommRing R] [CommRing S]
    [Algebra Rat R] [Algebra Rat S]
    (bB : Core.Base → R) (TB : AggregateIndex → R)
    (bC : Core.Base → S) (TC : AggregateIndex → S)
    (h : imageIdeal bC TC ≤ imageIdeal bB TB)
    (rows : Fin 5 → Fin 8) (cols : Fin 5 → Fin 64)
    (hB : ((flatten TB).submatrix rows cols).det=0)
    (hC : ((flatten TC).submatrix rows cols).det≠0) :
    imageIdeal bC TC < imageIdeal bB TB := by
  apply lt_of_le_of_ne h
  intro he
  have hm : fiveMinor rows cols∈imageIdeal bB TB := by
    change evaluation bB TB (fiveMinor rows cols)=0
    rw [eval_fiveMinor,hB]
  rw [← he] at hm
  change evaluation bC TC (fiveMinor rows cols)=0 at hm
  rw [eval_fiveMinor] at hm
  exact hC hm

/-- The exact nonzero minor in the relative pivot hull, with all
coordinates taken from the actual augmented chart. This is an
all-orders polynomial identity; no new normal vector is introduced. -/
noncomputable def relativeEntries : AggregateIndex → Residual.RelativePivotHull.Hull :=
  fun p => Residual.RelativeTarget.solution
    (Residual.RelativePairChart.pair MvPowerSeries.C Residual.RelativeAugmentedChart.x
      p.1 p.2.1 p.2.2.1 p.2.2.2)

theorem relative_minor :
    ((flatten relativeEntries).submatrix ActualReceiverMinor.rows
      ActualReceiverMinor.cols).det =
      MvPowerSeries.X (Sum.inr (0 : Fin 1)) := by
  have h : Residual.RelativeTarget.solution Residual.RelativeAugmentedChart.h =
      ((flatten relativeEntries).submatrix ActualReceiverMinor.rows
        ActualReceiverMinor.cols).det := by
    unfold Residual.RelativeAugmentedChart.h Residual.RelativeAugmentedChart.receiverMinor
      ActualReceiverMinor.minor
    rw [RingHom.map_det]
    congr 1
    rfl
  rw [← h]
  exact Residual.RelativeTarget.solution_h

theorem relative_minor_nonzero :
    ((flatten relativeEntries).submatrix ActualReceiverMinor.rows
      ActualReceiverMinor.cols).det ≠ 0 := by
  rw [relative_minor]
  exact MvPowerSeries.X_ne_zero _

end Brent.Paper2.Geometry.AbsoluteAggregates
