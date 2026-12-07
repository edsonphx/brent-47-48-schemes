import Brent.Paper2.SourceProvenance.Kauers.Directory47

/-! Literal term-order coverage for arbitrary finite external catalogues.
The actual external tables and their coverage proofs are parameters,
not axioms. This reduces geometry to one symmetry certificate per
canonical table, avoiding duplicate expensive local-ring proofs. -/
namespace Brent.Paper2.CatalogueExtension

open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue Brent.Paper2.SourceProvenance.Kauers

theorem reordered_equivalent (d e : BinaryTable) (p : Equiv.Perm Term47)
    (h : ∀ s m, cyclicOf d s m = cyclicOf e (p s) m) :
    ActualEquivalence d e := by
  have he : d = (termPermutation (ZMod 2) Vertex Term47 p).pullPoint e := by
    apply cyclicOf_injective
    funext s m
    rw [cyclic_relabel]
    exact h s m
  rw [he]
  exact (ActualEquivalence.relabel e p).symm

structure Coverage {I J : Type*} (files : I → BinaryTable)
    (canonical : J → BinaryTable) where
  representative : J → BinaryPoint
  equivalence : ∀ j, ActualEquivalence (canonical j) (binary (representative j))
  index : I → J
  permutation : I → Equiv.Perm Term47
  literal : ∀ i s m, cyclicOf (files i) s m =
    cyclicOf (canonical (index i)) (permutation i s) m

section Transfer

variable {I J : Type*} {files : I → BinaryTable} {canonical : J → BinaryTable}
variable (c : Coverage files canonical)

theorem file_equivalence (i : I) :
    ActualEquivalence (files i) (binary (c.representative (c.index i))) :=
  ActualEquivalence.trans
    (reordered_equivalent (files i) (canonical (c.index i)) (c.permutation i)
      (c.literal i))
    (c.equivalence (c.index i))

theorem file_solves (i : I) : (files i).Solves :=
  source_solves (file_equivalence c i)

theorem file_integral_geometry (i : I) :
    (2 : IntegerLocal (files i) (file_solves c i)) = 0 ∧
    ringKrullDim (IntegerLocal (files i) (file_solves c i)) = 139 ∧
    IsRegularLocalRing (IntegerLocal (files i) (file_solves c i)) :=
  source_integral_geometry (file_equivalence c i)

theorem file_integral_local_iso (i : I) :
    Nonempty (IntegerLocal (files i) (file_solves c i) ≃+*
      IntegralBinaryLocalRing (c.representative (c.index i))) :=
  matched_integer_local_iso _ _ (file_equivalence c i).symm (file_solves c i)

theorem file_binary_local_iso {K : Type} [Field K]
    (f : ZMod 2 →+* K) (i : I) :
    Nonempty (PointLocalRing ((files i).map f)
      (Decomposition.solves_map f (file_solves c i)) ≃+*
      PointLocalRing (binaryOver f (c.representative (c.index i)))
        (binaryOver_solves f (c.representative (c.index i)))) :=
  matched_binary_local_iso f _ _ (file_equivalence c i).symm (file_solves c i)

theorem file_binary_geometry {K : Type} [Field K]
    (f : ZMod 2 →+* K) (i : I) :
    ringKrullDim (PointLocalRing ((files i).map f)
      (Decomposition.solves_map f (file_solves c i))) = 139 ∧
    IsRegularLocalRing (PointLocalRing ((files i).map f)
      (Decomposition.solves_map f (file_solves c i))) :=
  ⟨matched_binary_dimension f _ _ (file_equivalence c i).symm (file_solves c i),
    matched_binary_regular f _ _ (file_equivalence c i).symm (file_solves c i)⟩

theorem file_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (i : I) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (files i).map f :=
  matched_no_lift rho f hunit _ _ (file_equivalence c i).symm (file_solves c i)

end Transfer

/-- The four unordered x47 tables need not be enumerated in class order. -/
abbrev X47Coverage (files : Fin 99101 → BinaryTable)
    (canonical : Fin 4 → BinaryTable) := Coverage files canonical

theorem x47_extension {files : Fin 99101 → BinaryTable}
    {canonical : Fin 4 → BinaryTable} (c : X47Coverage files canonical)
    (hclass : ∀ j, c.representative j = .at47 ∨ c.representative j = .km47)
    (i : Fin 99101) :
    ∃ p : BinaryPoint, (p = .at47 ∨ p = .km47) ∧
      ActualEquivalence (files i) (binary p) :=
  ⟨c.representative (c.index i), hclass (c.index i), file_equivalence c i⟩

def recoveredDirectoryCoverage :
    Coverage directory47Table directory47Table where
  representative := directory47Representative
  equivalence := directory47_equivalence
  index := id
  permutation := fun _ => Equiv.refl _
  literal := by intro i s m; rfl

end Brent.Paper2.CatalogueExtension
