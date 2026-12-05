import Brent.Paper2.SourceProvenance.Kauers.CatalogueSnapshot
import Brent.Paper2.SourceProvenance.Kauers.X47SnapshotData

/-! Actual original term order for every expression in the received x47
snapshot. Each permutation is an equivalence by construction (47 swaps),
so the generic coverage proof never enumerates 99,101 injectivity checks.
The external exact replay binds these definitions to the source bytes. -/
namespace Brent.Paper2.CatalogueExtension
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue Brent.Paper2.Originix.Kauers

def x47SnapshotDigit (i : Fin 99101) (s : Term47) : Term47 :=
  let block := x47SnapshotBlocks.getD (i.val / 1024) #[]
  let c := block.getD (47 * (i.val % 1024) + s.val) 'A'
  let n := if c.toNat < 91 then c.toNat - 65 else c.toNat - 97 + 26
  ⟨n % 47, Nat.mod_lt _ (by decide)⟩

def x47SnapshotPermutation (i : Fin 99101) : Equiv.Perm Term47 :=
  decodeSwaps (x47SnapshotDigit i)

noncomputable def x47SnapshotTable : Fin 99101 → BinaryTable :=
  x47Ordered x47SnapshotPermutation

noncomputable def x47SnapshotCoverage :
    X47Coverage x47SnapshotTable x47Canonical :=
  x47OrderedCoverage x47SnapshotPermutation

theorem x47_snapshot_extension (i : Fin 99101) :
    ∃ p : BinaryPoint, (p = .at47 ∨ p = .km47) ∧
      ActualEquivalence (x47SnapshotTable i) (binary p) :=
  x47_extension x47SnapshotCoverage x47_canonical_classes i

theorem x47_snapshot_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (i : Fin 99101) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (x47SnapshotTable i).map f :=
  file_no_lift x47SnapshotCoverage rho f hunit i

theorem original47_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (i : Directory47Index) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (original47SourceTable i).map f :=
  file_no_lift original47SourceCoverage rho f hunit i

/-- Transport the integral geometry to each concrete ordered snapshot. -/
theorem x47_snapshot_integral_geometry (i : Fin 99101) :
    (2 : IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) = 0 ∧
    ringKrullDim (IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) = 139 ∧
    IsRegularLocalRing (IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) :=
  file_integral_geometry x47SnapshotCoverage i

end Brent.Paper2.CatalogueExtension
