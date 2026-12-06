import Brent.Paper2.SourceProvenance.Kauers.Directory47_0
import Brent.Paper2.SourceProvenance.Kauers.Directory47_1
import Brent.Paper2.SourceProvenance.Kauers.Directory47_2
import Brent.Paper2.SourceProvenance.Kauers.Directory47_3

/-! Exact scope: the nineteen recorded tables in the recovered
Kauers /47/ audit. Each table is separately bound to a concrete
symmetry word. The original HTTP directory snapshot and x47 collection
are not asserted by this theorem. -/
namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

abbrev Directory47Index := Fin 19

def directory47Table (i : Directory47Index) : BinaryTable :=
  (![K0.table, K1.table, K2.table, K3.table, K4.table, K5.table, K6.table, K7.table, K8.table, K9.table, K10.table, K11.table, K12.table, K13.table, K14.table, K15.table, K16.table, K17.table, K18.table] : Fin 19 → BinaryTable) i

def directory47Representative (i : Directory47Index) : BinaryPoint :=
  (![K0.representative, K1.representative, K2.representative, K3.representative, K4.representative, K5.representative, K6.representative, K7.representative, K8.representative, K9.representative, K10.representative, K11.representative, K12.representative, K13.representative, K14.representative, K15.representative, K16.representative, K17.representative, K18.representative] : Fin 19 → BinaryPoint) i

def directory47Filename (i : Directory47Index) : String :=
  (![K0.filename, K1.filename, K2.filename, K3.filename, K4.filename, K5.filename, K6.filename, K7.filename, K8.filename, K9.filename, K10.filename, K11.filename, K12.filename, K13.filename, K14.filename, K15.filename, K16.filename, K17.filename, K18.filename] : Fin 19 → String) i

def directory47SHA256 (i : Directory47Index) : String :=
  (![K0.sourceSHA256, K1.sourceSHA256, K2.sourceSHA256, K3.sourceSHA256, K4.sourceSHA256, K5.sourceSHA256, K6.sourceSHA256, K7.sourceSHA256, K8.sourceSHA256, K9.sourceSHA256, K10.sourceSHA256, K11.sourceSHA256, K12.sourceSHA256, K13.sourceSHA256, K14.sourceSHA256, K15.sourceSHA256, K16.sourceSHA256, K17.sourceSHA256, K18.sourceSHA256] : Fin 19 → String) i

theorem directory47_filename_injective :
    Function.Injective directory47Filename := by decide +kernel

theorem directory47_equivalence (i : Directory47Index) :
    ActualEquivalence (directory47Table i)
      (binary (directory47Representative i)) := by
  fin_cases i
  · exact K0.equivalent
  · exact K1.equivalent
  · exact K2.equivalent
  · exact K3.equivalent
  · exact K4.equivalent
  · exact K5.equivalent
  · exact K6.equivalent
  · exact K7.equivalent
  · exact K8.equivalent
  · exact K9.equivalent
  · exact K10.equivalent
  · exact K11.equivalent
  · exact K12.equivalent
  · exact K13.equivalent
  · exact K14.equivalent
  · exact K15.equivalent
  · exact K16.equivalent
  · exact K17.equivalent
  · exact K18.equivalent

theorem directory47_solves (i : Directory47Index) :
    (directory47Table i).Solves :=
  source_solves (directory47_equivalence i)

/-- All nineteen recovered source tables satisfy the actual integral
local-ring theorem, not merely the numerical rank conclusion. -/
theorem directory47_integral_geometry (i : Directory47Index) :
    (2 : IntegerLocal (directory47Table i) (directory47_solves i)) = 0 ∧
    ringKrullDim (IntegerLocal (directory47Table i) (directory47_solves i)) = 139 ∧
    IsRegularLocalRing (IntegerLocal (directory47Table i) (directory47_solves i)) :=
  source_integral_geometry (directory47_equivalence i)

theorem directory47_binary_geometry {K : Type*} [Field K]
    (f : ZMod 2 →+* K) (i : Directory47Index) :
    ringKrullDim (PointLocalRing ((directory47Table i).map f)
      (Decomposition.solves_map f (directory47_solves i))) = 139 ∧
    IsRegularLocalRing (PointLocalRing ((directory47Table i).map f)
      (Decomposition.solves_map f (directory47_solves i))) :=
  ⟨matched_binary_dimension f _ _ (directory47_equivalence i).symm
      (directory47_solves i),
    matched_binary_regular f _ _ (directory47_equivalence i).symm
      (directory47_solves i)⟩

theorem directory47_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)
    (i : Directory47Index) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (directory47Table i).map f :=
  matched_no_lift rho f hunit _ _ (directory47_equivalence i).symm
    (directory47_solves i)

theorem directory47_counts :
    (Finset.univ.filter (fun i : Directory47Index =>
      directory47Representative i = .at47)).card = 5 ∧
    (Finset.univ.filter (fun i : Directory47Index =>
      directory47Representative i = .km47)).card = 13 ∧
    (Finset.univ.filter (fun i : Directory47Index =>
      directory47Representative i = .c3)).card = 1 := by decide +kernel

end Brent.Paper2.SourceProvenance.Kauers
