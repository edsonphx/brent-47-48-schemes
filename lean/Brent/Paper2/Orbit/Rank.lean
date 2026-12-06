import Brent.Paper2.Orbit.InverseCertificates.AT47
import Brent.Paper2.Orbit.InverseCertificates.KM47
import Brent.Paper2.Orbit.InverseCertificates.C3
import Brent.Paper2.Orbit.InverseCertificates.C4
import Brent.Paper2.Orbit.InverseCertificates.C5
import Brent.Paper2.Orbit.InverseCertificates.Gamma47B
import Brent.Paper2.Orbit.CentralDirections

/-! The binary orbit rank follows from a sparse right-inverse lower bound
and the three algebraically independent central kernel directions.
No elimination step, pivot, coverage or ordering audit is required. -/
namespace Brent.Paper2.Orbit
open Brent.PackedRank Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit

private def checkedInverse : BinaryPoint → RightInverse.Witness 142 2256 139
  | .at47 => InverseCertificates.AT47.witness
  | .km47 => InverseCertificates.KM47.witness
  | .c3 => InverseCertificates.C3.witness
  | .c4 => InverseCertificates.C4.witness
  | .c5 => InverseCertificates.C5.witness
  | .gamma47B => InverseCertificates.Gamma47B.witness

private theorem inverse_checked (p : BinaryPoint) :
    ∀ i, RightInverse.checkRow 2 (original p) (checkedInverse p) i = true := by
  cases p
  · exact InverseCertificates.AT47.checked
  · exact InverseCertificates.KM47.checked
  · exact InverseCertificates.C3.checked
  · exact InverseCertificates.C4.checked
  · exact InverseCertificates.C5.checked
  · exact InverseCertificates.Gamma47B.checked

theorem orbit_rank_lower (p : BinaryPoint) :
    139 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (coefficient (binary p)))) := by
  have h := RightInverse.rank_lower (p := 2) (by decide) (variableNumber 47)
    (original p) (checkedInverse p) (inverse_checked p)
  have he (g : Generator 47) : SparseRow.decode (K := ZMod 2)
      (fun x : Variable Vertex Term47 => (variableNumber 47 x).val) (original p g) =
      coefficient (binary p) g := by
    funext x
    rw [SparseRow.decode,original_correct]
    exact (coefficient_map (Int.castRingHom (ZMod 2)) (binaryInt p) g x).symm
  simpa only [he] using h

theorem orbit_rank (p : BinaryPoint) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (coefficient (binary p)))) = 139 := by
  have hker : Submodule.span (ZMod 2) (Set.range (centralBasis (K := ZMod 2))) ≤
      LinearMap.ker (orbitDifferential (binary p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact LinearMap.mem_ker.mpr (centralBasis_zero (binary p) h)
  have hdim := Submodule.finrank_mono hker
  rw [finrank_span_eq_card (centralBasis_independent (K := ZMod 2)),
    Fintype.card_fin] at hdim
  have h := (orbitDifferential (binary p)).finrank_range_add_finrank_ker
  rw [orbitDifferential_range,Module.finrank_fintype_fun_eq_card] at h
  change _ + _ = 142 at h
  have hl := orbit_rank_lower p
  omega

end Brent.Paper2.Orbit
