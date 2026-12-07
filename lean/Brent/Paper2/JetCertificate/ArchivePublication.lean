import Brent.Paper2.JetCertificate.ReplayCoverage
import Brent.Paper2.JetCertificate.ReplayChecks.Layout2
import Brent.Paper2.JetCertificate.ReplayChecks.Layout3
import Brent.Paper2.JetCertificate.ReplayChecks.Layout4
import Brent.Paper2.JetCertificate.ReplayChecks.Layout5
import Brent.Paper2.JetCertificate.ReplayChecks.Layout6
import Brent.Paper2.TensorSlices.DPS48Tensor

/-! Independent finite sixth-order certificate (publication item 46).
This module uses the original archive arrays, not a consequence of the
all-orders completion theorem. The computational premises are all
closed by the concrete node checks; no assumed certificate is accepted. -/
namespace Brent.Paper2.JetCertificate
open Brent MvPolynomial
open scoped BigOperators

theorem archived_layout (d : Degree) (hd : 2 ≤ d.val)
    (b : Nat) (hb : 128*b < (words d.val).length) :
    archiveBlockCheck d.val b (min 128 ((words d.val).length - 128*b)) = true := by
  fin_cases d
  · omega
  · omega
  · have hb' : b < 1 := by rw [words_count.2.2.1] at hb; omega
    simpa only [words_count.2.2.1] using archiveLayout2 ⟨b,hb'⟩
  · have hb' : b < 2 := by rw [words_count.2.2.2.1] at hb; omega
    simpa only [words_count.2.2.2.1] using archiveLayout3 ⟨b,hb'⟩
  · have hb' : b < 6 := by rw [words_count.2.2.2.2.1] at hb; omega
    simpa only [words_count.2.2.2.2.1] using archiveLayout4 ⟨b,hb'⟩
  · have hb' : b < 16 := by rw [words_count.2.2.2.2.2.1] at hb; omega
    simpa only [words_count.2.2.2.2.2.1] using archiveLayout5 ⟨b,hb'⟩
  · have hb' : b < 40 := by rw [words_count.2.2.2.2.2.2] at hb; omega
    simpa only [words_count.2.2.2.2.2.2] using archiveLayout6 ⟨b,hb'⟩

theorem archived_positive_residual (d : Degree) (hd : 0 < d.val) (e : E) :
    residual archivedRows d.val e = 0 :=
  residual_zero_of_packed_nodes archivedRows d.val (Nat.le_of_lt_succ d.isLt)
    (fun j => (checkNode_sound j (allNodesChecked j)).1)
    (fun j => (checkNode_sound j (allNodesChecked j)).2 d hd) e

theorem archived_constant_factor (x : V) :
    homogeneousFactor archivedRows 0 x = C (dps48Int.coordinates x) := by
  unfold homogeneousFactor
  change (∑ i : Fin 1, C (archivedRows 0 i x) * wordPoly (wordAt 0 i)) = _
  rw [Fin.sum_univ_one]
  simp [archivedRows, wordAt, words, wordsFrom, wordPoly]

theorem archived_constant_tensor (e : E) :
    residual archivedRows 0 e =
      C (16 * matrixMultiplicationEntry Int e.1 e.2.1 e.2.2) := by
  have hzero : degreeTriples 0 = {((0 : Degree), (0 : Degree), (0 : Degree))} := by
    decide +kernel
  calc
    residual archivedRows 0 e =
        ∑ s : Term48, ∑ p ∈ degreeTriples 0, tensorTerm archivedRows p s e := by
      simp only [residual, degreeTriples, Finset.sum_filter]
    _ = C (dps48Int.entry e.1 e.2.1 e.2.2) := by
      rw [hzero]
      simp only [Finset.sum_singleton, tensorTerm, archived_constant_factor,
        Decomposition.coordinates, ← map_mul, ← map_sum, Decomposition.entry]
    _ = _ := congrArg C (dps48Int_scaled_solves e.1 e.2.1 e.2.2)

/-- Literal ordered integer Brent tensor with the original scale 16,
modulo the seventh power, i.e. through degree six. -/
theorem archived_sixth_jet_int (e : E) :
    totalTensor archivedRows e -
      C (16 * matrixMultiplicationEntry Int e.1 e.2.1 e.2.2) ∈
        idealOfVars Transverse Int ^ 7 := by
  rw [← archived_constant_tensor e]
  apply totalTensor_mod_seventh
  intro d hd h6
  exact archived_positive_residual ⟨d,Nat.lt_succ_of_le h6⟩ hd e

/-- Transfer the checked integer identities to the actual rational jet.
No modular or floating-point test is used to infer rational vanishing. -/
theorem archived_sixth_jet_rat (e : E) :
    MvPolynomial.map (Int.castRingHom Rat) (totalTensor archivedRows e) -
      C (16 * matrixMultiplicationEntry Rat e.1 e.2.1 e.2.2) ∈
        idealOfVars Transverse Rat ^ 7 := by
  have h : MvPolynomial.map (Int.castRingHom Rat)
      (totalTensor archivedRows e -
        C (16 * matrixMultiplicationEntry Int e.1 e.2.1 e.2.2)) ∈
          idealOfVars Transverse Rat ^ 7 := by
    rw [mem_pow_idealOfVars_iff']
    intro a ha
    have hz := (mem_pow_idealOfVars_iff'.mp (archived_sixth_jet_int e)) a ha
    rw [MvPolynomial.coeff_map, hz, map_zero]
  by_cases he : e.1.2 = e.2.1.1 ∧ e.1.1 = e.2.2.1 ∧ e.2.1.2 = e.2.2.2
  · simpa [matrixMultiplicationEntry, he] using h
  · simpa [matrixMultiplicationEntry, he] using h

/-- Item 46: the literal archived constant, first-order rows and all
higher coefficients, with the actual rank-151 tangent witness and the
full rational seventh-power tensor congruence. No completion theorem,
hypothetical bound, or assumed residual is among the premises. -/
theorem independent_sixth_order_certificate :
    HasOriginalConstant archivedRows ∧ HasOriginalLinear archivedRows ∧
    (∀ (d : Degree) (i : Fin (words d.val).length) (x : V), 2 ≤ d.val →
      archivedRows d i x = archiveCoeff d.val i.val (variableNumber 48 x).val) ∧
    (combinedInt.map (Int.castRingHom F)).rank = 151 ∧
    (combinedInt.map (Int.castRingHom Rat)).rank = 151 ∧
    (∀ e : E, MvPolynomial.map (Int.castRingHom Rat) (totalTensor archivedRows e) -
      C (16 * matrixMultiplicationEntry Rat e.1 e.2.1 e.2.2) ∈
        idealOfVars Transverse Rat ^ 7) :=
  ⟨archivedRows_constant, archivedRows_linear, archivedRows_higher,
    combined_rank_mod3, combined_rank_rat, archived_sixth_jet_rat⟩

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.archived_layout
#print axioms Brent.Paper2.JetCertificate.archived_positive_residual
#print axioms Brent.Paper2.JetCertificate.archived_constant_tensor
#print axioms Brent.Paper2.JetCertificate.archived_sixth_jet_int
#print axioms Brent.Paper2.JetCertificate.archived_sixth_jet_rat
#print axioms Brent.Paper2.JetCertificate.independent_sixth_order_certificate
