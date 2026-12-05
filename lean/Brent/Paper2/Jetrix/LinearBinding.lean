import Brent.Paper2.Jetrix.LinearData
import Brent.Paper2.Orbit.DPS48Lower
import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions
import Brent.Paper2.Residual.ModularMinor

/-! Item 46: the ten rows selected by the independent archive verifier,
not the unrelated transverse directions of the all-orders construction.
The sparse modular duals certify independence modulo the actual 141
orbit rows. A nonzero minor transfers this independence to characteristic
zero; the first-order tensor identities themselves are checked over Z. -/
namespace Brent.Paper2.Jetrix
open Brent
open scoped BigOperators

abbrev V := Variable Vertex Term48
abbrev E := EquationIndex Vertex
abbrev F := ZMod 3
abbrev RowId := Fin 141 ⊕ Fin 10

def linearInt (i : Fin 10) (x : V) : Int :=
  (linearRows i).getD (variableNumber 48 x).val 0

def combinedInt : Matrix RowId V Int :=
  fun i x => Sum.elim (fun j => Orbit.DPS48.rowInt j x)
    (fun j => linearInt j x) i

def orbitMod (i : Fin 141) : V → F :=
  fun x => (Orbit.DPS48.rowInt i x : F)

def transverseMod (i : Fin 10) : V → F :=
  fun x => (linearInt i x : F)

/-- The candidate dual is evaluated on original ordered coordinates;
the support and integer weights are untrusted certificate data. -/
def dualPair (j : Fin 10) (v : V → F) : F :=
  ∑ k : Fin (dualRows j).size,
    (((dualRows j)[k.val]'k.isLt).2 : F) *
      v ((variableNumber 48).symm ((dualRows j)[k.val]'k.isLt).1)

def dual (j : Fin 10) : (V → F) →ₗ[F] F where
  toFun := dualPair j
  map_add' x y := by
    simp [dualPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp [dualPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Every dual annihilates each selected genuine orbit row. -/
theorem dual_orbit (j : Fin 10) : ∀ i : Fin 141, dual j (orbitMod i) = 0 := by
  fin_cases j <;> decide +kernel

/-- The sparse dual matrix on the ten independent archived rows is I. -/
theorem dual_transverse (j : Fin 10) :
    ∀ i : Fin 10, dual j (transverseMod i) = if j = i then 1 else 0 := by
  fin_cases j <;> decide +kernel

theorem orbit_mod_independent : LinearIndependent F orbitMod := by
  have h := Orbit.DPS48.rank_mod3
  rw [Matrix.rank_eq_finrank_span_row] at h
  apply linearIndependent_of_finrank_span_eq_card
  simpa [Orbit.DPS48.M,Matrix.row,orbitMod] using h

/-- Independence of the union, not merely independence of the ten
rows amongst themselves. -/
theorem combined_mod_independent :
    LinearIndependent F (combinedInt.map (Int.castRingHom F)).row := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hs :
      (∑ j : Fin 141, c (Sum.inl j) • orbitMod j) +
      (∑ j : Fin 10, c (Sum.inr j) • transverseMod j) = 0 := by
    simpa only [Fintype.sum_sum_type,combinedInt,Matrix.map_apply,Matrix.row,
      Sum.elim_inl,Sum.elim_inr,orbitMod,transverseMod] using hc
  have htr : ∀ j : Fin 10, c (Sum.inr j) = 0 := by
    intro j
    have he := congrArg (dual j) hs
    simp only [map_add,map_sum,map_smul,map_zero,dual_orbit,dual_transverse,
      smul_zero,Finset.sum_const_zero,zero_add,smul_eq_mul] at he
    have hz : (∑ k : Fin 10, c (Sum.inr k) * (if j=k then 1 else 0)) =
        c (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
    rwa [hz] at he
  have horb : ∀ j : Fin 141, c (Sum.inl j) = 0 := by
    apply (Fintype.linearIndependent_iff.mp orbit_mod_independent)
    simpa [htr] using hs
  cases i with
  | inl j => exact horb j
  | inr j => exact htr j

theorem combined_rank_mod3 :
    (combinedInt.map (Int.castRingHom F)).rank = 151 := by
  rw [Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card combined_mod_independent]
  simp [RowId]

theorem combined_rank_rat :
    (combinedInt.map (Int.castRingHom Rat)).rank = 151 := by
  let N := combinedInt.map (Int.castRingHom F)
  obtain ⟨f,g,hfg⟩ := Census.Minors.exists_minor_ne_zero N
    (n:=151) (by rw [show N.rank = 151 from combined_rank_mod3])
  have hm : ((combinedInt.submatrix f g).map (Int.castRingHom F)).det ≠ 0 := hfg
  have hr := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hm)
  apply le_antisymm
  · simpa [RowId] using Matrix.rank_le_card_height (combinedInt.map (Int.castRingHom Rat))
  · by_contra hn
    exact hr (Census.Minors.det_submatrix_eq_zero _ f g (by omega))

theorem combined_rat_independent :
    LinearIndependent Rat (combinedInt.map (Int.castRingHom Rat)).row := by
  apply linearIndependent_of_finrank_span_eq_card
  rw [← Matrix.rank_eq_finrank_span_row,combined_rank_rat]
  simp [RowId]

/-- Exact first residual using the original integral representative,
including the target scaling 16 in its constant coefficient. -/
def linearResidual (i : Fin 10) (e : E) : Int :=
  ActualJacobianKernel.evaluatedDense (linearRows i) e

private theorem linear_0_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 0 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_0_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 0 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_0_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 0 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_0_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 0 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_1_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_1_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_1_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_1_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_2_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 2 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_2_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 2 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_2_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 2 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_2_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 2 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_3_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_3_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_3_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_3_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_4_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 4 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_4_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 4 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_4_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 4 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_4_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 4 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_5_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 5 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_5_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 5 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_5_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 5 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_5_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 5 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_6_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 6 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_6_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 6 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_6_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 6 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_6_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 6 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_7_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_7_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_7_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_7_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_8_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 8 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_8_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 8 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_8_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 8 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_8_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 8 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_9_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((0 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_9_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((1 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_9_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((2 : Vertex),a₂),b,c) = 0 := by
  decide +kernel

private theorem linear_9_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((3 : Vertex),a₂),b,c) = 0 := by
  decide +kernel


theorem linearResidual_zero (i : Fin 10) (e : E) : linearResidual i e = 0 := by
  obtain ⟨⟨a₁,a₂⟩,b,c⟩ := e
  fin_cases i <;> fin_cases a₁
  · exact linear_0_0 a₂ b c
  · exact linear_0_1 a₂ b c
  · exact linear_0_2 a₂ b c
  · exact linear_0_3 a₂ b c
  · exact linear_1_0 a₂ b c
  · exact linear_1_1 a₂ b c
  · exact linear_1_2 a₂ b c
  · exact linear_1_3 a₂ b c
  · exact linear_2_0 a₂ b c
  · exact linear_2_1 a₂ b c
  · exact linear_2_2 a₂ b c
  · exact linear_2_3 a₂ b c
  · exact linear_3_0 a₂ b c
  · exact linear_3_1 a₂ b c
  · exact linear_3_2 a₂ b c
  · exact linear_3_3 a₂ b c
  · exact linear_4_0 a₂ b c
  · exact linear_4_1 a₂ b c
  · exact linear_4_2 a₂ b c
  · exact linear_4_3 a₂ b c
  · exact linear_5_0 a₂ b c
  · exact linear_5_1 a₂ b c
  · exact linear_5_2 a₂ b c
  · exact linear_5_3 a₂ b c
  · exact linear_6_0 a₂ b c
  · exact linear_6_1 a₂ b c
  · exact linear_6_2 a₂ b c
  · exact linear_6_3 a₂ b c
  · exact linear_7_0 a₂ b c
  · exact linear_7_1 a₂ b c
  · exact linear_7_2 a₂ b c
  · exact linear_7_3 a₂ b c
  · exact linear_8_0 a₂ b c
  · exact linear_8_1 a₂ b c
  · exact linear_8_2 a₂ b c
  · exact linear_8_3 a₂ b c
  · exact linear_9_0 a₂ b c
  · exact linear_9_1 a₂ b c
  · exact linear_9_2 a₂ b c
  · exact linear_9_3 a₂ b c

end Brent.Paper2.Jetrix

#print axioms Brent.Paper2.Jetrix.combined_mod_independent
#print axioms Brent.Paper2.Jetrix.combined_rat_independent
#print axioms Brent.Paper2.Jetrix.linearResidual_zero
