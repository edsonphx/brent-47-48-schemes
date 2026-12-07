import Brent.Paper2.JetCertificate.LinearChecks.Row0
import Brent.Paper2.JetCertificate.LinearChecks.Row1
import Brent.Paper2.JetCertificate.LinearChecks.Row2
import Brent.Paper2.JetCertificate.LinearChecks.Row3
import Brent.Paper2.JetCertificate.LinearChecks.Row4
import Brent.Paper2.JetCertificate.LinearChecks.Row5
import Brent.Paper2.JetCertificate.LinearChecks.Row6
import Brent.Paper2.JetCertificate.LinearChecks.Row7
import Brent.Paper2.JetCertificate.LinearChecks.Row8
import Brent.Paper2.JetCertificate.LinearChecks.Row9

namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Every dual annihilates each selected genuine orbit row. -/
theorem dual_orbit (j : Fin 10) : ∀ i : Fin 141, dual j (orbitMod i) = 0 := by
  fin_cases j
  · exact dual_orbit_0
  · exact dual_orbit_1
  · exact dual_orbit_2
  · exact dual_orbit_3
  · exact dual_orbit_4
  · exact dual_orbit_5
  · exact dual_orbit_6
  · exact dual_orbit_7
  · exact dual_orbit_8
  · exact dual_orbit_9

/-- The sparse dual matrix on the ten independent archived rows is I. -/
theorem dual_transverse (j : Fin 10) :
    ∀ i : Fin 10, dual j (transverseMod i) = if j = i then 1 else 0 := by
  fin_cases j
  · exact dual_transverse_0
  · exact dual_transverse_1
  · exact dual_transverse_2
  · exact dual_transverse_3
  · exact dual_transverse_4
  · exact dual_transverse_5
  · exact dual_transverse_6
  · exact dual_transverse_7
  · exact dual_transverse_8
  · exact dual_transverse_9

theorem orbit_mod_independent : LinearIndependent F orbitMod := by
  apply linearIndependent_of_finrank_span_eq_card
  simpa only [orbitMod,Fintype.card_fin] using Orbit.DPS48.rank_mod3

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

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.combined_mod_independent
#print axioms Brent.Paper2.JetCertificate.combined_rat_independent
#print axioms Brent.Paper2.JetCertificate.linearResidual_zero
