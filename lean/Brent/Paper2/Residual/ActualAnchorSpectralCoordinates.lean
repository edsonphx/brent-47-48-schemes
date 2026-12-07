import Brent.Paper2.Residual.ActualAnchorSpectralReferences

/-! Bind every packed spectral coefficient to the original reference
matrices using the checked reference inverse identities. The scalar
certificates evaluate only matrix products, never a Gaussian program. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralData
open ActualAnchor
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem group_a_eq (g : Fin 9) :
    (group g).a = (group g).Y 1 * (group g).Yinv := by
  simp only [group, ActualAnchor.cache_eq]

theorem group_b_eq (g : Fin 9) :
    (group g).b = (group g).Y 2 * (group g).Yinv := by
  simp only [group, ActualAnchor.cache_eq]

theorem group_c_eq (g : Fin 9) :
    (group g).c = (group g).Y 3 * (group g).Yinv := by
  simp only [group, ActualAnchor.cache_eq]

theorem group_X_eq (g : Fin 9) :
    (group g).X = ((group g).R 1 * (group g).Rinv -
      (group g).S 1 * (group g).Sinv) * (group g).Binv := by
  simp only [group, ActualAnchor.cache_eq]

theorem group_Z_eq (g : Fin 9) :
    (group g).Z = ((group g).R 3 * (group g).Rinv -
      (group g).S 3 * (group g).Sinv) * (group g).Binv := by
  simp only [group, ActualAnchor.cache_eq]

private theorem coefficient_0_a : ∀ i j : Fin 8,
    ((group 0).Y 1 * referenceInverse 0 0) i j = coefficient 0 0 i j := by
  decide +kernel

private theorem coefficient_0_b : ∀ i j : Fin 8,
    ((group 0).Y 2 * referenceInverse 0 0) i j = coefficient 0 1 i j := by
  decide +kernel

private theorem coefficient_0_c : ∀ i j : Fin 8,
    ((group 0).Y 3 * referenceInverse 0 0) i j = coefficient 0 2 i j := by
  decide +kernel

private theorem coefficient_0_X : ∀ i j : Fin 8,
    (normalizedDifference 0 1 * referenceInverse 0 3) i j = coefficient 0 3 i j := by
  decide +kernel

private theorem coefficient_0_Z : ∀ i j : Fin 8,
    (normalizedDifference 0 3 * referenceInverse 0 3) i j = coefficient 0 4 i j := by
  decide +kernel

private theorem coefficient_1_a : ∀ i j : Fin 8,
    ((group 1).Y 1 * referenceInverse 1 0) i j = coefficient 1 0 i j := by
  decide +kernel

private theorem coefficient_1_b : ∀ i j : Fin 8,
    ((group 1).Y 2 * referenceInverse 1 0) i j = coefficient 1 1 i j := by
  decide +kernel

private theorem coefficient_1_c : ∀ i j : Fin 8,
    ((group 1).Y 3 * referenceInverse 1 0) i j = coefficient 1 2 i j := by
  decide +kernel

private theorem coefficient_1_X : ∀ i j : Fin 8,
    (normalizedDifference 1 1 * referenceInverse 1 3) i j = coefficient 1 3 i j := by
  decide +kernel

private theorem coefficient_1_Z : ∀ i j : Fin 8,
    (normalizedDifference 1 3 * referenceInverse 1 3) i j = coefficient 1 4 i j := by
  decide +kernel

private theorem coefficient_2_a : ∀ i j : Fin 8,
    ((group 2).Y 1 * referenceInverse 2 0) i j = coefficient 2 0 i j := by
  decide +kernel

private theorem coefficient_2_b : ∀ i j : Fin 8,
    ((group 2).Y 2 * referenceInverse 2 0) i j = coefficient 2 1 i j := by
  decide +kernel

private theorem coefficient_2_c : ∀ i j : Fin 8,
    ((group 2).Y 3 * referenceInverse 2 0) i j = coefficient 2 2 i j := by
  decide +kernel

private theorem coefficient_2_X : ∀ i j : Fin 8,
    (normalizedDifference 2 1 * referenceInverse 2 3) i j = coefficient 2 3 i j := by
  decide +kernel

private theorem coefficient_2_Z : ∀ i j : Fin 8,
    (normalizedDifference 2 3 * referenceInverse 2 3) i j = coefficient 2 4 i j := by
  decide +kernel

private theorem coefficient_3_a : ∀ i j : Fin 8,
    ((group 3).Y 1 * referenceInverse 3 0) i j = coefficient 3 0 i j := by
  decide +kernel

private theorem coefficient_3_b : ∀ i j : Fin 8,
    ((group 3).Y 2 * referenceInverse 3 0) i j = coefficient 3 1 i j := by
  decide +kernel

private theorem coefficient_3_c : ∀ i j : Fin 8,
    ((group 3).Y 3 * referenceInverse 3 0) i j = coefficient 3 2 i j := by
  decide +kernel

private theorem coefficient_3_X : ∀ i j : Fin 8,
    (normalizedDifference 3 1 * referenceInverse 3 3) i j = coefficient 3 3 i j := by
  decide +kernel

private theorem coefficient_3_Z : ∀ i j : Fin 8,
    (normalizedDifference 3 3 * referenceInverse 3 3) i j = coefficient 3 4 i j := by
  decide +kernel

private theorem coefficient_4_a : ∀ i j : Fin 8,
    ((group 4).Y 1 * referenceInverse 4 0) i j = coefficient 4 0 i j := by
  decide +kernel

private theorem coefficient_4_b : ∀ i j : Fin 8,
    ((group 4).Y 2 * referenceInverse 4 0) i j = coefficient 4 1 i j := by
  decide +kernel

private theorem coefficient_4_c : ∀ i j : Fin 8,
    ((group 4).Y 3 * referenceInverse 4 0) i j = coefficient 4 2 i j := by
  decide +kernel

private theorem coefficient_4_X : ∀ i j : Fin 8,
    (normalizedDifference 4 1 * referenceInverse 4 3) i j = coefficient 4 3 i j := by
  decide +kernel

private theorem coefficient_4_Z : ∀ i j : Fin 8,
    (normalizedDifference 4 3 * referenceInverse 4 3) i j = coefficient 4 4 i j := by
  decide +kernel

private theorem coefficient_5_a : ∀ i j : Fin 8,
    ((group 5).Y 1 * referenceInverse 5 0) i j = coefficient 5 0 i j := by
  decide +kernel

private theorem coefficient_5_b : ∀ i j : Fin 8,
    ((group 5).Y 2 * referenceInverse 5 0) i j = coefficient 5 1 i j := by
  decide +kernel

private theorem coefficient_5_c : ∀ i j : Fin 8,
    ((group 5).Y 3 * referenceInverse 5 0) i j = coefficient 5 2 i j := by
  decide +kernel

private theorem coefficient_5_X : ∀ i j : Fin 8,
    (normalizedDifference 5 1 * referenceInverse 5 3) i j = coefficient 5 3 i j := by
  decide +kernel

private theorem coefficient_5_Z : ∀ i j : Fin 8,
    (normalizedDifference 5 3 * referenceInverse 5 3) i j = coefficient 5 4 i j := by
  decide +kernel

private theorem coefficient_6_a : ∀ i j : Fin 8,
    ((group 6).Y 1 * referenceInverse 6 0) i j = coefficient 6 0 i j := by
  decide +kernel

private theorem coefficient_6_b : ∀ i j : Fin 8,
    ((group 6).Y 2 * referenceInverse 6 0) i j = coefficient 6 1 i j := by
  decide +kernel

private theorem coefficient_6_c : ∀ i j : Fin 8,
    ((group 6).Y 3 * referenceInverse 6 0) i j = coefficient 6 2 i j := by
  decide +kernel

private theorem coefficient_6_X : ∀ i j : Fin 8,
    (normalizedDifference 6 1 * referenceInverse 6 3) i j = coefficient 6 3 i j := by
  decide +kernel

private theorem coefficient_6_Z : ∀ i j : Fin 8,
    (normalizedDifference 6 3 * referenceInverse 6 3) i j = coefficient 6 4 i j := by
  decide +kernel

private theorem coefficient_7_a : ∀ i j : Fin 8,
    ((group 7).Y 1 * referenceInverse 7 0) i j = coefficient 7 0 i j := by
  decide +kernel

private theorem coefficient_7_b : ∀ i j : Fin 8,
    ((group 7).Y 2 * referenceInverse 7 0) i j = coefficient 7 1 i j := by
  decide +kernel

private theorem coefficient_7_c : ∀ i j : Fin 8,
    ((group 7).Y 3 * referenceInverse 7 0) i j = coefficient 7 2 i j := by
  decide +kernel

private theorem coefficient_7_X : ∀ i j : Fin 8,
    (normalizedDifference 7 1 * referenceInverse 7 3) i j = coefficient 7 3 i j := by
  decide +kernel

private theorem coefficient_7_Z : ∀ i j : Fin 8,
    (normalizedDifference 7 3 * referenceInverse 7 3) i j = coefficient 7 4 i j := by
  decide +kernel

private theorem coefficient_8_a : ∀ i j : Fin 8,
    ((group 8).Y 1 * referenceInverse 8 0) i j = coefficient 8 0 i j := by
  decide +kernel

private theorem coefficient_8_b : ∀ i j : Fin 8,
    ((group 8).Y 2 * referenceInverse 8 0) i j = coefficient 8 1 i j := by
  decide +kernel

private theorem coefficient_8_c : ∀ i j : Fin 8,
    ((group 8).Y 3 * referenceInverse 8 0) i j = coefficient 8 2 i j := by
  decide +kernel

private theorem coefficient_8_X : ∀ i j : Fin 8,
    (normalizedDifference 8 1 * referenceInverse 8 3) i j = coefficient 8 3 i j := by
  decide +kernel

private theorem coefficient_8_Z : ∀ i j : Fin 8,
    (normalizedDifference 8 3 * referenceInverse 8 3) i j = coefficient 8 4 i j := by
  decide +kernel

theorem a_binding (g : Fin 9) :
    (group g).a = coefficient g 0 := by
  rw [group_a_eq, Yinv_binding]
  ext i j
  fin_cases g
  · exact coefficient_0_a i j
  · exact coefficient_1_a i j
  · exact coefficient_2_a i j
  · exact coefficient_3_a i j
  · exact coefficient_4_a i j
  · exact coefficient_5_a i j
  · exact coefficient_6_a i j
  · exact coefficient_7_a i j
  · exact coefficient_8_a i j

theorem b_binding (g : Fin 9) :
    (group g).b = coefficient g 1 := by
  rw [group_b_eq, Yinv_binding]
  ext i j
  fin_cases g
  · exact coefficient_0_b i j
  · exact coefficient_1_b i j
  · exact coefficient_2_b i j
  · exact coefficient_3_b i j
  · exact coefficient_4_b i j
  · exact coefficient_5_b i j
  · exact coefficient_6_b i j
  · exact coefficient_7_b i j
  · exact coefficient_8_b i j

theorem c_binding (g : Fin 9) :
    (group g).c = coefficient g 2 := by
  rw [group_c_eq, Yinv_binding]
  ext i j
  fin_cases g
  · exact coefficient_0_c i j
  · exact coefficient_1_c i j
  · exact coefficient_2_c i j
  · exact coefficient_3_c i j
  · exact coefficient_4_c i j
  · exact coefficient_5_c i j
  · exact coefficient_6_c i j
  · exact coefficient_7_c i j
  · exact coefficient_8_c i j

theorem X_binding (g : Fin 9) :
    (group g).X = coefficient g 3 := by
  rw [group_X_eq, Rinv_binding, Sinv_binding, Binv_binding]
  change normalizedDifference g 1 * referenceInverse g 3 = coefficient g 3
  ext i j
  fin_cases g
  · exact coefficient_0_X i j
  · exact coefficient_1_X i j
  · exact coefficient_2_X i j
  · exact coefficient_3_X i j
  · exact coefficient_4_X i j
  · exact coefficient_5_X i j
  · exact coefficient_6_X i j
  · exact coefficient_7_X i j
  · exact coefficient_8_X i j

theorem Z_binding (g : Fin 9) :
    (group g).Z = coefficient g 4 := by
  rw [group_Z_eq, Rinv_binding, Sinv_binding, Binv_binding]
  change normalizedDifference g 3 * referenceInverse g 3 = coefficient g 4
  ext i j
  fin_cases g
  · exact coefficient_0_Z i j
  · exact coefficient_1_Z i j
  · exact coefficient_2_Z i j
  · exact coefficient_3_Z i j
  · exact coefficient_4_Z i j
  · exact coefficient_5_Z i j
  · exact coefficient_6_Z i j
  · exact coefficient_7_Z i j
  · exact coefficient_8_Z i j

end Brent.Paper2.Residual.ActualAnchorSpectralData
