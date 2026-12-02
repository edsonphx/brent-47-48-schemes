import Brent.Paper2.Nonlinear.Agent45ExactAuditRestrictedCross
import Brent.Paper2.Nonlinear.ActualGenericCrossClosure

/-! Physical binding of the independently reconstructed restricted minor.
The only unresolved input is the actual pair of pure-axis matrix
identities. No graph-specialized row or padded inverse is used. -/
namespace Brent.Paper2.Nonlinear.Agent45ExactAuditPhysicalCross
open scoped BigOperators
open MvPolynomial CrossPolynomialOperator
open Agent30OddRankSource
open GenericCrossRank128 (axisColumn polyRow80 actual witness lift_actual actual_cubic actual_interior_row map_row80)
noncomputable section

theorem actual_kernel (g : Fin 2) (v : Fin 160 → K)
    (interior : ∀ i : Fin 48,
      polyCubic (physicalData base firstRoot secondRoot) ∣
      ∑ k : Fin 160, v k • polyRow (physicalData base firstRoot secondRoot)
        g ⟨i.val, by omega⟩ k)
    (axes : ∀ i : Fin 32, v (axisColumn i) = 0) : v = 0 := by
  obtain ⟨a, he, hm⟩ := lift_actual
  apply Agent45ExactAuditRestrictedCross.restricted_kernel
    (mark ()) (emb ()) (emb_inj ()) a g hm v
  intro i
  simp only [Agent27RankCoefficient.map_poly_cubic, map_row80, he]
  by_cases h : i.val < 48
  · have hi := interior ⟨i.val, h⟩
    rw [← actual_cubic] at hi
    unfold polyRow80
    simp only [dif_pos h]
    simpa only [actual_interior_row g (⟨i.val, h⟩ : Fin 48)] using hi
  · have hi : i.val - 48 < 32 := by have hh := i.isLt; omega
    have hz : (∑ k : Fin 160, v k • polyRow80 actual g i k) = 0 := by
      simp only [polyRow80, dif_neg h, smul_ite, smul_zero]
      rw [Finset.sum_eq_single (axisColumn ⟨i.val-48, hi⟩)]
      · simp [axes]
      · intro k _ hk
        simp [hk]
      · simp
    rw [hz]
    exact dvd_zero _

open Receiving PhysicalSource
open Receiving.ActualCrossReduction Receiving.ActualCrossQuotient
open Receiving.ActualGenericCrossRows
open Agent34PhysicalUnits

local instance : DecidableEq K := Classical.decEq K

theorem physical_vector_zero (ha : ActualGenericCrossClosure.axes)
    (h g : Fin 2) :
    actualVector Agent27RankSource.base ActualGenericCrossClosure.v
      Agent27RankSource.firstRoot Agent27RankSource.secondRoot h g = 0 := by
  apply actual_kernel g
  · intro i
    rw [ActualGenericCrossClosure.source_same,
      ActualGenericCrossClosure.left_root_same,
      ActualGenericCrossClosure.right_root_same]
    exact interior_divisibility (actual_openChart 0 0)
      actual_ccd_nonzero (receiver_reference 0) (omega_nonzero 0) h g i
  · exact ActualGenericCrossClosure.axis_entry ha h g

theorem crossZeros_of_axes (ha : ActualGenericCrossClosure.axes) :
    Agent33MarkedDescentChart.CrossZeros := by
  constructor
  · intro h k
    have e := zero_of_packed (actual_openChart 0 0) h
      (physical_vector_zero ha h) 0 k
    simpa [coefficients, ActualGenericCrossClosure.v,
      Agent33MarkedDescentChart.gv] using e
  · intro h k
    have e := zero_of_packed (actual_openChart 0 0) h
      (physical_vector_zero ha h) 1 k
    simpa [coefficients, ActualGenericCrossClosure.v,
      Agent33MarkedDescentChart.gv] using e

end
end Brent.Paper2.Nonlinear.Agent45ExactAuditPhysicalCross
