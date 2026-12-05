import Brent.Paper2.Archive.Transport.SourceData
import Brent.Paper2.Archive.Transport.ActualFlow

/-!
# Published transport source correspondence

Original source provenance:
  DPS48_ambient_marked_reduction.zip
  SHA-256 4b7e89022fa2dfbfbae6cd9c0b390e02d9dfd9fea60e0e510a2b6e5fae5fbb50
  inputs/ambient-source.zip
  SHA-256 a59da6cf61e5e4d5d9feda5395cf30d18a4ae88848fb6fb291299251351915e8
  agent_5_cycle_001_ambient_germ_equivalence/cycle120/transport_inputs/
  core-358-Q.json
  SHA-256 9e153f7891fe5bf3f8e61b6b5fe2b7e1d6e08f7cf47150175f68901f2c4d4b19
  core-transport-pade.json
  SHA-256 e4c2fc8807d6266d9c97a92429c7c9ca530492defa3cb47176fc08794d48827c

External comparisons are provenance evidence, not proof oracles. The
theorems below use the existing Lean-native certificate.
-/
namespace Brent.Paper2.Archive.ActualTransport.PublishedSource
open SparseRat TransportCheck TransportFlow TransportFactors TransportRestore PowerSeries
open scoped BigOperators

def recovered : Data :=
  SourceData.fromLines TransportLineData.lineList.toArray

theorem recovered_eq_actual : recovered = actual :=
  SourceData.actual_eq_source.symm

theorem recovered_scale_mark : mark recovered.scale = 1 := by
  rw [recovered_eq_actual]
  exact scale_mark

theorem recovered_common_den_mark : mark recovered.commonDen = -8 := by
  rw [recovered_eq_actual]
  exact commonDen_mark

theorem recovered_tensor_den_mark (e : Equation) :
    mark (recovered.tensorDen e) ≠ 0 := by
  rw [recovered_eq_actual]
  exact tensor_den_mark e

theorem recovered_coefficient_den_mark (i : Idx) :
    mark (recovered.coefficientDen i) ≠ 0 := by
  rw [recovered_eq_actual]
  exact coefficient_den_mark i

theorem recovered_tensor_binding (e : Equation) :
    denote recovered.scale * denote (recovered.tensorNum e) =
      denote (recovered.tensorDen e) * denote (recovered.scaled e) := by
  simpa only [recovered_eq_actual] using tensorBinding e

/-- The full sixth-line differential identity on the reconstructed
source, for all 512 ordered tensor coordinates. -/
theorem recovered_transport (e : Equation) :
    denote recovered.commonDen * MvPolynomial.pderiv 2 (denote (recovered.scaled e)) =
      (∑ m : Fin 3, ∑ j : Fin 8,
        denote (recovered.cleared (modeIdx e m j)) *
          denote (recovered.scaled (replaceMode e m j))) +
      ∑ i : Fin 6, if i = 2 then 0 else
        denote (recovered.cleared (baseIdx i)) *
          MvPolynomial.pderiv i (denote (recovered.scaled e)) := by
  simpa only [recovered_eq_actual] using allTransport e

noncomputable def recoveredMarkedTarget (e : Equation) : Rat :=
  mark (recovered.tensorNum e) / mark (recovered.tensorDen e)

/-- Original source formal transport for every ordered factor tuple in
the actual marked fiber, not only for the distinguished point. -/
theorem recovered_marked_transport (a : Slot → Rat)
    (ha : ∀ e : Equation,
      (∑ s : Fin 16, a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2)) =
        recoveredMarkedTarget e) :
    ∃ x : Base Rat, ∃ z : Factors Rat,
      (∀ i, coeff 0 (x i) = markBase i) ∧
      (∀ i, (x i).derivativeFun =
        baseField recovered (RingHom.id Rat) x i) ∧
      (∀ s, coeff 0 (z s) = a s) ∧
      tensor z = target recovered (RingHom.id Rat) x := by
  unfold recoveredMarkedTarget at ha
  rw [recovered_eq_actual] at ha ⊢
  exact marked_transport a ha

end Brent.Paper2.Archive.ActualTransport.PublishedSource
