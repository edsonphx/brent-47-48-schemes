import Brent.Paper2.Archive.Ambient.Flatten0
import Brent.Paper2.Archive.Ambient.Flatten1
import Brent.Paper2.Archive.Ambient.Flatten2
import Brent.Paper2.Archive.Ambient.Projected

/-! The checked polynomial identities imply the full moving tensor
identity over any commutative coefficient ring, including rings
with nilpotents. Denominators are required to be units at the
chosen chart point. No sampled equality or generic-field descent
is used for this step. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart BigOperators

theorem residual0 (i j k : Fin 16) :
    denote (embDen 0)*denote (residual i j k)=
      ∑ a : Fin 8, denote (emb 0 i a)*denote (residual (pivots 0 a) j k) := by
  have h := eq_of_check _ _ (flatten0_checks i j k)
  simpa [flattenCheck,flatten0,denote_sumFin] using h

theorem residual1 (i j k : Fin 16) :
    denote (embDen 1)*denote (residual i j k)=
      ∑ a : Fin 8, denote (emb 1 j a)*denote (residual i (pivots 1 a) k) := by
  have h := eq_of_check _ _ (flatten1_checks i j k)
  simpa [flattenCheck,flatten1,denote_sumFin] using h

theorem residual2 (i j k : Fin 16) :
    denote (embDen 2)*denote (residual i j k)=
      ∑ a : Fin 8, denote (emb 2 k a)*denote (residual i j (pivots 2 a)) := by
  have h := eq_of_check _ _ (flatten2_checks i j k)
  simpa [flattenCheck,flatten2,denote_sumFin] using h

theorem residual_projected (a b c : Fin 8) :
    denote (ActualTransport.actual.tensorDen (a,b,c)) *
      denote (residual (pivots 0 a) (pivots 1 b) (pivots 2 c)) =
        denote denominator*denote (ActualTransport.actual.tensorNum (a,b,c)) := by
  have h := eq_of_check _ _ (projected_checks a b c)
  simpa [projectedCheck] using h

variable {R : Type*} [CommRing R]

theorem cancel_unit {d x y : R} (hd : IsUnit d) (h : d*x=d*y) : x=y := by
  obtain ⟨u,rfl⟩ := hd
  have h' := congrArg (fun v : R => (↑u⁻¹ : R)*v) h
  simpa [← mul_assoc] using h'

/-- A coefficient-ring realization of the three embedding fractions. -/
theorem full_residual (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (C : Equation → R)
    (hv : ∀ m i a, E (denote (embDen m))*v m i a=E (denote (emb m i a)))
    (hu : ∀ m, IsUnit (E (denote (embDen m))))
    (hc : ∀ e, E (denote (ActualTransport.actual.tensorDen e))*C e=
      E (denote (ActualTransport.actual.tensorNum e)))
    (hcu : ∀ e, IsUnit (E (denote (ActualTransport.actual.tensorDen e))))
    (i j k : Fin 16) :
    E (denote (residual i j k))= E (denote denominator)*
      ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
        v 0 i a*v 1 j b*v 2 k c*C (a,b,c) := by
  let r := fun i j k => E (denote (residual i j k))
  have h0 (i j k : Fin 16) :
      r i j k=∑ a : Fin 8,v 0 i a*r (pivots 0 a) j k := by
    apply cancel_unit (hu 0)
    have h := congrArg E (residual0 i j k)
    simpa only [map_mul,map_sum,Finset.mul_sum,← hv, mul_assoc] using h
  have h1 (i j k : Fin 16) :
      r i j k=∑ b : Fin 8,v 1 j b*r i (pivots 1 b) k := by
    apply cancel_unit (hu 1)
    have h := congrArg E (residual1 i j k)
    simpa only [map_mul,map_sum,Finset.mul_sum,← hv,mul_assoc] using h
  have h2 (i j k : Fin 16) :
      r i j k=∑ c : Fin 8,v 2 k c*r i j (pivots 2 c) := by
    apply cancel_unit (hu 2)
    have h := congrArg E (residual2 i j k)
    simpa only [map_mul,map_sum,Finset.mul_sum,← hv,mul_assoc] using h
  have hp (a b c : Fin 8) :
      r (pivots 0 a) (pivots 1 b) (pivots 2 c)=E (denote denominator)*C (a,b,c) := by
    apply cancel_unit (hcu (a,b,c))
    have h := congrArg E (residual_projected a b c)
    simp only [map_mul] at h
    rw [← hc] at h
    simpa [r,mul_left_comm,mul_comm,mul_assoc] using h
  change r i j k=_
  rw [h0 i j k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h1 (pivots 0 a) j k,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [h2 (pivots 0 a) (pivots 1 b) k,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [hp]
  ring

end Brent.Paper2.Archive.AmbientChart
