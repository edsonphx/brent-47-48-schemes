import Brent.Paper2.Archive.TransportFlow

/-! Transport arbitrary ordered core tuples, not merely a selected
family. Each of the three factors follows its mode's linear ODE.
The tensor then follows the certified tensor ODE by the product rule
and uniqueness, with no smoothness assumption on the initial tuple. -/
namespace Brent.Paper2.Archive.TransportFactors
open SparseRat TransportCheck TransportFlow PowerSeries
open Brent.Paper2.Ambient
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

abbrev Slot := Fin 16 × Fin 3 × Fin 8
abbrev Factors (K : Type*) [CommRing K] := Slot → Series K

noncomputable def factorField (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (s : Slot) : Series K :=
  ∑ j : Fin 8,
    velocity d f x (modeIdx
      (s.2.2,s.2.2,s.2.2) s.2.1 j)*z (s.1,s.2.1,j)

theorem factor_causal (d : Data) (f : Rat →+* K) (x : Base K) :
    CausalODE.Causal (factorField d f x) := by
  intro n u v h s k hk
  simp only [factorField,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact RationalCausality.mul_close (fun _ _ => rfl) (h (s.1,s.2.1,j)) k hk

noncomputable def tensor (z : Factors K) (e : Equation) : Series K :=
  ∑ s : Fin 16, z (s,0,e.1)*z (s,1,e.2.1)*z (s,2,e.2.2)

theorem tensor_initial (z : Factors K) (a : Slot → K)
    (hz : ∀ s, coeff 0 (z s)=a s) (e : Equation) :
    coeff 0 (tensor z e)=∑ s : Fin 16,
      a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2) := by
  have h : ∀ s, constantCoeff (z s)=a s := by
    intro s
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hz s
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [tensor,h]

theorem factor_tensor_derivative (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (hz : ∀ s, (z s).derivativeFun=factorField d f x z s)
    (e : Equation) :
    (tensor z e).derivativeFun=tensorField d f x (tensor z) e := by
  classical
  change (PowerSeries.derivative K) (∑ s : Fin 16,
    z (s,0,e.1)*z (s,1,e.2.1)*z (s,2,e.2.2))=_
  rw [map_sum]
  change (∑ s : Fin 16,
    (z (s,0,e.1)*z (s,1,e.2.1)*z (s,2,e.2.2)).derivativeFun)=_
  simp only [PowerSeries.derivativeFun_mul,smul_eq_mul,hz,factorField]
  unfold tensorField tensor
  -- First expand the three mode sums, then exchange the term and
  -- mode-index sums. The remaining identities are scalar ring laws.
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [modeIdx,modeCoord,replaceMode]
  simp only [Fin.reduceFinMk,Fin.val_zero,Fin.val_one]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  conv_rhs =>
    congr
    · rw [Finset.sum_comm]
    · congr <;> rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  congr 1 <;> {
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    ring
  }

theorem transport_tuple (d : Data) (f : Rat →+* K)
    (x : Base K) (cert : ∀ e, check (transportError d e)=true)
    (hx : ∀ i, (x i).derivativeFun=baseField d f x i)
    (hu : constantCoeff (denominator d f x)≠0)
    (a : Slot → K)
    (ha : ∀ e : Equation,
      (∑ s : Fin 16, a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2)) =
      coeff 0 (scaledTensor d f x e)) :
    ∃ z : Factors K, (∀ s, coeff 0 (z s)=a s) ∧
      tensor z=scaledTensor d f x := by
  obtain ⟨z,hz0,hz⟩ := CausalODE.solves
    (factorField d f x) (factor_causal d f x) a
  refine ⟨z,hz0,?_⟩
  apply TransportODE.initial_value_unique
    (tensorField d f x) (tensor_causal d f x)
    (fun e => coeff 0 (scaledTensor d f x e))
  · intro e
    rw [tensor_initial z a hz0,ha]
  · intro e; rfl
  · exact factor_tensor_derivative d f x z hz
  · exact tensor_flow d f x cert hx hu

end Brent.Paper2.Archive.TransportFactors
