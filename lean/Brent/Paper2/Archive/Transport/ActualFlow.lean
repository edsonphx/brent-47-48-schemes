import Brent.Paper2.Archive.Transport.TensorCertified
import Brent.Paper2.Archive.TransportRestore

/-! The sixth-line transport of arbitrary ordered factor tuples at the
actual marked tensor. All polynomial hypotheses are discharged by
the concrete Lean certificate. The input tuple is the variable
point in the fixed-target fiber, not a fabricated smooth family. -/
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck TransportFlow TransportFactors TransportRestore PowerSeries
open scoped BigOperators

abbrev MarkedBase := Fin 6 → Rat
def markBase : MarkedBase := fun _ => 1
noncomputable def markedTarget (e : Equation) : Rat :=
  mark (actual.tensorNum e) / mark (actual.tensorDen e)

theorem scaled_at_mark (e : Equation) : mark (actual.scaled e)=markedTarget e := by
  have h := congrArg (MvPolynomial.eval markBase) (tensorBinding e)
  change MvPolynomial.eval (fun _ : Fin 6 => (1 : Rat))
      (denote actual.scale*denote (actual.tensorNum e)) = _ at h
  simp only [map_mul,markBase,eval_mark,scale_mark,one_mul] at h
  apply (eq_div_iff (tensor_den_mark e)).mpr
  rw [mul_comm]
  exact h.symm

theorem value_at_mark (x : Base Rat)
    (hx : ∀ i, coeff 0 (x i)=markBase i) (p : Poly) :
    constantCoeff (value (RingHom.id Rat) x p)=mark p := by
  have he : (fun i => constantCoeff (x i))=markBase := by
    funext i
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply] using hx i
  unfold value
  rw [constant_eval,he]
  change MvPolynomial.eval markBase (denote p)=mark p
  exact eval_mark p

theorem marked_transport (a : Slot → Rat)
    (ha : ∀ e : Equation,
      (∑ s : Fin 16, a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2))=markedTarget e) :
    ∃ x : Base Rat, ∃ z : Factors Rat,
      (∀ i, coeff 0 (x i)=markBase i) ∧
      (∀ i, (x i).derivativeFun=baseField actual (RingHom.id Rat) x i) ∧
      (∀ s, coeff 0 (z s)=a s) ∧
      tensor z=target actual (RingHom.id Rat) x := by
  let f := RingHom.id Rat
  obtain ⟨x,hx0,hx⟩ := base_flow actual f markBase
  have hD : constantCoeff (denominator actual f x)≠0 := by
    change constantCoeff (value f x actual.commonDen)≠0
    rw [value_at_mark x hx0,commonDen_mark]
    norm_num
  have hs : constantCoeff (value f x actual.scale)=1 := by
    rw [value_at_mark x hx0,scale_mark]
  have hden : ∀ e, constantCoeff (value f x (actual.tensorDen e))≠0 := by
    intro e
    rw [value_at_mark x hx0]
    exact tensor_den_mark e
  have ha' : ∀ e : Equation,
      (∑ s : Fin 16, a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2)) =
      coeff 0 (scaledTensor actual f x e) := by
    intro e
    rw [ha e,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change markedTarget e=constantCoeff (value f x (actual.scaled e))
    rw [value_at_mark x hx0,scaled_at_mark]
  obtain ⟨z,hz0,hz⟩ := transport_tuple actual f x transportChecks hx hD a ha'
  refine ⟨x,restore actual f x z,hx0,hx,?_,?_⟩
  · exact restore_initial actual f x z a hz0 hs
  · apply restores_solutions actual f x z hz tensorChecks _ hden
    rw [hs]
    exact one_ne_zero

end Brent.Paper2.Archive.ActualTransport
