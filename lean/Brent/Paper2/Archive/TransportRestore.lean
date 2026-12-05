import Brent.Paper2.Archive.TransportFactors

/-! Restore the actual rational target after transport of the
polynomially scaled target. A single common unit rescaling on the
first factor restores the original tensor exactly. -/
namespace Brent.Paper2.Archive.TransportRestore
open SparseRat TransportCheck TransportFlow TransportFactors PowerSeries
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]

noncomputable def target (d : Data) (f : Rat →+* K) (x : Base K)
    (e : Equation) : Series K :=
  value f x (d.tensorNum e)*(value f x (d.tensorDen e))⁻¹

noncomputable def restore (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) : Factors K :=
  fun s => if s.2.1=0 then (value f x d.scale)⁻¹*z s else z s

theorem tensor_restore (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (e : Equation) :
    tensor (restore d f x z) e=(value f x d.scale)⁻¹*tensor z e := by
  unfold tensor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [restore]
  ring

theorem target_binding (d : Data) (f : Rat →+* K) (x : Base K)
    (cert : ∀ e, check (tensorError d e)=true)
    (hs : constantCoeff (value f x d.scale)≠0)
    (hd : ∀ e, constantCoeff (value f x (d.tensorDen e))≠0)
    (e : Equation) :
    (value f x d.scale)⁻¹*scaledTensor d f x e=target d f x e := by
  let S := value f x d.scale
  let D := value f x (d.tensorDen e)
  let N := value f x (d.tensorNum e)
  let T := scaledTensor d f x e
  have h := congrArg (evaluation f x) (tensor_identity d e (cert e))
  simp only [map_mul] at h
  have hb : S*N=D*T := h
  change S⁻¹*T=N*D⁻¹
  calc
    _ = (S⁻¹*T)*(D*D⁻¹) := by rw [PowerSeries.mul_inv_cancel _ (hd e),mul_one]
    _ = S⁻¹*(D*T)*D⁻¹ := by ring
    _ = S⁻¹*(S*N)*D⁻¹ := by rw [← hb]
    _ = (S⁻¹*S)*N*D⁻¹ := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ hs,one_mul]

theorem restores_solutions (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (hz : tensor z=scaledTensor d f x)
    (cert : ∀ e, check (tensorError d e)=true)
    (hs : constantCoeff (value f x d.scale)≠0)
    (hd : ∀ e, constantCoeff (value f x (d.tensorDen e))≠0) :
    tensor (restore d f x z)=target d f x := by
  funext e
  rw [tensor_restore,hz,target_binding d f x cert hs hd]

theorem restore_initial (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (a : Slot → K) (hz : ∀ s, coeff 0 (z s)=a s)
    (hs : constantCoeff (value f x d.scale)=1) :
    ∀ s, coeff 0 (restore d f x z s)=a s := by
  have hS : constantCoeff (value f x d.scale)≠0 := by rw [hs]; exact one_ne_zero
  have hi : constantCoeff ((value f x d.scale)⁻¹)=1 := by
    have h := congrArg constantCoeff (PowerSeries.inv_mul_cancel (value f x d.scale) hS)
    rw [map_mul,hs,mul_one,map_one] at h
    exact h
  intro s
  by_cases h : s.2.1=0
  · rw [restore,if_pos h,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hi,one_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,hz]
  · simp [restore,h,hz]

end Brent.Paper2.Archive.TransportRestore
