import Brent.Paper2.Archive.QRingResidualTransport

/-! Restore the actual rational target after transport of the
polynomially scaled target. A single common unit rescaling on the
first factor restores the original tensor exactly. -/
namespace Brent.Paper2.Archive.QRingTransportRestore
open SparseRat TransportCheck QRingTransportFlow QRingTransportFactors PowerSeries
open Brent.Paper2.Ambient QSeriesRational
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra Rat K]

noncomputable def target (d : Data) (f : Rat →+* K) (x : Base K)
    (e : Equation) : Series K :=
  value f x (d.tensorNum e)*unitInv (value f x (d.tensorDen e))

noncomputable def restore (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) : Factors K :=
  fun s => if s.2.1=0 then unitInv (value f x d.scale)*z s else z s

theorem tensor_restore (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (e : Equation) :
    tensor (restore d f x z) e=unitInv (value f x d.scale)*tensor z e := by
  unfold tensor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [restore]
  ring

theorem target_binding (d : Data) (f : Rat →+* K) (x : Base K)
    (cert : ∀ e, check (tensorError d e)=true)
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (hd : ∀ e, IsUnit (constantCoeff (value f x (d.tensorDen e))))
    (e : Equation) :
    unitInv (value f x d.scale)*scaledTensor d f x e=target d f x e := by
  let S := value f x d.scale
  let D := value f x (d.tensorDen e)
  let N := value f x (d.tensorNum e)
  let T := scaledTensor d f x e
  have h := congrArg (evaluation f x) (tensor_identity d e (cert e))
  simp only [map_mul] at h
  have hb : S*N=D*T := h
  change unitInv S*T=N*unitInv D
  calc
    _ = (unitInv S*T)*(D*unitInv D) := by rw [mul_unitInv _ (hd e),mul_one]
    _ = unitInv S*(D*T)*unitInv D := by ring
    _ = unitInv S*(S*N)*unitInv D := by rw [← hb]
    _ = (unitInv S*S)*N*unitInv D := by ring
    _ = _ := by rw [unitInv_mul _ hs,one_mul]

theorem restores_solutions (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (hz : tensor z=scaledTensor d f x)
    (cert : ∀ e, check (tensorError d e)=true)
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (hd : ∀ e, IsUnit (constantCoeff (value f x (d.tensorDen e)))) :
    tensor (restore d f x z)=target d f x := by
  funext e
  rw [tensor_restore,hz,target_binding d f x cert hs hd]


/-- Multiplication of every generator by a single unit preserves
the ideal over an arbitrary commutative ring. -/
theorem unit_scale_ideal {R I : Type*} [CommRing R]
    (s : R) (hs : IsUnit s) (r : I → R) :
    Closure.equationsIdeal (fun i => s*r i)=Closure.equationsIdeal r := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mul_mem_left _ _ (Closure.mem_equationsIdeal r i)
  · obtain ⟨u,rfl⟩ := hs
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h := Ideal.mul_mem_left (Closure.equationsIdeal (fun j => (u : R)*r j))
      (↑u⁻¹ : R) (Closure.mem_equationsIdeal (fun j => (u : R)*r j) i)
    simpa [← mul_assoc] using h

theorem restored_residual_ideal (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (cert : ∀ e,check (tensorError d e)=true)
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (hd : ∀ e,IsUnit (constantCoeff (value f x (d.tensorDen e)))) :
    Closure.equationsIdeal (fun e => tensor (restore d f x z) e-target d f x e)=
      Closure.equationsIdeal (QRingResidualTransport.residual d f x z) := by
  have h : (fun e => tensor (restore d f x z) e-target d f x e)=
      fun e => unitInv (value f x d.scale)*QRingResidualTransport.residual d f x z e := by
    funext e
    rw [tensor_restore,← target_binding d f x cert hs hd]
    unfold QRingResidualTransport.residual
    ring
  rw [h]
  have hu : IsUnit (unitInv (value f x d.scale)) :=
    ⟨⟨unitInv (value f x d.scale),value f x d.scale,
      unitInv_mul _ hs,mul_unitInv _ hs⟩,rfl⟩
  exact unit_scale_ideal _ hu _

theorem restored_initial (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Factors K) (a : Slot → K)
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (ha : ∀ s,coeff 0 (z s)=
      if s.2.1=0 then constantCoeff (value f x d.scale)*a s else a s) :
    ∀ s,coeff 0 (restore d f x z s)=a s := by
  intro s
  have hi : constantCoeff (unitInv (value f x d.scale))*
      constantCoeff (value f x d.scale)=1 := by
    rw [← map_mul,unitInv_mul _ hs,map_one]
  by_cases h : s.2.1=0
  · rw [restore,if_pos h,coeff_zero_eq_constantCoeff_apply,map_mul,
      ← coeff_zero_eq_constantCoeff_apply (z s),ha,if_pos h,← mul_assoc,hi,one_mul]
  · rw [restore,if_neg h,ha,if_neg h]

end Brent.Paper2.Archive.QRingTransportRestore
