import Brent.Paper2.Archive.QRingTransportRestore

/-! A full off-shell tuple transport over any Q-algebra. This is
the actual certified six-base tensor, with its original scaling
polynomial and the original 198 coefficients. -/
namespace Brent.Paper2.Archive.ActualOffshellTransport
open SparseRat TransportCheck QRingTransportFlow QRingTransportFactors QRingTransportRestore
open Brent.Paper2.Ambient QSeriesRational PowerSeries
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra Rat K]
abbrev d := ActualTransport.actual

noncomputable def initialScaled (f : Rat →+* K) (x : Base K) (a : Slot → K) : Slot → K :=
  fun s => if s.2.1=0 then constantCoeff (value f x d.scale)*a s else a s

theorem initial_aggregate (f : Rat →+* K) (x : Base K) (a : Slot → K) (e : Equation) :
    (∑ s : Fin 16,initialScaled f x a (s,0,e.1)*
      initialScaled f x a (s,1,e.2.1)*initialScaled f x a (s,2,e.2.2))=
      constantCoeff (value f x d.scale)*
      ∑ s : Fin 16,a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [initialScaled]
  ring

theorem initial_target (f : Rat →+* K) (x : Base K)
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (hd : ∀ e,IsUnit (constantCoeff (value f x (d.tensorDen e)))) (e : Equation) :
    constantCoeff (scaledTensor d f x e)=
      constantCoeff (value f x d.scale)*constantCoeff (target d f x e) := by
  have h := target_binding d f x ActualTransport.tensorChecks hs hd e
  have h' := congrArg (fun w => value f x d.scale*w) h
  dsimp only at h'
  rw [← mul_assoc,mul_unitInv _ hs,one_mul] at h'
  exact (congrArg constantCoeff h').trans (map_mul _ _ _)

theorem offshell_flow (f : Rat →+* K) (x : Base K)
    (hx : ∀ i,(x i).derivativeFun=baseField d f x i)
    (hu : IsUnit (constantCoeff (denominator d f x)))
    (hs : IsUnit (constantCoeff (value f x d.scale)))
    (hd : ∀ e,IsUnit (constantCoeff (value f x (d.tensorDen e))))
    (a : Slot → K) :
    ∃ z : Factors K,
      (∀ s,coeff 0 (z s)=a s) ∧
      Closure.equationsIdeal (fun e => tensor z e-target d f x e)=
        Closure.equationsIdeal (fun e => C ((∑ s : Fin 16,
          a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2))-
          constantCoeff (target d f x e))) := by
  obtain ⟨z,hz0,hz⟩ := QSeriesODE.solves (factorField d f x)
    (factor_causal d f x) (initialScaled f x a)
  refine ⟨restore d f x z,restored_initial d f x z a hs hz0,?_⟩
  rw [restored_residual_ideal d f x z ActualTransport.tensorChecks hs hd,
    QRingResidualTransport.actual_residual_ideal f x hx hu z hz _ hz0]
  have he : (fun e => C ((∑ s : Fin 16,initialScaled f x a (s,0,e.1)*
      initialScaled f x a (s,1,e.2.1)*initialScaled f x a (s,2,e.2.2))-
        coeff 0 (scaledTensor d f x e))) =
      fun e => C (constantCoeff (value f x d.scale)) *
        C ((∑ s : Fin 16,a (s,0,e.1)*a (s,1,e.2.1)*a (s,2,e.2.2))-
          constantCoeff (target d f x e)) := by
    funext e
    rw [initial_aggregate,coeff_zero_eq_constantCoeff_apply,initial_target f x hs hd,
      ← mul_sub,map_mul]
  rw [he]
  exact unit_scale_ideal _ (hs.map C) _

theorem start_units (f : Rat →+* K) (x : Base K) (a : Fin 6 → K)
    (hx : ∀ i,coeff 0 (x i)=a i) (p : Poly)
    (hp : IsUnit (MvPolynomial.eval₂Hom f a (denote p))) :
    IsUnit (constantCoeff (value f x p)) := by
  have he : (fun i => constantCoeff (x i))=a := by
    funext i
    exact (coeff_zero_eq_constantCoeff_apply (x i)).symm.trans (hx i)
  change IsUnit (constantCoeff (evaluation f x (denote p)))
  rw [constant_eval,he]
  exact hp

theorem base_and_tuple (f : Rat →+* K) (a : Fin 6 → K)
    (hD : IsUnit (MvPolynomial.eval₂Hom f a (denote d.commonDen)))
    (hS : IsUnit (MvPolynomial.eval₂Hom f a (denote d.scale)))
    (hT : ∀ e,IsUnit (MvPolynomial.eval₂Hom f a (denote (d.tensorDen e))))
    (w : Slot → K) :
    ∃ x : Base K, ∃ z : Factors K,
      (∀ i,coeff 0 (x i)=a i) ∧
      (∀ i,(x i).derivativeFun=baseField d f x i) ∧
      (∀ s,coeff 0 (z s)=w s) ∧
      Closure.equationsIdeal (fun e => tensor z e-target d f x e)=
        Closure.equationsIdeal (fun e => C ((∑ s : Fin 16,
          w (s,0,e.1)*w (s,1,e.2.1)*w (s,2,e.2.2))-
          constantCoeff (target d f x e))) := by
  obtain ⟨x,hx0,hx⟩ := base_flow d f a
  obtain ⟨z,hz,hI⟩ := offshell_flow f x hx
    (start_units f x a hx0 _ hD) (start_units f x a hx0 _ hS)
    (fun e => start_units f x a hx0 _ (hT e)) w
  exact ⟨x,z,hx0,hx,hz,hI⟩

end Brent.Paper2.Archive.ActualOffshellTransport
