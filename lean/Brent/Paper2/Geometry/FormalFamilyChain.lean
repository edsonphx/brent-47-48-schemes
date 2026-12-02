import Brent.Paper2.Geometry.CoordinatePrimeChain

/-! Formal inverse coordinates give an actual strict chain in the
uncompleted ring, while retaining the original prime kernel.
No dimension-preservation theorem for completion is used. -/
namespace Brent.Paper2.Geometry.FormalFamilyChain
open Brent.Formal MvPowerSeries CoordinatePrimeChain

variable {A k : Type} [CommRing A] [Field k] (n : Nat)

theorem exists_chain (f : A →+* MvPowerSeries (Fin n) k)
    (z : Fin n → A) (h0 : ∀ i, constantCoeff (f (z i))=0)
    (hJ : IsUnit (linPart (fun i => f (z i)))) :
    ∃ c : LTSeries (PrimeSpectrum A), c.length=n ∧
      c.head.asIdeal=RingHom.ker f := by
  let b : Fin n → MvPowerSeries (Fin n) k := fun i => f (z i)
  let q : MvPowerSeries (Fin n) k →ₐ[k] MvPowerSeries (Fin n) k :=
    substAlgHom (hasSubst_of_constantCoeff_zero h0)
  have hq : Function.Bijective q := by
    have heq : (q : MvPowerSeries (Fin n) k → MvPowerSeries (Fin n) k) =
        subst b := by
      funext s
      exact substAlgHom_apply _ s
    rw [heq]
    exact subst_bijective h0 hJ
  let e : MvPowerSeries (Fin n) k ≃+* MvPowerSeries (Fin n) k :=
    RingEquiv.ofBijective q.toRingHom hq
  let g : A →+* MvPowerSeries (Fin n) k := e.symm.toRingHom.comp f
  have hg : ∀ i, g (z i)=X i := by
    intro i
    apply e.injective
    change e (e.symm (f (z i)))=q (X i)
    rw [e.apply_symm_apply,substAlgHom_X]
  have hk : RingHom.ker g=RingHom.ker f := by
    ext x
    change e.symm (f x)=0 ↔ f x=0
    simpa only [map_zero] using
      (e.symm.injective.eq_iff (a := f x) (b := 0))
  exact ⟨chain n g z hg,chain_length n g z hg,(chain_head n g z hg).trans hk⟩

end Brent.Paper2.Geometry.FormalFamilyChain
