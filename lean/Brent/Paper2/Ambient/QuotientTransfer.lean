import Brent.Paper2.Closure
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Scheme-theoretic ambient elimination. After killing the normal
ideal the residual ideal is exactly the core residual ideal.
The resulting quotient equivalence preserves nilpotents. -/
namespace Brent.Paper2.Ambient.QuotientTransfer

variable {R S : Type*} [CommRing R] [CommRing S]
  {ι κ : Type*} [Fintype κ]

theorem ker_quotient_comp (q : R →+* S) (I : Ideal S) :
    RingHom.ker ((Ideal.Quotient.mk I).comp q)=Ideal.comap q I := by
  ext x
  change Ideal.Quotient.mk I (q x)=0 ↔ q x∈I
  exact Ideal.Quotient.eq_zero_iff_mem

theorem comap_eq_of_residuals
    (q : R →+* S) (J : Ideal R) (I : Ideal S)
    (hq : Function.Surjective q) (hker : RingHom.ker q ≤ J)
    (hmap : J.map q=I) : Ideal.comap q I=J := by
  rw [← hmap]
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hx
    have hz : x-y∈RingHom.ker q := by
      change q (x-y)=0
      rw [map_sub,hyx,sub_self]
    have hh := J.add_mem (hker hz) hy
    simpa only [sub_add_cancel] using hh
  · exact Ideal.le_comap_map

noncomputable def quotientEquiv
    (q : R →+* S) (J : Ideal R) (I : Ideal S)
    (hq : Function.Surjective q) (hker : RingHom.ker q ≤ J)
    (hmap : J.map q=I) : (R ⧸ J) ≃+* (S ⧸ I) := by
  let f := (Ideal.Quotient.mk I).comp q
  have hk : RingHom.ker f=J := by
    rw [ker_quotient_comp,comap_eq_of_residuals q J I hq hker hmap]
  exact (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (f:=f) (Ideal.Quotient.mk_surjective.comp hq))

end Brent.Paper2.Ambient.QuotientTransfer
