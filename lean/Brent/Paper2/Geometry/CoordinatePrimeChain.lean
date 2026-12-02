import Brent.Paper2.Geometry.FullRankFamily

/-! A formal family into a power-series ring need not be a surjective
map from the uncompleted local ring. It nevertheless pulls back a
strict chain if each coordinate variable has a preimage. The witnesses
are the individual coordinates, not arbitrary power series. -/
namespace Brent.Paper2.Geometry.CoordinatePrimeChain
open Brent.Formal MvPowerSeries

variable {A k : Type} [CommRing A] [Field k] (n : Nat)
abbrev S := MvPowerSeries (Fin n) k

noncomputable def chain (f : A →+* S n (k:=k))
    (z : Fin n → A) (hz : ∀ i, f (z i)=X i) :
    LTSeries (PrimeSpectrum A) :=
  LTSeries.mk n
    (fun i => PrimeSpectrum.comap f
      ⟨varIdeal {s : Fin n | s.val < i.val},inferInstance⟩)
    (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      change Ideal.comap f (varIdeal {s : Fin n | s.val < i.castSucc.val}) <
        Ideal.comap f (varIdeal {s : Fin n | s.val < i.succ.val})
      apply lt_of_le_of_ne
      · apply Ideal.comap_mono
        exact Ideal.span_mono (Set.image_mono (by intro s hs; simp only [Set.mem_setOf_eq,Fin.val_castSucc,Fin.val_succ] at hs ⊢; omega))
      · intro he
        have hm : z i∈Ideal.comap f (varIdeal {s : Fin n | s.val < i.succ.val}) := by
          change f (z i)∈varIdeal _
          rw [hz]
          exact Ideal.subset_span ⟨i,by simp,rfl⟩
        have hn : z i∈Ideal.comap f (varIdeal {s : Fin n | s.val < i.castSucc.val}) := by
          rw [he]
          exact hm
        change f (z i)∈varIdeal _ at hn
        rw [hz] at hn
        exact X_not_mem_varIdeal (k:=k) (T:={s : Fin n | s.val < i.castSucc.val})
          (t:=i) (by simp) hn)

theorem chain_length (f : A →+* S n (k:=k)) (z : Fin n → A)
    (hz : ∀ i, f (z i)=X i) : (chain n f z hz).length=n := rfl

theorem chain_head (f : A →+* S n (k:=k)) (z : Fin n → A)
    (hz : ∀ i, f (z i)=X i) :
    (chain n f z hz).head.asIdeal=RingHom.ker f := by
  change Ideal.comap f (varIdeal {s : Fin n | s.val < 0})=RingHom.ker f
  have h : (varIdeal {s : Fin n | s.val < 0} : Ideal (S n (k:=k)))=⊥ := by
    rw [varIdeal,Ideal.span_eq_bot]
    rintro _ ⟨i,hi,rfl⟩
    exact (Nat.not_lt_zero _ hi).elim
  rw [h]
  rfl

end Brent.Paper2.Geometry.CoordinatePrimeChain
