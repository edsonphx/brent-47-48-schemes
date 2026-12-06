import Brent.Formal.FiniteLocalizationComparison
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Ideal.Operations

/-! Cofinal finite quotient systems give actual isomorphisms of adic
completions. The two-sided bounds I^(2n) <= K_n <= I^n are exactly
the bounds for the rectangular (p^n, X^n) filtration. The proof uses
the inverse-limit universal property, not an abstract dimension count. -/
namespace Brent.Formal

structure CofinalFiltration {R : Type*} [CommRing R] (I : Ideal R) where
  level : Nat → Ideal R
  decreasing : Antitone level
  lower : ∀ n, I^(n+n) ≤ level n
  upper : ∀ n, level n ≤ I^n

namespace CofinalFiltration

noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
variable {I : Ideal R} {J : Ideal S}

/-- The ordinary power filtration is a special case. -/
def powers (I : Ideal R) : CofinalFiltration I where
  level n := I^n
  decreasing := fun _ _ h => Ideal.pow_le_pow_right h
  lower n := Ideal.pow_le_pow_right (by omega)
  upper _ := le_rfl

/-- The rectangular filtration of a sum of two ideals. -/
def rectangular (U V : Ideal R) : CofinalFiltration (U ⊔ V) where
  level n := U^n ⊔ V^n
  decreasing := fun _ _ h => sup_le_sup
    (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower _ := Ideal.sup_pow_add_le_pow_sup_pow
  upper n := sup_le (Ideal.pow_right_mono le_sup_left n)
    (Ideal.pow_right_mono le_sup_right n)

theorem eval_transition (I : Ideal R) {m n : Nat} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk,AdicCompletion.evalₐ_mk]
  change Ideal.Quotient.mk (I^m) (a.val n) =
    Ideal.Quotient.mk (I^m) (a.val m)
  exact AdicCompletion.Ideal.mk_eq_mk I h a

def proj (F : CofinalFiltration I) (n : Nat) :
    AdicCompletion I R →+* (R ⧸ F.level n) :=
  (Ideal.Quotient.factor (F.lower n)).comp (AdicCompletion.evalₐ I (n+n)).toRingHom

theorem proj_mk (F : CofinalFiltration I) (n : Nat) (a : AdicCompletion.AdicCauchySequence I R) :
    F.proj n (AdicCompletion.mk I R a) =
      Ideal.Quotient.mk (F.level n) (a.val (n+n)) := by
  change Ideal.Quotient.factor (F.lower n)
    (AdicCompletion.evalₐ I (n+n) (AdicCompletion.mk I R a)) = _
  rw [AdicCompletion.evalₐ_mk,Ideal.Quotient.factor_mk]

theorem proj_compatible (F : CofinalFiltration I) {m n : Nat} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factor (F.decreasing h) (F.proj n x) = F.proj m x := by
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [proj_mk,proj_mk,Ideal.Quotient.factor_mk]
  have he := AdicCompletion.Ideal.mk_eq_mk I (Nat.add_le_add h h) a
  exact congrArg (Ideal.Quotient.factor (F.lower m)) he

theorem proj_to_eval (F : CofinalFiltration I) (n : Nat) (x : AdicCompletion I R) :
    Ideal.Quotient.factor (F.upper n) (F.proj n x) = AdicCompletion.evalₐ I n x := by
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [proj_mk,Ideal.Quotient.factor_mk,AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I (by omega : n ≤ n+n) a

theorem proj_separates (F : CofinalFiltration I) {x y : AdicCompletion I R}
    (h : ∀ n, F.proj n x = F.proj n y) : x = y := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [← F.proj_to_eval n x,← F.proj_to_eval n y,h n]

variable (F : CofinalFiltration I) (G : CofinalFiltration J)
variable (e : ∀ n : Nat, (R ⧸ F.level n) ≃+* (S ⧸ G.level n))

/-- Compatibility is required on actual transition maps. -/
def Compatible : Prop :=
  ∀ {m n : Nat} (h : m ≤ n) (z : R ⧸ F.level n),
    Ideal.Quotient.factor (G.decreasing h) (e n z) =
      e m (Ideal.Quotient.factor (F.decreasing h) z)

theorem compatible_symm (he : Compatible F G e) :
    Compatible G F (fun n => (e n).symm) := by
  intro m n h z
  apply (e m).injective
  have hh := he h ((e n).symm z)
  rw [RingEquiv.apply_symm_apply] at hh
  rw [RingEquiv.apply_symm_apply]
  exact hh.symm

/-- Compatible levelwise ring equivalences compose. -/
theorem Compatible.trans
    {T : Type*} [CommRing T] {K : Ideal T}
    (F : CofinalFiltration I) (G : CofinalFiltration J)
    (H : CofinalFiltration K)
    (e : ∀ n : Nat, (R ⧸ F.level n) ≃+* (S ⧸ G.level n))
    (g : ∀ n : Nat, (S ⧸ G.level n) ≃+* (T ⧸ H.level n))
    (he : Compatible F G e) (hg : Compatible G H g) :
    Compatible F H (fun n => (e n).trans (g n)) := by
  intro m n h z
  change Ideal.Quotient.factor (H.decreasing h) (g n (e n z)) =
    g m (e m (Ideal.Quotient.factor (F.decreasing h) z))
  rw [hg h, he h]

def transferLevel (n : Nat) : AdicCompletion I R →+* (S ⧸ J^n) :=
  (Ideal.Quotient.factor (G.upper n)).comp ((e n).toRingHom.comp (F.proj n))

theorem transferLevel_compatible (he : Compatible F G e) {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp (transferLevel F G e n) =
      transferLevel F G e m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
    (Ideal.Quotient.factor (G.upper n) (e n (F.proj n x))) =
      Ideal.Quotient.factor (G.upper m) (e m (F.proj m x))
  rw [Ideal.Quotient.factor_comp_apply,
    ← Ideal.Quotient.factor_comp_apply (G.decreasing h) (G.upper m),
    he h, F.proj_compatible h]

def transfer (he : Compatible F G e) : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (transferLevel F G e) (transferLevel_compatible F G e he)

theorem transfer_spec (he : Compatible F G e) (n : Nat) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (transfer F G e he x) = transferLevel F G e n x :=
  AdicCompletion.evalₐ_liftRingHom J (transferLevel F G e)
    (transferLevel_compatible F G e he) n x

theorem transfer_proj (he : Compatible F G e) (n : Nat) (x : AdicCompletion I R) :
    G.proj n (transfer F G e he x) = e n (F.proj n x) := by
  change Ideal.Quotient.factor (G.lower n)
    (AdicCompletion.evalₐ J (n+n) (transfer F G e he x)) = _
  rw [transfer_spec]
  change Ideal.Quotient.factor (G.lower n)
    (Ideal.Quotient.factor (G.upper (n+n)) (e (n+n) (F.proj (n+n) x))) = _
  rw [Ideal.Quotient.factor_comp_apply]
  have h : n ≤ n+n := by omega
  change Ideal.Quotient.factor (G.decreasing h) (e (n+n) (F.proj (n+n) x)) = _
  rw [he h, F.proj_compatible h]

theorem transfer_inverse (he : Compatible F G e) (x : AdicCompletion I R) :
    transfer G F (fun n => (e n).symm) (compatible_symm F G e he)
      (transfer F G e he x) = x := by
  apply F.proj_separates
  intro n
  rw [transfer_proj,transfer_proj,RingEquiv.symm_apply_apply]

/-- Compatible isomorphisms at all cofinal finite levels give an
isomorphism of the actual completions, in both directions. -/
def completionEquiv (he : Compatible F G e) :
    AdicCompletion I R ≃+* AdicCompletion J S :=
  { transfer F G e he with
    invFun := transfer G F (fun n => (e n).symm) (compatible_symm F G e he)
    left_inv := transfer_inverse F G e he
    right_inv := by
      intro x
      change transfer F G e he
        (transfer G F (fun n => (e n).symm) (compatible_symm F G e he) x) = x
      apply G.proj_separates
      intro n
      rw [transfer_proj,transfer_proj,RingEquiv.apply_symm_apply] }

/-- Quotient equivalence induced by an ideal-preserving ring equivalence. -/
def quotientEquivOfRingEquiv (a : R ≃+* S) (U : Ideal R) (V : Ideal S)
    (h : V = U.map a.toRingHom) : (R ⧸ U) ≃+* (S ⧸ V) :=
  Ideal.quotientEquiv U V a h

@[simp] theorem quotientEquivOfRingEquiv_mk
    (a : R ≃+* S) (U : Ideal R) (V : Ideal S)
    (h : V = U.map a.toRingHom) (r : R) :
    quotientEquivOfRingEquiv a U V h (Ideal.Quotient.mk U r) =
      Ideal.Quotient.mk V (a r) :=
  Ideal.quotientEquiv_mk U V a h r

def powerEquivOfRingEquiv (a : R ≃+* S) (U : Ideal R) (V : Ideal S)
    (h : U.map a.toRingHom = V) (n : Nat) :
    (R ⧸ U^n) ≃+* (S ⧸ V^n) :=
  quotientEquivOfRingEquiv a (U^n) (V^n) (by rw [Ideal.map_pow, h])

theorem powerEquivOfRingEquiv_compatible (a : R ≃+* S)
    (U : Ideal R) (V : Ideal S) (h : U.map a.toRingHom = V) :
    Compatible (powers U) (powers V) (powerEquivOfRingEquiv a U V h) := by
  intro m n hmn z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- Transport actual adic completions along an ideal-preserving ring isomorphism. -/
def completionEquivOfRingEquiv (a : R ≃+* S)
    (U : Ideal R) (V : Ideal S) (h : U.map a.toRingHom = V) :
    AdicCompletion U R ≃+* AdicCompletion V S :=
  completionEquiv (powers U) (powers V) (powerEquivOfRingEquiv a U V h)
    (powerEquivOfRingEquiv_compatible a U V h)

end
end CofinalFiltration
end Brent.Formal
