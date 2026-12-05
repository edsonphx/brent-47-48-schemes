import Brent.Formal.MixedAdicCompleteness
import Brent.Formal.PrimePowerCoefficientComparison

/-! The mixed maximal-adic completion of a formal series ring over the
local integers is the p-adic formal series ring. This compares actual
rectangular quotient maps at every order and then invokes the cofinal
completion equivalence. -/
namespace Brent.Formal.MixedAdicCoefficientComparison
open MvPowerSeries IsLocalRing
open Brent.Formal.MixedAdicCompleteness
open Brent.Formal.PrimePowerCoefficientComparison

noncomputable section
variable {σ A B D : Type*} [Fintype σ] [CommRing A] [CommRing B] [CommRing D]

theorem map_surjective (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (MvPowerSeries.map (σ:=σ) f) := by
  intro s
  choose a ha using fun d : σ →₀ ℕ => hf (coeff d s)
  refine ⟨(fun d => a d : MvPowerSeries σ A),?_⟩
  ext d
  rw [coeff_map]
  exact ha d

theorem map_kernel (f : A →+* B) (c : A)
    (hc : RingHom.ker f = Ideal.span {c}) :
    RingHom.ker (MvPowerSeries.map (σ:=σ) f) = coefficientIdeal c := by
  classical
  apply le_antisymm
  · intro s hs
    have h (d : σ →₀ ℕ) : c ∣ coeff d s := by
      have hm : f (coeff d s) = 0 := by
        have hz : MvPowerSeries.map f s = 0 := hs
        rw [← coeff_map,hz,map_zero]
      have hk := RingHom.mem_ker.mpr hm
      rw [hc,Ideal.mem_span_singleton] at hk
      exact hk
    choose a ha using h
    let q : MvPowerSeries σ A := fun d => a d
    have he : s = C c * q := by
      apply MvPowerSeries.ext
      intro d
      rw [coeff_C_mul]
      exact ha d
    rw [he,coefficientIdeal]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [coefficientIdeal,Ideal.span_singleton_le_iff_mem]
    change MvPowerSeries.map f (C c : MvPowerSeries σ A) = 0
    have h : c ∈ RingHom.ker f := hc.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    rw [MvPowerSeries.map_C,RingHom.mem_ker.mp h,map_zero]

theorem map_variables (f : A →+* B) :
    (mX σ A).map (MvPowerSeries.map f) = mX σ B := by
  rw [mX,mX,Ideal.map_span,← Set.range_comp]
  have h : MvPowerSeries.map f ∘ (X : σ → MvPowerSeries σ A) = X := by
    funext i
    exact MvPowerSeries.map_X f i
  rw [h]

abbrev FiniteSeries (B : Type*) [CommRing B] (n : Nat) :=
  MvPowerSeries σ B ⧸ mX σ B^n

def reduce (f : A →+* B) (n : Nat) :
    MvPowerSeries σ A →+* FiniteSeries (σ:=σ) B n :=
  (Ideal.Quotient.mk _).comp (MvPowerSeries.map f)

theorem reduce_kernel (f : A →+* B) (hf : Function.Surjective f)
    (c : A) (n : Nat) (hc : RingHom.ker f = Ideal.span {c^n}) :
    RingHom.ker (reduce (σ:=σ) f n) = rectangle c n := by
  rw [reduce,← RingHom.comap_ker,Ideal.mk_ker,
    ← map_variables f,← Ideal.map_pow,
    Ideal.comap_map_of_surjective' _ (map_surjective f hf),
    map_kernel f (c^n) hc,rectangle,coefficientIdeal_pow,sup_comm]
  rfl

theorem reduce_surjective (f : A →+* B) (hf : Function.Surjective f) (n : Nat) :
    Function.Surjective (reduce (σ:=σ) f n) :=
  Ideal.Quotient.mk_surjective.comp (map_surjective f hf)

def finiteEquiv (f : A →+* B) (hf : Function.Surjective f)
    (c : A) (n : Nat) (hc : RingHom.ker f = Ideal.span {c^n}) :
    (MvPowerSeries σ A ⧸ rectangle c n) ≃+* FiniteSeries (σ:=σ) B n :=
  (Ideal.quotEquivOfEq (reduce_kernel f hf c n hc).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=reduce f n) (reduce_surjective f hf n))

@[simp] theorem finiteEquiv_mk (f : A →+* B) (hf : Function.Surjective f)
    (c : A) (n : Nat) (hc : RingHom.ker f = Ideal.span {c^n})
    (s : MvPowerSeries σ A) :
    finiteEquiv f hf c n hc (Ideal.Quotient.mk _ s) = reduce f n s := by
  simp [finiteEquiv]

def transition (f : B →+* D) {m n : Nat} (h : m ≤ n) :
    FiniteSeries (σ:=σ) B n →+* FiniteSeries (σ:=σ) D m :=
  Ideal.Quotient.lift _ (reduce f m) (by
    intro s hs
    change Ideal.Quotient.mk (mX σ D^m) (MvPowerSeries.map f s) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm := Ideal.mem_map_of_mem (MvPowerSeries.map f) hs
    rw [Ideal.map_pow,map_variables] at hm
    exact Ideal.pow_le_pow_right h hm)

theorem reduce_compatible (f : A →+* B) (g : A →+* D) (u : B →+* D)
    (hu : u.comp f = g) {m n : Nat} (h : m ≤ n) (s : MvPowerSeries σ A) :
    transition u h (reduce f n s) = reduce g m s := by
  change Ideal.Quotient.mk (mX σ D^m) (MvPowerSeries.map u (MvPowerSeries.map f s)) =
    Ideal.Quotient.mk (mX σ D^m) (MvPowerSeries.map g s)
  rw [MvPowerSeries.map_map,hu]

/-- Reduce a centered formal equation ideal together with the exact
coefficient-prime-power and variable-power relations. -/
def reduceRelations (f : A →+* B) (L : Ideal (MvPowerSeries σ A)) (n : Nat) :
    MvPowerSeries σ A →+*
      (MvPowerSeries σ B ⧸ (L.map (MvPowerSeries.map f) ⊔ mX σ B^n)) :=
  (Ideal.Quotient.mk _).comp (MvPowerSeries.map f)

theorem reduceRelations_kernel (f : A →+* B) (hf : Function.Surjective f)
    (L : Ideal (MvPowerSeries σ A)) (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n}) :
    RingHom.ker (reduceRelations (σ:=σ) f L n) =
      L ⊔ rectangle (σ:=σ) c n := by
  rw [reduceRelations, ← RingHom.comap_ker, Ideal.mk_ker,
    ← map_variables f, ← Ideal.map_pow, ← Ideal.map_sup,
    Ideal.comap_map_of_surjective' _ (map_surjective f hf),
    map_kernel f (c^n) hc]
  rw [rectangle, coefficientIdeal_pow, coefficientIdeal]
  ac_rfl

theorem reduceRelations_surjective (f : A →+* B) (hf : Function.Surjective f)
    (L : Ideal (MvPowerSeries σ A)) (n : Nat) :
    Function.Surjective (reduceRelations (σ:=σ) f L n) :=
  Ideal.Quotient.mk_surjective.comp (map_surjective f hf)

def finiteEquivRelations (f : A →+* B) (hf : Function.Surjective f)
    (L : Ideal (MvPowerSeries σ A)) (c : A) (n : Nat)
    (hc : RingHom.ker f = Ideal.span {c^n}) :
    (MvPowerSeries σ A ⧸ (L ⊔ rectangle (σ:=σ) c n)) ≃+*
      (MvPowerSeries σ B ⧸ (L.map (MvPowerSeries.map f) ⊔ mX σ B^n)) :=
  (Ideal.quotEquivOfEq (reduceRelations_kernel f hf L c n hc).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=reduceRelations f L n)
      (reduceRelations_surjective f hf L n))

@[simp] theorem finiteEquivRelations_mk (f : A →+* B)
    (hf : Function.Surjective f) (L : Ideal (MvPowerSeries σ A))
    (c : A) (n : Nat) (hc : RingHom.ker f = Ideal.span {c^n})
    (s : MvPowerSeries σ A) :
    finiteEquivRelations f hf L c n hc (Ideal.Quotient.mk _ s) =
      reduceRelations f L n s := by
  rw [finiteEquivRelations, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- The transition between finite quotients after coefficient reduction,
with a possibly changing centered equation ideal. -/
def relationTransition (u : B →+* D)
    (LB : Ideal (MvPowerSeries σ B)) (LD : Ideal (MvPowerSeries σ D))
    {m n : Nat} (h : m ≤ n)
    (hL : LB.map (MvPowerSeries.map u) ≤ LD) :
    (MvPowerSeries σ B ⧸ (LB ⊔ mX σ B^n)) →+*
      (MvPowerSeries σ D ⧸ (LD ⊔ mX σ D^m)) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPowerSeries.map u)) (by
    intro s hs
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm := Ideal.mem_map_of_mem (MvPowerSeries.map u) hs
    have hpow : (mX σ B^n).map (MvPowerSeries.map u) ≤ mX σ D^m := by
      rw [Ideal.map_pow,map_variables]
      exact Ideal.pow_le_pow_right h
    have hmap : (LB ⊔ mX σ B^n).map (MvPowerSeries.map u) ≤
        LD ⊔ mX σ D^m := by
      rw [Ideal.map_sup]
      exact sup_le (hL.trans le_sup_left) (hpow.trans le_sup_right)
    exact hmap hm)

@[simp] theorem relationTransition_mk (u : B →+* D)
    (LB : Ideal (MvPowerSeries σ B)) (LD : Ideal (MvPowerSeries σ D))
    {m n : Nat} (h : m ≤ n)
    (hL : LB.map (MvPowerSeries.map u) ≤ LD)
    (s : MvPowerSeries σ B) :
    relationTransition u LB LD h hL (Ideal.Quotient.mk _ s) =
      Ideal.Quotient.mk _ (MvPowerSeries.map u s) := by
  simp [relationTransition]

/-- Both reduced relation ideals are images of the same source ideal. -/
theorem mappedRelations_le (f : A →+* B) (g : A →+* D)
    (u : B →+* D) (hu : u.comp f = g) (L : Ideal (MvPowerSeries σ A)) :
    (L.map (MvPowerSeries.map f)).map (MvPowerSeries.map u) ≤
      L.map (MvPowerSeries.map g) := by
  have hmap : (MvPowerSeries.map (σ:=σ) u).comp (MvPowerSeries.map f) =
      MvPowerSeries.map g := by
    apply RingHom.ext
    intro s
    change MvPowerSeries.map u (MvPowerSeries.map f s) = MvPowerSeries.map g s
    rw [MvPowerSeries.map_map, hu]
  rw [Ideal.map_map, hmap] <;> exact le_rfl

theorem reduceRelations_compatible (f : A →+* B) (g : A →+* D)
    (u : B →+* D) (hu : u.comp f = g)
    (L : Ideal (MvPowerSeries σ A)) {m n : Nat} (h : m ≤ n)
    (s : MvPowerSeries σ A) :
    relationTransition u (L.map (MvPowerSeries.map f))
      (L.map (MvPowerSeries.map g)) h (mappedRelations_le f g u hu L)
      (reduceRelations f L n s) = reduceRelations g L m s := by
  change Ideal.Quotient.mk _ (MvPowerSeries.map u (MvPowerSeries.map f s)) =
    Ideal.Quotient.mk _ (MvPowerSeries.map g s)
  rw [MvPowerSeries.map_map, hu]

theorem rectangle_le (c : A) {m n : Nat} (h : m ≤ n) :
    rectangle (σ:=σ) c n ≤ rectangle c m := by
  unfold rectangle
  exact sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)

theorem relation_rectangle_le (L : Ideal (MvPowerSeries σ A))
    (c : A) {m n : Nat} (h : m ≤ n) :
    L ⊔ rectangle (σ:=σ) c n ≤ L ⊔ rectangle c m :=
  sup_le_sup le_rfl (rectangle_le c h)

/-- Naturality for the actual centered relation ideals. -/
theorem finiteEquivRelations_compatible
    (f : A →+* B) (g : A →+* D) (u : B →+* D)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hu : u.comp f = g) (L : Ideal (MvPowerSeries σ A))
    (c : A) {m n : Nat} (h : m ≤ n)
    (hc_n : RingHom.ker f = Ideal.span {c^n})
    (hc_m : RingHom.ker g = Ideal.span {c^m}) :
    (relationTransition u (L.map (MvPowerSeries.map f))
        (L.map (MvPowerSeries.map g)) h (mappedRelations_le f g u hu L)).comp
        (finiteEquivRelations f hf L c n hc_n).toRingHom =
      (finiteEquivRelations g hg L c m hc_m).toRingHom.comp
        (Ideal.Quotient.factor (relation_rectangle_le L c h)) := by
  apply RingHom.ext
  intro z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  change relationTransition u _ _ h (mappedRelations_le f g u hu L)
      (finiteEquivRelations f hf L c n hc_n (Ideal.Quotient.mk _ s)) =
    finiteEquivRelations g hg L c m hc_m (Ideal.Quotient.mk _ s)
  rw [finiteEquivRelations_mk, finiteEquivRelations_mk]
  exact reduceRelations_compatible f g u hu L h s

section Prime
variable (p : Nat) [Fact p.Prime]

theorem local_maximal :
    maximalIdeal (L p) = Ideal.span {(p : L p)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change (Ideal.span {(p : Int)}).map (algebraMap Int (L p)) = _
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

theorem local_kernel_span (n : Nat) :
    RingHom.ker (localReduction p n) = Ideal.span {(p : L p)^n} := by
  rw [localReduction_kernel]
  change (maximalIdeal (L p))^n = _
  rw [local_maximal,Ideal.span_singleton_pow]

theorem padic_kernel_span (n : Nat) :
    RingHom.ker (PadicInt.toZModPow n : PadicInt p →+* ZMod (p^n)) =
      Ideal.span {(p : PadicInt p)^n} :=
  PadicInt.ker_toZModPow n

abbrev LocalSeries := MvPowerSeries σ (L p)
abbrev PadicSeries := MvPowerSeries σ (PadicInt p)

def localFiltration : CofinalFiltration (maximalIdeal (LocalSeries (σ:=σ) p)) where
  level := rectangle (p : L p)
  decreasing := fun _ _ h => sup_le_sup
    (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [maximalIdeal_eq (p : L p) (local_maximal p)]
    exact mixed_to_rectangle _ _
  upper n := by
    rw [maximalIdeal_eq (p : L p) (local_maximal p)]
    exact rectangle_to_mixed _ _

def padicFiltration : CofinalFiltration (maximalIdeal (PadicSeries (σ:=σ) p)) where
  level := rectangle (p : PadicInt p)
  decreasing := fun _ _ h => sup_le_sup
    (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [maximalIdeal_eq (p : PadicInt p) PadicInt.maximalIdeal_eq_span_p]
    exact mixed_to_rectangle _ _
  upper n := by
    rw [maximalIdeal_eq (p : PadicInt p) PadicInt.maximalIdeal_eq_span_p]
    exact rectangle_to_mixed _ _

def localFinite (n : Nat) :
    (LocalSeries (σ:=σ) p ⧸ (localFiltration p).level n) ≃+*
      FiniteSeries (σ:=σ) (ZMod (p^n)) n :=
  finiteEquiv (localReduction p n) (localReduction_surjective p n)
    (p : L p) n (local_kernel_span p n)

def padicFinite (n : Nat) :
    (PadicSeries (σ:=σ) p ⧸ (padicFiltration p).level n) ≃+*
      FiniteSeries (σ:=σ) (ZMod (p^n)) n :=
  finiteEquiv (PadicInt.toZModPow n) (padicReduction_surjective p n)
    (p : PadicInt p) n (padic_kernel_span p n)

theorem localFinite_compatible {m n : Nat} (h : m ≤ n)
    (z : LocalSeries (σ:=σ) p ⧸ (localFiltration p).level n) :
    transition (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) h (localFinite p n z) =
      localFinite p m (Ideal.Quotient.factor ((localFiltration p).decreasing h) z) := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  change transition _ h (finiteEquiv (localReduction p n) _ _ n _ (Ideal.Quotient.mk _ s)) =
    finiteEquiv (localReduction p m) _ _ m _ (Ideal.Quotient.mk _ s)
  rw [finiteEquiv_mk,finiteEquiv_mk]
  exact reduce_compatible _ _ _ (localReduction_compatible p h) h s

theorem padicFinite_compatible {m n : Nat} (h : m ≤ n)
    (z : PadicSeries (σ:=σ) p ⧸ (padicFiltration p).level n) :
    transition (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))) h (padicFinite p n z) =
      padicFinite p m (Ideal.Quotient.factor ((padicFiltration p).decreasing h) z) := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  change transition _ h (finiteEquiv (PadicInt.toZModPow n) _ _ n _ (Ideal.Quotient.mk _ s)) =
    finiteEquiv (PadicInt.toZModPow m) _ _ m _ (Ideal.Quotient.mk _ s)
  rw [finiteEquiv_mk,finiteEquiv_mk]
  exact reduce_compatible _ _ _ (PadicInt.zmod_cast_comp_toZModPow m n h) h s

def compareLevel (n : Nat) :
    (LocalSeries (σ:=σ) p ⧸ (localFiltration p).level n) ≃+*
      (PadicSeries (σ:=σ) p ⧸ (padicFiltration p).level n) :=
  (localFinite p n).trans (padicFinite p n).symm

theorem compareLevel_compatible :
    CofinalFiltration.Compatible (localFiltration (σ:=σ) p) (padicFiltration p)
      (compareLevel p) := by
  intro m n h z
  apply (padicFinite p m).injective
  rw [← padicFinite_compatible p h]
  change transition _ h (padicFinite p n ((padicFinite p n).symm (localFinite p n z))) =
    padicFinite p m ((padicFinite p m).symm
      (localFinite p m (Ideal.Quotient.factor ((localFiltration p).decreasing h) z)))
  rw [RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,localFinite_compatible]

/-- The complete mixed-adic comparison, with no identification of
the uncompleted local integers and the p-adic integers. -/
def completionEquiv :
    AdicCompletion (maximalIdeal (LocalSeries (σ:=σ) p)) (LocalSeries (σ:=σ) p) ≃+*
      PadicSeries (σ:=σ) p :=
  (CofinalFiltration.completionEquiv (localFiltration (σ:=σ) p)
    (padicFiltration (σ:=σ) p) (compareLevel (σ:=σ) p)
    (compareLevel_compatible (σ:=σ) p)).trans (padicCompletionEquiv (σ:=σ) p)

end Prime
end
end Brent.Formal.MixedAdicCoefficientComparison
