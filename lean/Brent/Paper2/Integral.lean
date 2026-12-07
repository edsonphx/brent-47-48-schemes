import Brent.Paper2.PrimeImages
import Brent.Paper2.RationalUpper
import Brent.Paper2.Formal.SmoothPoint
import Brent.Formal.BaseChange
import Mathlib

/-! The integral corollary has two independent parts: the unit minor gives
a genuine untruncated implicit coordinate chart over the local integers;
full dimension in characteristic zero forces every remaining power series
to vanish coefficientwise. No finite jet supplies the second premise. -/
namespace Brent.Paper2.Integral
open MvPowerSeries
open Brent.Formal
open Brent.Paper2.Formal

section FullDimension

variable {σ : Type} [Fintype σ] [DecidableEq σ]
variable {k : Type} [Field k]

/-- A nonzero ideal of a formal power series ring over a field strictly
lowers dimension. The proof explicitly prepends the zero prime. -/
theorem ideal_zero_of_full_dimension (I : Ideal (MvPowerSeries σ k))
    (hd : (Fintype.card σ : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries σ k ⧸ I)) :
    I = ⊥ := by
  classical
  by_contra hI
  let R := MvPowerSeries σ k
  let f : R →+* R ⧸ I := Ideal.Quotient.mk I
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp hd
  have hm : StrictMono (PrimeSpectrum.comap f) :=
    Monotone.strictMono_of_injective (fun a b h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective f Ideal.Quotient.mk_surjective)
  let d := c.map (PrimeSpectrum.comap f) hm
  let P : PrimeSpectrum R := ⟨⊥,Ideal.bot_prime⟩
  have hker : I ≤ d.head.asIdeal := by
    simp only [d,LTSeries.head_map,PrimeSpectrum.comap_asIdeal]
    intro a ha
    change f a ∈ c.head.asIdeal
    have hzero : f a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [hzero]
    exact Ideal.zero_mem _
  have hstrict : P < d.head := by
    change (⊥ : Ideal R) < d.head.asIdeal
    exact (bot_lt_iff_ne_bot.mpr hI).trans_le hker
  have hlarge := Geometry.dim_ge_of_strict_below_chain P d hstrict
  rw [show d.length = Fintype.card σ by simpa [d,LTSeries.map_length] using hc,
    ringKrullDim_mvPowerSeries] at hlarge
  norm_cast at hlarge
  omega

theorem map_series_injective {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hinj : Function.Injective f) :
    Function.Injective (MvPowerSeries.map (σ := σ) f) := by
  intro x y h
  ext m
  apply hinj
  simpa only [coeff_map] using congrArg (coeff m) h

/-- Residual series over A vanish if their characteristic-zero quotient
has the maximum possible dimension. The injection is coefficientwise. -/
theorem residuals_zero_of_generic_dimension {A : Type} [CommRing A]
    (f : A →+* k) (hinj : Function.Injective f) {ι : Type}
    (g : ι → MvPowerSeries σ A)
    (hd : (Fintype.card σ : WithBot ℕ∞) ≤ ringKrullDim
      (MvPowerSeries σ k ⧸ Ideal.span (Set.range fun i => MvPowerSeries.map f (g i)))) :
    ∀ i, g i = 0 := by
  let I := Ideal.span (Set.range fun i => MvPowerSeries.map f (g i))
  have hI : I = ⊥ := ideal_zero_of_full_dimension I hd
  intro i
  apply map_series_injective f hinj
  rw [map_zero]
  have hm : MvPowerSeries.map f (g i) ∈ I := Ideal.subset_span ⟨i,rfl⟩
  simpa [hI] using hm

end FullDimension

/-! ### Actual local integer chart -/
instance : (Ideal.span {(3 : Int)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three

abbrev R0 := Localization.AtPrime (Ideal.span {(3 : Int)})

instance : IsDomain R0 :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors _)

private theorem int_unit_mod3 (s : (Ideal.span {(3 : Int)}).primeCompl) :
    IsUnit (Int.castRingHom (ZMod 3) (s : Int)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact s.2 (Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h))

noncomputable def rho3 : R0 →+* ZMod 3 :=
  IsLocalization.lift (M := (Ideal.span {(3 : Int)}).primeCompl) (S := R0) int_unit_mod3

@[simp] theorem rho3_intCast (a : Int) : rho3 (a : R0) = (a : ZMod 3) := by
  rw [← algebraMap_int_eq, rho3, IsLocalization.lift_eq]
  rfl

theorem isUnit_of_rho3_ne_zero (a : R0) (ha : rho3 a ≠ 0) : IsUnit a := by
  by_contra hu
  have hm : a ∈ IsLocalRing.maximalIdeal R0 := (IsLocalRing.mem_maximalIdeal _).mpr hu
  have hle : IsLocalRing.maximalIdeal R0 ≤ RingHom.ker rho3 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap,RingHom.mem_ker]
    change rho3 (algebraMap Int R0 z) = 0
    rw [algebraMap_int_eq,rho3_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (Ideal.mem_span_singleton.mp hz)
  exact ha (hle hm)

/-- Normalize the scaled input by a genuine unit in a commutative ring. -/
def dpsOfUnit (R : Type*) [CommRing R] (s : Rˣ) :
    Decomposition R Vertex Term48 where
  u i a := dps48Int.u i a
  v i a := dps48Int.v i a
  w i a := (dps48Int.w i a : R) * (↑s⁻¹ : R)

theorem dpsOfUnit_solves (R : Type*) [CommRing R] (s : Rˣ)
    (hs : (s : R) = 16) : (dpsOfUnit R s).Solves := by
  intro a b c
  have h := congrArg (fun z : Int => (z : R)) (dps48Int_scaled_solves a b c)
  push_cast at h
  have ht : (matrixMultiplicationEntry Int a b c : R) =
      matrixMultiplicationEntry R a b c := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [ht] at h
  simp only [Decomposition.entry,Int.cast_sum,Int.cast_mul] at h
  simp only [dpsOfUnit,Decomposition.entry,← mul_assoc,← Finset.sum_mul]
  rw [h,← hs]
  calc
    _ = matrixMultiplicationEntry R a b c*((s : R)*(↑s⁻¹ : R)) := by ring
    _ = _ := by simp

theorem unit16 : IsUnit (16 : R0) :=
  isUnit_of_rho3_ne_zero _ (by norm_num)

noncomputable def dpsR0 : Decomposition R0 Vertex Term48 := dpsOfUnit R0 unit16.unit

theorem dpsR0_solves : dpsR0.Solves :=
  dpsOfUnit_solves R0 unit16.unit unit16.unit_spec

theorem dpsR0_mod3 : dpsR0.map rho3 = dps48Int.map (Int.castRingHom (ZMod 3)) := by
  have h16 : rho3 (16 : R0) = 1 := by norm_num
  have hu : rho3 (↑unit16.unit⁻¹ : R0) = 1 := by
    have h := congrArg rho3 (Units.mul_inv unit16.unit)
    rw [map_mul,map_one,unit16.unit_spec,h16,one_mul] at h
    exact h
  apply Decomposition.eq_of_components <;> funext s a <;>
    simp [dpsR0,dpsOfUnit,Decomposition.map,hu]

theorem exists_unit_minor :
    ∃ (col : Fin 2153 → V48) (eqn : Fin 2153 → E48),
      Function.Injective col ∧ Function.Injective eqn ∧
      IsUnit (minorAt dpsR0 col eqn).det := by
  obtain ⟨eqn,col,he,hc,hd⟩ := exists_integral_minor
  refine ⟨col,eqn,hc,he,isUnit_of_rho3_ne_zero _ ?_⟩
  have hm : (minorAt dpsR0 col eqn).map rho3 =
      (JInt.submatrix eqn col).map (Int.cast : Int → ZMod 3) := by
    ext i j
    change rho3 (dpsR0.jacobianColumn (col j) (eqn i).1 (eqn i).2.1 (eqn i).2.2) =
      (JInt (eqn i) (col j) : ZMod 3)
    rw [← Decomposition.jacobianColumn_map,dpsR0_mod3]
    exact jacobianColumn_cast dps48Int (col j) (eqn i)
  rw [RingHom.map_det,RingHom.mapMatrix_apply,hm,← Int.cast_det]
  exact fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)


attribute [local instance] Classical.propDecidable

/-- Naturality of the actual centered cubic equations. -/
theorem map_eqAt_dps48 (e : E48) :
    MvPowerSeries.map rho3 (eqAt (dpsR0) e) =
      eqAt ((dpsR0.map rho3)) e := by
  have hc (x : V48) : rho3 ((dpsR0).coordinates x) =
      ((dpsR0.map rho3)).coordinates x := by
    obtain ⟨s,m,a⟩ := x
    cases m <;> rfl
  have ht : rho3 (matrixMultiplicationEntry R0 e.1 e.2.1 e.2.2) =
      matrixMultiplicationEntry (ZMod 3) e.1 e.2.1 e.2.2 := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  simp only [eqAt, equation, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hc, ht]

/-- The selected coordinate change itself commutes with reduction. -/
theorem map_newCoord {n : ℕ} (col : Fin n → V48) (hcol : Function.Injective col)
    (eqn : Fin n → E48) (x : V48) :
    MvPowerSeries.map rho3 (newCoord (dpsR0) col hcol eqn x) =
      newCoord ((dpsR0.map rho3)) col hcol eqn x := by
  classical
  by_cases hx : x ∈ Set.range col
  · obtain ⟨i, rfl⟩ := hx
    rw [newCoord_col, newCoord_col, map_eqAt_dps48]
  · let y : Free col := ⟨x,hx⟩
    change MvPowerSeries.map rho3 (newCoord (dpsR0) col hcol eqn y) =
      newCoord ((dpsR0.map rho3)) col hcol eqn y
    simp only [newCoord_free, MvPowerSeries.map_X]

section InverseTuple
variable {R : Type} [CommRing R] [Nontrivial R]

/-- A bijective centered substitution has a centered inverse tuple.  Its
constant term is proved to vanish, not assumed. -/
theorem exists_centered_inverse (a : V48 → MvPowerSeries V48 R)
    (ha : ∀ x, constantCoeff (a x) = 0)
    (hbij : Function.Bijective (subst (R := R) a)) :
    ∃ b : V48 → MvPowerSeries V48 R,
      (∀ x, constantCoeff (b x) = 0) ∧
      (∀ x, subst (R := R) a (b x) = X x) ∧
      (∀ x, subst (R := R) b (a x) = X x) := by
  classical
  have hsa := hasSubst_of_constantCoeff_zero ha
  choose b hb using fun x : V48 => hbij.2 (X x)
  let F : MvPowerSeries V48 R →ₐ[R] MvPowerSeries V48 R := substAlgHom hsa
  have hF (x : V48) : F (b x) = X x := by
    simpa only [F, substAlgHom_apply] using hb x
  have hC (r : R) : F (C r) = C r := by
    simpa [MvPowerSeries.algebraMap_apply] using F.commutes r
  have hb0 (x : V48) : constantCoeff (b x) = 0 := by
    have hz : constantCoeff (b x - C (constantCoeff (b x))) = 0 := by simp
    have h : constantCoeff (F (b x - C (constantCoeff (b x)))) = 0 := by
      simpa only [F, substAlgHom_apply] using
        (constantCoeff_subst_eq_zero hsa ha hz)
    rw [map_sub, hF, hC, map_sub, constantCoeff_X, constantCoeff_C,
      zero_sub, neg_eq_zero] at h
    exact h
  refine ⟨b, hb0, hb, fun x => hbij.1 ?_⟩
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hb0) hsa]
  change subst (fun i => subst a (b i)) (a x) = subst a (X x)
  rw [show (fun i => subst a (b i)) = (X : V48 → MvPowerSeries V48 R) from funext hb]
  simp only [subst_self, id_eq, subst_X hsa]

end InverseTuple

/-- Set precisely the selected normal coordinates to zero, keeping the other
variables. The target is written in the ambient index set, so that identical
index sets are used over both coefficient rings. -/
noncomputable def killNormal {R : Type} [CommRing R] {n : ℕ} (col : Fin n → V48)
    (x : V48) : MvPowerSeries V48 R := by
  classical
  exact if x ∈ Set.range col then 0 else X x

theorem centered_killNormal {R : Type} [CommRing R] {n : ℕ} (col : Fin n → V48) (x : V48) :
    constantCoeff (killNormal (R := R) col x) = 0 := by
  classical
  unfold killNormal
  split_ifs <;> simp

theorem map_killNormal {n : ℕ} (col : Fin n → V48) (x : V48) :
    MvPowerSeries.map rho3 (killNormal (R := R0) col x) =
      killNormal (R := ZMod 3) col x := by
  classical
  unfold killNormal
  split_ifs <;> simp

/-- Actual all-orders normal elimination for a chosen unit minor: the inverse
exists over R0, its reduction is a two-sided inverse for the actual modular
coordinate tuple, selected Brent equations disappear, and every residual
Brent equation commutes with reduction. -/
theorem normal_elimination_for_minor {n : ℕ} (col : Fin n → V48)
    (hcol : Function.Injective col) (eqn : Fin n → E48)
    (hu : IsUnit (minorAt (dpsR0) col eqn).det) :
    ∃ b : V48 → MvPowerSeries V48 R0,
      (∀ x, constantCoeff (b x) = 0) ∧
      (∀ x, subst (newCoord (dpsR0) col hcol eqn) (b x) = X x) ∧
      (∀ x, subst b (newCoord (dpsR0) col hcol eqn x) = X x) ∧
      (∀ x, subst (newCoord ((dpsR0.map rho3)) col hcol eqn)
          (MvPowerSeries.map rho3 (b x)) = X x) ∧
      (∀ x, subst (fun i => MvPowerSeries.map rho3 (b i))
          (newCoord ((dpsR0.map rho3)) col hcol eqn x) = X x) ∧
      (∀ j, subst (killNormal (R := R0) col) (subst b (eqAt (dpsR0) (eqn j))) = 0) ∧
      (∀ e : E48, MvPowerSeries.map rho3
        (subst (killNormal (R := R0) col) (subst b (eqAt (dpsR0) e))) =
        subst (killNormal (R := ZMod 3) col) (subst (fun i => MvPowerSeries.map rho3 (b i))
          (eqAt ((dpsR0.map rho3)) e))) := by
  let a := newCoord (dpsR0) col hcol eqn
  have ha := constantCoeff_newCoord _ (dpsR0_solves) col hcol eqn
  have hbij := newCoord_bijective_of_unit _ (dpsR0_solves) col hcol eqn hu
  obtain ⟨b, hb, hab, hba⟩ := exists_centered_inverse a ha hbij
  obtain ⟨hmba, hmab⟩ := inverse_tuple_baseChange rho3 a b ha hb hba hab
  have hmba' (x : V48) : subst (fun j => MvPowerSeries.map rho3 (b j))
      (newCoord ((dpsR0.map rho3)) col hcol eqn x) = X x := by
    simpa only [a, map_newCoord] using hmba x
  have hmab' (x : V48) : subst (newCoord ((dpsR0.map rho3)) col hcol eqn)
      (MvPowerSeries.map rho3 (b x)) = X x := by
    simpa only [a, map_newCoord] using hmab x
  refine ⟨b, hb, hab, hba, hmab', hmba', ?_, ?_⟩
  · intro j
    rw [← newCoord_col (dpsR0) col hcol eqn j, hba (col j),
      subst_X (hasSubst_of_constantCoeff_zero (centered_killNormal (R := R0) col))]
    classical
    simp [killNormal, Set.mem_range_self]
  · intro e
    rw [map_subst_centered rho3 (centered_killNormal (R := R0) col),
      map_subst_centered rho3 hb, map_eqAt_dps48]
    rw [show (fun i => MvPowerSeries.map rho3 (killNormal (R := R0) col i)) =
      killNormal (R := ZMod 3) col from funext (map_killNormal col)]

/-- The concrete chart has 151 free coordinates. -/
theorem card_free (col : Fin 2153 → V48) (hcol : Function.Injective col) :
    Fintype.card (Free col) = 151 := by
  classical
  have h := Fintype.card_congr (splitEquiv' col hcol)
  rw [Fintype.card_sum, Fintype.card_fin, variable_count_48] at h
  omega

/-- The actual 2153-equation elimination exists with 151 free coordinates,
with no assumed minor or inverse, and every residual equation reduces naturally. -/
theorem normal_elimination_exists :
    ∃ (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
      (hcol : Function.Injective col) (b : V48 → MvPowerSeries V48 R0),
      Function.Injective eqn ∧ Fintype.card (Free col) = 151 ∧
      (∀ x, constantCoeff (b x) = 0) ∧
      (∀ x, subst (newCoord (dpsR0) col hcol eqn) (b x) = X x) ∧
      (∀ x, subst b (newCoord (dpsR0) col hcol eqn x) = X x) ∧
      (∀ x, subst (newCoord ((dpsR0.map rho3)) col hcol eqn)
          (MvPowerSeries.map rho3 (b x)) = X x) ∧
      (∀ x, subst (fun i => MvPowerSeries.map rho3 (b i))
          (newCoord ((dpsR0.map rho3)) col hcol eqn x) = X x) ∧
      (∀ j, subst (killNormal (R := R0) col) (subst b (eqAt (dpsR0) (eqn j))) = 0) ∧
      (∀ e : E48, MvPowerSeries.map rho3
        (subst (killNormal (R := R0) col) (subst b (eqAt (dpsR0) e))) =
        subst (killNormal (R := ZMod 3) col) (subst (fun i => MvPowerSeries.map rho3 (b i))
          (eqAt ((dpsR0.map rho3)) e))) := by
  obtain ⟨col, eqn, hc, he, hu⟩ := exists_unit_minor
  obtain ⟨b, hb⟩ := normal_elimination_for_minor col hc eqn hu
  exact ⟨col, eqn, hc, b, he, card_free col hc, hb⟩


end Brent.Paper2.Integral
