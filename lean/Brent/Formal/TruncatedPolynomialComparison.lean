import Brent.Formal.PowerSeriesAdic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact finite-level comparison between polynomial and series quotients.
This works for arbitrary commutative coefficient rings and arbitrary
polynomial ideals, in particular with a prime-power coefficient ideal
adjoined. No completion, convergence, or flatness is presumed here. -/
namespace Brent.Formal.TruncatedPolynomialComparison
open MvPowerSeries Brent.Formal
noncomputable section
variable {σ A : Type*} [Fintype σ] [DecidableEq σ] [CommRing A]

abbrev P := MvPolynomial σ A
abbrev S := MvPowerSeries σ A

def inclusion : P (σ:=σ) (A:=A) →+* S (σ:=σ) (A:=A) :=
  MvPolynomial.coeToMvPowerSeries.ringHom

def V : Ideal (P (σ:=σ) (A:=A)) := MvPolynomial.idealOfVars σ A

abbrev W : Ideal (S (σ:=σ) (A:=A)) := mX σ A

theorem map_variables : (V (σ:=σ) (A:=A)).map inclusion = W := by
  change (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))).map inclusion =
    Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ A))
  rw [Ideal.map_span,← Set.range_comp]
  congr 1
  ext x
  simp [inclusion,Function.comp_def]

def trunc (n : Nat) (s : S (σ:=σ) (A:=A)) : P (σ:=σ) (A:=A) :=
  MvPowerSeries.trunc' A (box n) s

theorem trunc_close (n : Nat) (s : S (σ:=σ) (A:=A)) :
    s-inclusion (trunc n s) ∈ W^n :=
  sub_trunc_mem n s

variable (J : Ideal (P (σ:=σ) (A:=A)))

def polynomialIdeal (n : Nat) : Ideal (P (σ:=σ) (A:=A)) := J ⊔ V^n

def seriesIdeal (n : Nat) : Ideal (S (σ:=σ) (A:=A)) := J.map inclusion ⊔ W^n

theorem map_ideal (n : Nat) :
    (polynomialIdeal J n).map inclusion = seriesIdeal J n := by
  rw [polynomialIdeal,seriesIdeal,Ideal.map_sup,Ideal.map_pow,map_variables]

def finiteValue (n : Nat) (s : S (σ:=σ) (A:=A)) : P ⧸ polynomialIdeal J n :=
  Ideal.Quotient.mk _ (trunc n s)

theorem agrees (n : Nat) (s : S (σ:=σ) (A:=A)) (p : P (σ:=σ) (A:=A))
    (hp : s-inclusion p ∈ W^n) :
    finiteValue J n s = Ideal.Quotient.mk _ p := by
  apply Ideal.Quotient.eq.mpr
  have he : inclusion (trunc n s)-inclusion p ∈ W^n := by
    rw [show inclusion (trunc n s)-inclusion p =
      (s-inclusion p)-(s-inclusion (trunc n s)) by ring]
    exact Ideal.sub_mem _ hp (trunc_close n s)
  have hpol : trunc n s-p ∈ V^n := by
    apply mem_pow_idealOfVars_of_coe
    change inclusion (trunc n s-p) ∈ W^n
    rw [map_sub]
    exact he
  exact (show V^n ≤ polynomialIdeal J n from le_sup_right) hpol

/-- Polynomial truncation is a ring homomorphism modulo the variables
to order n and the original polynomial relations. -/
def finiteMap (n : Nat) : S (σ:=σ) (A:=A) →+* P ⧸ polynomialIdeal J n where
  toFun := finiteValue J n
  map_zero' := by
    rw [agrees J n 0 0 (by simp),map_zero]
  map_one' := by
    rw [agrees J n 1 1 (by simp),map_one]
  map_add' s t := by
    have hp : s+t-inclusion (trunc n s+trunc n t) ∈ W^n := by
      rw [map_add,show s+t-(inclusion (trunc n s)+inclusion (trunc n t)) =
        (s-inclusion (trunc n s))+(t-inclusion (trunc n t)) by ring]
      exact Ideal.add_mem _ (trunc_close n s) (trunc_close n t)
    rw [agrees J n _ _ hp,map_add] <;> rfl
  map_mul' s t := by
    have hp : s*t-inclusion (trunc n s*trunc n t) ∈ W^n := by
      rw [map_mul,show s*t-inclusion (trunc n s)*inclusion (trunc n t) =
        (s-inclusion (trunc n s))*t+inclusion (trunc n s)*(t-inclusion (trunc n t)) by ring]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (trunc_close n s))
        (Ideal.mul_mem_left _ _ (trunc_close n t))
    rw [agrees J n _ _ hp,map_mul] <;> rfl

theorem finiteMap_poly (n : Nat) (p : P (σ:=σ) (A:=A)) :
    finiteMap J n (inclusion p) = Ideal.Quotient.mk _ p :=
  agrees J n _ _ (by simp)

theorem finiteMap_surjective (n : Nat) : Function.Surjective (finiteMap J n) := by
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨inclusion p,finiteMap_poly J n p⟩

/-- Both inclusions of the kernel are exact. In particular, polynomial
relations acquire no extra finite-order consequences through the series
presentation. -/
theorem kernel (n : Nat) : RingHom.ker (finiteMap J n) = seriesIdeal J n := by
  apply le_antisymm
  · intro s hs
    have hz : finiteValue J n s = 0 := hs
    have ht : trunc n s ∈ polynomialIdeal J n := Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hm := Ideal.mem_map_of_mem inclusion ht
    rw [map_ideal J n] at hm
    have hlow : s-inclusion (trunc n s) ∈ seriesIdeal J n :=
      (show W^n ≤ seriesIdeal J n from le_sup_right) (trunc_close n s)
    rw [show s=(s-inclusion (trunc n s))+inclusion (trunc n s) by ring]
    exact Ideal.add_mem _ hlow hm
  · unfold seriesIdeal
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change finiteMap J n (inclusion p) = 0
      rw [finiteMap_poly]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show J ≤ polynomialIdeal J n from le_sup_left) hp)
    · intro s hs
      change finiteValue J n s = 0
      rw [agrees J n s 0 (by simpa using hs),map_zero]

/-- Exact equality of the two truncated schemes, with all the polynomial
relations retained. -/
def finiteEquiv (n : Nat) :
    (S (σ:=σ) (A:=A) ⧸ seriesIdeal J n) ≃+* (P ⧸ polynomialIdeal J n) :=
  (Ideal.quotEquivOfEq (kernel J n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=finiteMap J n)
      (finiteMap_surjective J n))

theorem polynomial_le {m n : Nat} (h : m ≤ n) :
    polynomialIdeal J n ≤ polynomialIdeal J m :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

theorem series_le {m n : Nat} (h : m ≤ n) :
    seriesIdeal J n ≤ seriesIdeal J m :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

theorem compatible {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factor (polynomial_le J h)).comp (finiteMap J n) =
      finiteMap J m := by
  ext s
  change Ideal.Quotient.mk (polynomialIdeal J m) (trunc n s) = finiteValue J m s
  symm
  exact agrees J m s _ (Ideal.pow_le_pow_right h (trunc_close n s))

@[simp] theorem finiteEquiv_mk (n : Nat) (s : S (σ:=σ) (A:=A)) :
    finiteEquiv J n (Ideal.Quotient.mk (seriesIdeal J n) s) =
      Ideal.Quotient.mk (polynomialIdeal J n) (trunc n s) := by
  rw [finiteEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

/-- Polynomial and series quotient comparisons remain compatible when
the relation ideal varies antitonically with the truncation level. -/
def polynomialIdealOf (K : Nat → Ideal (P (σ:=σ) (A:=A))) (n : Nat) :
    Ideal (P (σ:=σ) (A:=A)) :=
  K n ⊔ V^n

def seriesIdealOf (K : Nat → Ideal (P (σ:=σ) (A:=A))) (n : Nat) :
    Ideal (S (σ:=σ) (A:=A)) :=
  (K n).map inclusion ⊔ W^n

theorem polynomialIdealOf_le (K : Nat → Ideal (P (σ:=σ) (A:=A)))
    (hK : Antitone K) {m n : Nat} (h : m ≤ n) :
    polynomialIdealOf K n ≤ polynomialIdealOf K m :=
  sup_le_sup (hK h) (Ideal.pow_le_pow_right h)

theorem seriesIdealOf_le (K : Nat → Ideal (P (σ:=σ) (A:=A)))
    (hK : Antitone K) {m n : Nat} (h : m ≤ n) :
    seriesIdealOf K n ≤ seriesIdealOf K m :=
  sup_le_sup (Ideal.map_mono (hK h)) (Ideal.pow_le_pow_right h)

def finiteEquivOf (K : Nat → Ideal (P (σ:=σ) (A:=A))) (n : Nat) :
    (S (σ:=σ) (A:=A) ⧸ seriesIdealOf K n) ≃+*
      (P (σ:=σ) (A:=A) ⧸ polynomialIdealOf K n) :=
  finiteEquiv (K n) n

theorem finiteEquivOf_compatible (K : Nat → Ideal (P (σ:=σ) (A:=A)))
    (hK : Antitone K) {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factor (polynomialIdealOf_le K hK h)).comp
        (finiteEquivOf K n).toRingHom =
      (finiteEquivOf K m).toRingHom.comp
        (Ideal.Quotient.factor (seriesIdealOf_le K hK h)) := by
  apply RingHom.ext
  intro z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.factor (polynomialIdealOf_le K hK h)
      (finiteEquiv (K n) n (Ideal.Quotient.mk _ s)) =
    finiteEquiv (K m) m
      (Ideal.Quotient.factor (seriesIdealOf_le K hK h)
        (Ideal.Quotient.mk _ s))
  rw [finiteEquiv_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, finiteEquiv_mk]
  apply Ideal.Quotient.eq.mpr
  have hclose : inclusion (trunc n s) - inclusion (trunc m s) ∈ W^m := by
    rw [show inclusion (trunc n s) - inclusion (trunc m s) =
      (s - inclusion (trunc m s)) - (s - inclusion (trunc n s)) by ring]
    exact Ideal.sub_mem _ (trunc_close m s)
      (Ideal.pow_le_pow_right h (trunc_close n s))
  have hpol : trunc n s - trunc m s ∈ V^m := by
    apply mem_pow_idealOfVars_of_coe
    change inclusion (trunc n s - trunc m s) ∈ W^m
    rw [map_sub]
    exact hclose
  exact (show V^m ≤ polynomialIdealOf K m from le_sup_right) hpol

end
end Brent.Formal.TruncatedPolynomialComparison

namespace Brent.Formal

/-- Rectangular coefficient/variable filtrations and powers of their sum
are cofinal. This applies to (p^n, (X)^n) and the maximal ideal (p,X)
without assuming that the coefficient ring is already complete. -/
theorem rectangular_cofinal {R : Type*} [CommRing R] (I J : Ideal R) (n : Nat) :
    (I ⊔ J)^(n+n) ≤ I^n ⊔ J^n ∧ I^n ⊔ J^n ≤ (I ⊔ J)^n := by
  refine ⟨Ideal.sup_pow_add_le_pow_sup_pow,?_⟩
  exact sup_le (Ideal.pow_right_mono le_sup_left n)
    (Ideal.pow_right_mono le_sup_right n)

/-- The inverse finite comparison sends a polynomial class to
its original power-series class. The truncation error is already in
the variable-power ideal of the polynomial quotient. -/
@[simp] theorem finiteEquivOf_symm_mk (K : Nat → Ideal P) (n : Nat)
    (p : P) :
    (finiteEquivOf K n).symm (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (p : S) := by
  apply (finiteEquivOf K n).injective
  rw [RingEquiv.apply_symm_apply, finiteEquivOf_mk]
  apply Ideal.Quotient.eq.mpr
  have hclose := sub_trunc_mem n (p : S)
  have hclose' : ((p - trunc n (p : S) : P) : S) ∈ mX σ R ^ n := by
    simpa using hclose
  have hpoly := mem_pow_idealOfVars_of_coe hclose'
  have hmem : (trunc n (p : S) - p) ∈ polynomialIdealOf K n := by
    have h := (polynomialIdealOf K n).neg_mem
      (le_sup_right hpoly)
    simpa using h
  exact hmem

/-- Compatibility of the inverse finite polynomial/series comparison. -/
theorem finiteEquivOf_symm_compatible (K : Nat → Ideal P)
    (hK : Antitone K) {m n : Nat} (h : m ≤ n) :
    (Ideal.Quotient.factor
      (show seriesIdealOf K n ≤ seriesIdealOf K m from
        sup_le_sup (Ideal.map_mono (hK h)) (Ideal.pow_le_pow_right h))).comp
        (finiteEquivOf K n).symm.toRingHom =
      (finiteEquivOf K m).symm.toRingHom.comp
        (Ideal.Quotient.factor
          (show polynomialIdealOf K n ≤ polynomialIdealOf K m from
            sup_le_sup (hK h) (Ideal.pow_le_pow_right h))) := by
  apply RingHom.ext
  intro x
  have hfin := congrArg (fun k => k ((finiteEquivOf K n).symm x))
    (finiteEquivOf_compatible K h)
  have hfin' :
      (finiteEquivOf K m).symm
          (Ideal.Quotient.factor
            (show polynomialIdealOf K n ≤ polynomialIdealOf K m from
              sup_le_sup (hK h) (Ideal.pow_le_pow_right h)) x) =
        Ideal.Quotient.factor
          (show seriesIdealOf K n ≤ seriesIdealOf K m from
            sup_le_sup (Ideal.map_mono (hK h)) (Ideal.pow_le_pow_right h))
          ((finiteEquivOf K n).symm x) := by
    simpa using congrArg (fun y => (finiteEquivOf K m).symm y) hfin
  exact hfin'.symm
end Brent.Formal
