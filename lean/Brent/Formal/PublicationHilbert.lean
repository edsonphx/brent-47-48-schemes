import Brent.Formal.MixedAdicCompleteness
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! All-degree Hilbert coefficients. In mixed characteristic the
coefficient uniformizer contributes one independent grading direction.
The mixed filtration is by its actual powers, not the rectangular
filtration used to construct the completion. -/
namespace Brent.Formal.PublicationHilbert
open MvPowerSeries Finsupp MixedAdicCompleteness
open scoped BigOperators
noncomputable section

abbrev Exponents (σ : Type*) (n : Nat) := {d : σ →₀ Nat // d.degree = n}
abbrev BoundedExponents (σ : Type*) (n : Nat) := {d : σ →₀ Nat // d.degree ≤ n}

def degreeSym (σ : Type*) [DecidableEq σ] (n : Nat) :
    Sym σ n ≃ Exponents σ n :=
  (Sym.equivNatSum σ n).trans
    (Equiv.subtypeEquivRight (fun d => by rfl))

instance degreeFintype (σ : Type*) [Fintype σ] [DecidableEq σ] (n : Nat) :
    Fintype (Exponents σ n) :=
  Fintype.ofEquiv (Sym σ n) (degreeSym σ n)

theorem card_exponents (σ : Type*) [Fintype σ] [DecidableEq σ] (n : Nat) :
    Fintype.card (Exponents σ n) =
      Nat.choose (Fintype.card σ+n-1) n := by
  rw [← Fintype.card_congr (degreeSym σ n),Sym.card_sym_eq_choose]

/-- Add the missing degree as the exponent of the uniformizer. -/
def boundedEquiv (σ : Type*) [Fintype σ] (n : Nat) :
    BoundedExponents σ n ≃ Exponents (Option σ) n where
  toFun d := ⟨Finsupp.equivFunOnFinite.symm
    (fun i => match i with
      | none => n-d.1.degree
      | some j => d.1 j), by
        rw [Finsupp.degree_eq_sum,Fintype.sum_option]
        simp only [Finsupp.equivFunOnFinite_symm_apply_toFun]
        rw [← Finsupp.degree_eq_sum]
        exact Nat.sub_add_cancel d.2⟩
  invFun e := ⟨Finsupp.equivFunOnFinite.symm (fun i => e.1 (some i)), by
    have he := e.2
    rw [Finsupp.degree_eq_sum,Fintype.sum_option] at he
    rw [Finsupp.degree_eq_sum]
    simp only [Finsupp.equivFunOnFinite_symm_apply_toFun]
    omega⟩
  left_inv d := by
    apply Subtype.ext
    ext i
    simp
  right_inv e := by
    apply Subtype.ext
    ext i
    cases i with
    | some j => simp
    | none =>
      have he := e.2
      rw [Finsupp.degree_eq_sum,Fintype.sum_option] at he
      simp only [Finsupp.equivFunOnFinite_symm_apply_toFun,Finsupp.degree_eq_sum]
      omega

instance boundedFintype (σ : Type*) [Fintype σ] [DecidableEq σ] (n : Nat) :
    Fintype (BoundedExponents σ n) :=
  Fintype.ofEquiv (Exponents (Option σ) n) (boundedEquiv σ n).symm

theorem card_bounded (σ : Type*) [Fintype σ] [DecidableEq σ] (n : Nat) :
    Fintype.card (BoundedExponents σ n) = Nat.choose (Fintype.card σ+n) n := by
  rw [Fintype.card_congr (boundedEquiv σ n),card_exponents]
  simp
  congr 1
  omega

section Field
variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [Field k]

abbrev FieldPower (n : Nat) :=
  ((mX σ k)^n).restrictScalars k

def fieldLeading (n : Nat) : FieldPower (σ:=σ) (k:=k) n →ₗ[k]
    (Exponents σ n → k) where
  toFun f d := coeff d.1 f.1
  map_add' f g := by funext d; exact map_add (coeff d.1) f.1 g.1
  map_smul' a f := by funext d; exact map_smul (coeff d.1) a f.1

theorem fieldLeading_surjective (n : Nat) :
    Function.Surjective (fieldLeading (σ:=σ) (k:=k) n) := by
  classical
  intro a
  let f : MvPowerSeries σ k := fun d => if h : d.degree=n then a ⟨d,h⟩ else 0
  have hf : f ∈ (mX σ k)^n := mem_pow_of_lowZero n f fun d hd => by
    change (if h : d.degree=n then a ⟨d,h⟩ else 0) = 0
    rw [dif_neg (Nat.ne_of_lt hd)]
  refine ⟨⟨f,hf⟩,?_⟩
  funext d
  change (if h : d.1.degree=n then a ⟨d.1,h⟩ else 0) = a d
  rw [dif_pos d.2]

theorem fieldLeading_kernel (n : Nat) (f : FieldPower (σ:=σ) (k:=k) n) :
    fieldLeading n f = 0 ↔ f.1 ∈ (mX σ k)^(n+1) := by
  constructor
  · intro h
    apply mem_pow_of_lowZero
    intro d hd
    by_cases he : d.degree=n
    · exact congrFun h ⟨d,he⟩
    · exact lowZero_of_mem_pow n f.2 d (by omega)
  · intro h
    funext d
    exact lowZero_of_mem_pow (n+1) h d.1 (by rw [d.2]; omega)

abbrev fieldNext (n : Nat) : Submodule k (FieldPower (σ:=σ) (k:=k) n) :=
  (((mX σ k)^(n+1)).restrictScalars k).comap
    (FieldPower (σ:=σ) (k:=k) n).subtype

theorem fieldLeading_ker (n : Nat) :
    LinearMap.ker (fieldLeading (σ:=σ) (k:=k) n) = fieldNext n := by
  ext f
  exact fieldLeading_kernel n f

def fieldGradedEquiv (n : Nat) :
    (FieldPower (σ:=σ) (k:=k) n ⧸ fieldNext n) ≃ₗ[k]
      (Exponents σ n → k) :=
  (Submodule.quotEquivOfEq _ _ (fieldLeading_ker (σ:=σ) (k:=k) n).symm).trans
    ((fieldLeading n).quotKerEquivOfSurjective (fieldLeading_surjective n))

/-- The Hilbert function of the actual variable-adic degree quotient. -/
theorem field_hilbert (n : Nat) :
    Module.finrank k (FieldPower (σ:=σ) (k:=k) n ⧸ fieldNext n) =
      Nat.choose (Fintype.card σ+n-1) n := by
  rw [(fieldGradedEquiv (σ:=σ) (k:=k) n).finrank_eq,
    Module.finrank_fintype_fun_eq_card,card_exponents]
end Field

section Mixed
variable {σ A : Type*} [Fintype σ] [DecidableEq σ] [CommRing A]

/-- The weighted coefficient ideal records the exact mixed order. -/
def weighted (c : A) (n : Nat) : Ideal (MvPowerSeries σ A) where
  carrier := {s | ∀ d : σ →₀ Nat, coeff d s ∈ (Ideal.span {c})^(n-d.degree)}
  zero_mem' := by intro d; simp
  add_mem' := by
    intro a b ha hb d
    rw [map_add]
    exact Ideal.add_mem _ (ha d) (hb d)
  smul_mem' := by
    intro a b hb d
    change coeff d (a*b) ∈ (Ideal.span {c})^(n-d.degree)
    rw [coeff_mul]
    apply Ideal.sum_mem
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    have hd : p.2.degree ≤ d.degree := by
      rw [← he,map_add]
      omega
    exact Ideal.mul_mem_left _ _
      (Ideal.pow_le_pow_right (by omega : n-d.degree ≤ n-p.2.degree) (hb p.2))

theorem mixed_term_le (c : A) (n j : Nat) :
    (coefficientIdeal (σ:=σ) c)^j * (mX σ A)^(n-j) ≤ weighted c n := by
  rw [coefficientIdeal_pow]
  apply Ideal.span_singleton_mul_le_iff.mpr
  intro s hs d
  change coeff d (C (c^j)*s) ∈ (Ideal.span {c})^(n-d.degree)
  rw [coeff_C_mul]
  by_cases hd : d.degree < n-j
  · rw [lowZero_of_mem_pow _ hs d hd,mul_zero]
    exact Ideal.zero_mem _
  · have hj : n-d.degree ≤ j := by omega
    apply Ideal.pow_le_pow_right hj
    rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem mixed_pow_le_weighted (c : A) (n : Nat) :
    (mixedIdeal (σ:=σ) c)^n ≤ weighted c n := by
  rw [mixedIdeal,← Ideal.add_eq_sup,add_pow,Ideal.sum_eq_sup]
  apply Finset.sup_le
  intro j hj
  exact Ideal.mul_le_right.trans (mixed_term_le c n j)

/-- A coefficient in degree d below n must be divisible by c^(n-d).
Conversely, separate the finitely many low homogeneous degrees and the
tail. Every piece lies in the actual mixed n-th ideal power. -/
theorem mixed_mem_iff (c : A) (n : Nat) (s : MvPowerSeries σ A) :
    s ∈ (mixedIdeal (σ:=σ) c)^n ↔
      ∀ d : σ →₀ Nat, coeff d s ∈ (Ideal.span {c})^(n-d.degree) := by
  classical
  refine ⟨fun h => mixed_pow_le_weighted c n h,?_⟩
  intro h
  have hd (d : σ →₀ Nat) : c^(n-d.degree) ∣ coeff d s := by
    simpa only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using h d
  choose a ha using hd
  let q (j : Nat) : MvPowerSeries σ A := fun d => if d.degree=j then a d else 0
  let t (j : Nat) : MvPowerSeries σ A := C (c^(n-j))*q j
  have hq (j : Nat) : q j ∈ (mX σ A)^j := by
    apply mem_pow_of_lowZero
    intro d hd
    change (if d.degree=j then a d else 0) = 0
    rw [if_neg (Nat.ne_of_lt hd)]
  have ht (j : Nat) (hj : j < n) : t j ∈ (mixedIdeal (σ:=σ) c)^n := by
    have hc : C (c^(n-j)) ∈ (coefficientIdeal (σ:=σ) c)^(n-j) := by
      rw [coefficientIdeal_pow]
      exact Ideal.subset_span (Set.mem_singleton _)
    have h1 := Ideal.pow_right_mono (show coefficientIdeal (σ:=σ) c ≤ mixedIdeal c from le_sup_left)
      (n-j) hc
    have h2 := Ideal.pow_right_mono (show mX σ A ≤ mixedIdeal c from le_sup_right) j (hq j)
    have hh := Ideal.mul_mem_mul h1 h2
    rw [← pow_add,Nat.sub_add_cancel hj.le] at hh
    exact hh
  let p := ∑ j ∈ Finset.range n, t j
  have hp : p ∈ (mixedIdeal (σ:=σ) c)^n := by
    apply Ideal.sum_mem
    intro j hj
    exact ht j (Finset.mem_range.mp hj)
  have htail : s-p ∈ (mX σ A)^n := by
    apply mem_pow_of_lowZero
    intro d hd
    rw [map_sub,sub_eq_zero]
    change coeff d s = coeff d (∑ j ∈ Finset.range n, t j)
    rw [map_sum,Finset.sum_eq_single d.degree]
    · rw [show t d.degree = C (c^(n-d.degree))*q d.degree from rfl,coeff_C_mul]
      change coeff d s = c^(n-d.degree)*(if d.degree=d.degree then a d else 0)
      simpa using ha d
    · intro j hj hne
      rw [show t j = C (c^(n-j))*q j from rfl,coeff_C_mul]
      change c^(n-j)*(if d.degree=j then a d else 0) = 0
      rw [if_neg (Ne.symm hne),mul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr hd))
  have hh := Ideal.pow_right_mono (show mX σ A ≤ mixedIdeal c from le_sup_right) n htail
  simpa only [sub_add_cancel] using Ideal.add_mem _ hh hp
end Mixed

section Uniformizer
variable {σ A k : Type*} [Fintype σ] [DecidableEq σ]
  [CommRing A] [IsDomain A] [Field k]
  (c : A) (hc : c ≠ 0) (rho : A →+* k)
  (hr : RingHom.ker rho = Ideal.span {c})

abbrev MixedPower (n : Nat) := ↥((mixedIdeal (σ:=σ) c)^n)

def dividedCoeff (n : Nat) (s : MixedPower (σ:=σ) c n)
    (d : BoundedExponents σ n) : A :=
  Classical.choose (show c^(n-d.1.degree) ∣ coeff d.1 s.1 from by
    simpa only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using
      (mixed_mem_iff c n s.1).mp s.2 d.1)

theorem dividedCoeff_spec (n : Nat) (s : MixedPower (σ:=σ) c n)
    (d : BoundedExponents σ n) :
    coeff d.1 s.1 = c^(n-d.1.degree)*dividedCoeff c n s d :=
  Classical.choose_spec (show c^(n-d.1.degree) ∣ coeff d.1 s.1 from by
    simpa only [Ideal.span_singleton_pow,Ideal.mem_span_singleton] using
      (mixed_mem_iff c n s.1).mp s.2 d.1)

def mixedLeading (n : Nat) : MixedPower (σ:=σ) c n →+
    (BoundedExponents σ n → k) where
  toFun s d := rho (dividedCoeff c n s d)
  map_zero' := by
    funext d
    have h := dividedCoeff_spec c n (0 : MixedPower (σ:=σ) c n) d
    change 0 = c^(n-d.1.degree)*dividedCoeff c n 0 d at h
    have hz := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc)
    simp [hz]
  map_add' a b := by
    funext d
    have h := dividedCoeff_spec c n (a+b) d
    change coeff d.1 (a.1+b.1) = c^(n-d.1.degree)*dividedCoeff c n (a+b) d at h
    rw [map_add,dividedCoeff_spec c n a d,dividedCoeff_spec c n b d,← mul_add] at h
    have he := mul_left_cancel₀ (pow_ne_zero _ hc) h
    change rho (dividedCoeff c n (a+b) d) =
      rho (dividedCoeff c n a d)+rho (dividedCoeff c n b d)
    rw [← he,map_add]

theorem mixedLeading_surjective (hs : Function.Surjective rho) (n : Nat) :
    Function.Surjective (mixedLeading (σ:=σ) c hc rho n) := by
  classical
  intro v
  choose a ha using fun d : BoundedExponents σ n => hs (v d)
  let s : MvPowerSeries σ A := fun d =>
    if h : d.degree≤n then c^(n-d.degree)*a ⟨d,h⟩ else 0
  have hmem : s ∈ (mixedIdeal (σ:=σ) c)^n := by
    apply (mixed_mem_iff c n s).mpr
    intro d
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    change c^(n-d.degree) ∣
      (if h : d.degree≤n then c^(n-d.degree)*a ⟨d,h⟩ else 0)
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  refine ⟨⟨s,hmem⟩,?_⟩
  funext d
  have h := dividedCoeff_spec c n ⟨s,hmem⟩ d
  change (if h : d.1.degree≤n then c^(n-d.1.degree)*a ⟨d.1,h⟩ else 0) =
    c^(n-d.1.degree)*dividedCoeff c n ⟨s,hmem⟩ d at h
  rw [dif_pos d.2] at h
  have he := mul_left_cancel₀ (pow_ne_zero _ hc) h
  change rho (dividedCoeff c n ⟨s,hmem⟩ d) = v d
  rw [← he,ha]

theorem mixedLeading_kernel (n : Nat) (s : MixedPower (σ:=σ) c n) :
    mixedLeading c hc rho n s = 0 ↔ s.1 ∈ (mixedIdeal (σ:=σ) c)^(n+1) := by
  constructor
  · intro h
    apply (mixed_mem_iff c (n+1) s.1).mpr
    intro d
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    by_cases hd : d.degree≤n
    · let e : BoundedExponents σ n := ⟨d,hd⟩
      have hz : rho (dividedCoeff c n s e)=0 := congrFun h e
      have hdvd : c ∣ dividedCoeff c n s e := by
        rw [← Ideal.mem_span_singleton,← hr]
        exact hz
      obtain ⟨a,ha⟩ := hdvd
      have hpow : n+1-d.degree = (n-d.degree)+1 := by omega
      rw [dividedCoeff_spec c n s e,ha,hpow,pow_succ,mul_assoc]
      exact dvd_mul_right _ _
    · have he : n+1-d.degree=0 := by omega
      rw [he,pow_zero]
      exact one_dvd _
  · intro h
    funext d
    have hmem := (mixed_mem_iff c (n+1) s.1).mp h d.1
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hmem
    obtain ⟨a,ha⟩ := hmem
    have hpow : n+1-d.1.degree=(n-d.1.degree)+1 := by have := d.2; omega
    rw [dividedCoeff_spec c n s d,hpow,pow_succ,mul_assoc] at ha
    have he := mul_left_cancel₀ (pow_ne_zero _ hc) ha
    change rho (dividedCoeff c n s d)=0
    rw [he,map_mul]
    have hzero : rho c = 0 := RingHom.mem_ker.mp
      (hr.symm ▸ Ideal.subset_span (Set.mem_singleton c))
    rw [hzero,zero_mul]

/-- This is the actual quotient by the next mixed ideal power, expressed
as an additive quotient. The kernel theorem identifies the submodule
without replacing it by an unrelated formal vector space. -/
def mixedNext (n : Nat) : AddSubgroup (MixedPower (σ:=σ) c n) :=
  (((mixedIdeal (σ:=σ) c)^(n+1)).toAddSubgroup).comap
    ((mixedIdeal (σ:=σ) c)^n).toAddSubgroup.subtype

theorem mixedLeading_ker (n : Nat) :
    (mixedLeading (σ:=σ) c hc rho n).ker = mixedNext c n := by
  ext s
  exact mixedLeading_kernel c hc rho hr n s

def mixedGradedEquiv (hs : Function.Surjective rho) (n : Nat) :
    (MixedPower (σ:=σ) c n ⧸ mixedNext c n) ≃+
      (BoundedExponents σ n → k) :=
  (QuotientAddGroup.quotientAddEquivOfEq (mixedLeading_ker c hc rho hr n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      (mixedLeading_surjective c hc rho hs n))

theorem mixed_graded_card [Fintype k] (hs : Function.Surjective rho) (n : Nat) :
    Nat.card (MixedPower (σ:=σ) c n ⧸ mixedNext c n) =
      (Fintype.card k)^(Nat.choose (Fintype.card σ+n) n) := by
  rw [Nat.card_congr (mixedGradedEquiv c hc rho hr hs n).toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_fun,card_bounded]
end Uniformizer

theorem rational_hilbert (n : Nat) :
    Module.finrank Rat (FieldPower (σ:=Fin 151) (k:=Rat) n ⧸ fieldNext n) =
      Nat.choose (150+n) n := by
  rw [field_hilbert,Fintype.card_fin]
  congr 1
  omega

theorem special_hilbert (n : Nat) :
    Module.finrank (ZMod 3) (FieldPower (σ:=Fin 151) (k:=ZMod 3) n ⧸ fieldNext n) =
      Nat.choose (150+n) n := by
  rw [field_hilbert,Fintype.card_fin]
  congr 1
  omega

end
end Brent.Formal.PublicationHilbert
