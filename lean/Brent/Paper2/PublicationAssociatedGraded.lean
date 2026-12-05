import Brent.Formal.PublicationAssociatedGraded
import Brent.Paper2.PublicationFiniteJets

/-! Multiplicative, all-degree comparison of the associated graded
rings of the original rational and special marked local rings. -/
namespace Brent.Paper2.PublicationAssociatedGraded
open Brent.Formal Brent.Formal.PublicationAssociatedGraded
open IsLocalRing
open scoped BigOperators
noncomputable section

section Transfer
variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [IsLocalRing S]

def pull (e : AdicCompletion (maximalIdeal R) R ≃+* S) : R →+* S :=
  e.toRingHom.comp (algebraMap R (AdicCompletion (maximalIdeal R) R))

theorem map_extended (e : AdicCompletion (maximalIdeal R) R ≃+* S) :
    (PublicationHilbert.extendedMax (R:=R)).map e.toRingHom =
      maximalIdeal S := by
  letI : IsLocalRing (AdicCompletion (maximalIdeal R) R) := e.symm.isLocalRing
  rw [PublicationHilbert.extendedMax_eq_maximal]
  exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective

theorem map_extended_pow (e : AdicCompletion (maximalIdeal R) R ≃+* S)
    (n : Nat) :
    ((PublicationHilbert.extendedMax (R:=R))^n).map e.toRingHom =
      (maximalIdeal S)^n := by
  rw [Ideal.map_pow,map_extended e]

theorem mem_map_extended_pow (e : AdicCompletion (maximalIdeal R) R ≃+* S)
    (n : Nat) (x : AdicCompletion (maximalIdeal R) R) :
    e x ∈ (maximalIdeal S)^n ↔
      x ∈ (PublicationHilbert.extendedMax (R:=R))^n := by
  rw [← map_extended_pow e n]
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
    exact (e.injective he) ▸ hy
  · exact Ideal.mem_map_of_mem e.toRingHom

theorem pull_mem_iff (e : AdicCompletion (maximalIdeal R) R ≃+* S)
    (n : Nat) (r : R) :
    pull e r ∈ (maximalIdeal S)^n ↔ r ∈ (maximalIdeal R)^n := by
  change e (algebraMap R _ r) ∈ _ ↔ _
  rw [mem_map_extended_pow e n,← PublicationHilbert.completion_eval_kernel]
  change AdicCompletion.evalₐ (maximalIdeal R) n
    (AdicCompletion.of (maximalIdeal R) R r)=0 ↔ _
  rw [AdicCompletion.evalₐ_of,Ideal.Quotient.eq_zero_iff_mem]

/-- Exact density at every finite power, not just topological density
for a cofinal filtration. -/
theorem pull_dense (e : AdicCompletion (maximalIdeal R) R ≃+* S)
    (n : Nat) (s : S) :
    ∃ r : R, pull e r-s ∈ (maximalIdeal S)^n := by
  let x := e.symm s
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (maximalIdeal R) n x)
  refine ⟨r,?_⟩
  change e (algebraMap R _ r)-s ∈ _
  rw [← e.apply_symm_apply s,← map_sub,mem_map_extended_pow e n,
    ← PublicationHilbert.completion_eval_kernel]
  change AdicCompletion.evalₐ (maximalIdeal R) n
    (AdicCompletion.of (maximalIdeal R) R r-x)=0
  rw [map_sub,AdicCompletion.evalₐ_of,hr,sub_self]
end Transfer

section Field
variable {σ k : Type} [Fintype σ] [DecidableEq σ] [Field k]

/-- Exact homogeneous leading part of a power series. The finite
box is only a truncation device, not the grading. -/
def part (n : Nat) : MvPowerSeries σ k →ₗ[k] MvPolynomial σ k :=
  (MvPolynomial.homogeneousComponent n).comp
    (MvPowerSeries.trunc' k (box (n+1)))

theorem coeff_part (n : Nat) (f : MvPowerSeries σ k) (d : σ →₀ Nat) :
    (part n f).coeff d =
      if d.degree=n then MvPowerSeries.coeff d f else 0 := by
  rw [part,LinearMap.comp_apply,MvPolynomial.coeff_homogeneousComponent,
    MvPowerSeries.coeff_trunc']
  split_ifs with hd
  · rfl
  · exact False.elim (‹¬ d ≤ box (n+1)› (le_box (by omega)))
  · rfl

theorem part_homogeneous (n : Nat) (f : MvPowerSeries σ k) :
    (part n f).IsHomogeneous n :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

theorem part_one : part 0 (1 : MvPowerSeries σ k)=1 := by
  ext d
  rw [coeff_part,MvPowerSeries.coeff_one,MvPolynomial.coeff_one]
  by_cases hd : d=0
  · subst d
    simp
  · by_cases hdeg : d.degree=0
    · exact False.elim (hd (Finsupp.degree_eq_zero_iff.mp hdeg))
    · simp [hd,hdeg]

theorem part_mul (m n : Nat) (f g : MvPowerSeries σ k)
    (hf : f ∈ (mX σ k)^m) (hg : g ∈ (mX σ k)^n) :
    part (m+n) (f*g)=part m f * part n g := by
  classical
  ext d
  rw [coeff_part,MvPowerSeries.coeff_mul,MvPolynomial.coeff_mul]
  by_cases hd : d.degree=m+n
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro a ha
    have hdeg : a.1.degree+a.2.degree=m+n := by
      rw [← map_add,Finset.mem_antidiagonal.mp ha,hd]
    rw [coeff_part,coeff_part]
    by_cases h1 : a.1.degree=m
    · have h2 : a.2.degree=n := by omega
      rw [if_pos h1,if_pos h2]
    · by_cases hlt : a.1.degree<m
      · rw [lowZero_of_mem_pow m hf _ hlt,if_neg h1,zero_mul,zero_mul]
      · have hlt' : a.2.degree<n := by omega
        rw [lowZero_of_mem_pow n hg _ hlt',if_neg h1,zero_mul,mul_zero]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    rw [coeff_part,coeff_part]
    by_cases h1 : a.1.degree=m
    · have h2 : a.2.degree≠n := by
        intro h2
        apply hd
        rw [← Finset.mem_antidiagonal.mp ha,map_add,h1,h2]
      simp [h1,h2]
    · simp [h1]

theorem part_zero_iff (n : Nat) (f : MvPowerSeries σ k)
    (hf : f ∈ (mX σ k)^n) :
    part n f=0 ↔ f ∈ (mX σ k)^(n+1) := by
  constructor
  · intro h
    apply mem_pow_of_lowZero
    intro d hd
    by_cases he : d.degree=n
    · have hz := congrArg (MvPolynomial.coeff d) h
      simpa [coeff_part,he] using hz
    · exact lowZero_of_mem_pow n hf d (by omega)
  · intro h
    ext d
    rw [coeff_part,MvPolynomial.coeff_zero]
    split_ifs with hd
    · exact lowZero_of_mem_pow (n+1) h d (by omega)
    · rfl

theorem coe_homogeneous_mem (n : Nat) (p : MvPolynomial σ k)
    (hp : p.IsHomogeneous n) :
    (p : MvPowerSeries σ k) ∈ (mX σ k)^n := by
  apply mem_pow_of_lowZero
  intro d hd
  rw [MvPolynomial.coeff_coe]
  exact hp.coeff_eq_zero (by omega)

theorem part_coe (n : Nat) (p : MvPolynomial σ k)
    (hp : p.IsHomogeneous n) :
    part n (p : MvPowerSeries σ k)=p := by
  ext d
  rw [coeff_part,MvPolynomial.coeff_coe]
  split_ifs with hd
  · rfl
  · exact (hp.coeff_eq_zero hd).symm

variable {R : Type} [CommRing R] (I : Ideal R)
  (f : R →+* MvPowerSeries σ k)
  (hm : ∀ n r, f r ∈ (mX σ k)^n ↔ r ∈ I^n)
  (hd : ∀ n s, ∃ r, f r-s ∈ (mX σ k)^n)

def component (n : Nat) : ↥(I^n) →+ MvPolynomial σ k where
  toFun x := part n (f x.1)
  map_zero' := by simp
  map_add' a b := by
    change part n (f (a.1+b.1))=_
    rw [map_add,map_add]
    rfl

/-- A filtered dense map with exact inverse images of each power
induces the actual associated graded polynomial ring. -/
def fieldLeading : Leading I σ k where
  component := component I f
  homogeneous n x := part_homogeneous n _
  one := by
    change part 0 (f 1)=1
    rw [map_one,part_one]
  mul m n x y := by
    change part (m+n) (f (x.1*y.1))=part m (f x.1)*part n (f y.1)
    rw [map_mul]
    exact part_mul m n _ _ ((hm m _).mpr x.2) ((hm n _).mpr y.2)
  ker n x := by
    change part n (f x.1)=0 ↔ _
    rw [part_zero_iff n _ ((hm n _).mpr x.2),hm]
  onto n p hp := by
    obtain ⟨r,hr⟩ := hd (n+1) (p : MvPowerSeries σ k)
    have hsmall := Ideal.pow_le_pow_right (Nat.le_succ n) hr
    have hmem : f r ∈ (mX σ k)^n := by
      have h := Ideal.add_mem _ hsmall (coe_homogeneous_mem n p hp)
      simpa only [sub_add_cancel] using h
    refine ⟨⟨r,(hm n _).mp hmem⟩,?_⟩
    change part n (f r)=p
    have hz := (part_zero_iff n _ hsmall).mpr hr
    rw [map_sub,part_coe n p hp,sub_eq_zero] at hz
    exact hz

def completionLeading {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R]
    (e : AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries σ k) :
    Leading (maximalIdeal R) σ k :=
  fieldLeading _ (pull e)
    (fun n r => by
      rw [← FieldLocalCompletion.series_maximal_eq_variables]
      exact pull_mem_iff e n r)
    (fun n s => by
      rw [← FieldLocalCompletion.series_maximal_eq_variables]
      exact pull_dense e n s)
end Field

open PublicationHilbert (RationalLocal SpecialLocal)

def rationalAssociatedGraded :
    Associated (maximalIdeal RationalLocal) ≃+* MvPolynomial (Fin 151) Rat :=
  (completionLeading (Classical.choice FieldLocalCompletion.originalRationalCompletion)).ringEquiv

def specialAssociatedGraded :
    Associated (maximalIdeal SpecialLocal) ≃+* MvPolynomial (Fin 151) (ZMod 3) :=
  (completionLeading (Classical.choice FieldLocalCompletion.originalSpecialCompletion)).ringEquiv

theorem rational_graded (n : Nat) (x : ↥((maximalIdeal RationalLocal)^n)) :
    (rationalAssociatedGraded
      (Ideal.Quotient.mk _ (mon (maximalIdeal RationalLocal) n x))).IsHomogeneous n := by
  rw [rationalAssociatedGraded,Leading.ringEquiv_mon]
  exact Leading.homogeneous _ _ _

theorem special_graded (n : Nat) (x : ↥((maximalIdeal SpecialLocal)^n)) :
    (specialAssociatedGraded
      (Ideal.Quotient.mk _ (mon (maximalIdeal SpecialLocal) n x))).IsHomogeneous n := by
  rw [specialAssociatedGraded,Leading.ringEquiv_mon]
  exact Leading.homogeneous _ _ _

end
end Brent.Paper2.PublicationAssociatedGraded

#print axioms Brent.Paper2.PublicationAssociatedGraded.rationalAssociatedGraded
#print axioms Brent.Paper2.PublicationAssociatedGraded.specialAssociatedGraded
#print axioms Brent.Paper2.PublicationAssociatedGraded.rational_graded
#print axioms Brent.Paper2.PublicationAssociatedGraded.special_graded
