import Brent.Formal.PublicationAssociatedGraded
import Brent.Formal.PublicationHilbert

/-! Multiplicative mixed-adic leading forms, including the uniformizer
as a separate degree-one generator. The division of coefficients is
exact and uses the nonzero uniformizer only in the coefficient domain.
Every polynomial monomial is lifted to an actual series monomial. -/
namespace Brent.Formal.PublicationMixedGraded
open Brent.Formal.PublicationAssociatedGraded
open Brent.Formal.PublicationHilbert MixedAdicCompleteness Finsupp
open scoped BigOperators
noncomputable section

section Homogeneous
variable {τ k : Type*} [Fintype τ] [DecidableEq τ] [Field k]

def fromValues (n : Nat) : (Exponents τ n → k) →+ MvPolynomial τ k where
  toFun a := ∑ e : Exponents τ n, MvPolynomial.monomial e.1 (a e)
  map_zero' := by simp
  map_add' a b := by
    change (∑ e : Exponents τ n, MvPolynomial.monomial e.1 (a e+b e)) = _
    simp only [map_add,Finset.sum_add_distrib]
    rfl

theorem coeff_fromValues (n : Nat) (a : Exponents τ n → k) (e : τ →₀ Nat) :
    (fromValues n a).coeff e =
      if h : e.degree=n then a ⟨e,h⟩ else 0 := by
  classical
  change (MvPolynomial.coeff e
    (∑ d : Exponents τ n, MvPolynomial.monomial d.1 (a d)))=_
  rw [MvPolynomial.coeff_sum]
  by_cases he : e.degree=n
  · rw [dif_pos he,Finset.sum_eq_single (⟨e,he⟩ : Exponents τ n)]
    · simp
    · intro d _ hne
      rw [MvPolynomial.coeff_monomial,if_neg]
      intro h
      exact hne (Subtype.ext h)
    · simp
  · rw [dif_neg he]
    apply Finset.sum_eq_zero
    intro d _
    rw [MvPolynomial.coeff_monomial,if_neg]
    intro h
    exact he (h ▸ d.2)

theorem fromValues_homogeneous (n : Nat) (a : Exponents τ n → k) :
    (fromValues n a).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro d _
  exact MvPolynomial.isHomogeneous_monomial _ d.2

theorem fromValues_injective (n : Nat) :
    Function.Injective (fromValues (τ:=τ) (k:=k) n) := by
  intro a b hab
  funext d
  have h := congrArg (MvPolynomial.coeff d.1) hab
  simpa only [coeff_fromValues,dif_pos d.2] using h

theorem fromValues_of_homogeneous (n : Nat) (p : MvPolynomial τ k)
    (hp : p.IsHomogeneous n) :
    fromValues n (fun d => p.coeff d.1)=p := by
  ext d
  rw [coeff_fromValues]
  split_ifs with h
  · rfl
  · exact (hp.coeff_eq_zero h).symm
end Homogeneous

section Mixed
variable {σ A k : Type*} [Fintype σ] [DecidableEq σ]
  [CommRing A] [IsDomain A] [Field k]
  (c : A) (hc : c ≠ 0) (rho : A →+* k)
  (hr : RingHom.ker rho=Ideal.span {c})

abbrev J := mixedIdeal (σ:=σ) c
abbrev MP (n : Nat) := MixedPower (σ:=σ) c n

def reindex (n : Nat) : (BoundedExponents σ n → k) →+
    (Exponents (Option σ) n → k) where
  toFun a e := a ((boundedEquiv σ n).symm e)
  map_zero' := rfl
  map_add' _ _ := rfl

def component (n : Nat) : MP c n →+ MvPolynomial (Option σ) k :=
  (fromValues n).comp ((reindex (σ:=σ) n).comp (mixedLeading c hc rho n))

theorem component_coeff (n : Nat) (x : MP c n) (e : Exponents (Option σ) n) :
    (component c hc rho n x).coeff e.1 =
      rho (dividedCoeff c n x ((boundedEquiv σ n).symm e)) := by
  simp [component,reindex,coeff_fromValues,e.2,mixedLeading]

theorem component_homogeneous (n : Nat) (x : MP c n) :
    (component c hc rho n x).IsHomogeneous n :=
  fromValues_homogeneous n _

theorem component_ker (n : Nat) (x : MP c n) :
    component c hc rho n x=0 ↔ x.1 ∈ (J c)^(n+1) := by
  rw [← mixedLeading_kernel c hc rho hr n x]
  constructor
  · intro h
    funext d
    have hh := congrArg
      (MvPolynomial.coeff ((boundedEquiv σ n d).1)) h
    simpa [component_coeff, mixedLeading,
      (boundedEquiv σ n).symm_apply_apply d] using hh
  · intro h
    simp [component,h]

theorem component_onto (hs : Function.Surjective rho) (n : Nat)
    (p : MvPolynomial (Option σ) k) (hp : p.IsHomogeneous n) :
    ∃ x : MP c n, component c hc rho n x=p := by
  obtain ⟨x,hx⟩ := mixedLeading_surjective c hc rho hs n
    (fun d => p.coeff (boundedEquiv σ n d).1)
  refine ⟨x,?_⟩
  change fromValues n (reindex n (mixedLeading c hc rho n x))=p
  rw [hx]
  have he : reindex n (fun d : BoundedExponents σ n =>
      p.coeff (boundedEquiv σ n d).1) = fun e : Exponents (Option σ) n =>
        p.coeff e.1 := by
    funext e
    simp [reindex]
  rw [he,fromValues_of_homogeneous n p hp]

/-- Remove the extra exponent corresponding to the coefficient
uniformizer. -/
def physical (e : Option σ →₀ Nat) : σ →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (fun i => e (some i))

theorem physical_apply (e : Option σ →₀ Nat) (i : σ) :
    physical e i=e (some i) := by simp [physical]

theorem physical_add (e f : Option σ →₀ Nat) :
    physical (e+f)=physical e+physical f := by
  ext i
  simp [physical_apply]

theorem physical_degree (e : Option σ →₀ Nat) :
    e.degree=e none+(physical e).degree := by
  rw [Finsupp.degree_eq_sum,Fintype.sum_option,Finsupp.degree_eq_sum]
  simp [physical_apply]

def physicalBound (n : Nat) (e : Exponents (Option σ) n) :
    BoundedExponents σ n :=
  ⟨physical e.1,by have h := physical_degree e.1; rw [e.2] at h; omega⟩

theorem physicalBound_eq (n : Nat) (e : Exponents (Option σ) n) :
    physicalBound n e=(boundedEquiv σ n).symm e := by
  apply Subtype.ext
  ext i
  rfl

theorem exponent_uniformizer (n : Nat) (e : Exponents (Option σ) n) :
    n-(physical e.1).degree=e.1 none := by
  have h := physical_degree e.1
  rw [e.2] at h
  omega

def liftMonomial (e : Option σ →₀ Nat) (a : A) : MvPowerSeries σ A :=
  MvPowerSeries.monomial (physical e) (c^(e none)*a)

theorem liftMonomial_mem (n : Nat) (e : Exponents (Option σ) n) (a : A) :
    liftMonomial c e.1 a ∈ (J c)^n := by
  apply (mixed_mem_iff c n _).mpr
  intro d
  rw [liftMonomial,MvPowerSeries.coeff_monomial,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  split_ifs with h
  · rw [h,exponent_uniformizer n e]
    exact dvd_mul_right _ _
  · exact dvd_zero _

def gen (n : Nat) (e : Exponents (Option σ) n) (a : A) : MP c n :=
  ⟨liftMonomial c e.1 a,liftMonomial_mem c n e a⟩

theorem component_gen (n : Nat) (e : Exponents (Option σ) n) (a : A) :
    component c hc rho n (gen c n e a)=MvPolynomial.monomial e.1 (rho a) := by
  classical
  ext d
  by_cases hd : d.degree=n
  · let d' : Exponents (Option σ) n := ⟨d,hd⟩
    change (component c hc rho n (gen c n e a)).coeff d'.1=_
    rw [component_coeff,MvPolynomial.coeff_monomial,← physicalBound_eq]
    have h := dividedCoeff_spec c n (gen c n e a) (physicalBound n d')
    change MvPowerSeries.coeff (physical d) (liftMonomial c e.1 a) =
      c^(n-(physical d).degree)*dividedCoeff c n (gen c n e a) (physicalBound n d') at h
    rw [liftMonomial,MvPowerSeries.coeff_monomial] at h
    by_cases he : e.1=d
    · have hpd : physical d=physical e.1 := congrArg physical he.symm
      have hpow : n-(physical d).degree=e.1 none := by
        rw [hpd]
        exact exponent_uniformizer n e
      rw [if_pos hpd,hpow] at h
      have hv := mul_left_cancel₀ (pow_ne_zero _ hc) h
      rw [if_pos he,← hv]
    · have hp : physical d≠physical e.1 := by
        intro hpe
        have hsub : physicalBound n d'=physicalBound n e := Subtype.ext hpe
        rw [physicalBound_eq,physicalBound_eq] at hsub
        exact he (congrArg Subtype.val ((boundedEquiv σ n).symm.injective hsub).symm)
      rw [if_neg hp] at h
      have hv := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hc)
      rw [if_neg he,hv,map_zero]
  · rw [(component_homogeneous c hc rho n _).coeff_eq_zero hd,
      MvPolynomial.coeff_monomial,if_neg]
    intro h
    exact hd (h ▸ e.2)

def exponentAdd {m n : Nat} (e : Exponents (Option σ) m)
    (f : Exponents (Option σ) n) : Exponents (Option σ) (m+n) :=
  ⟨e.1+f.1,by rw [map_add,e.2,f.2]⟩

theorem gen_mul {m n : Nat} (e : Exponents (Option σ) m)
    (f : Exponents (Option σ) n) (a b : A) :
    powMul (J c) (gen c m e a) (gen c n f b) =
      gen c (m+n) (exponentAdd e f) (a*b) := by
  apply Subtype.ext
  change liftMonomial c e.1 a*liftMonomial c f.1 b =
    liftMonomial c (e.1+f.1) (a*b)
  rw [liftMonomial,liftMonomial,liftMonomial,
    MvPowerSeries.monomial_mul_monomial,physical_add,Finsupp.add_apply,pow_add]
  congr 1
  ring

theorem component_gen_mul {m n : Nat} (e : Exponents (Option σ) m)
    (f : Exponents (Option σ) n) (a b : A) :
    component c hc rho (m+n) (powMul (J c) (gen c m e a) (gen c n f b)) =
      component c hc rho m (gen c m e a)*component c hc rho n (gen c n f b) := by
  rw [gen_mul,component_gen,component_gen,component_gen,
    MvPolynomial.monomial_mul,map_mul]
  rfl

/-- Every leading form has an exact finite sum of series monomial
representatives. This is not a truncated approximation to multiplication. -/
def representative (n : Nat) (x : MP c n) : MP c n :=
  ∑ e : Exponents (Option σ) n,
    gen c n e (dividedCoeff c n x ((boundedEquiv σ n).symm e))

theorem component_representative (n : Nat) (x : MP c n) :
    component c hc rho n (representative c n x)=component c hc rho n x := by
  rw [representative,map_sum]
  simp_rw [component_gen]
  rfl

theorem representative_error (n : Nat) (x : MP c n) :
    x.1-(representative c n x).1 ∈ (J c)^(n+1) := by
  apply (component_ker c hc rho hr n (x-representative c n x)).mp
  rw [map_sub,component_representative,sub_self]

theorem powMul_add_left {m n : Nat} (x y : MP c m) (z : MP c n) :
    powMul (J c) (x+y) z=powMul (J c) x z+powMul (J c) y z :=
  Subtype.ext (add_mul _ _ _)

theorem powMul_add_right {m n : Nat} (x : MP c m) (y z : MP c n) :
    powMul (J c) x (y+z)=powMul (J c) x y+powMul (J c) x z :=
  Subtype.ext (mul_add _ _ _)

def mulLeft {m n : Nat} (z : MP c n) : MP c m →+ MP c (m+n) where
  toFun x := powMul (J c) x z
  map_zero' := Subtype.ext (zero_mul _)
  map_add' x y := powMul_add_left c x y z

def mulRight {m n : Nat} (x : MP c m) : MP c n →+ MP c (m+n) where
  toFun y := powMul (J c) x y
  map_zero' := Subtype.ext (mul_zero _)
  map_add' y z := powMul_add_right c x y z

theorem powMul_sum_left {ι : Type*} {m n : Nat} (s : Finset ι)
    (a : ι → MP c m) (y : MP c n) :
    powMul (J c) (∑ i ∈ s, a i) y = ∑ i ∈ s, powMul (J c) (a i) y :=
  map_sum (mulLeft c y) a s

theorem powMul_sum_right {ι : Type*} {m n : Nat} (s : Finset ι)
    (x : MP c m) (b : ι → MP c n) :
    powMul (J c) x (∑ i ∈ s, b i) = ∑ i ∈ s, powMul (J c) x (b i) :=
  map_sum (mulRight c x) b s

theorem representative_mul (m n : Nat) (x : MP c m) (y : MP c n) :
    component c hc rho (m+n)
        (powMul (J c) (representative c m x) (representative c n y)) =
      component c hc rho m (representative c m x)*
        component c hc rho n (representative c n y) := by
  classical
  unfold representative
  rw [powMul_sum_left,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [powMul_sum_right,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  exact component_gen_mul c hc rho _ _ _ _

theorem component_mul (m n : Nat) (x : MP c m) (y : MP c n) :
    component c hc rho (m+n) (powMul (J c) x y) =
      component c hc rho m x * component c hc rho n y := by
  let u := representative c m x
  let v := representative c n y
  have hx := representative_error c hc rho hr m x
  have hy := representative_error c hc rho hr n y
  have h1 := Ideal.mul_mem_mul hx y.2
  rw [← pow_add,show m+1+n=m+n+1 by omega] at h1
  have h2 := Ideal.mul_mem_mul u.2 hy
  rw [← pow_add,show m+(n+1)=m+n+1 by omega] at h2
  have he : x.1*y.1-u.1*v.1 ∈ (J c)^(m+n+1) := by
    rw [show x.1*y.1-u.1*v.1 =
      (x.1-u.1)*y.1+u.1*(y.1-v.1) by ring]
    exact Ideal.add_mem _ h1 h2
  have hh := (component_ker c hc rho hr (m+n)
    (powMul (J c) x y-powMul (J c) u v)).mpr he
  rw [map_sub,sub_eq_zero] at hh
  rw [hh,representative_mul,component_representative,component_representative]

theorem component_one :
    component c hc rho 0 (powOne (J c))=1 := by
  let e : Exponents (Option σ) 0 := ⟨0,by simp⟩
  have he : gen c 0 e 1=powOne (J c) := by
    apply Subtype.ext
    simp [gen,liftMonomial,e,physical,powOne]
  rw [← he,component_gen]
  simp [e]

def mixedModel (hs : Function.Surjective rho) :
    Leading (J c) (Option σ) k where
  component := component c hc rho
  homogeneous := component_homogeneous c hc rho
  one := component_one c hc rho
  mul := component_mul c hc rho hr
  ker := component_ker c hc rho hr
  onto := component_onto c hc rho hs
end Mixed

end
end Brent.Formal.PublicationMixedGraded
