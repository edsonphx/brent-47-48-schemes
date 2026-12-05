import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! The associated graded ring is the canonical Rees quotient
`R[It] / I R[It]`. This presentation retains multiplication of the
original ideal powers. A leading-coefficient comparison must prove
multiplicativity, homogeneity, its exact kernel, and surjectivity. -/

namespace Brent.Formal.PublicationAssociatedGraded
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]

abbrev Rees (I : Ideal R) := ↥(reesAlgebra I)

def extended (I : Ideal R) : Ideal (Rees I) :=
  I.map (algebraMap R (Rees I))

abbrev Associated (I : Ideal R) := Rees I ⧸ extended I

def mon (I : Ideal R) (n : Nat) (x : ↥(I^n)) : Rees I :=
  ⟨Polynomial.monomial n x.1, reesAlgebra.monomial_mem.mpr x.2⟩

def powMul (I : Ideal R) {m n : Nat}
    (x : ↥(I^m)) (y : ↥(I^n)) : ↥(I^(m+n)) :=
  ⟨x.1*y.1, by rw [pow_add]; exact Ideal.mul_mem_mul x.2 y.2⟩

def powOne (I : Ideal R) : ↥(I^0) := ⟨1, by simp⟩

theorem mon_add (I : Ideal R) (n : Nat) (x y : ↥(I^n)) :
    mon I n (x+y)=mon I n x+mon I n y := by
  apply Subtype.ext
  exact map_add (Polynomial.monomial n) x.1 y.1

theorem mon_zero (I : Ideal R) (n : Nat) :
    mon I n 0=0 := by
  apply Subtype.ext
  exact map_zero (Polynomial.monomial n)

theorem mon_mul (I : Ideal R) {m n : Nat}
    (x : ↥(I^m)) (y : ↥(I^n)) :
    mon I m x * mon I n y = mon I (m+n) (powMul I x y) := by
  apply Subtype.ext
  exact Polynomial.monomial_mul_monomial m n x.1 y.1

theorem mon_one (I : Ideal R) :
    mon I 0 (powOne I)=1 := by
  apply Subtype.ext
  simp [mon,powOne]

def atDegree (I : Ideal R) (p : Rees I) (n : Nat) : ↥(I^n) :=
  ⟨p.1.coeff n,p.2 n⟩

theorem rees_decompose (I : Ideal R) (p : Rees I) :
    (∑ n ∈ p.1.support, mon I n (atDegree I p n))=p := by
  apply Subtype.ext
  change (∑ n ∈ p.1.support, Polynomial.monomial n (p.1.coeff n))=p.1
  exact p.1.sum_monomial_eq

/-- A certificate for the actual associated graded ring. The kernel
condition is at every degree, not just a dimension or Hilbert count. -/
structure Leading (I : Ideal R) (σ k : Type*) [Field k] where
  component : ∀ n : Nat, ↥(I^n) →+ MvPolynomial σ k
  homogeneous : ∀ n x, (component n x).IsHomogeneous n
  one : component 0 (powOne I)=1
  mul : ∀ (m n : Nat) (x : ↥(I^m)) (y : ↥(I^n)),
    component (m+n) (powMul I x y) = component m x * component n y
  ker : ∀ n (x : ↥(I^n)), component n x=0 ↔ x.1 ∈ I^(n+1)
  onto : ∀ n (q : MvPolynomial σ k), q.IsHomogeneous n →
    ∃ x : ↥(I^n), component n x=q

namespace Leading
variable {I : Ideal R} {σ k : Type*} [Field k] (L : Leading I σ k)

def sumMap (p : Rees I) : MvPolynomial σ k :=
  ∑ n ∈ p.1.support, L.component n (atDegree I p n)

theorem sumMap_over (p : Rees I) (s : Finset Nat) (h : p.1.support ⊆ s) :
    L.sumMap p = ∑ n ∈ s, L.component n (atDegree I p n) := by
  classical
  apply Finset.sum_subset h
  intro n _ hn
  have hz : p.1.coeff n=0 := Polynomial.notMem_support_iff.mp hn
  have hx : atDegree I p n=0 := Subtype.ext hz
  rw [hx,map_zero]

def additive : Rees I →+ MvPolynomial σ k where
  toFun := L.sumMap
  map_zero' := by simp [sumMap]
  map_add' p q := by
    classical
    let s := p.1.support ∪ q.1.support
    rw [L.sumMap_over (p+q) s Polynomial.support_add,
      L.sumMap_over p s Finset.subset_union_left,
      L.sumMap_over q s Finset.subset_union_right, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have h : atDegree I (p+q) n = atDegree I p n+atDegree I q n :=
      Subtype.ext (Polynomial.coeff_add _ _ _)
    rw [h,map_add]

@[simp] theorem additive_mon (n : Nat) (x : ↥(I^n)) :
    L.additive (mon I n x)=L.component n x := by
  classical
  change L.sumMap (mon I n x)=_
  rw [L.sumMap_over _ {n} (Polynomial.support_monomial' n x.1),Finset.sum_singleton]
  congr 1
  apply Subtype.ext
  exact Polynomial.coeff_monomial_same n x.1

/-- Multiplication is checked on homogeneous representatives and then
extended additively to arbitrary Rees elements. -/
theorem additive_mul (p q : Rees I) :
    L.additive (p*q)=L.additive p*L.additive q := by
  classical
  have hm (i : Nat) (x : ↥(I^i)) :
      L.additive (mon I i x*q)=L.additive (mon I i x)*L.additive q := by
    calc
      _ = L.additive (mon I i x *
          ∑ j ∈ q.1.support, mon I j (atDegree I q j)) :=
        congrArg (fun z => L.additive (mon I i x*z)) (rees_decompose I q).symm
      _ = ∑ j ∈ q.1.support,
          L.additive (mon I i x * mon I j (atDegree I q j)) := by
        rw [Finset.mul_sum,map_sum]
      _ = ∑ j ∈ q.1.support,
          L.additive (mon I i x)*L.additive (mon I j (atDegree I q j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [mon_mul,additive_mon,additive_mon,additive_mon]
        exact L.mul i j _ _
      _ = _ := by rw [← Finset.mul_sum,← map_sum,rees_decompose]
  calc
    _ = L.additive ((∑ i ∈ p.1.support, mon I i (atDegree I p i))*q) :=
      congrArg (fun z => L.additive (z*q)) (rees_decompose I p).symm
    _ = ∑ i ∈ p.1.support, L.additive (mon I i (atDegree I p i)*q) := by
      rw [Finset.sum_mul,map_sum]
    _ = ∑ i ∈ p.1.support, L.additive (mon I i (atDegree I p i))*L.additive q := by
      exact Finset.sum_congr rfl (fun i _ => hm i _)
    _ = _ := by rw [← Finset.sum_mul,← map_sum,rees_decompose]

def hom : Rees I →+* MvPolynomial σ k :=
  { L.additive with
    map_one' := by rw [← mon_one I,L.additive_mon]; exact L.one
    map_mul' := L.additive_mul }

@[simp] theorem hom_mon (n : Nat) (x : ↥(I^n)) :
    L.hom (mon I n x)=L.component n x := L.additive_mon n x

theorem hom_coeff (p : Rees I) (d : σ →₀ Nat) :
    (L.hom p).coeff d = (L.component d.degree (atDegree I p d.degree)).coeff d := by
  classical
  let s := insert d.degree p.1.support
  change (L.sumMap p).coeff d=_
  rw [L.sumMap_over p s (Finset.subset_insert _ _),MvPolynomial.coeff_sum]
  apply Finset.sum_eq_single d.degree
  · intro n _ hn
    exact (L.homogeneous n _).coeff_eq_zero (Ne.symm hn)
  · intro hn
    exact (hn (Finset.mem_insert_self _ _)).elim

theorem hom_zero_iff (p : Rees I) :
    L.hom p=0 ↔ ∀ n, p.1.coeff n ∈ I^(n+1) := by
  constructor
  · intro hp n
    apply (L.ker n (atDegree I p n)).mp
    ext d
    by_cases hd : d.degree=n
    · have h := congrArg (MvPolynomial.coeff d) hp
      rw [L.hom_coeff,hd] at h
      exact h
    · rw [(L.homogeneous n _).coeff_eq_zero hd,MvPolynomial.coeff_zero]
  · intro hp
    ext d
    rw [L.hom_coeff,(L.ker _ _).mpr (hp d.degree),MvPolynomial.coeff_zero]
    
theorem hom_surjective : Function.Surjective L.hom := by
  classical
  intro p
  have hs (d : σ →₀ Nat) : ∃ x : ↥(I^d.degree),
      L.component d.degree x=MvPolynomial.monomial d (p.coeff d) :=
    L.onto _ _ (MvPolynomial.isHomogeneous_monomial _ rfl)
  choose x hx using hs
  refine ⟨∑ d ∈ p.support, mon I d.degree (x d),?_⟩
  rw [map_sum]
  simp_rw [hom_mon,hx]
  exact p.support_sum_monomial_coeff

/-- Every element of I^(n+1) in degree n is in the extended ideal,
using I * I^n rather than a dimension argument. -/
theorem mon_mem_extended (n : Nat) (x : ↥(I^n)) (hx : x.1 ∈ I^(n+1)) :
    mon I n x ∈ extended I := by
  let J := extended I
  have hmono (a : R) (ha : a ∈ I^(n+1)) :
      ∃ h : a ∈ I^n, mon I n ⟨a,h⟩ ∈ J := by
    rw [pow_succ'] at ha
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro r hr s hs
      have ht : r*s ∈ I^n := Ideal.mul_mem_left _ r hs
      refine ⟨ht,?_⟩
      have he : mon I n ⟨r*s,ht⟩ =
          (algebraMap R (Rees I) r) * mon I n ⟨s,hs⟩ := by
        apply Subtype.ext
        change Polynomial.monomial n (r*s)=Polynomial.C r*Polynomial.monomial n s
        rw [← Polynomial.monomial_zero_left,Polynomial.monomial_mul_monomial,zero_add]
      rw [he]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hr)
    · intro a b ha hb
      obtain ⟨ha',ha⟩ := ha
      obtain ⟨hb',hb⟩ := hb
      refine ⟨Ideal.add_mem _ ha' hb',?_⟩
      change mon I n (⟨a,ha'⟩+⟨b,hb'⟩) ∈ J
      rw [mon_add]
      exact Ideal.add_mem _ ha hb
  obtain ⟨h,hh⟩ := hmono x.1 hx
  exact hh

theorem hom_ker : RingHom.ker L.hom = extended I := by
  apply le_antisymm
  · intro p hp
    have hz := (L.hom_zero_iff p).mp (RingHom.mem_ker.mp hp)
    rw [← rees_decompose I p]
    exact Ideal.sum_mem _ fun n _ => mon_mem_extended (I:=I) n _ (hz n)
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change L.hom (algebraMap R (Rees I) r)=0
    have h : (algebraMap R (Rees I) r) = mon I 0 ⟨r,by simp⟩ := by
      apply Subtype.ext
      exact (Polynomial.monomial_zero_left r).symm
    rw [h,hom_mon]
    exact (L.ker 0 _).mpr (by simpa using hr)

def ringEquiv : Associated I ≃+* MvPolynomial σ k :=
  (Ideal.quotEquivOfEq L.hom_ker.symm).trans
    (L.hom.quotientKerEquivOfSurjective L.hom_surjective)

/-- The actual degree-n representative maps to its homogeneous
polynomial, so the ring equivalence respects the grading. -/
theorem ringEquiv_mon (n : Nat) (x : ↥(I^n)) :
    L.ringEquiv (Ideal.Quotient.mk _ (mon I n x)) = L.component n x := by
  simp [ringEquiv]

section Transport
variable {S : Type*} [CommRing S] {J : Ideal S}
  (f : R →+* S) (hf : ∀ n r, f r ∈ J^n ↔ r ∈ I^n)
  (hd : ∀ n s, ∃ r, f r-s ∈ J^n)

/-- The map on each actual ideal power. -/
def powerMap (n : Nat) : ↥(I^n) →+ ↥(J^n) where
  toFun x := ⟨f x.1,(hf n _).mpr x.2⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' a b := Subtype.ext (map_add f a.1 b.1)

variable (M : Leading J σ k)

/-- A map inducing exact, surjective comparisons at every finite
level transports the multiplication and the kernel of the leading
forms to the original ring. -/
def pullback : Leading I σ k where
  component n := (M.component n).comp (powerMap f hf n)
  homogeneous n x := M.homogeneous n _
  one := by
    change M.component 0 (powerMap f hf 0 (powOne I))=1
    have h : powerMap f hf 0 (powOne I)=powOne J := Subtype.ext (map_one f)
    rw [h,M.one]
  mul m n x y := by
    change M.component (m+n) (powerMap f hf (m+n) (powMul I x y)) =
      M.component m (powerMap f hf m x)*M.component n (powerMap f hf n y)
    have h : powerMap f hf (m+n) (powMul I x y) =
        powMul J (powerMap f hf m x) (powerMap f hf n y) :=
      Subtype.ext (map_mul f x.1 y.1)
    rw [h,M.mul]
  ker n x := by
    change M.component n (powerMap f hf n x)=0 ↔ _
    rw [M.ker]
    exact hf (n+1) x.1
  onto n p hp := by
    obtain ⟨y,hy⟩ := M.onto n p hp
    obtain ⟨r,hr⟩ := hd (n+1) y.1
    have hsmall := Ideal.pow_le_pow_right (Nat.le_succ n) hr
    have hm : f r ∈ J^n := by
      have h := Ideal.add_mem _ hsmall y.2
      simpa only [sub_add_cancel] using h
    let x : ↥(I^n) := ⟨r,(hf n r).mp hm⟩
    refine ⟨x,?_⟩
    have hz := (M.ker n (powerMap f hf n x-y)).mpr hr
    rw [map_sub,sub_eq_zero,hy] at hz
    exact hz
end Transport

end Leading

end
end Brent.Formal.PublicationAssociatedGraded
