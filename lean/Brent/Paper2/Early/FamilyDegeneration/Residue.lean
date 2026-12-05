import Brent.Paper2.Early.FamilyDegeneration.PrimitiveChart
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Small residue calculus for arbitrary valuation subrings.
This is independent of the large receiving-component machinery. -/
namespace Brent.Paper2.Early.FamilyDegeneration.Residue
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
variable {K : Type*} [Field K] (R : ValuationSubring K)

abbrev k := IsLocalRing.ResidueField R

def At (x : K) (q : k R) : Prop :=
  ∃ a : R, (a : K) = x ∧ IsLocalRing.residue R a = q

def Regular (x : K) : Prop := ∃ q : k R, At R x q

theorem at_mem {x : K} {q : k R} (h : At R x q) : x ∈ R := by
  obtain ⟨a,rfl,_⟩ := h
  exact a.property

theorem regular_of_mem {x : K} (h : x ∈ R) : Regular R x :=
  ⟨IsLocalRing.residue R ⟨x,h⟩,⟨x,h⟩,rfl,rfl⟩

theorem at_unique {x : K} {a b : k R} (ha : At R x a) (hb : At R x b) : a = b := by
  obtain ⟨u,hu,hur⟩ := ha
  obtain ⟨v,hv,hvr⟩ := hb
  have he : u = v := Subtype.ext (hu.trans hv.symm)
  exact hur.symm.trans (he.symm ▸ hvr)

theorem at_zero : At R 0 0 := ⟨0,rfl,map_zero _⟩
theorem at_one : At R 1 1 := ⟨1,rfl,map_one _⟩
theorem at_int (n : ℤ) : At R (n : K) (n : k R) :=
  ⟨(n : R),map_intCast R.toSubring.subtype n,map_intCast _ n⟩
theorem at_nat (n : ℕ) : At R (n : K) (n : k R) :=
  ⟨(n : R),map_natCast R.toSubring.subtype n,map_natCast _ n⟩

theorem at_add {x y : K} {a b : k R} (hx : At R x a) (hy : At R y b) :
    At R (x+y) (a+b) := by
  obtain ⟨u,hu,hur⟩ := hx
  obtain ⟨v,hv,hvr⟩ := hy
  exact ⟨u+v,by change (u:K)+(v:K)=_; rw [hu,hv],by rw [map_add,hur,hvr]⟩

theorem at_neg {x : K} {a : k R} (hx : At R x a) : At R (-x) (-a) := by
  obtain ⟨u,hu,hur⟩ := hx
  exact ⟨-u,by change -(u:K)=_; rw [hu],by rw [map_neg,hur]⟩

theorem at_sub {x y : K} {a b : k R} (hx : At R x a) (hy : At R y b) :
    At R (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using at_add R hx (at_neg R hy)

theorem at_mul {x y : K} {a b : k R} (hx : At R x a) (hy : At R y b) :
    At R (x*y) (a*b) := by
  obtain ⟨u,hu,hur⟩ := hx
  obtain ⟨v,hv,hvr⟩ := hy
  exact ⟨u*v,by change (u:K)*(v:K)=_; rw [hu,hv],by rw [map_mul,hur,hvr]⟩

theorem at_pow {x : K} {a : k R} (hx : At R x a) (n : ℕ) : At R (x^n) (a^n) := by
  obtain ⟨u,hu,hur⟩ := hx
  exact ⟨u^n,by change (u:K)^n=_; rw [hu],by rw [map_pow,hur]⟩

theorem at_nonzero {x : K} {a : k R} (hx : At R x a) (ha : a ≠ 0) : x ≠ 0 := by
  intro hz
  rw [hz] at hx
  exact ha (at_unique R hx (at_zero R))

theorem at_inv {x : K} {a : k R} (hx : At R x a) (ha : a ≠ 0) :
    At R x⁻¹ a⁻¹ := by
  obtain ⟨u,hu,hur⟩ := hx
  have hunit : IsUnit u := (IsLocalRing.residue_ne_zero_iff_isUnit u).mp (hur.symm ▸ ha)
  let v := hunit.unit
  have hv : (v : R) = u := hunit.unit_spec
  refine ⟨↑v⁻¹,?_,?_⟩
  · have e := congrArg R.toSubring.subtype (Units.mul_inv v)
    rw [map_mul,map_one,hv,hu] at e
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using e)
  · have e := congrArg (IsLocalRing.residue R) (Units.mul_inv v)
    rw [map_mul,map_one,hv,hur] at e
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using e)

theorem at_div {x y : K} {a b : k R} (hx : At R x a) (hy : At R y b) (hb : b ≠ 0) :
    At R (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using at_mul R hx (at_inv R hy hb)

theorem at_sum {I : Type*} (s : Finset I) (x : I → K) (q : I → k R)
    (h : ∀ i ∈ s, At R (x i) (q i)) : At R (∑ i ∈ s,x i) (∑ i ∈ s,q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using at_zero R
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact at_add R (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem at_nonunit_iff {x : K} {q : k R} (hx : At R x q) :
    x ∈ R.nonunits ↔ q = 0 := by
  obtain ⟨a,ha,hr⟩ := hx
  rw [← ha,← hr,R.coe_mem_nonunits_iff,IsLocalRing.residue_eq_zero_iff]

theorem at_inverse_zero (x : K) (hx : x ∉ R) : At R x⁻¹ 0 := by
  have hm : x⁻¹ ∈ R.nonunits := R.inv_mem_nonunits_iff.mpr (Or.inr hx)
  obtain ⟨q,hq⟩ := regular_of_mem R (R.nonunits_subset hm)
  have hz := (at_nonunit_iff R hq).mp hm
  exact hz ▸ hq

theorem at_unit_residue {x : K} {q : k R} (hx : At R x q) (hi : x⁻¹ ∈ R)
    (hn : x ≠ 0) : q ≠ 0 := by
  intro hz
  have hm := (at_nonunit_iff R hx).mpr hz
  rcases R.mem_nonunits_iff_or.mp hm with h | h
  · exact hn h
  · exact h hi

theorem at_eval {x : K} {q : k R} (hx : At R x q) (p : Coeffs) :
    At R (eval x p) (eval q p) := by
  induction p with
  | nil => exact at_zero R
  | cons a p ih => exact at_add R (at_int R a) (at_mul R hx ih)

theorem regular_sum {I : Type*} (s : Finset I) (x : I → K)
    (h : ∀ i ∈ s, Regular R (x i)) : Regular R (∑ i ∈ s,x i) :=
  regular_of_mem R (R.toSubring.sum_mem (fun i hi => at_mem R (Classical.choose_spec (h i hi))))

theorem regular_mul {x y : K} (hx : Regular R x) (hy : Regular R y) : Regular R (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨_,at_mul R ha hb⟩

theorem scalar_of_primitive {x a : K} {q : k R} (hx : At R x q) (hq : q ≠ 0)
    (ha : Regular R (a*x)) : Regular R a := by
  obtain ⟨b,hb⟩ := ha
  have e : (a*x)/x = a := by field_simp [at_nonzero R hx hq]
  exact ⟨b/q,e ▸ at_div R hb hx hq⟩

/-- Product-one (or any unit product) of integral scalars makes each
residue scalar nonzero. -/
theorem three_scalars {a b c : K} {q : k R}
    (ha : Regular R a) (hb : Regular R b) (hc : Regular R c)
    (hp : At R (a*b*c) q) (hq : q ≠ 0) :
    ∃ a0 b0 c0 : k R, At R a a0 ∧ At R b b0 ∧ At R c c0 ∧
      a0 ≠ 0 ∧ b0 ≠ 0 ∧ c0 ≠ 0 := by
  obtain ⟨a0,ha0⟩ := ha
  obtain ⟨b0,hb0⟩ := hb
  obtain ⟨c0,hc0⟩ := hc
  have e := at_unique R (at_mul R (at_mul R ha0 hb0) hc0) hp
  refine ⟨a0,b0,c0,ha0,hb0,hc0,?_,?_,?_⟩
  · intro h; rw [h,zero_mul,zero_mul] at e; exact hq e.symm
  · intro h; rw [h,mul_zero,zero_mul] at e; exact hq e.symm
  · intro h; rw [h,mul_zero] at e; exact hq e.symm

def MatAt {I J : Type*} (A : Matrix I J K) (B : Matrix I J (k R)) : Prop :=
  ∀ i j, At R (A i j) (B i j)

theorem matAt_mul {I J L : Type*} [Fintype J]
    {A : Matrix I J K} {B : Matrix J L K}
    {A0 : Matrix I J (k R)} {B0 : Matrix J L (k R)}
    (ha : MatAt R A A0) (hb : MatAt R B B0) : MatAt R (A*B) (A0*B0) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact at_sum R Finset.univ _ _ (fun k _ => at_mul R (ha i k) (hb k j))

theorem matAt_smul {I J : Type*} {A : Matrix I J K} {B : Matrix I J (k R)}
    {a : K} {b : k R} (ha : At R a b) (hA : MatAt R A B) :
    MatAt R (a • A) (b • B) := fun i j => at_mul R ha (hA i j)

theorem matAt_one {I : Type*} [DecidableEq I] :
    MatAt R (1 : Matrix I I K) (1 : Matrix I I (k R)) := by
  intro i j
  by_cases h : i=j
  · simpa [Matrix.one_apply,h] using at_one R
  · simpa [Matrix.one_apply,h] using at_zero R

theorem matAt_unique {I J : Type*} {A : Matrix I J K} {B C : Matrix I J (k R)}
    (hb : MatAt R A B) (hc : MatAt R A C) : B = C := by
  ext i j
  exact at_unique R (hb i j) (hc i j)

theorem matAt_exists {I J : Type*} (A : Matrix I J K)
    (h : ∀ i j, A i j ∈ R) : ∃ B : Matrix I J (k R), MatAt R A B :=
  ⟨fun i j => IsLocalRing.residue R ⟨A i j,h i j⟩,fun i j => ⟨⟨A i j,h i j⟩,rfl,rfl⟩⟩

theorem matAt_inverse_pair {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I K} {A0 B0 : Matrix I I (k R)}
    (ha : MatAt R A A0) (hb : MatAt R B B0)
    (hab : A*B=1) (hba : B*A=1) : A0*B0=1 ∧ B0*A0=1 := by
  have h1 := matAt_mul R ha hb
  have h2 := matAt_mul R hb ha
  rw [hab] at h1
  rw [hba] at h2
  exact ⟨matAt_unique R h1 (matAt_one R),matAt_unique R h2 (matAt_one R)⟩

end Brent.Paper2.Early.FamilyDegeneration.Residue
