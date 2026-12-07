import Brent.Paper2.Nonlinear.EtaArchive
import Brent.Paper2.Spectral.FormalGraphRecovery
import Mathlib.RingTheory.Localization.FractionRing

/-! A regular value over a general coefficient field, with its exact
residue. Used for specialization at the generic graph zero section, where the
residue field is the graph function field, rather than the rationals.
All divisions in the physical rational formulas are lifted
through units; no inverse of a vanishing series is introduced. -/
namespace Brent.Paper2.Nonlinear.RegularOver
open scoped BigOperators
variable {R F k : Type*} [CommRing R] [Field F] [Field k]
local instance : DecidableEq F := Classical.decEq F

structure Context (R F k : Type*) [CommRing R] [Field F] [Field k] where
  emb : R →+* F
  mark : R →+* k
  inj : Function.Injective emb
  unit : ∀ x : R, mark x ≠ 0 → IsUnit x

variable (C : Context R F k)

def At (x : F) (q : k) : Prop :=
  ∃ r : R, C.emb r=x ∧ C.mark r=q

theorem ofRing (r : R) : At C (C.emb r) (C.mark r) := ⟨r,rfl,rfl⟩

theorem zero : At C 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem one : At C 1 1 := ⟨1,map_one _,map_one _⟩
theorem nat (n : Nat) : At C (n : F) (n : k) :=
  ⟨(n : R),map_natCast _ _,map_natCast _ _⟩
theorem int (n : Int) : At C (n : F) (n : k) :=
  ⟨(n : R),map_intCast _ _,map_intCast _ _⟩

theorem add {x y : F} {a b : k} (hx : At C x a) (hy : At C y b) :
    At C (x+y) (a+b) := by
  obtain ⟨r,hr,hm⟩ := hx
  obtain ⟨s,hs,hn⟩ := hy
  exact ⟨r+s,by rw [map_add,hr,hs],by rw [map_add,hm,hn]⟩

theorem neg {x : F} {a : k} (hx : At C x a) : At C (-x) (-a) := by
  obtain ⟨r,hr,hm⟩ := hx
  exact ⟨-r,by rw [map_neg,hr],by rw [map_neg,hm]⟩

theorem sub {x y : F} {a b : k} (hx : At C x a) (hy : At C y b) :
    At C (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using add C hx (neg C hy)

theorem mul {x y : F} {a b : k} (hx : At C x a) (hy : At C y b) :
    At C (x*y) (a*b) := by
  obtain ⟨r,hr,hm⟩ := hx
  obtain ⟨s,hs,hn⟩ := hy
  exact ⟨r*s,by rw [map_mul,hr,hs],by rw [map_mul,hm,hn]⟩

theorem pow {x : F} {a : k} (hx : At C x a) (n : Nat) :
    At C (x^n) (a^n) := by
  obtain ⟨r,hr,hm⟩ := hx
  exact ⟨r^n,by rw [map_pow,hr],by rw [map_pow,hm]⟩

theorem inv {x : F} {a : k} (hx : At C x a) (ha : a≠0) :
    At C x⁻¹ a⁻¹ := by
  obtain ⟨r,hr,hm⟩ := hx
  let u := (C.unit r (hm.symm ▸ ha)).unit
  have hu : (u : R)=r := (C.unit r (hm.symm ▸ ha)).unit_spec
  have he : C.emb (u : R)=x := by rw [hu,hr]
  have hq : C.mark (u : R)=a := by rw [hu,hm]
  refine ⟨↑u⁻¹,?_,?_⟩
  · have h := congrArg C.emb (Units.mul_inv u)
    rw [map_mul,he,map_one] at h
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)
  · have h := congrArg C.mark (Units.mul_inv u)
    rw [map_mul,hq,map_one] at h
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)

theorem div {x y : F} {a b : k} (hx : At C x a) (hy : At C y b)
    (hb : b≠0) : At C (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using mul C hx (inv C hy hb)

theorem sum {I : Type*} (s : Finset I) (x : I → F) (q : I → k)
    (h : ∀ i ∈ s, At C (x i) (q i)) :
    At C (∑ i ∈ s,x i) (∑ i ∈ s,q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add C (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def MatAt {I J : Type*} (A : Matrix I J F) (B : Matrix I J k) : Prop :=
  ∀ i j, At C (A i j) (B i j)

theorem matrix_lift {I J : Type*} {A : Matrix I J F} {B : Matrix I J k}
    (h : MatAt C A B) :
    ∃ M : Matrix I J R, M.map C.emb=A ∧ M.map C.mark=B := by
  classical
  let M : Matrix I J R := fun i j => Classical.choose (h i j)
  refine ⟨M,?_,?_⟩
  · ext i j; exact (Classical.choose_spec (h i j)).1
  · ext i j; exact (Classical.choose_spec (h i j)).2

theorem matrix_of_lift {I J : Type*} {A : Matrix I J F} {B : Matrix I J k}
    (M : Matrix I J R) (ha : M.map C.emb=A) (hb : M.map C.mark=B) :
    MatAt C A B := fun i j => ⟨M i j,
      congrFun (congrFun ha i) j,congrFun (congrFun hb i) j⟩

theorem matrix_mul {I J L : Type*} [Fintype J]
    {A : Matrix I J F} {B : Matrix J L F}
    {A₀ : Matrix I J k} {B₀ : Matrix J L k}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A*B) (A₀*B₀) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact sum C Finset.univ _ _ (fun k _ => mul C (ha i k) (hb k j))

theorem matrix_smul {I J : Type*} {x : F} {q : k}
    {A : Matrix I J F} {B : Matrix I J k}
    (hx : At C x q) (hA : MatAt C A B) : MatAt C (x • A) (q • B) := by
  intro i j
  exact mul C hx (hA i j)

theorem matrix_add {I J : Type*}
    {A B : Matrix I J F} {A₀ B₀ : Matrix I J k}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A+B) (A₀+B₀) := fun i j => add C (ha i j) (hb i j)

theorem matrix_sub {I J : Type*}
    {A B : Matrix I J F} {A₀ B₀ : Matrix I J k}
    (ha : MatAt C A A₀) (hb : MatAt C B B₀) :
    MatAt C (A-B) (A₀-B₀) := fun i j => sub C (ha i j) (hb i j)

theorem matrix_one {I : Type*} [DecidableEq I] :
    MatAt C (1 : Matrix I I F) (1 : Matrix I I k) := by
  intro i j
  by_cases h : i=j
  · simp [Matrix.one_apply,h,one]
  · simp [Matrix.one_apply,h,zero]

theorem matrix_zero {I J : Type*} :
    MatAt C (0 : Matrix I J F) (0 : Matrix I J k) := fun _ _ => zero C

theorem matrix_inv {n : Nat}
    {A : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin n) (Fin n) k}
    (h : MatAt C A B) (hd : B.det≠0) :
    MatAt C (Receiving.inv A) (Receiving.inv B) := by
  classical
  obtain ⟨M,he,hm⟩ := matrix_lift C h
  have hu : IsUnit M.det := C.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]
    exact hd)
  let U := ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit
  have hv : (U : Matrix (Fin n) (Fin n) R)=M :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit_spec
  have hleft : (↑U⁻¹ : Matrix (Fin n) (Fin n) R)*M=1 := by
    rw [← hv,Units.inv_mul]
  have he' := congrArg (fun N : Matrix (Fin n) (Fin n) R => N.map C.emb) hleft
  have hm' := congrArg (fun N : Matrix (Fin n) (Fin n) R => N.map C.mark) hleft
  rw [Matrix.map_mul,he,Matrix.map_one] at he'
  rw [Matrix.map_mul,hm,Matrix.map_one] at hm'
  exact matrix_of_lift C (↑U⁻¹) (Receiving.inv_of_left A _ he').symm
    (Receiving.inv_of_left B _ hm').symm

theorem cache {n m : Nat} {A : Matrix (Fin n) (Fin m) F}
    {B : Matrix (Fin n) (Fin m) k} (h : MatAt C A B) :
    MatAt C (Receiving.cache A) (Receiving.cache B) := by
  simpa only [Receiving.cache_eq] using h

/-- A regular value with zero image has zero residue and zero lift.
This is the exact descent step for full-field identities. -/
theorem zero_lift {x : R} (h : C.emb x=0) : x=0 :=
  C.inj (by simpa using h)

noncomputable def lift {x : F} {q : k} (h : At C x q) : R :=
  Classical.choose h

theorem lift_emb {x : F} {q : k} (h : At C x q) : C.emb (lift C h)=x :=
  (Classical.choose_spec h).1

theorem lift_mark {x : F} {q : k} (h : At C x q) : C.mark (lift C h)=q :=
  (Classical.choose_spec h).2

theorem lift_unique {x : F} {q : k} (h : At C x q) (r : R)
    (hr : C.emb r=x) : lift C h=r :=
  C.inj ((lift_emb C h).trans hr.symm)

end Brent.Paper2.Nonlinear.RegularOver
