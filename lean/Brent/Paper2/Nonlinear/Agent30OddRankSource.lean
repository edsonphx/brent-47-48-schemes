import Brent.Paper2.Nonlinear.CrossPolynomialOperator
import Brent.Paper2.Nonlinear.OddRulingData
import Brent.Paper2.Nonlinear.ModularRegularAt
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Mixed-characteristic local source for the ordered two-root cover.
The seven indeterminates are the six ORIGINAL graph coordinates and
the first ordered receiving root. The second root is rational on this
cover, not assumed rational on the unordered base. Localize the
integer polynomial ring at the actual modular mark; in particular
there is no map from a characteristic-zero field to ZMod 1013. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankSource

open MvPolynomial
open ModularRegularAt
open Receiving
open scoped BigOperators
noncomputable section

abbrev P := MvPolynomial (Fin 7) ℤ
abbrev K := FractionRing P
abbrev E := OddRuling.F
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K

def marks (o : Unit) : Fin 7 → E :=
  ![3,5,6,3,-6,-5/2,OddRuling.ell]

def evalMark (o : Unit) : P →+* E :=
  MvPolynomial.eval₂Hom (Int.castRingHom E) (marks o)

def denominators (o : Unit) : Submonoid P where
  carrier := {a | evalMark o a ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change evalMark o (a*b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb

abbrev Local (o : Unit) := Localization (denominators o)

theorem denom_ne (o : Unit) (s : denominators o) : (s : P) ≠ 0 := by
  intro h
  exact s.property (by rw [h,map_zero])

theorem mark_unit (o : Unit) (s : denominators o) :
    IsUnit (evalMark o s) :=
  Ne.isUnit s.property

theorem generic_unit (o : Unit) (s : denominators o) :
    IsUnit (algebraMap P K s) :=
  Ne.isUnit (fun h => denom_ne o s
    (IsFractionRing.injective P K (by simpa using h)))

def emb (o : Unit) : Local o →+* K :=
  IsLocalization.lift (generic_unit o)

def mark (o : Unit) : Local o →+* E :=
  IsLocalization.lift (mark_unit o)

theorem emb_inj (o : Unit) : Function.Injective (emb o) := by
  apply (injective_iff_map_eq_zero (emb o)).mpr
  intro x hx
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (denominators o) x
  have h : algebraMap P K a = algebraMap P K (s : P)*0 :=
    (IsLocalization.lift_mk'_spec (generic_unit o) a 0 s).mp hx
  have ha : a=0 := IsFractionRing.injective P K (by simpa using h)
  rw [ha,IsLocalization.mk'_zero]

theorem unit_of_mark (o : Unit) (x : Local o) (hx : mark o x ≠ 0) :
    IsUnit x := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (denominators o) x
  have ha : evalMark o a ≠ 0 := by
    have h := congrArg (mark o) hs
    simp only [map_mul,mark,IsLocalization.lift_eq] at h
    exact h ▸ mul_ne_zero hx s.property
  have hu : IsUnit (x*algebraMap P (Local o) (s : P)) := by
    rw [hs]
    exact IsLocalization.map_units (Local o) (⟨a,ha⟩ : denominators o)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  exact isUnit_iff_exists_inv.mpr ⟨algebraMap P (Local o) (s : P)*y,
    by rw [← mul_assoc,hy]⟩

def ctx (o : Unit) : Context (Local o) K E :=
  ⟨emb o,mark o,emb_inj o,unit_of_mark o⟩

def x (i : Fin 7) : K := algebraMap P K (MvPolynomial.X i)

theorem x_regular (o : Unit) (i : Fin 7) :
    At (ctx o) (x i) (marks o i) := by
  refine ⟨algebraMap P (Local o) (MvPolynomial.X i),?_,?_⟩
  · exact IsLocalization.lift_eq (generic_unit o) _
  · change mark o (algebraMap P (Local o) (MvPolynomial.X i))=_
    rw [mark,IsLocalization.lift_eq]
    simp [evalMark]

def base : GraphBase K := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩
def anchor : GraphBase E := ⟨3,5,6,3,-6,-5/2⟩
def firstRoot : K := x 6

theorem first_regular (o : Unit) :
    At (ctx o) firstRoot (OddRuling.ell) :=
  x_regular o 6

structure BaseAt (o : Unit) : Prop where
  A : At (ctx o) base.A anchor.A
  T : At (ctx o) base.T anchor.T
  s : At (ctx o) base.s anchor.s
  r : At (ctx o) base.r anchor.r
  z : At (ctx o) base.z anchor.z
  y : At (ctx o) base.y anchor.y

theorem base_regular (o : Unit) : BaseAt o :=
  ⟨x_regular o 0,x_regular o 1,x_regular o 2,x_regular o 3,
    x_regular o 4,x_regular o 5⟩

/-- The relation obtained by eliminating the ruling parameter u from
l+m=-cg-u*p1 and l*m=u*p0-A. This is the ordered cover coordinate. -/
def companion {L : Type*} [Field L] (A cg p l : L) : L :=
  -(l+cg+A*p)/(1+p*l)

def secondRoot : K :=
  companion base.A (PhysicalSource.cg base.physical)
    (PhysicalReference.rulingRatio base) firstRoot

theorem companion_sum_prod {L : Type*} [Field L]
    (A cg p0 p1 l : L) (h0 : p0 ≠ 0) (hd : 1+(p1/p0)*l ≠ 0) :
    let m := companion A cg (p1/p0) l
    let u := (l*m+A)/p0
    l+m = -cg-u*p1 ∧ l*m = u*p0-A := by
  dsimp only
  have hm : companion A cg (p1/p0) l*(1+(p1/p0)*l) =
      -(l+cg+A*(p1/p0)) :=
    (div_mul_cancel₀ _ hd)
  constructor
  · field_simp [h0] at hm ⊢
    linear_combination hm
  · field_simp [h0] <;> ring

theorem companion_unique {L : Type*} [Field L]
    (A cg p0 p1 l m u : L) (h0 : p0 ≠ 0)
    (hd : 1+(p1/p0)*l ≠ 0)
    (hs : l+m = -cg-u*p1) (hp : l*m = u*p0-A) :
    m = companion A cg (p1/p0) l := by
  apply (eq_div_iff hd).mpr
  field_simp [h0]
  linear_combination p0*hs+p1*hp

end
end Brent.Paper2.Nonlinear.Agent30OddRankSource
