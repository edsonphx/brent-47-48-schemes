import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Coefficientwise equivalence between iterated formal power
series and formal power series in the disjoint union of variables.
The multiplication proof is a bijection of finite antidiagonals;
there is no analytic convergence or interchange of infinite sums. -/
namespace Brent.Paper2.Archive.SeriesCurry
open MvPowerSeries Finsupp
open scoped BigOperators

variable {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
abbrev A := σ →₀ Nat
abbrev B := τ →₀ Nat
abbrev U := (σ ⊕ τ) →₀ Nat

noncomputable def split : U (σ:=σ) (τ:=τ) ≃+ (A (σ:=σ) × B (τ:=τ)) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp

noncomputable def join (a : A (σ:=σ)) (b : B (τ:=τ)) : U (σ:=σ) (τ:=τ) := split.symm (a,b)

@[simp] theorem split_join (a : A (σ:=σ)) (b : B (τ:=τ)) :
    split (join a b)=(a,b) := split.apply_symm_apply _
@[simp] theorem join_split (m : U (σ:=σ) (τ:=τ)) :
    join (split m).1 (split m).2=m := split.symm_apply_apply _

theorem join_zero : join (0 : A (σ:=σ)) (0 : B (τ:=τ))=0 :=
  split.symm.map_zero

theorem join_single_left (s : σ) (n : Nat) :
    join (single s n) (0 : B (τ:=τ))=single (Sum.inl s) n := by
  exact Finsupp.sumElim_single_zero _ _

theorem join_single_right (t : τ) (n : Nat) :
    join (0 : A (σ:=σ)) (single t n)=single (Sum.inr t) n := by
  exact Finsupp.sumElim_zero_single _ _

noncomputable def pairEmb :
    ((B (τ:=τ) × B (τ:=τ)) × (A (σ:=σ) × A (σ:=σ))) ↪
      (U (σ:=σ) (τ:=τ) × U (σ:=σ) (τ:=τ)) where
  toFun p := (join p.2.1 p.1.1,join p.2.2 p.1.2)
  inj' := by
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩ hp
    have h1 := congrArg (fun p : U (σ:=σ) (τ:=τ) × U (σ:=σ) (τ:=τ) => split p.1) hp
    have h2 := congrArg (fun p : U (σ:=σ) (τ:=τ) × U (σ:=σ) (τ:=τ) => split p.2) hp
    simp only [split_join,Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨rfl,rfl⟩
    rcases h2 with ⟨rfl,rfl⟩
    rfl

theorem antidiagonal_join (m : U (σ:=σ) (τ:=τ)) :
    Finset.antidiagonal m=
      ((Finset.antidiagonal (split m).2) ×ˢ
        (Finset.antidiagonal (split m).1)).map pairEmb := by
  classical
  ext p
  simp only [Finset.mem_antidiagonal,Finset.mem_map,Finset.mem_product]
  constructor
  · intro hp
    have h := congrArg split hp
    rw [map_add] at h
    refine ⟨(((split p.1).2,(split p.2).2),((split p.1).1,(split p.2).1)),?_,?_⟩
    · exact ⟨congrArg Prod.snd h,congrArg Prod.fst h⟩
    · simp [pairEmb,join_split]
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨ha,hc⟩,rfl⟩
    apply split.injective
    change split (join c a+join d b)=_
    rw [map_add,split_join,split_join]
    exact Prod.ext hc ha

variable {R : Type*} [CommRing R]

noncomputable def flatten (f : MvPowerSeries τ (MvPowerSeries σ R)) :
    MvPowerSeries (σ ⊕ τ) R :=
  fun m => coeff (split m).1 (coeff (split m).2 f)

noncomputable def curry (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun b a => coeff (join a b) f

theorem coeff_flatten (f : MvPowerSeries τ (MvPowerSeries σ R)) (m : U (σ:=σ) (τ:=τ)) :
    coeff m (flatten f)=coeff (split m).1 (coeff (split m).2 f) := rfl

theorem coeff_curry (f : MvPowerSeries (σ ⊕ τ) R) (a : A (σ:=σ)) (b : B (τ:=τ)) :
    coeff a (coeff b (curry f))=coeff (join a b) f := rfl

theorem flatten_curry (f : MvPowerSeries (σ ⊕ τ) R) : flatten (curry f)=f := by
  ext m
  rw [coeff_flatten,coeff_curry,join_split]

theorem curry_flatten (f : MvPowerSeries τ (MvPowerSeries σ R)) : curry (flatten f)=f := by
  ext b a
  rw [coeff_curry,coeff_flatten,split_join]

theorem flatten_mul (f g : MvPowerSeries τ (MvPowerSeries σ R)) :
    flatten (f*g)=flatten f*flatten g := by
  classical
  ext m
  rw [coeff_flatten,MvPowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul,
    antidiagonal_join,Finset.sum_map,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro q _
  simp only [pairEmb,Function.Embedding.coeFn_mk,coeff_flatten,split_join]

noncomputable def equiv : MvPowerSeries τ (MvPowerSeries σ R) ≃+*
    MvPowerSeries (σ ⊕ τ) R where
  toFun := flatten
  invFun := curry
  left_inv := curry_flatten
  right_inv := flatten_curry
  map_add' f g := by ext m; simp [coeff_flatten]
  map_mul' := flatten_mul

theorem coeff_join (f : MvPowerSeries τ (MvPowerSeries σ R))
    (a : A (σ:=σ)) (b : B (τ:=τ)) :
    coeff (join a b) (equiv f)=coeff a (coeff b f) := by
  change coeff (join a b) (flatten f)=_
  rw [coeff_flatten,split_join]

theorem constant (f : MvPowerSeries τ (MvPowerSeries σ R)) :
    constantCoeff (equiv f)=constantCoeff (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply,← join_zero,coeff_join]
  rfl

theorem left_jet (f : MvPowerSeries τ (MvPowerSeries σ R)) (s : σ) :
    coeff (single (Sum.inl s) 1) (equiv f)=
      coeff (single s 1) (constantCoeff f) := by
  rw [← join_single_left,coeff_join,coeff_zero_eq_constantCoeff_apply]

theorem right_jet (f : MvPowerSeries τ (MvPowerSeries σ R)) (t : τ) :
    coeff (single (Sum.inr t) 1) (equiv f)=
      constantCoeff (coeff (single t 1) f) := by
  rw [← join_single_right,coeff_join,coeff_zero_eq_constantCoeff_apply]

/-- The one-variable version used by the sixth-line ODE. -/
noncomputable def oneVariable : PowerSeries (MvPowerSeries σ R) ≃+*
    MvPowerSeries (σ ⊕ Unit) R := equiv

end Brent.Paper2.Archive.SeriesCurry
