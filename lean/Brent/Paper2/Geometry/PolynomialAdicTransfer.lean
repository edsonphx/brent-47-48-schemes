import Brent.Formal.PowerSeriesAdic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Ideal.GoingDown

/-! A polynomial presentation with a marked origin admits a surjection
from the finite-variable formal series ring onto its actual adic
completion. The proof uses compatible polynomial truncations and
lifts Cauchy representatives, not a dimension or tangent estimate.
Flatness of Noetherian adic completion then lifts marked prime chains. -/
namespace Brent.Paper2.Geometry.PolynomialAdicTransfer
open MvPowerSeries Brent.Formal
open scoped BigOperators

noncomputable section
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {A : Type*} [CommRing A]

abbrev P (σ : Type*) := MvPolynomial σ Rat
abbrev S (σ : Type*) := MvPowerSeries σ Rat

variable (f : P σ →+* A)

def J : Ideal A := (MvPolynomial.idealOfVars σ Rat).map f

abbrev completion := AdicCompletion (J f) A

def trunc (n : Nat) (s : S σ) : P σ :=
  MvPowerSeries.trunc' Rat (box n) s

theorem trunc_close (n : Nat) (s : S σ) :
    s-(trunc n s : S σ)∈mX σ Rat^n :=
  sub_trunc_mem n s

def finiteValue (n : Nat) (s : S σ) : A ⧸ J f ^ n :=
  Ideal.Quotient.mk _ (f (trunc n s))

theorem agrees (n : Nat) (s : S σ) (p : P σ)
    (hp : s-(p : S σ)∈mX σ Rat^n) :
    finiteValue f n s=Ideal.Quotient.mk _ (f p) := by
  apply Ideal.Quotient.eq.mpr
  rw [←map_sub]
  have he : (trunc n s : S σ)-(p : S σ)∈mX σ Rat^n := by
    rw [show (trunc n s : S σ)-(p : S σ)=
      (s-(p : S σ))-(s-(trunc n s : S σ)) by ring]
    exact Ideal.sub_mem _ hp (trunc_close n s)
  have hpol : trunc n s-p∈MvPolynomial.idealOfVars σ Rat^n := by
    apply mem_pow_idealOfVars_of_coe
    simpa using he
  rw [J,←Ideal.map_pow]
  exact Ideal.mem_map_of_mem f hpol

def finiteMap (n : Nat) : S σ →+* A ⧸ J f ^ n where
  toFun := finiteValue f n
  map_zero' := by
    rw [agrees f n 0 0 (by simp)]
    simp
  map_one' := by
    rw [agrees f n 1 1 (by simp)]
    simp
  map_add' s t := by
    have hp : s+t-((trunc n s+trunc n t : P σ) : S σ)∈mX σ Rat^n := by
      push_cast
      rw [show s+t-((trunc n s : S σ)+(trunc n t : S σ))=
        (s-(trunc n s : S σ))+(t-(trunc n t : S σ)) by ring]
      exact Ideal.add_mem _ (trunc_close n s) (trunc_close n t)
    rw [agrees f n _ _ hp]
    simp [finiteValue]
  map_mul' s t := by
    have hp : s*t-((trunc n s*trunc n t : P σ) : S σ)∈mX σ Rat^n := by
      push_cast
      rw [show s*t-(trunc n s : S σ)*(trunc n t : S σ)=
        (s-(trunc n s : S σ))*t+(trunc n s : S σ)*(t-(trunc n t : S σ)) by ring]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (trunc_close n s))
        (Ideal.mul_mem_left _ _ (trunc_close n t))
    rw [agrees f n _ _ hp]
    simp [finiteValue]

theorem finiteMap_poly (n : Nat) (p : P σ) :
    finiteMap f n (p : S σ)=Ideal.Quotient.mk _ (f p) :=
  agrees f n _ _ (by simp)

theorem compatible {m n : Nat} (h : m≤n) :
    (Ideal.Quotient.factorPow (J f) h).comp (finiteMap f n)=finiteMap f m := by
  ext s
  change Ideal.Quotient.factorPow (J f) h
      (Ideal.Quotient.mk _ (f (trunc n s)))=finiteValue f m s
  change Ideal.Quotient.mk _ (f (trunc n s))=finiteValue f m s
  symm
  exact agrees f m s _ (Ideal.pow_le_pow_right h (trunc_close n s))

def seriesMap : S σ →+* completion f :=
  AdicCompletion.liftRingHom (J f) (finiteMap f) (compatible f)

theorem seriesMap_poly (p : P σ) :
    seriesMap f (p : S σ)=algebraMap A (completion f) (f p) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [seriesMap,AdicCompletion.evalₐ_liftRingHom]
  change finiteMap f n (p : S σ)=
    AdicCompletion.evalₐ (J f) n (AdicCompletion.of (J f) A (f p))
  rw [AdicCompletion.evalₐ_of,finiteMap_poly]

/-- Surjectivity is proved by actual Cauchy lifts along the polynomial
presentation. The difference of successive representatives is lifted
in the required power of the variable ideal. -/
theorem seriesMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (seriesMap f) := by
  classical
  intro b
  obtain ⟨a,rfl⟩ := AdicCompletion.mk_surjective (J f) A b
  have hd (n : Nat) : a.val (n+1)-a.val n∈J f^n := by
    apply Ideal.Quotient.eq.mp
    exact AdicCompletion.Ideal.mk_eq_mk (J f) (by omega : n≤n+1) a
  have hl (n : Nat) : ∃ p : P σ, p∈MvPolynomial.idealOfVars σ Rat^n ∧
      f p=a.val (n+1)-a.val n := by
    have h := hd n
    change a.val (n+1)-a.val n ∈ ((MvPolynomial.idealOfVars σ Rat).map f)^n at h
    rw [← Ideal.map_pow] at h
    exact (Ideal.mem_map_iff_of_surjective f hf).mp h
  choose d hd hf_d using hl
  obtain ⟨p0,hp0⟩ := hf (a.val 0)
  let p : Nat → P σ := Nat.rec p0 (fun n z => z+d n)
  have hp (n : Nat) : f (p n)=a.val n := by
    induction n with
    | zero => exact hp0
    | succ n ih =>
      change f (p n+d n)=a.val (n+1)
      rw [map_add,ih,hf_d]
      ring
  let coeP : P σ →+* S σ := MvPolynomial.coeToMvPowerSeries.ringHom (σ:=σ) (R:=Rat)
  have hstep (n : Nat) : coeP (p (n+1))-coeP (p n)∈mX σ Rat^n := by
    change coeP (p n+d n)-coeP (p n)∈_
    rw [map_add]
    rw [add_sub_cancel_left]
    have hmap : (MvPolynomial.idealOfVars σ Rat).map
        (MvPolynomial.coeToMvPowerSeries.ringHom (σ:=σ) (R:=Rat))=mX σ Rat := by
      rw [MvPolynomial.idealOfVars,mX,Ideal.map_span,←Set.range_comp]
      congr 1
      ext x
      simp [Function.comp_def]
    have hh := Ideal.mem_map_of_mem
      (MvPolynomial.coeToMvPowerSeries.ringHom (σ:=σ) (R:=Rat)) (hd n)
    rw [Ideal.map_pow,hmap] at hh
    exact hh
  obtain ⟨s,hs⟩ := exists_limit (fun n => coeP (p n)) hstep
  refine ⟨s,?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [seriesMap,AdicCompletion.evalₐ_liftRingHom,AdicCompletion.evalₐ_mk]
  change finiteValue f n s=Ideal.Quotient.mk _ (a.val n)
  rw [agrees f n s (p n) (hs n),hp]

/-- A marked prime chain survives completion because the latter is
flat. We specify a prime upstairs over the marked ideal using the
actual residue map, rather than selecting an arbitrary completion
component. -/
theorem lift_marked_chain [IsNoetherianRing A]
    (ρ : A →+* Rat) (hJ : J f≤RingHom.ker ρ)
    (l : LTSeries (PrimeSpectrum A)) (hl : l.last.asIdeal=RingHom.ker ρ) :
    (l.length : WithBot ℕ∞)≤ringKrullDim (completion f) := by
  let ρq : (A ⧸ J f) →+* Rat :=
    Ideal.Quotient.lift _ ρ (fun _ ha => hJ ha)
  let ρc : completion f →+* Rat :=
    ρq.comp (AdicCompletion.evalOneₐ (J f)).toRingHom
  let Q := RingHom.ker ρc
  letI : Q.IsPrime := RingHom.ker_isPrime _
  have hover : Q.LiesOver l.last.asIdeal := by
    constructor
    rw [hl,Ideal.under_def]
    ext a
    change ρc (algebraMap A (completion f) a)=0 ↔ ρ a=0
    change ρq (AdicCompletion.evalOneₐ (J f)
      (AdicCompletion.of (J f) A a))=0 ↔ _
    rw [AdicCompletion.evalOneₐ_of]
    rfl
  letI : Q.LiesOver l.last.asIdeal := hover
  letI : Module.Flat A (completion f) := inferInstance
  obtain ⟨L,hL,-,-⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  rw [←hL]
  exact Order.LTSeries.length_le_krullDim L

end
end Brent.Paper2.Geometry.PolynomialAdicTransfer
