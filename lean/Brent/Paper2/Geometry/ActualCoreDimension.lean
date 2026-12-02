import Brent.Paper2.Geometry.AbsoluteCommonTotal
import Brent.Paper2.Geometry.PolynomialAdicTransfer
import Brent.Paper2.Geometry.MovingCoreFrameAlgebra

/-! The actual raw marked core and its 142-variable polynomial extension.
The extra variables have their own prime-chain witnesses. We lift the
resulting chain at the actual marked ideal through Noetherian adic
completion. There is no use of the Jacobian rank in this lower bound. -/
namespace Brent.Paper2.Geometry.ActualCoreDimension
open Core Brent.Formal
open scoped BigOperators

noncomputable section
open MvPolynomial

abbrev V := Core.Vars ActualCore.data
abbrev Raw := Core.RingAtChart ActualCore.data
abbrev Extra := Fin 142
abbrev Vars := V ⊕ Extra
abbrev A := MvPolynomial Extra Raw

noncomputable instance freeFintype : Fintype (Core.FreeFactor ActualCore.data) :=
  Fintype.ofFinite _
noncomputable instance varsDecidableEq : DecidableEq Vars := Classical.decEq _

def rawQuotient : MvPolynomial V Rat →+* Raw := Ideal.Quotient.mk _
def rawMark : Raw →+* Rat := Core.evalAtMark ActualCore.data ActualCore.mark_solves
def mark : A →+* Rat := eval₂Hom rawMark (fun _ => 0)

def scalar : Rat →+* A := C.comp (rawQuotient.comp C)
def polynomialCoordinates : Vars → A
  | Sum.inl x => C (rawQuotient (X x-C (Core.marked ActualCore.data x)))
  | Sum.inr i => X i

def presentation : MvPolynomial Vars Rat →+* A :=
  eval₂Hom scalar polynomialCoordinates

/-- Center the raw coordinates before adjoining the 142 actual free
parameters; constants in the original raw equations are unchanged. -/
def polynomialIn : MvPolynomial V Rat →+* MvPolynomial Vars Rat :=
  eval₂Hom C (fun x => X (Sum.inl x)+C (Core.marked ActualCore.data x))

theorem presentation_polynomialIn :
    presentation.comp polynomialIn=C.comp rawQuotient := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [presentation,polynomialIn,scalar]
  · intro x
    simp [presentation,polynomialIn,polynomialCoordinates,scalar]
    ring

theorem presentation_surjective : Function.Surjective presentation := by
  intro a
  induction a using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨polynomialIn p,DFunLike.congr_fun presentation_polynomialIn p⟩
  | add a b ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add _ _ _⟩
  | mul_X a i ha =>
    obtain ⟨p,rfl⟩ := ha
    exact ⟨p*X (Sum.inr i),by simp [presentation,polynomialCoordinates]⟩

theorem rawMark_poly (p : MvPolynomial V Rat) :
    rawMark (rawQuotient p)=MvPolynomial.eval (Core.marked ActualCore.data) p := rfl

theorem marked_variables (i : Vars) :
    mark (presentation (X i))=0 := by
  cases i with
  | inl x =>
    simp [presentation,polynomialCoordinates,mark,rawMark_poly]
  | inr i => simp [presentation,polynomialCoordinates,mark]

theorem adic_le_mark :
    PolynomialAdicTransfer.J presentation≤RingHom.ker mark := by
  rw [PolynomialAdicTransfer.J,Ideal.map_le_iff_le_comap,MvPolynomial.idealOfVars]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact marked_variables i

theorem mark_presentation :
    mark.comp presentation=MvPolynomial.eval (fun _ : Vars => (0 : Rat)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [mark,presentation,scalar,rawMark_poly]
  · intro i
    simpa only [RingHom.comp_apply,MvPolynomial.eval_X] using marked_variables i

theorem polynomial_origin_ideal (p : MvPolynomial Vars Rat)
    (hp : MvPolynomial.eval (fun _ : Vars => (0 : Rat)) p=0) :
    p∈MvPolynomial.idealOfVars Vars Rat := by
  let ev := MvPolynomial.eval (fun _ : Vars => (0 : Rat))
  have h : ∀ q : MvPolynomial Vars Rat,
      q-C (ev q)∈MvPolynomial.idealOfVars Vars Rat := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [ev]
    | add p q hp hq =>
      rw [map_add,map_add,show p+q-(C (ev p)+C (ev q))=
        (p-C (ev p))+(q-C (ev q)) by ring]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      have hX : X i∈MvPolynomial.idealOfVars Vars Rat :=
        Ideal.subset_span ⟨i,rfl⟩
      have hz : ev (p*X i)=0 := by simp [ev]
      rw [hz,map_zero,sub_zero]
      exact Ideal.mul_mem_left _ _ hX
  have hh := h p
  change ev p=0 at hp
  simpa [hp] using hh

/-- The completion ideal is precisely the distinguished maximal ideal,
not an ideal at an unrelated affine point. -/
theorem adic_eq_mark :
    PolynomialAdicTransfer.J presentation=RingHom.ker mark := by
  apply le_antisymm adic_le_mark
  intro a ha
  obtain ⟨p,rfl⟩ := presentation_surjective a
  have hp : MvPolynomial.eval (fun _ : Vars => (0 : Rat)) p=0 := by
    rw [←mark_presentation]
    exact ha
  exact Ideal.mem_map_of_mem presentation (polynomial_origin_ideal p hp)

abbrev Completed := PolynomialAdicTransfer.completion presentation
abbrev S := MvPowerSeries Vars Rat

def toCompletion : S →+* Completed := PolynomialAdicTransfer.seriesMap presentation

theorem toCompletion_surjective : Function.Surjective toCompletion :=
  PolynomialAdicTransfer.seriesMap_surjective presentation presentation_surjective

theorem toCompletion_polynomialIn (p : MvPolynomial V Rat) :
    toCompletion (polynomialIn p : S)=algebraMap A Completed (C (rawQuotient p)) := by
  rw [toCompletion,PolynomialAdicTransfer.seriesMap_poly]
  exact congrArg (algebraMap A Completed) (DFunLike.congr_fun presentation_polynomialIn p)

theorem toCompletion_residual (e : CoreEquation) :
    toCompletion (polynomialIn (Core.residual ActualCore.data e) : S)=0 := by
  rw [toCompletion_polynomialIn]
  have hz : rawQuotient (Core.residual ActualCore.data e)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e,rfl⟩)
  rw [hz,map_zero,map_zero]

/-- Extension of a raw prime to the polynomial ring in the free
parameters. Its quotient is a polynomial ring over an integral
domain; the same ordered core labels remain in the coefficients. -/
def extend (p : PrimeSpectrum Raw) : PrimeSpectrum A := by
  letI : p.asIdeal.IsPrime := p.isPrime
  exact ⟨RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk p.asIdeal)),
    RingHom.ker_isPrime _⟩

theorem extend_mono : Monotone extend := by
  intro p q hp z hz
  change MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) z=0 at hz
  change MvPolynomial.map (Ideal.Quotient.mk q.asIdeal) z=0
  have he : (Ideal.Quotient.factor hp).comp (Ideal.Quotient.mk p.asIdeal)=
      Ideal.Quotient.mk q.asIdeal := by ext x; rfl
  rw [←he,←MvPolynomial.map_map,hz,map_zero]

theorem extend_strict : StrictMono extend := by
  intro p q hp
  refine lt_of_le_of_ne (extend_mono hp.le) ?_
  intro he
  apply hp.ne
  apply PrimeSpectrum.ext
  ext x
  have hh := congrArg PrimeSpectrum.asIdeal he
  have hx : C (σ:=Extra) x∈(extend p).asIdeal ↔
      C (σ:=Extra) x∈(extend q).asIdeal := by rw [hh]
  simpa [extend,RingHom.mem_ker,MvPolynomial.C_eq_zero] using hx

def coefficientSeries : A →+* MvPowerSeries Extra Rat :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map rawMark)

theorem coefficientSeries_X (i : Extra) : coefficientSeries (X i)=MvPowerSeries.X i := by
  simp [coefficientSeries]

def freePrefix (n : Nat) : Set Extra := {i | i.val<n}
def freePrime (n : Nat) : PrimeSpectrum A :=
  PrimeSpectrum.comap coefficientSeries ⟨varIdeal (freePrefix n),inferInstance⟩

theorem freePrime_step (n : Nat) (hn : n<142) : freePrime n<freePrime (n+1) := by
  let i : Extra := ⟨n,hn⟩
  change Ideal.comap coefficientSeries (varIdeal (freePrefix n)) <
    Ideal.comap coefficientSeries (varIdeal (freePrefix (n+1)))
  refine lt_of_le_of_ne (Ideal.comap_mono (Ideal.span_mono
    (Set.image_mono (fun x hx => Nat.lt.step hx)))) ?_
  intro he
  have hm : X i∈Ideal.comap coefficientSeries (varIdeal (freePrefix (n+1))) := by
    change coefficientSeries (X i)∈varIdeal _
    rw [coefficientSeries_X]
    exact Ideal.subset_span ⟨i,by simp [freePrefix,i],rfl⟩
  rw [←he] at hm
  change coefficientSeries (X i)∈varIdeal (freePrefix n) at hm
  rw [coefficientSeries_X] at hm
  exact X_not_mem_varIdeal (k:=Rat) (show i∉freePrefix n by simp [freePrefix,i]) hm

theorem extend_below_free (p : PrimeSpectrum Raw) (hp : p.asIdeal≤RingHom.ker rawMark) :
    extend p<freePrime 1 := by
  apply lt_of_le_of_ne
  · intro z hz
    change MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) z=0 at hz
    let ρ : (Raw ⧸ p.asIdeal) →+* Rat :=
      Ideal.Quotient.lift _ rawMark (fun _ ha => hp ha)
    have hρ : ρ.comp (Ideal.Quotient.mk p.asIdeal)=rawMark := by ext x; rfl
    have he : MvPolynomial.map rawMark z=0 := by
      rw [←hρ,←MvPolynomial.map_map,hz,map_zero]
    change coefficientSeries z∈varIdeal _
    simp [coefficientSeries,he]
  · intro h
    have hm : X (0:Extra)∈(freePrime 1).asIdeal := by
      change coefficientSeries (X 0)∈varIdeal _
      rw [coefficientSeries_X]
      exact Ideal.subset_span ⟨0,by simp [freePrefix],rfl⟩
    rw [←h] at hm
    have hz : MvPolynomial.map (Ideal.Quotient.mk p.asIdeal)
        (X (0:Extra))=0 := hm
    letI : p.asIdeal.IsPrime := p.isPrime
    simpa using hz

theorem coefficientSeries_mark (z : A) :
    MvPowerSeries.constantCoeff (coefficientSeries z)=mark z := by
  have h : (MvPowerSeries.constantCoeff : MvPowerSeries Extra Rat →+* Rat).comp
      coefficientSeries=mark := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [coefficientSeries,mark]
    · intro i; simp [coefficientSeries_X,mark]
  exact DFunLike.congr_fun h z

theorem freePrime_last : (freePrime 142).asIdeal=RingHom.ker mark := by
  have hprefix : freePrefix 142=Set.univ := by
    ext i; simp [freePrefix,i.isLt]
  have hI : (varIdeal (Set.univ : Set Extra) : Ideal (MvPowerSeries Extra Rat))=
      RingHom.ker MvPowerSeries.constantCoeff := by
    apply le_antisymm
    · rw [varIdeal,Ideal.span_le]
      rintro _ ⟨i,hi,rfl⟩
      exact MvPowerSeries.constantCoeff_X i
    · intro x hx
      rw [varIdeal, Set.image_univ]
      apply maximalIdeal_le_span_X Extra Rat
      change ¬ IsUnit x
      intro hu
      exact (hu.map MvPowerSeries.constantCoeff).ne_zero hx
  change Ideal.comap coefficientSeries (varIdeal (freePrefix 142))=_
  rw [hprefix,hI]
  ext z
  change MvPowerSeries.constantCoeff (coefficientSeries z)=0 ↔ mark z=0
  rw [coefficientSeries_mark]

def freeChain : LTSeries (PrimeSpectrum A) :=
  LTSeries.mk 141 (fun i : Fin 142 => freePrime (i.val+1)) (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact freePrime_step (i.val+1) (by omega))

theorem freeChain_head : freeChain.head=freePrime 1 := rfl
theorem freeChain_last : freeChain.last=freePrime 142 := rfl

/-- The marked raw prime chain and all 142 free-coordinate strict
inclusions, ending at the actual extended marked ideal. -/
theorem exists_extended_chain
    (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ∃ l : LTSeries (PrimeSpectrum A), l.length=151 ∧
      l.last.asIdeal=RingHom.ker mark := by
  have h9 := AbsoluteCoreRecovery.core_dimension_of_receiving hr
  obtain ⟨l,hlen⟩ := Order.le_krullDim_iff.mp h9
  let m := RingHom.ker rawMark
  letI : m.IsPrime := RingHom.ker_isPrime _
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso ActualCore.MarkedRing m
  let g : PrimeSpectrum ActualCore.MarkedRing → PrimeSpectrum Raw :=
    fun p => (e p).val
  have hg : StrictMono g := fun _ _ h => e.strictMono h
  let l' := l.map (extend ∘ g) (extend_strict.comp hg)
  have hlt : l'.last<freeChain.head := by
    rw [freeChain_head]
    change extend (g l.last)<freePrime 1
    apply extend_below_free
    exact (e l.last).property
  refine ⟨l'.append freeChain hlt,?_,?_⟩
  · simp [l',freeChain,RelSeries.append_length,hlen]
  · rw [RelSeries.last_append,freeChain_last,freePrime_last]

theorem completed_dimension (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    (151 : WithBot ℕ∞)≤ringKrullDim Completed := by
  obtain ⟨l,hlen,hl⟩ := exists_extended_chain hr
  have h := PolynomialAdicTransfer.lift_marked_chain presentation mark
    adic_le_mark l hl
  rw [hlen] at h
  exact h

end
end Brent.Paper2.Geometry.ActualCoreDimension
