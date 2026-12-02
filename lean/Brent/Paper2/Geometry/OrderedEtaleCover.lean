import Brent.Paper2.Geometry.RationalMark
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Ordered root covers are genuine algebraic extensions, not
formal-series rings assumed to have the desired dimension. A monic
root adjunction is finite free. At a rational simple root its
marked localization belongs to the standard etale open. -/
namespace Brent.Paper2.Geometry.OrderedEtaleCover
open Polynomial
open AffinePrimeImage

section Height
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
  [Algebra.IsIntegral A S] [Module.Flat A S]

theorem contraction_strict :
    StrictMono (PrimeSpectrum.comap (algebraMap A S)) := by
  intro x y h
  obtain ⟨hle,z,hz,hzx⟩ := SetLike.lt_iff_le_and_exists.mp
    (show x.asIdeal < y.asIdeal from h)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff hle ⟨hz,hzx⟩
    (Algebra.IsIntegral.isIntegral z)

theorem height_eq (Q : Ideal S) [Q.IsPrime] :
    Q.height=(Q.under A).height := by
  let p : Ideal A := Q.under A
  haveI : p.IsPrime := Ideal.IsPrime.under A Q
  haveI : Q.LiesOver p := ⟨rfl⟩
  rw [Ideal.height_eq_primeHeight,Ideal.height_eq_primeHeight]
  apply le_antisymm
  · exact Order.height_le_height_apply_of_strictMono
      (PrimeSpectrum.comap (algebraMap A S)) contraction_strict
      (⟨Q,inferInstance⟩ : PrimeSpectrum S)
  · apply Order.height_le
    intro l hl
    haveI : Q.LiesOver l.last.asIdeal := by
      rw [hl]
      exact inferInstanceAs (Q.LiesOver p)
    obtain ⟨L,hL,hLast,_⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
    have hh := Order.length_le_height_last (p:=L)
    rwa [hL,hLast] at hh

theorem local_dimension_eq (Q : Ideal S) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q)=
      ringKrullDim (Localization.AtPrime (Q.under A)) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q),
    IsLocalization.AtPrime.ringKrullDim_eq_height (Q.under A)
      (Localization.AtPrime (Q.under A)),height_eq (A:=A) Q]

end Height

section Root
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable (ρ : A →ₐ[k] k) (p : Polynomial A)

noncomputable def rootMark (μ : k) (h : p.eval₂ ρ μ=0) :
    AdjoinRoot p →ₐ[k] k := AdjoinRoot.liftAlgHom p ρ μ h

theorem rootMark_base (μ : k) (h : p.eval₂ ρ μ=0) (a : A) :
    rootMark ρ p μ h (algebraMap A (AdjoinRoot p) a)=ρ a := by
  simp [rootMark,AdjoinRoot.algebraMap_eq]

theorem rootMark_root (μ : k) (h : p.eval₂ ρ μ=0) :
    rootMark ρ p μ h (AdjoinRoot.root p)=μ := by
  simp [rootMark]

theorem under_rootMark (μ : k) (h : p.eval₂ ρ μ=0) :
    (mark (rootMark ρ p μ h)).under A=mark ρ := by
  ext a
  change rootMark ρ p μ h (algebraMap A (AdjoinRoot p) a)=0 ↔ ρ a=0
  rw [rootMark_base]

/-- This dimension comparison is valid without requiring the base
or the root adjunction to be a domain. In particular it can be
iterated over all ordered characteristic roots. -/
theorem root_local_dimension (hp : p.Monic) (μ : k)
    (h : p.eval₂ ρ μ=0) :
    ringKrullDim (Localization.AtPrime (mark (rootMark ρ p μ h)))=
      ringKrullDim (Localization.AtPrime (mark ρ)) := by
  letI : Module.Free A (AdjoinRoot p) := hp.free_adjoinRoot
  letI : Module.Finite A (AdjoinRoot p) := hp.finite_adjoinRoot
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (mark (rootMark ρ p μ h)) (Localization.AtPrime (mark (rootMark ρ p μ h))),
    IsLocalization.AtPrime.ringKrullDim_eq_height (mark ρ)
      (Localization.AtPrime (mark ρ))]
  have hh := height_eq (A:=A) (mark (rootMark ρ p μ h))
  rw [under_rootMark] at hh
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) hh

/-- The standard etale open is the localization of the actual
monic root extension at the derivative. -/
noncomputable def standardPair (hp : p.Monic) : StandardEtalePair A where
  f := p
  monic_f := hp
  g := p.derivative
  cond := ⟨1,0,1,by simp⟩

noncomputable def standardMark (hp : p.Monic) (μ : k)
    (h : p.eval₂ ρ μ=0) (hd : p.derivative.eval₂ ρ μ≠0) :
    (standardPair p hp).Ring →+* k := by
  letI : Algebra A k := ρ.toRingHom.toAlgebra
  let P := standardPair p hp
  have hx : P.HasMap μ := ⟨h, isUnit_iff_ne_zero.mpr hd⟩
  exact (P.lift μ hx).toRingHom

/-- The localization at the marked root is already on the etale
open: the derivative is a unit in precisely that local ring. -/
theorem derivative_unit_at_root (μ : k) (h : p.eval₂ ρ μ=0)
    (hd : p.derivative.eval₂ ρ μ≠0) :
    IsUnit (algebraMap (AdjoinRoot p)
      (Localization.AtPrime (mark (rootMark ρ p μ h)))
      (AdjoinRoot.mk p p.derivative)) := by
  apply IsLocalization.map_units _ (⟨AdjoinRoot.mk p p.derivative,?_⟩ :
    (mark (rootMark ρ p μ h)).primeCompl)
  change rootMark ρ p μ h (AdjoinRoot.mk p p.derivative)≠0
  simpa [rootMark,AdjoinRoot.liftAlgHom_mk] using hd

end Root

/-- Data of a finite sequence of monic root adjunctions. The
dimension equality refers to the specified rational local rings.
It is not a tangent-space comparison. -/
structure Tower {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (ρ : A →ₐ[k] k) (p : Polynomial A) (n : Nat) (μ : Fin n → k) where
  B : Type
  [ring : CommRing B]
  [alg : Algebra k B]
  base : A →ₐ[k] B
  residue : B →ₐ[k] k
  residue_base : residue.comp base=ρ
  roots : Fin n → B
  root_eq : ∀ i,p.eval₂ base (roots i)=0
  root_mark : ∀ i,residue (roots i)=μ i
  strict_comap : StrictMono (PrimeSpectrum.comap base.toRingHom)
  dim_eq : ringKrullDim (Localization.AtPrime (mark residue))=
    ringKrullDim (Localization.AtPrime (mark ρ))

attribute [instance] Tower.ring Tower.alg

section TowerConstruction
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- Adjoin the prescribed roots successively, retaining the actual
marked prime at every step. The root polynomial is monic throughout.
Repeated indices are allowed in this construction; distinct marked
values are used later to obtain unit root differences. -/
theorem exists_tower (ρ : A →ₐ[k] k) (p : Polynomial A) (hp : p.Monic)
    (n : Nat) (μ : Fin n → k) (hm : ∀ i,p.eval₂ ρ (μ i)=0) :
    Nonempty (Tower ρ p n μ) := by
  induction n with
  | zero =>
    refine ⟨{
      B := A
      ring := inferInstance
      alg := inferInstance
      base := AlgHom.id k A
      residue := ρ
      residue_base := by ext; rfl
      roots := Fin.elim0
      root_eq := fun i => Fin.elim0 i
      root_mark := fun i => Fin.elim0 i
      strict_comap := ?_
      dim_eq := rfl }⟩
    intro x y h
    simpa using h
  | succ n ih =>
    let μ' : Fin n → k := μ ∘ Fin.castSucc
    obtain ⟨t⟩ := ih μ' (fun i => hm i.castSucc)
    let q : Polynomial t.B := p.map t.base.toRingHom
    have hq : q.Monic := hp.map _
    let m := μ (Fin.last n)
    have hz : q.eval₂ t.residue m=0 := by
      rw [Polynomial.eval₂_map]
      change p.eval₂ (t.residue.comp t.base).toRingHom m=0
      rw [t.residue_base]
      exact hm (Fin.last n)
    let f : t.B →ₐ[k] AdjoinRoot q := AdjoinRoot.ofAlgHom k q
    let r := rootMark t.residue q m hz
    have hf (x : t.B) : r (f x)=t.residue x := rootMark_base t.residue q m hz x
    let roots : Fin (n+1) → AdjoinRoot q :=
      Fin.lastCases (AdjoinRoot.root q) (f ∘ t.roots)
    refine ⟨{
      B := AdjoinRoot q
      ring := inferInstance
      alg := inferInstance
      base := f.comp t.base
      residue := r
      residue_base := ?_
      roots := roots
      root_eq := ?_
      root_mark := ?_
      strict_comap := ?_
      dim_eq := (root_local_dimension t.residue q hq m hz).trans t.dim_eq }⟩
    · ext x
      change r (f (t.base x))=ρ x
      rw [hf]
      exact DFunLike.congr_fun t.residue_base x
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [roots,Fin.lastCases_last]
        change p.eval₂ (f.toRingHom.comp t.base.toRingHom) (AdjoinRoot.root q)=0
        rw [← Polynomial.eval₂_map]
        exact AdjoinRoot.eval₂_root q
      · simp only [roots,Fin.lastCases_castSucc,Function.comp_apply]
        change p.eval₂ (f.toRingHom.comp t.base.toRingHom) (f (t.roots j))=0
        simpa only [Polynomial.hom_eval₂,map_zero] using
          congrArg f.toRingHom (t.root_eq j)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [roots,Fin.lastCases_last] using rootMark_root t.residue q m hz
      · simp only [roots,Fin.lastCases_castSucc,Function.comp_apply]
        change r (f (t.roots j))=μ j.castSucc
        rw [hf]
        exact t.root_mark j
    · letI : Module.Free t.B (AdjoinRoot q) := hq.free_adjoinRoot
      letI : Module.Finite t.B (AdjoinRoot q) := hq.finite_adjoinRoot
      intro x y h
      rw [show (f.comp t.base).toRingHom=f.toRingHom.comp t.base.toRingHom from rfl,
        PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
      apply t.strict_comap
      exact contraction_strict (A:=t.B) (S:=AdjoinRoot q) h

end TowerConstruction
end Brent.Paper2.Geometry.OrderedEtaleCover
