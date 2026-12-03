import Brent.Paper2.Archive.TransportCheck
import Brent.Paper2.Ambient.TransportODE
import Brent.Paper2.Ambient.RationalCausality

/-! The cleared polynomial identities imply the actual characteristic
ODE over formal power series. The base velocities have the opposite
sign to the five partial-derivative terms in the certificate.
No external generator or oracle is needed to use this theorem. -/
namespace Brent.Paper2.Archive.TransportFlow
open SparseRat TransportCheck PowerSeries
open Brent.Paper2.Ambient
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K]
abbrev Series (K : Type*) [CommRing K] := PowerSeries K
abbrev Base (K : Type*) [CommRing K] := Fin 6 → Series K

noncomputable def evaluation (f : Rat →+* K) (x : Base K) :
    P 6 →+* Series K :=
  MvPolynomial.eval₂Hom ((PowerSeries.C (R:=K)).comp f) x

theorem chain_rule (f : Rat →+* K) (x : Base K) (p : P 6) :
    (evaluation f x p).derivativeFun =
      ∑ i : Fin 6, evaluation f x (MvPolynomial.pderiv i p)*(x i).derivativeFun := by
  classical
  let E := evaluation f x
  change (E p).derivativeFun=_
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [E,evaluation,PowerSeries.derivativeFun_C,MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add,PowerSeries.derivativeFun_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hx : E (MvPolynomial.X j)=x j := by simp [E,evaluation]
    have hsingle : (∑ i : Fin 6,
        E (MvPolynomial.pderiv i (MvPolynomial.X j))* (x i).derivativeFun) =
        (x j).derivativeFun := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hi)]
      · simp
    simp only [map_mul,PowerSeries.derivativeFun_mul,smul_eq_mul,hx,hp,
      MvPolynomial.pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib]
    have h₁ : (∑ i : Fin 6,
        (E (MvPolynomial.pderiv i p)*x j)*(x i).derivativeFun) =
        x j * ∑ i : Fin 6, E (MvPolynomial.pderiv i p)*(x i).derivativeFun := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have h₂ : (∑ i : Fin 6,
        (E p*E (MvPolynomial.pderiv i (MvPolynomial.X j)))*(x i).derivativeFun) =
        E p*(x j).derivativeFun := by
      rw [← hsingle,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change E p * (x j).derivativeFun +
        x j * (∑ i : Fin 6, E (MvPolynomial.pderiv i p) * (x i).derivativeFun) =
      (∑ i : Fin 6, E (MvPolynomial.pderiv i p) * E (MvPolynomial.X j) *
        (x i).derivativeFun) +
      (∑ i : Fin 6, E p * E (MvPolynomial.pderiv i (MvPolynomial.X j)) *
        (x i).derivativeFun)
    rw [hx,h₁,h₂] <;> abel

theorem constant_eval (f : Rat →+* K) (x : Base K) (p : P 6) :
    constantCoeff (evaluation f x p)=
      MvPolynomial.eval₂Hom f (fun i => constantCoeff (x i)) p := by
  change (constantCoeff.comp (evaluation f x)) p=_
  rw [evaluation,MvPolynomial.comp_eval₂Hom]
  have h : constantCoeff.comp ((PowerSeries.C (R:=K)).comp f)=f := by
    ext a
    simp
  rw [h]

theorem eval_close (f : Rat →+* K) {n : Nat} {x y : Base K}
    (h : CausalODE.Agree n x y) (p : P 6) :
    RationalCausality.Close n (evaluation f x p) (evaluation f y p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro m hm
    simp [evaluation]
  | add p q hp hq =>
    simp only [map_add]
    exact RationalCausality.add_close hp hq
  | mul_X p i hp =>
    simp only [map_mul,evaluation,MvPolynomial.eval₂Hom_X']
    exact RationalCausality.mul_close hp (h i)

noncomputable def value (f : Rat →+* K) (x : Base K) (a : Poly) : Series K :=
  evaluation f x (denote a)

noncomputable def denominator (d : Data) (f : Rat →+* K) (x : Base K) :=
  value f x d.commonDen

noncomputable def velocity (d : Data) (f : Rat →+* K) (x : Base K) (i : Idx) :=
  value f x (d.cleared i)*(denominator d f x)⁻¹

noncomputable def baseField (d : Data) (f : Rat →+* K) (x : Base K) : Base K :=
  fun i => if i=2 then 1 else -velocity d f x (baseIdx i)

theorem base_causal (d : Data) (f : Rat →+* K) :
    CausalODE.Causal (baseField d f) := by
  intro n x y h i
  by_cases hi : i=2
  · intro m hm
    simp only [baseField,hi,if_true]
  · simp only [baseField,hi,if_false,velocity,denominator,value]
    exact RationalCausality.neg_close
      (RationalCausality.mul_close (eval_close f h _)
        (RationalCausality.inv_close (eval_close f h _)))

theorem base_flow (d : Data) (f : Rat →+* K) (a : Fin 6 → K) :
    ∃ x : Base K, (∀ i, coeff 0 (x i)=a i) ∧
      (∀ i, (x i).derivativeFun=baseField d f x i) :=
  CausalODE.solves (baseField d f) (base_causal d f) a

theorem denominator_at_start (d : Data) (f : Rat →+* K)
    (x : Base K) (a : Fin 6 → K) (hx : ∀ i, coeff 0 (x i)=a i)
    (hu : MvPolynomial.eval₂Hom f a (denote d.commonDen)≠0) :
    constantCoeff (denominator d f x)≠0 := by
  change constantCoeff (evaluation f x (denote d.commonDen))≠0
  rw [constant_eval]
  have he : (fun i => constantCoeff (x i))=a := by
    funext i
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hx i
  rw [he]
  exact hu

theorem denominator_mul_velocity (d : Data) (f : Rat →+* K) (x : Base K)
    (hu : constantCoeff (denominator d f x)≠0) (i : Idx) :
    denominator d f x * velocity d f x i=value f x (d.cleared i) := by
  unfold velocity
  calc
    _ = value f x (d.cleared i)*
        (denominator d f x*(denominator d f x)⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hu,mul_one]

noncomputable def scaledTensor (d : Data) (f : Rat →+* K) (x : Base K) :
    Equation → Series K :=
  fun e => value f x (d.scaled e)

noncomputable def tensorField (d : Data) (f : Rat →+* K) (x : Base K)
    (z : Equation → Series K) (e : Equation) : Series K :=
  ∑ m : Fin 3, ∑ j : Fin 8, velocity d f x (modeIdx e m j)*z (replaceMode e m j)

theorem tensor_causal (d : Data) (f : Rat →+* K) (x : Base K) :
    CausalODE.Causal (tensorField d f x) := by
  intro n u v h e k hk
  simp only [tensorField,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  exact RationalCausality.mul_close (fun _ _ => rfl) (h (replaceMode e m j)) k hk

theorem tensor_flow (d : Data) (f : Rat →+* K) (x : Base K)
    (cert : ∀ e, check (transportError d e)=true)
    (hx : ∀ i, (x i).derivativeFun=baseField d f x i)
    (hu : constantCoeff (denominator d f x)≠0) (e : Equation) :
    (scaledTensor d f x e).derivativeFun =
      tensorField d f x (scaledTensor d f x) e := by
  let E := evaluation f x
  let D := denominator d f x
  let P' : Fin 6 → Series K := fun i =>
    E (MvPolynomial.pderiv i (denote (d.scaled e)))
  let a : Fin 6 → Series K := fun i =>
    if i=2 then 0 else value f x (d.cleared (baseIdx i))*P' i
  have hsum : D*(scaledTensor d f x e).derivativeFun =
      D*P' 2-∑ i : Fin 6, a i := by
    change D*(E (denote (d.scaled e))).derivativeFun=_
    rw [chain_rule,Finset.mul_sum]
    have hterm : ∀ i : Fin 6,
        D*(P' i*(x i).derivativeFun) =
        (if i=2 then D*P' 2 else 0)-a i := by
      intro i
      rw [hx i]
      by_cases hi : i=2
      · subst i
        simp [a,baseField]
      · simp only [hi,if_false,a,baseField]
        calc
          _ = -(P' i*(D*velocity d f x (baseIdx i))) := by ring
          _ = _ := by rw [denominator_mul_velocity d f x hu]; ring
    change (∑ i : Fin 6, D*(P' i*(x i).derivativeFun))=_
    simp_rw [hterm,Finset.sum_sub_distrib]
    simp
  have hmode : D*tensorField d f x (scaledTensor d f x) e =
      ∑ m : Fin 3, ∑ j : Fin 8,
        value f x (d.cleared (modeIdx e m j))*scaledTensor d f x (replaceMode e m j) := by
    unfold tensorField
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,denominator_mul_velocity d f x hu]
  have hp := congrArg E (transport_identity d e (cert e))
  simp only [map_mul,map_add,map_sum] at hp
  have hs : E (denote d.commonDen)*P' 2 =
      (∑ m : Fin 3, ∑ j : Fin 8,
        value f x (d.cleared (modeIdx e m j))*scaledTensor d f x (replaceMode e m j))+
        ∑ i : Fin 6, a i := by
    -- Only the finite conditional in the five base derivatives remains.
    have hbase : (∑ i : Fin 6, E (if i=2 then 0 else
        denote (d.cleared (baseIdx i))*MvPolynomial.pderiv i (denote (d.scaled e)))) =
        ∑ i : Fin 6, a i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i=2 <;> simp [hi,a,P',value,E]
    rw [hbase] at hp
    exact hp
  have hD : D≠0 := by
    intro h
    apply hu
    change constantCoeff D=0
    rw [h,map_zero]
  apply mul_left_cancel₀ hD
  rw [hsum,hmode]
  change D*P' 2-∑ i : Fin 6, a i=_
  change D*P' 2=_ at hs
  rw [hs]
  abel

end Brent.Paper2.Archive.TransportFlow
