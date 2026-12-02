import Brent.Paper2.Nonlinear.Agent71SingleAxisJetTransport
import Brent.Paper2.Nonlinear.Agent59JetSpectralCubic

/-! Polynomial extensionality for the square-zero coefficient
ring.  Evaluation at all constant points of the infinite base
field detects BOTH polynomial components, unlike evaluation after
projecting away epsilon.  This gives a legitimate way to promote
the physical moving-point identities to polynomial identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent71SingleAxisJet
open PhysicalSource FirstJetPath Agent26CrossBoundary
open Agent32OddInterior (polynomialToJet coeffToPolyJet)
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev JP (K : Type*) := MvPolynomial (Fin 2) (DualNumber K)
abbrev BP (K : Type*) := MvPolynomial (Fin 2) K

def constantDual : K →+* DualNumber K where
  toFun x := ⟨x,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

def liftBasePoly : BP K →+* JP K := MvPolynomial.map constantDual

def epsilonPoly : JP K := MvPolynomial.C (⟨0,1⟩ : DualNumber K)

theorem epsilonPoly_square : epsilonPoly (K:=K)*epsilonPoly=0 := by
  unfold epsilonPoly
  rw [← map_mul]
  have h : (⟨0,1⟩ : DualNumber K)*⟨0,1⟩=0 := by
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]
  rw [h,map_zero]

/-- Explicit inverse to the coefficientwise two-component map.
The proof uses epsilon squared = 0, not a domain assumption. -/
def fromPolyJet : DualNumber (BP K) →+* JP K where
  toFun z := liftBasePoly z.fst+epsilonPoly*liftBasePoly z.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by
    change liftBasePoly (a.fst+b.fst)+epsilonPoly*liftBasePoly (a.snd+b.snd)=_
    simp only [map_add]
    ring
  map_mul' a b := by
    change liftBasePoly (a*b).fst+epsilonPoly*liftBasePoly (a*b).snd=
      (liftBasePoly a.fst+epsilonPoly*liftBasePoly a.snd)*
        (liftBasePoly b.fst+epsilonPoly*liftBasePoly b.snd)
    simp only [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul,map_add,map_mul]
    linear_combination -(liftBasePoly a.snd*liftBasePoly b.snd)*
      epsilonPoly_square (K:=K)

theorem fromPolyJet_C (z : DualNumber K) :
    fromPolyJet (polynomialToJet (MvPolynomial.C z))=MvPolynomial.C z := by
  change fromPolyJet (MvPolynomial.eval₂Hom coeffToPolyJet
    (fun i : Fin 2 => (⟨MvPolynomial.X i,0⟩ : DualNumber (BP K)))
    (MvPolynomial.C z))=_
  rw [MvPolynomial.eval₂Hom_C]
  change liftBasePoly (MvPolynomial.C z.fst)+
    epsilonPoly*liftBasePoly (MvPolynomial.C z.snd)=_
  simp only [liftBasePoly,MvPolynomial.map_C,epsilonPoly,← map_mul,← map_add]
  congr 1
  apply TrivSqZeroExt.ext <;>
    simp [constantDual,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem fromPolyJet_X (i : Fin 2) :
    fromPolyJet (polynomialToJet (MvPolynomial.X i))=
      (MvPolynomial.X i : JP K) := by
  unfold polynomialToJet
  rw [MvPolynomial.eval₂Hom_X]
  change liftBasePoly (MvPolynomial.X i)+epsilonPoly*liftBasePoly 0=_
  simp [liftBasePoly]

theorem fromPolyJet_left_inverse :
    (fromPolyJet (K:=K)).comp polynomialToJet=RingHom.id (JP K) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    exact fromPolyJet_C z
  · intro i
    exact fromPolyJet_X i

theorem polynomialToJet_injective :
    Function.Injective (polynomialToJet (K:=K)) := by
  intro p q hp
  have h := congrArg (fromPolyJet (K:=K)) hp
  change ((fromPolyJet (K:=K)).comp polynomialToJet) p=
    ((fromPolyJet (K:=K)).comp polynomialToJet) q at h
  rw [fromPolyJet_left_inverse] at h
  exact h

def dualEval (a : Fin 2 → K) : DualNumber (BP K) →+* DualNumber K where
  toFun z := ⟨MvPolynomial.eval a z.fst,MvPolynomial.eval a z.snd⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;>
      simp [TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

theorem dualEval_binding (a : Fin 2 → K) :
    (dualEval a).comp polynomialToJet=
      MvPolynomial.eval (fun i => constantDual (a i)) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    apply TrivSqZeroExt.ext <;>
      simp [dualEval,polynomialToJet,coeffToPolyJet]
  · intro i
    apply TrivSqZeroExt.ext <;>
      simp [dualEval,polynomialToJet,constantDual]

/-- A characteristic-zero polynomial identity with dual coefficients
can be checked on all constant points, since the evaluations retain
the full dual value.  This cannot be replaced by finite modular tests. -/
theorem dual_poly_ext {p q : JP K}
    (h : ∀ a : Fin 2 → K,
      MvPolynomial.eval (fun i => constantDual (a i)) p=
      MvPolynomial.eval (fun i => constantDual (a i)) q) : p=q := by
  apply polynomialToJet_injective
  apply TrivSqZeroExt.ext
  · apply MvPolynomial.funext
    intro a
    have he := h a
    rw [← dualEval_binding] at he
    exact congrArg (fun z : DualNumber K => z.fst) he
  · apply MvPolynomial.funext
    intro a
    have he := h a
    rw [← dualEval_binding] at he
    exact congrArg (fun z : DualNumber K => z.snd) he

end

section MovingCubic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
open Agent59JetSpectral CrossPolynomialOperator

/-- The actual moving determinant gap equals the physical moving
cubic as a polynomial over dual numbers, not merely at evaluated
dual chart coordinates. -/
theorem moving_cubic_polynomial_binding (b : GraphBase K)
    (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0) (hQ : (Q b).det≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner b) 0 1).det≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hl : ((PhysicalReference.refR b l).transpose*Om b.physical).det≠0)
    (hm : ((PhysicalReference.refR b m).transpose*Om b.physical).det≠0) :
    polyCubic (movingData b p l m)=
      CubicReduction.eval (CubicReduction.mapCoeff MvPolynomial.C
        (movingCubic b p l m)) (MvPolynomial.X 0) (MvPolynomial.X 1) := by
  apply dual_poly_ext
  intro a
  let e : JP K →+* DualNumber K := MvPolynomial.eval (fun i => constantDual (a i))
  have he : e.comp MvPolynomial.C=RingHom.id (DualNumber K) := by
    ext z
    simp [e]
  change e (polyCubic (movingData b p l m))=_
  rw [polyCubic,cubic_map,map_map_data,he,CubicReduction.map_eval]
  have hd : (movingData b p l m).map (RingHom.id (DualNumber K))=
      movingData b p l m := by
    cases movingData b p l m
    simp [Data.map,Ref.map]
  rw [hd]
  have hc : CubicReduction.mapCoeff e (CubicReduction.mapCoeff MvPolynomial.C
      (movingCubic b p l m))=movingCubic b p l m := by
    cases movingCubic b p l m
    simp [CubicReduction.mapCoeff,e]
  rw [hc]
  exact moving_cubic_binding b u hδ hQ hN p l m hne hs hp hl hm _ _

end MovingCubic
end Brent.Paper2.Nonlinear.Receiving.Agent71SingleAxisJet
