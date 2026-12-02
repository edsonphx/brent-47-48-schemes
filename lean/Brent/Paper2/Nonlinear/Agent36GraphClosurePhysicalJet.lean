import Brent.Paper2.Nonlinear.Agent36GraphClosureEvenJet
import Brent.Paper2.Nonlinear.Agent28OddJetSlotBinding

namespace Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open FirstJetPhysical (q0)
open ActualNumerators (oddIndex)
open DonorDivisionActualCoefficients (boundaryMatrix etaMatrix)
open PhysicalReference (refR refU weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem shiftJet_L_commute (b : GraphBase K) (p l m : K)
    (hQ : (Q b).det≠0) :
    Commute (shiftJet b p l m) (epsL b p) := by
  have hX : Commute (X b) (X b) := rfl
  have h1 := DonorCompatibility.commute_one (X b)
  have hq : Commute (X b) (Q b) := by
    rw [Q,cache_eq]
    exact ((hX.mul_right hX).sub_right
      (DonorCompatibility.commute_smul _ _ _ hX)).sub_right
      (DonorCompatibility.commute_smul _ _ _ h1)
  have hd : Commute (X b) (dir b p) :=
    h1.sub_right (DonorCompatibility.commute_smul _ _ _ hX)
  have hc := ((DonorCompatibility.commute_inverse _ _ hQ hq).mul_right hd).neg_right
  have hs : Commute (shift (X b) l) (-(inv (Q b)*dir b p)) := by
    unfold shift
    exact (hc.symm.add_right (DonorCompatibility.commute_smul _ _ _
      (DonorCompatibility.commute_one _))).symm
  show shiftJet b p l m*epsL b p=epsL b p*shiftJet b p l m
  simp only [shiftJet,epsL,dj_mul,one_mul,mul_one]
  rw [hs.eq]
  congr 1
  abel

theorem epsL_right_binding (b : GraphBase K) (p l m : K)
    (hQ : (Q b).det≠0) (hne : l≠m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    epsL b p*epsS b p=dj (Q b) 0 := by
  have hc := (shiftJet_L_commute b p l m hQ).symm.mul_right
    (shiftJet_L_commute b p m l hQ).symm
  rw [← shiftJet_product b p l m hne hs hp,hc.eq,
    shiftJet_product b p l m hne hs hp,L_binding b p hQ]

/-- The actual chart U has the same first jet as the root-free
physical multiplier times the complementary shifted donor factor. -/
theorem movingU_physical (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hl : ((refR b l).transpose*Om b.physical).det≠0) :
    movingU b l (rootDot p l m)=
      epsL b p*shiftJet b p m l*dj (D b.physical 1) 0 := by
  let A := (refR b l).transpose*Om b.physical
  let B := (rootDot p l m • R b.physical 1).transpose*Om b.physical
  let N := epsL b p*shiftJet b p m l*dj (D b.physical 1) 0
  have hN : movingLref b l (rootDot p l m)*N=dj (weightedZ b) 0 := by
    rw [movingLref_shift b u hd p l m]
    unfold N
    calc
      _ = dj ((R b.physical 1).transpose*Om b.physical) 0*
          (shiftJet b p l m*epsL b p)*shiftJet b p m l*
          dj (D b.physical 1) 0 := by noncomm_ring
      _ = dj ((R b.physical 1).transpose*Om b.physical) 0*
          (epsL b p*(shiftJet b p l m*shiftJet b p m l))*
          dj (D b.physical 1) 0 := by
            rw [(shiftJet_L_commute b p l m hQ).eq]
            noncomm_ring
      _ = _ := by
        rw [shiftJet_product b p l m hne hs hp,
          epsL_right_binding b p l m hQ hne hs hp]
        simp [dj_mul,weightedZ,cache_eq,mul_assoc]
  change dj A B*N=dj (weightedZ b) 0 at hN
  change Worker17.inverseJet A B*dj (weightedZ b) 0=N
  rw [← hN,← mul_assoc,Worker17.inverseJet,
    inverseJet_left A B (inv A) (inv_left A hl)]
  rw [dj_mul,one_mul,one_mul,zero_mul,add_zero]
  -- The remaining expression is the entrywise eta expansion of N.
  ext i j
  apply TrivSqZeroExt.ext <;> rfl

def diagonalSlots (b : GraphBase K) (j : Fin 4) : DualNumber K :=
  ⟨b.A⁻¹*boundaryRow b (gauge b) 2 j,
    (slope b (rulingRatio b)/b.A)*boundaryRow b (gauge b) 2 j+
      b.A⁻¹*Agent28OddJetSlotBinding.etaSlot b j⟩

/-- The eta contribution survives precisely at first order. Both
moving-root and correction velocities are included. -/
theorem diagonalSlots_binding (b : GraphBase K) (l m : K)
    (hne : l≠m) (hp : l*m= -b.A) (j : Fin 4) :
    diagonalChartJet b l m*mixLeftJet b (rulingRatio b) l m j+
    diagonalChartJet b m l*mixRightJet b (rulingRatio b) l m j=
      diagonalSlots b j := by
  unfold diagonalChartJet
  rw [diagonal_mixing_jet b (rulingRatio b) l m _ hne hp,
    Agent28OddJetSlotBinding.mix1,Agent28OddJetSlotBinding.mix2_eq]
  apply TrivSqZeroExt.ext <;>
    simp [diagonalSlots,epsB,constantJet,Agent28OddJetSlotBinding.boundarySlot,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul] <;> ring

theorem diagonalSlots_qo (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    1+diagonalSlots b 0=epsQO b (slope b (rulingRatio b)) := by
  apply TrivSqZeroExt.ext
  · exact qo0_binding b u
  · have h : Agent28OddJetSlotBinding.etaSlot b 0=0 := rfl
    simp [diagonalSlots,epsQO,qo1,h]

/-- Linearity in all four slots, including the R term which is
multiplied by the moving odd denominator. -/
theorem oddSlotJet_linear (b : GraphBase K) (p : K)
    (a z : Fin 4 → DualNumber K) (c d : DualNumber K) (h : Fin 2) :
    c • oddSlotJet b p a h+d • oddSlotJet b p z h=
      oddSlotJet b p (fun j => c*a j+d*z j) h := by
  fin_cases h <;>
    simp [oddSlotJet,smul_add,smul_sub,smul_smul,Matrix.mul_smul,
      Matrix.mul_add,Matrix.mul_sub,add_smul] <;> module

theorem diagonal_odd_affine_binding (b : GraphBase K) (l m : K)
    (hne : l≠m) (hp : l*m= -b.A) (h : Fin 2) :
    ringAffine (movingOddAffine b (rulingRatio b) l m h)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=
    dj (R b.physical (oddIndex h)) 0+
      oddSlotJet b (rulingRatio b) (diagonalSlots b) h := by
  simp only [ringAffine,movingOddAffine,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_assoc]
  rw [oddSlotJet_linear]
  congr 1
  funext j
  exact diagonalSlots_binding b l m hne hp j

/-- The Agent28 numerator is exactly the same diagonal evaluation,
not a separate candidate first-order polynomial. -/
theorem diagonal_odd_affine_agent28 (b : GraphBase K) (l m : K)
    (hne : l≠m) (hp : l*m= -b.A) (h : Fin 2) :
    ringAffine (Agent28OddJetCoefficients.physicalOddAffine b
      (rulingRatio b) l m h)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=
    dj (R b.physical (oddIndex h)) 0+
      oddSlotJet b (rulingRatio b) (diagonalSlots b) h := by
  rw [← Agent28OddJetSlotBinding.moving_affine_binding b (rulingRatio b) l m hne h]
  exact diagonal_odd_affine_binding b l m hne hp h

end
end Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
