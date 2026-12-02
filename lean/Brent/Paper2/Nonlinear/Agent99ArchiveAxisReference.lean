import Brent.Paper2.Nonlinear.Agent99ArchiveAxisMultiplier
import Brent.Paper2.Nonlinear.Agent59JetSpectralSwap

/-! Reference transport and the opposite root order for the same
actual donor slot. All fixed physical matrices remain unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
open PhysicalSource ActualDonorCancellation ActualDonorDivision ActualNumerators
open FirstJetPath Agent26CrossBoundary
open Agent60CrossRulingJet (constantHom)
open PhysicalReference (refR weightedZ)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem separation_reverse (p l m : K) (hne : l≠m) :
    separationJetInv p m l= -separationJetInv p l m := by
  let L := rootJet p l m
  let M := rootJet p m l
  let z := separationJetInv p l m
  let w := separationJetInv p m l
  have hz : (M-L)*z=1 := separationJet_cancel p l m hne
  have hw : (L-M)*w=1 := separationJet_cancel p m l hne.symm
  have hz' : (L-M)*(-z)=1 := by
    calc
      _ = (M-L)*z := by ring
      _ = _ := hz
  change w= -z
  calc
    _ = ((L-M)*(-z))*w := by rw [hz',one_mul]
    _ = (-z)*((L-M)*w) := by ring
    _ = _ := by rw [hw,mul_one]

theorem mixLeftJet_swap (b : GraphBase K) (p l m : K) (hne : l≠m)
    (j : Fin 4) : mixLeftJet b p m l j=mixRightJet b p l m j := by
  unfold mixLeftJet mixRightJet
  rw [separation_reverse p l m hne]
  ring

/-- The original right odd slot has the same donor cancellation in
the opposite order. This does not swap the cubic reduction pivot. -/
theorem moving_right_slot_cancellation (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (hQ : (Q b).det≠0)
    (hm : (shift (X b) m).det≠0) (h : Fin 2) :
    (rootJet p l m-rootJet p m l) •
      oddSlotJet b p (mixRightJet b p l m) h =
      mixNum constantHom b (rootJet p l m) 0 •
        dj (R b.physical (oddIndex h)) 0+
      (dj (Q b) 0*shiftInverse b p m l)*
        donorQuotient constantHom b (rootJet p l m) h := by
  have hmix : mixRightJet b p l m=mixLeftJet b p m l := by
    funext j
    exact (mixLeftJet_swap b p l m hne j).symm
  rw [hmix]
  exact moving_slot_cancellation b u hd href hr he p m l hne.symm
    (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hQ hm h

/-- The moving Gram reference is the fixed physical Lrow(1) times
the moving shifted donor, with the exact derivative of the root. -/
theorem moving_gram_factor (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (p l m : K) :
    movingLref b l (rootDot p l m)=
      dj (Lrow b 1) 0*donorShift constantHom b (rootJet p l m) := by
  rw [movingLref,shift_jet,dj_mul]
  simp only [zero_mul,add_zero,Matrix.mul_smul,mul_one,
    Matrix.transpose_smul,Matrix.smul_mul]
  have h0 := PhysicalReference.reference_linear b u hd l
  change (refR b l).transpose*Om b.physical=
    Lrow b 1*shift (X b) l at h0
  rw [h0]
  rfl

/-- Normalized resolvent of the actual moving receiver. The identity
is obtained from its physical pairing equation and an explicit
left inverse, not by a fraction-field evaluation on dual numbers. -/
theorem moving_refU_factor (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (p l m : K)
    (hl : (shift (X b) l).det≠0)
    (hL : ((refR b l).transpose*Om b.physical).det≠0) :
    movingU b l (rootDot p l m)=
      shiftInverse b p l m*dj (Q b*D b.physical 1) 0 := by
  let L := movingLref b l (rootDot p l m)
  let A := shiftInverse b p l m*dj (Q b*D b.physical 1) 0
  let Li := Worker17.inverseJet ((refR b l).transpose*Om b.physical)
    (((rootDot p l m) • R b.physical 1).transpose*Om b.physical)
  have hleft : Li*L=1 := by
    change _*dj ((refR b l).transpose*Om b.physical)
      (((rootDot p l m) • R b.physical 1).transpose*Om b.physical)=1
    rw [Agent59JetSpectral.inverseJet_left _ _ hL,Agent59JetSpectral.dj_one]
  have hA : L*A=dj (weightedZ b) 0 := by
    dsimp only [L,A]
    rw [moving_gram_factor b u hd p l m]
    calc
      _ = dj (Lrow b 1) 0*
          (donorShift constantHom b (rootJet p l m)*shiftInverse b p l m)*
          dj (Q b*D b.physical 1) 0 := by noncomm_ring
      _ = _ := by
        rw [moving_shift_inverse b p l m hl,mul_one,dj_mul]
        simp only [mul_zero,zero_mul,add_zero]
        congr 1
        simp only [weightedZ,cache_eq,Lrow,mul_assoc]
  have hU : L*movingU b l (rootDot p l m)=dj (weightedZ b) 0 :=
    movingU_pairing b l (rootDot p l m) hL
  change movingU b l (rootDot p l m)=A
  calc
    _ = Li*(L*movingU b l (rootDot p l m)) := by
      rw [← mul_assoc,hleft,one_mul]
    _ = Li*(L*A) := by rw [hU,hA]
    _ = _ := by rw [← mul_assoc,hleft,one_mul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
