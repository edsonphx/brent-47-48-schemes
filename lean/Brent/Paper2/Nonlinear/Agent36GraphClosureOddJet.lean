import Brent.Paper2.Nonlinear.Agent36GraphClosurePhysicalJet

namespace Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open ActualNumerators (oddIndex)
open FirstJetPhysical (q0)
open DonorDivisionActualCoefficients (boundaryMatrix etaMatrix)
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def slotMatrix (a : Fin 4 → DualNumber K) :
    Matrix (Fin 2) (Fin 2) (DualNumber K) :=
  !![a 1,a 2;a 3,-a 1]

def oddPairJet (b : GraphBase K)
    (M : Matrix (Fin 2) (Fin 2) (DualNumber K)) (h : Fin 2) : Jet8 K :=
  M h 0 • dj (D b.physical 2) 0+M h 1 • dj (D b.physical 3) 0

theorem oddPairJet_slots (b : GraphBase K) (a : Fin 4 → DualNumber K) (h : Fin 2) :
    oddPairJet b (slotMatrix a) h=
      (if h=0 then a 1 • dj (D b.physical 2) 0+a 2 • dj (D b.physical 3) 0
      else a 3 • dj (D b.physical 2) 0-a 1 • dj (D b.physical 3) 0) := by
  fin_cases h <;> simp [oddPairJet,slotMatrix,neg_smul,sub_eq_add_neg]

theorem oddPairJet_smul (b : GraphBase K) (a : DualNumber K)
    (M : Matrix (Fin 2) (Fin 2) (DualNumber K)) (h : Fin 2) :
    oddPairJet b (a • M) h=a • oddPairJet b M h := by
  simp [oddPairJet,Matrix.smul_apply,smul_eq_mul,smul_smul,smul_add]

theorem oddPairJet_dj (b : GraphBase K) (M N : M2 (K:=K)) (h : Fin 2) :
    oddPairJet b (dj M N) h=
      dj (mix2 M (D b.physical) (oddIndex h))
        (mix2 N (D b.physical) (oddIndex h)) := by
  fin_cases h <;>
    simp [oddPairJet,dj_smul,dj_add,dj,mix2,oddIndex,Fin.sum_univ_two,Fin.ofNat,
      smul_eq_mul,zero_smul,add_zero]

theorem diagonalSlots_matrix (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    slotMatrix (diagonalSlots b)=dj (odd0 b) (odd1 b (slope b (rulingRatio b))) := by
  have h0 : b.A⁻¹ • boundaryMatrix b 2=odd0 b := by
    rw [boundaryC b u,smul_smul,odd0,← mul_assoc,inv_mul_cancel₀ u.physical.A,one_mul]
  rw [← h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply TrivSqZeroExt.ext <;>
    simp [slotMatrix,diagonalSlots,dj,odd1,boundaryMatrix,etaMatrix,
      Agent28OddJetSlotBinding.etaSlot,etaRow,EtaArchive.actualSource,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- Includes the scalar denominator derivative, with no division in
the dual-number ring. -/
theorem diagonalSlots_donor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h : Fin 2) :
    oddPairJet b (slotMatrix (diagonalSlots b)) h=
      epsQO b (slope b (rulingRatio b)) •
        dj (mix2 (even0 b) (D b.physical) (oddIndex h))
          (mix2 (normOdd1 b (slope b (rulingRatio b))) (D b.physical) (oddIndex h)) := by
  rw [diagonalSlots_matrix b u,← odd_quotient_binding b u,
    oddPairJet_smul,oddPairJet_dj]

theorem odd_extra (b : GraphBase K) (h : Fin 2) :
    mix2 (even0 b) (D b.physical) (oddIndex h)=
      ActualDonorCompatibility.extra b (oddIndex h) := by
  fin_cases h <;> simp [even0,mix2,oddIndex,ActualDonorCompatibility.extra,
    Fin.sum_univ_two,Fin.ofNat]

/-- This is the actual physical receiving jet before the constant
vertex frame. Its base is the actual graph diagonal, and its
derivative is FirstJetPath.receivingDot. -/
def physicalOddReceivingJet (b : GraphBase K) (h : Fin 2) : Jet8 K :=
  dj (R b.physical (oddIndex h)+ActualDonorCompatibility.extra b (oddIndex h))
    (receivingDot b (rulingRatio b) h)

theorem physicalOddReceivingJet_expression (b : GraphBase K) (h : Fin 2) :
    dj (R b.physical (oddIndex h)) 0+
      epsL b (rulingRatio b)*
        dj (mix2 (even0 b) (D b.physical) (oddIndex h))
          (mix2 (normOdd1 b (slope b (rulingRatio b))) (D b.physical) (oddIndex h))=
      physicalOddReceivingJet b h := by
  simp only [epsL,dj_mul,dj_add,one_mul,zero_add]
  rw [odd_extra]
  unfold physicalOddReceivingJet receivingDot
  rw [odd_extra]
  congr 1
  abel

/-- Exact chart numerator transport, with the full moving scalar
denominator. It is an equality of dual matrices, not just of
their diagonal entries or of their constant terms. -/
theorem diagonal_odd_numerator_physical (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hne : l≠m) (hp : l*m= -b.A) (h : Fin 2) :
    ringAffine (movingOddAffine b (rulingRatio b) l m h)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=
      epsQO b (slope b (rulingRatio b)) • physicalOddReceivingJet b h := by
  rw [diagonal_odd_affine_binding b l m hne hp h,oddSlotJet,
    ← oddPairJet_slots,diagonalSlots_donor b u h]
  rw [Matrix.mul_smul,← physicalOddReceivingJet_expression b h,smul_add]
  have hq := diagonalSlots_qo b u
  rw [← hq,add_smul,one_smul]
  abel

theorem diagonal_odd_numerator_agent28 (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hne : l≠m) (hp : l*m= -b.A) (h : Fin 2) :
    ringAffine (Agent28OddJetCoefficients.physicalOddAffine b
      (rulingRatio b) l m h) (diagonalChartJet b l m)
      (diagonalChartJet b m l)=
      epsQO b (slope b (rulingRatio b)) • physicalOddReceivingJet b h := by
  rw [← Agent28OddJetSlotBinding.moving_affine_binding b (rulingRatio b) l m hne h]
  exact diagonal_odd_numerator_physical b u l m hne hp h

theorem physicalOddReceivingJet_fst (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (hQ : (Q b).det≠0) (h : Fin 2) :
    (physicalOddReceivingJet b h).map jetFst=
      receiving (EtaArchive.actualSource b) (diagonalInput b) (oddIndex h) := by
  rw [receiving_diagonal b u hQ]
  rfl

end
end Brent.Paper2.Nonlinear.Receiving.Agent36GraphClosure
