import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.ReceivingZeroSection
import Brent.Paper2.Residual.ActualPhysicalClosure

/-! Eliminate the archived eta correction from the actual odd
receiver pencils using the newly established donor quotient.
This is a characteristic-zero identity on the actual regular
domain. In particular no sample-root or eta coefficient
specialization occurs in the new formula. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddElimination
open scoped BigOperators
open PhysicalSource GraphReflection
open DonorDivisionActualCoefficients ActualDonorDivision
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def B (b : GraphBase K) (i : Fin 3) (h : Fin 2) : M8 (K:=K) :=
  fullMix b (boundaryMatrix b i) h

def E (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  fullMix b (etaMatrix b) h

def oddMixMatrix (s : Source K) (v : Input K) : M2 (K:=K) :=
  !![oddMix s v 1,oddMix s v 2;oddMix s v 3,-oddMix s v 1]

def p (b : GraphBase K) (i : Fin 2) : K := ruling b (gauge b) i

def direction (s : Source K) (v : Input K) : K :=
  v.b*p s.base 0-v.a*p s.base 1

theorem correction_weight (s : Source K) (v : Input K) :
    cg s.base.physical*v.a+mn s v+s.base.A*v.b=v.u*direction s v := by
  unfold mn direction p
  ring

theorem mix_entry (b : GraphBase K) (v : Input K) (j : Fin 4) :
    oddMix (EtaArchive.actualSource b) v j=
      v.a*boundaryRow b (gauge b) 0 j+
      v.b*boundaryRow b (gauge b) 2 j+
      (v.u*direction (EtaArchive.actualSource b) v)*
        (![0,EtaArchive.correction b 0,EtaArchive.correction b 1,
          EtaArchive.correction b 2] : Fin 4 → K) j := by
  have h := correction_weight (EtaArchive.actualSource b) v
  have hzero : boundaryRow b (gauge b) 1 j=0 := by
    simp only [boundaryRow,if_pos rfl,Pi.zero_apply]
  change v.a*(boundaryRow b (gauge b) 0 j+
      cg b.physical*(_ : K))+mn (EtaArchive.actualSource b) v*
        (boundaryRow b (gauge b) 1 j+1*(_ : K))+
      v.b*(boundaryRow b (gauge b) 2 j+b.A*(_ : K))=_
  rw [hzero,zero_add,one_mul]
  change cg b.physical*v.a+mn (EtaArchive.actualSource b) v+
    b.A*v.b=v.u*direction (EtaArchive.actualSource b) v at h
  linear_combination
    ((![0,EtaArchive.correction b 0,EtaArchive.correction b 1,
      EtaArchive.correction b 2] : Fin 4 → K) j)*h

theorem oddMix_boundary (b : GraphBase K) (v : Input K) :
    oddMixMatrix (EtaArchive.actualSource b) v=
      v.a • boundaryMatrix b 0+v.b • boundaryMatrix b 2+
        (v.u*direction (EtaArchive.actualSource b) v) • etaMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [oddMixMatrix,boundaryMatrix,etaMatrix,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const,mix_entry] <;> ring

theorem fullMix_add (b : GraphBase K) (M N : M2) (h : Fin 2) :
    fullMix b (M+N) h=fullMix b M h+fullMix b N h := by
  simp only [fullMix,Matrix.add_apply,add_smul]
  abel

theorem fullMix_smul (b : GraphBase K) (c : K) (M : M2) (h : Fin 2) :
    fullMix b (c • M) h=c • fullMix b M h := by
  simp [fullMix,Matrix.smul_apply,smul_eq_mul,smul_add,smul_smul]

theorem numerator (b : GraphBase K) (v : Input K) (h : Fin 2) :
    fullMix b (oddMixMatrix (EtaArchive.actualSource b) v) h=
      v.a • B b 0 h+v.b • B b 2 h+
        (v.u*direction (EtaArchive.actualSource b) v) • E b h := by
  rw [oddMix_boundary,fullMix_add,fullMix_add,
    fullMix_smul,fullMix_smul,fullMix_smul]
  rfl

/-- Exact elimination of the large eta archive from the odd
correction after multiplying by the common even denominator S. -/
theorem cleared_odd (b : GraphBase K) (v : Input K) (h : Fin 2)
    (u : GraphOpen b) (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    Q b*fullMix b (oddMixMatrix (EtaArchive.actualSource b) v) h=
      S (EtaArchive.actualSource b) v*
        (v.a • B b 0 h+v.b • B b 2 h)+
      v.u • ((v.b • X b-v.a • (1 : M8))*
        (p b 0 • B b 0 h+p b 1 • B b 2 h)) := by
  rw [numerator]
  simp only [Matrix.mul_add,Matrix.mul_smul]
  have hD : Q b*E b h=X b*B b 0 h+B b 2 h :=
    actual_division b u hd hl hr he h
  rw [hD]
  simp only [S,cache_eq,EtaArchive.actualSource,direction,p,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,
    smul_add,smul_sub,smul_smul]
  module

def reducedOdd (b : GraphBase K) (v : Input K) (h : Fin 2) : M8 (K:=K) :=
  v.a • B b 0 h+v.b • B b 2 h+
    v.u • (inv (S (EtaArchive.actualSource b) v)*
      ((v.b • X b-v.a • (1 : M8))*
        (p b 0 • B b 0 h+p b 1 • B b 2 h)))

/-- No eta slot evaluation is necessary for the two odd matrix
numerators. The scalar qo is already independent of eta. -/
theorem odd_eliminated (b : GraphBase K) (v : Input K) (h : Fin 2)
    (u : GraphOpen b) (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0) :
    L (EtaArchive.actualSource b) v*
      fullMix b (oddMixMatrix (EtaArchive.actualSource b) v) h=
      reducedOdd b v h := by
  let s := EtaArchive.actualSource b
  have hclear := cleared_odd b v h u hd hl hr he
  have hmul : S s v*(L s v*fullMix b (oddMixMatrix s v) h)=
      S s v*reducedOdd b v h := by
    rw [← mul_assoc,ActualCubic.S_mul_L s v hS]
    rw [hclear]
    unfold reducedOdd
    rw [Matrix.mul_add,Matrix.mul_smul,← mul_assoc (S s v),
      inv_right _ hS,one_mul]
  have hc := congrArg (fun M : M8 => inv (S s v)*M) hmul
  simpa only [← mul_assoc,inv_left _ hS,one_mul] using hc

theorem qo_boundary (s : Source K) (v : Input K) :
    qo s v=1+v.a*boundaryRow s.base (gauge s.base) 0 0+
      v.b*boundaryRow s.base (gauge s.base) 2 0 := by
  have hzero : boundaryRow s.base (gauge s.base) 1 0=0 := by
    simp only [boundaryRow,if_pos rfl,Pi.zero_apply]
  simp only [qo,oddMix,mixing,xi,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Matrix.head_cons,Matrix.head_fin_const,mul_zero,
    add_zero,hzero]
  ring

theorem odd_slice (b : GraphBase K) (v : Input K) (h : Fin 2)
    (u : GraphOpen b) (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0) :
    receiving (EtaArchive.actualSource b) v (ActualNumerators.oddIndex h)=
      R b.physical (ActualNumerators.oddIndex h)+
        (qo (EtaArchive.actualSource b) v)⁻¹ • reducedOdd b v h := by
  rw [← odd_eliminated b v h u hd hl hr he hS]
  fin_cases h <;>
    simp [ActualNumerators.oddIndex,receiving,cache_eq,fullMix,oddMixMatrix,
      neg_smul,sub_eq_add_neg]

end Brent.Paper2.Nonlinear.Receiving.ActualOddElimination

namespace Brent.Paper2.Residual.ActualOddElimination
open Nonlinear RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeMovingRegular
open PhysicalSource (M8)
noncomputable section

local notation "b" => movingBase
local notation "b₀" => Receiving.anchorBase

/-- The remaining alternating form is polynomial in four of the
base coordinates; its regularity requires no new implicit lift. -/
theorem omega_regular : MatAt ctx (PhysicalSource.Om b.physical)
    (PhysicalSource.Om b₀.physical) := by
  have hA := A_regular
  have hT := T_regular
  have hs := s_regular
  have hr := r_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [PhysicalSource.Om,PhysicalSource.graded,PhysicalSource.omega,
      PhysicalSource.flip,Fin.ofNat] <;>
    repeat' first | assumption | exact RegularAt.zero ctx |
      exact RegularAt.one ctx | apply RegularAt.nat |
      apply RegularAt.mul | apply RegularAt.add | apply RegularAt.sub |
      apply RegularAt.neg

theorem Lrow_regular : MatAt ctx (Receiving.ActualDonorDivision.Lrow b 1)
    (Receiving.ActualDonorDivision.Lrow b₀ 1) :=
  matrix_mul ctx (fun i j => receiver_regular 1 j i) omega_regular

theorem Lrow_nonzero : (Receiving.ActualDonorDivision.Lrow b 1).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx Lrow_regular (by decide))).ne_zero

theorem etaDen_nonzero : Receiving.EtaDivisionData.etaDen b.physical≠0 := by
  rw [← Receiving.EtaDivisionData.etaDen_binding]
  exact ne_of_regular RelativeAggregateRegular.denominator_regular (by decide)

theorem actual_odd (h : Fin 2) :
    Receiving.receiving actualSource actualInput (Receiving.ActualNumerators.oddIndex h)=
      PhysicalSource.R b.physical (Receiving.ActualNumerators.oddIndex h)+
      (Receiving.qo actualSource actualInput)⁻¹ •
        Receiving.ActualOddElimination.reducedOdd b actualInput h :=
  Receiving.ActualOddElimination.odd_slice b actualInput h
    (ActualReflectedTarget.graphOpen b moving_marked)
    RelativeActualPair.donor_det_nonzero Lrow_nonzero
    (ne_of_regular r_regular (by decide)) etaDen_nonzero
    RelativeActualPair.S_det_nonzero

end
end Brent.Paper2.Residual.ActualOddElimination
