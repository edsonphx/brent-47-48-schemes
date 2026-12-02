import Brent.Paper2.Residual.ActualReceiverAffine

/-! The direct certificate needs only three off-reference
commutator matrices, with entries polynomial in the last
receiving coordinate. The actual cubic is a common divisor.
No new auxiliary chart or root choice enters the criterion. -/
namespace Brent.Paper2.Residual.ActualReceiverRemainder
open scoped BigOperators
open Nonlinear Receiving
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput)
open ActualReceiverAffine
noncomputable section

abbrev M := Matrix (Fin 8) (Fin 8) K
abbrev PM := Matrix (Fin 8) (Fin 8) (Polynomial K)

def ev : Polynomial K →+* K := Polynomial.evalRingHom actualInput.b

def iRef : M := receiving actualSource actualInput 1
def left : M := S actualSource actualInput
def value (i : Fin 4) : M := receiving actualSource actualInput i
def scalar (i : Fin 4) : K := ReceiverAffine.scale actualSource actualInput i

theorem iRef_nonzero : iRef.det≠0 := by
  change (RelativeCommuteTransport.oldReference 0).det≠0
  exact RelativeCommuteTransport.oldReference_nonzero 0

theorem left_nonzero : left.det≠0 := RelativeActualPair.S_det_nonzero

theorem scalar_nonzero (i : Fin 4) : scalar i≠0 :=
  ReceiverAffine.scale_nonzero actualSource actualInput qo_nonzero i

theorem N_value (i : Fin 4) :
    (N i).map ev=scalar i • (left*value i) :=
  N_eval i

theorem ref_value : (N 1).map ev=left*iRef := reference_eval

theorem ref_nonzero : ((N 1).map ev).det≠0 := by
  rw [ref_value,Matrix.det_mul]
  exact mul_ne_zero left_nonzero iRef_nonzero

theorem ref_inverse :
    inv ((N 1).map ev)=inv iRef*inv left := by
  apply inv_of_right
  rw [ref_value]
  calc
    _ = left*(iRef*inv iRef)*inv left := by noncomm_ring
    _ = _ := by rw [inv_right _ iRef_nonzero,mul_one,inv_right _ left_nonzero]

theorem adj_eq_scaled (A : M) (h : A.det≠0) :
    A.adjugate=A.det • inv A := by
  calc
    _ = (A.adjugate*A)*inv A := by rw [mul_assoc,inv_right _ h,mul_one]
    _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]

def numerator (i j : Fin 4) : PM :=
  N i*(N 1).adjugate*N j-N j*(N 1).adjugate*N i

/-- Polynomial divisibility gives an exact zero at the actual
formal cubic root, not a zero at a numerical sample. -/
theorem eval_dvd (p : Polynomial K) (h : cubic∣p) : ev p=0 := by
  obtain ⟨q,rfl⟩ := h
  rw [map_mul,show ev cubic=0 from cubic_eval_zero,zero_mul]

theorem numerator_zero (i j : Fin 4)
    (h : ∀ a b, cubic∣numerator i j a b) :
    (numerator i j).map ev=0 := by
  ext a b
  exact eval_dvd _ (h a b)

theorem cross_of_scaled_middle (i j : Fin 4) (J : M) (q : K)
    (hq : q≠0) (hJ : J=q • inv ((N 1).map ev))
    (h' : ((N i).map ev)*J*((N j).map ev)=
      ((N j).map ev)*J*((N i).map ev)) :
    value i*inv iRef*value j=value j*inv iRef*value i := by
  rw [hJ,ref_inverse] at h'
  simp only [N_value] at h'
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul] at h'
  have h'' : (scalar i*(q*scalar j)) •
      (left*(value i*inv iRef*value j))=
      (scalar i*(q*scalar j)) •
      (left*(value j*inv iRef*value i)) := by
    calc
      _ = (scalar i*(q*scalar j)) •
        ((left*value i)*(inv iRef*inv left)*(left*value j)) := by
          congr 1
          calc
            _ = left*(value i*inv iRef*(inv left*left)*value j) := by
              rw [inv_left _ left_nonzero,mul_one]
            _ = _ := by noncomm_ring
      _ = (scalar j*(q*scalar i)) •
        ((left*value j)*(inv iRef*inv left)*(left*value i)) := by
          simpa only [mul_assoc] using h'
      _ = _ := by
        rw [show scalar j*(q*scalar i)=
          scalar i*(q*scalar j) by ring]
        congr 1
        calc
          _ = left*(value j*inv iRef*(inv left*left)*value i) := by noncomm_ring
          _ = _ := by rw [inv_left _ left_nonzero,mul_one]
  have hc : left*(value i*inv iRef*value j)=
      left*(value j*inv iRef*value i) := by
    ext a b
    apply mul_left_cancel₀ (mul_ne_zero (scalar_nonzero i)
      (mul_ne_zero hq (scalar_nonzero j)))
    simpa only [Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun h'' a) b
  have he := congrArg (fun M : M => inv left*M) hc
  simpa only [← mul_assoc,inv_left _ left_nonzero,one_mul] using he

theorem cross_of_numerator (i j : Fin 4)
    (h : (numerator i j).map ev=0) :
    value i*inv iRef*value j=value j*inv iRef*value i := by
  have h' : ((N i).map ev)*((N 1).map ev).adjugate*((N j).map ev)=
      ((N j).map ev)*((N 1).map ev).adjugate*((N i).map ev) := by
    apply sub_eq_zero.mp
    have ha : (N 1).adjugate.map ev = ((N 1).map ev).adjugate :=
      ev.map_adjugate _
    simpa only [numerator,Matrix.map_mul,Matrix.map_sub,ha] using h
  exact cross_of_scaled_middle i j _ _ ref_nonzero (adj_eq_scaled _ ref_nonzero) h'

theorem commute_of_numerator (i j : Fin 4)
    (h : ∀ a b, cubic∣numerator i j a b) :
    Commute (value i*inv iRef) (value j*inv iRef) := by
  have hc := congrArg (fun X : M => X*inv iRef)
    (cross_of_numerator i j (numerator_zero i j h))
  simpa only [mul_assoc] using hc

/-- Exactly three independent non-reference pairs. A polynomial
division certificate for these supplies every one of the original
eight-slice normalized commutators. -/
theorem receiving_of_commutes
    (h02' : Commute (value 0*inv iRef) (value 2*inv iRef))
    (h03' : Commute (value 0*inv iRef) (value 3*inv iRef))
    (h23' : Commute (value 2*inv iRef) (value 3*inv iRef)) :
    ActualPhysicalClosure.ReceivingCompatible := by
  have h1 : value 1*inv iRef=1 := inv_right _ iRef_nonzero
  have hAll (i j : Fin 4) : Commute (value i*inv iRef) (value j*inv iRef) := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact Commute.refl _
      | exact h02'
      | exact h02'.symm
      | exact h03'
      | exact h03'.symm
      | exact h23'
      | exact h23'.symm
      | rw [h1]; exact Commute.one_left _
      | rw [h1]; exact Commute.one_right _
  intro i j
  change Commute
    (Receiving.aggregate actualSource actualInput 0 i*inv iRef)
    (Receiving.aggregate actualSource actualInput 0 j*inv iRef)
  by_cases hi : i.val<4
  · simp [aggregate,hi,Commute.zero_left]
  by_cases hj : j.val<4
  · simp [aggregate,hj,Commute.zero_right]
  simpa only [aggregate,if_pos rfl,hi,hj,if_false,value] using
    hAll (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

theorem receiving_of_three
    (h02 : ∀ a b, cubic∣numerator 0 2 a b)
    (h03 : ∀ a b, cubic∣numerator 0 3 a b)
    (h23 : ∀ a b, cubic∣numerator 2 3 a b) :
    ActualPhysicalClosure.ReceivingCompatible := by
  have h02' := commute_of_numerator 0 2 h02
  have h03' := commute_of_numerator 0 3 h03
  have h23' := commute_of_numerator 2 3 h23
  exact receiving_of_commutes h02' h03' h23'

theorem closure_of_three
    (h02 : ∀ a b, cubic∣numerator 0 2 a b)
    (h03 : ∀ a b, cubic∣numerator 0 3 a b)
    (h23 : ∀ a b, cubic∣numerator 2 3 a b) :
    RelativeDivisor.residual=0 ∧ RelativeParameter.parameter≠0 ∧
      (∀ i : Fin 256, RelativeTarget.solution (RelativeAugmentedChart.total i)=
        RelativeTarget.solution (RelativeTarget.target i)) ∧
      RelativeTarget.solution RelativeAugmentedChart.h≠0 :=
  ActualPhysicalClosure.actual_total_of_receiving (receiving_of_three h02 h03 h23)

end
end Brent.Paper2.Residual.ActualReceiverRemainder
