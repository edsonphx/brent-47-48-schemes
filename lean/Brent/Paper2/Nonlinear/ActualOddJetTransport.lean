import Brent.Paper2.Nonlinear.ActualOddRulingDegree
import Brent.Paper2.Nonlinear.FirstJetPath

/-! Root-coordinate transport for the actual pole-cleared quadratic
odd numerator. The jet is entrywise and retains the derivative of
the clearing scalar until the constant commutator is zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddJetTransport
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open FirstJetPath
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def polyJet (P : Polynomial K) (x v : K) : DualNumber K :=
  ⟨P.eval x, v * P.derivative.eval x⟩

theorem polyJet_mul (P Q : Polynomial K) (x v : K) :
    polyJet (P*Q) x v=polyJet P x v*polyJet Q x v := by
  apply TrivSqZeroExt.ext
  · simp [polyJet,TrivSqZeroExt.fst_mul]
  · simp [polyJet,Polynomial.derivative_mul,DualNumber.snd_mul,smul_eq_mul]
    <;> ring

theorem polyJet_add (P Q : Polynomial K) (x v : K) :
    polyJet (P+Q) x v=polyJet P x v+polyJet Q x v := by
  apply TrivSqZeroExt.ext <;> simp [polyJet,mul_add]

def matrixJet (P : PM (K:=K)) (x v : K) :
    Matrix (Fin 8) (Fin 8) (DualNumber K) :=
  dj (evaluate P x) (fun i j => v*(P i j).derivative.eval x)

theorem matrixJet_entry (P : PM (K:=K)) (x v : K) (i j : Fin 8) :
    matrixJet P x v i j=polyJet (P i j) x v := by
  rfl

/-- A zero constant term removes the derivative of the clearing
factor. Both the scalar and the actual root velocity are cancelled. -/
theorem cleared_jet_cancel (P : Polynomial K) (x v a da : K)
    (ha : a≠0) (hv : v≠0) (hP : P.eval x=0)
    (hjet : (⟨a,da⟩ : DualNumber K)*polyJet P x v=0) :
    P.derivative.eval x=0 := by
  have h := congrArg (fun z : DualNumber K => z.snd) hjet
  simp [polyJet,DualNumber.snd_mul,smul_eq_mul,hP] at h
  exact (mul_eq_zero.mp (show a*(v*P.derivative.eval x)=0 by
    simpa [mul_comm,mul_left_comm,mul_assoc] using h)).resolve_left ha
    |> fun h' => (mul_eq_zero.mp h').resolve_left hv

/-- The velocity is not an additional unit assumption: it follows
from the simple graph-root equation and the actual ruling denominator.
The physical jet premise is deliberately retained, not inferred from
the constant graph-boundary identity. -/
theorem actual_k2_derivative (b : GraphBase K) (p l m dl a da : K)
    (hs : l+m= -cg b.physical) (hne : l≠m)
    (hD : rulingD p l≠0)
    (hroot : (2*l+cg b.physical)*dl+rulingD p l=0)
    (ha : a≠0) (h0 : K2 b p l=0)
    (hjet : (⟨a,da⟩ : DualNumber K) • matrixJet (k2Poly b p) l dl=0) :
    ∀ i j, (k2Poly b p i j).derivative.eval l=0 := by
  have hv := (graph_root_velocity b p l m dl hs hne hD hroot).2
  intro i j
  have he : (k2Poly b p i j).eval l=0 := by
    have h := congrFun (congrFun (eval_k2Poly b p l) i) j
    rw [h0,Matrix.zero_apply] at h
    exact h
  apply cleared_jet_cancel _ l dl a da ha hv he
  have h := congrFun (congrFun hjet i) j
  simpa only [Matrix.smul_apply,smul_eq_mul,matrixJet_entry,Matrix.zero_apply] using h

end
end Brent.Paper2.Nonlinear.Receiving.ActualOddJetTransport
