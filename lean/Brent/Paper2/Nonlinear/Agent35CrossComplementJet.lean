import Brent.Paper2.Nonlinear.Agent35CrossComplementReferenceGauge
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryCoefficientJet
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryRows

/-! Moving-root algebra for the actual common quadratic. The
normalization derivative is canceled only under an explicit
graph-zero hypothesis on the reduced coefficient. No field-valued
inverse is evaluated in the dual-number ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource ActualDonorCancellation CubicBalance
open Agent26CrossBoundary FirstJetPath
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem rootJet_mobius (b : GraphBase K) (p l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    (1+constantJet p*rootJet p l m)*rootJet p m l=
      constantJet (-(cg b.physical+b.A*p))-rootJet p l m := by
  have hsum := rootDot_sum p l m hne
  have hprod := rootDot_prod p l m hne
  apply TrivSqZeroExt.ext
  · simp [constantJet,rootJet,TrivSqZeroExt.fst_mul]
    linear_combination hs+p*hp
  · simp [constantJet,rootJet,DualNumber.snd_mul,smul_eq_mul,
      TrivSqZeroExt.fst_mul]
    linear_combination hsum+p*hprod

/-- Evaluation in the dual ring of the three actual polynomial
coefficients, retaining both the linear and quadratic derivatives. -/
def commonJet (d : AxisData K) (p n x dx : K) :
    Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  dj (coeff0 d n) 0+ (⟨x,dx⟩ : DualNumber K) • dj (coeff1 d p n) 0+
    (⟨x,dx⟩ : DualNumber K)^2 • dj (coeff2 d p) 0

theorem commonJet_exact (d : AxisData K) (p n x dx : K) :
    commonJet d p n x dx=
      dj ((commonPoly d p n).map (Polynomial.evalRingHom x))
        (fun i j => dx*(commonPoly d p n i j).derivative.eval x) := by
  ext i j
  apply TrivSqZeroExt.ext
  · simp [commonJet,dj,commonPoly,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,pow_two,TrivSqZeroExt.fst_mul] <;> ring
  · simp [commonJet,dj,commonPoly,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,pow_two,DualNumber.snd_mul,TrivSqZeroExt.fst_mul,
      Polynomial.derivative_add,Polynomial.derivative_mul] <;> ring

/-- Moving coefficient, selected from the actual common-pivot
dual reduction, rather than from a generic field vector. -/
def physicalAxisJet (b : GraphBase K) (p l m : K) (h s : Fin 2) :
    Matrix (Fin 8) (Fin 8) (DualNumber K) :=
  fun i j => if s=0 then (movingReduced b p l m h s i j).c
    else (movingReduced b p l m h s i j).d

def physicalAxisDot (b : GraphBase K) (p l m : K) (h s : Fin 2) : M8 :=
  fun i j => (physicalAxisJet b p l m h s i j).snd

theorem physicalAxisDot_entries (b : GraphBase K) (p l m : K)
    (h g : Fin 2) (i : Fin 16) :
    derivativeEntries b p l m h g 0 0 i=
      physicalAxisDot b p l m h 0
        (Fin.ofNat 8 (4*g.val+i.val/4))
        (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4)) ∧
    derivativeEntries b p l m h g 1 1 i=
      physicalAxisDot b p l m h 1
        (Fin.ofNat 8 (4*g.val+i.val/4))
        (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4)) := by
  constructor <;> simp [derivativeEntries,jetFive,physicalAxisDot,physicalAxisJet]

/-- Exact product rule with the physical fixed gauge. The derivative
of the entire clearing scalar (Gram factor, determinant, separation,
ruling factor or pivot, when present) multiplies the graph-zero
coefficient and hence disappears. -/
theorem normalize_graph_zero (b : GraphBase K)
    (a : Matrix (Fin 8) (Fin 8) (DualNumber K))
    (hzero : ∀ i j, (a i j).fst=0) (f : DualNumber K) :
    f • (dj (Om b.physical) 0*a*dj (fixedGauge b) 0)=
      dj 0 (f.fst • (Om b.physical*(fun i j => (a i j).snd)*fixedGauge b)) := by
  have ha : a=dj 0 (fun i j => (a i j).snd) := by
    ext i j
    apply TrivSqZeroExt.ext
    · exact hzero i j
    · rfl
  rw [ha,dj_mul,dj_mul,dj_smul]
  simp

/-- The common quadratic implies the precise equality of the two
normalized derivatives when its two graph zeros and its physical
jet bindings have been supplied. This is the degree-to-jet
interface; it does not assert either missing physical binding. -/
theorem commonJet_ruling (b : GraphBase K) (h g k : Fin 2)
    (p l m EL EM : K) (hp : p=PhysicalReference.rulingRatio b)
    (i j : Fin 4) (hne : l≠m)
    (hs : l+m= -cg b.physical)
    (hl : qscalar b l=0) (hm : qscalar b m=0)
    (h0 : (actualCommonPoly b h g k i j).eval l=0)
    (h1 : (actualCommonPoly b h g k i j).eval m=0)
    (hpl : 1+p*l≠0) (hpm : 1+p*m≠0)
    (hL : (commonJet (actualAxisData b h g k) p
      (-(cg b.physical+b.A*p)) l (rootDot p l m) i j).snd=(1+p*l)*EL)
    (hM : (commonJet (actualAxisData b h g k) p
      (-(cg b.physical+b.A*p)) m (rootDot p m l) i j).snd=(1+p*m)*EM) :
    EL=EM := by
  subst p
  rw [commonJet_exact] at hL hM
  exact ruling_from_common_quadratic b (actualCommonPoly b h g k i j)
    l m (PhysicalReference.rulingRatio b) EL EM hne hs hl hm
    (actualCommonPoly_degree b h g k i j) h0 h1 hpl hpm hL hM

/-- Final sixteen rows in the archived ordering, once the
determinant-weighted equality of the two physical axis derivatives
has been established. No condition is imposed on the generic
field coefficient vector. -/
theorem actual_ruling_rows (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (d : CrossCoefficient.Data K)
    (hweighted : ∀ i : Fin 16,
      d.leftDet*physicalAxisDot b p l m h 0
        (Fin.ofNat 8 (4*g.val+i.val/4))
        (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))=
      d.rightDet*physicalAxisDot b p l m h 1
        (Fin.ofNat 8 (4*g.val+i.val/4))
        (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))) :
    ∀ i : Fin 16, (∑ j, CrossCoefficient.rulingRow d i j*
      actualDerivativeVector b p l m h g j)=0 := by
  intro i
  unfold actualDerivativeVector
  rw [ruling_row_action]
  obtain ⟨h0,h1⟩ := physicalAxisDot_entries b p l m h g i
  rw [h0,h1,hweighted i,sub_self]

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
