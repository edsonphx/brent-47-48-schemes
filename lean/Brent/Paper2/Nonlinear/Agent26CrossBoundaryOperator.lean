import Brent.Paper2.Nonlinear.Agent26CrossBoundaryCoefficientJet
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryRows

/-! Actual cross boundary row interfaces. These isolate the remaining
geometric obligations: a common quadratic with its actual axis jet
bindings, and the physical diagonal transport with its graph zeros.
No vanishing of the generic coefficient vector is required. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
open PhysicalSource ActualCrossReduction ActualNumerators ActualDonorCancellation
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rulingIndex (i : Fin 16) : Fin 96 :=
  ⟨48+i.val,by have hi := i.isLt; omega⟩

def diagonalIndex (s : Fin 2) (i : Fin 16) : Fin 96 :=
  ⟨64+16*s.val+i.val,by have hs := s.isLt; have hi := i.isLt; omega⟩

theorem actual_ruling_row (b : GraphBase K) (l m c d : K) (g : Fin 2)
    (i : Fin 16) (j : Fin 160) :
    CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (rulingIndex i) j =
    CrossCoefficient.rulingRow (physicalBoundaryData b l m g) i j := by
  fin_cases i <;> rfl

theorem actual_diagonal_row (b : GraphBase K) (l m c d : K) (g s : Fin 2)
    (i : Fin 16) (j : Fin 160) :
    CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (diagonalIndex s i) j =
    CrossCoefficient.diagonalRow (physicalBoundaryData b l m g)
      ⟨16*s.val+i.val,by have hs := s.isLt; have hi := i.isLt; omega⟩ j := by
  fin_cases s <;> fin_cases i <;> rfl

def derivativeMatrix (b : GraphBase K) (p l m : K) (h s : Fin 2)
    (k : Fin 5) : M8 (K:=K) :=
  fun i j => jetFive (movingReduced b p l m h s i j) k

/-- The actual determinant-weighted rows follow from the SAME quadratic
at the two graph roots. The polynomial construction, bound and jet
bindings are explicitly outstanding inputs, not a closure claim. -/
theorem rulingRows_from_quadratic (b : GraphBase K) (u : UnitOpen b.physical)
    (l m c d : K) (h g : Fin 2)
    (F : Matrix (Fin 8) (Fin 8) (Polynomial K))
    (hne : l≠m) (hs : l+m= -cg b.physical)
    (hl : qscalar b l=0) (hm : qscalar b m=0)
    (hO : (Om b.physical).det≠0)
    (hpl : 1+PhysicalReference.rulingRatio b*l≠0)
    (hpm : 1+PhysicalReference.rulingRatio b*m≠0)
    (hdeg : ∀ i j, (F i j).natDegree≤2)
    (h0 : ∀ i j, (F i j).eval l=0)
    (h1 : ∀ i j, (F i j).eval m=0)
    (hL : ∀ i j, rootDot (PhysicalReference.rulingRatio b) l m*
        (F i j).derivative.eval l=
      (1+PhysicalReference.rulingRatio b*l)*
        (pg b l*derivativeMatrix b (PhysicalReference.rulingRatio b) l m h 0 0 i j))
    (hM : ∀ i j, rootDot (PhysicalReference.rulingRatio b) m l*
        (F i j).derivative.eval m=
      (1+PhysicalReference.rulingRatio b*m)*
        (pg b m*derivativeMatrix b (PhysicalReference.rulingRatio b) l m h 1 1 i j))
    (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (rulingIndex i) j*
        actualDerivativeVector b (PhysicalReference.rulingRatio b) l m h g j)=0 := by
  let p := PhysicalReference.rulingRatio b
  have hp : pg b l • derivativeMatrix b p l m h 0 0 =
      pg b m • derivativeMatrix b p l m h 1 1 := by
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    exact ruling_from_common_quadratic b (F i j) l m p _ _ hne hs hl hm
      (hdeg i j) (h0 i j) (h1 i j) hpl hpm (hL i j) (hM i j)
  have hd := pg_det_common b u l m g hO _ _ hp
  have he := congrFun (congrFun hd (Fin.ofNat 8 (4*g.val+i.val/4)))
      (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  simp_rw [actual_ruling_row]
  unfold actualDerivativeVector
  rw [ruling_row_action]
  apply sub_eq_zero.mpr
  exact he

/-- The diagonal rows are coefficient derivatives at the graph roots.
The physical raw jet and the determinant tangent must be supplied
before invoking this interface. Cubic subtraction is transported
before evaluating the nilpotent component. -/
theorem diagonalRows_from_physical_jet (b : GraphBase K) (l m c d : K)
    (h g : Fin 2)
    (hC : CubicReduction.eval (movingCubic b (PhysicalReference.rulingRatio b) l m)
      (diagonalChartJet b l m) (diagonalChartJet b m l)=0)
    (hRaw : ∀ s i j, (CubicReduction.eval
      (movingRaw b (PhysicalReference.rulingRatio b) l m h s i j)
      (diagonalChartJet b l m) (diagonalChartJet b m l)).snd=0)
    (hGraph : ∀ s i j,
      let n := movingReduced b (PhysicalReference.rulingRatio b) l m h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0)
    (hDegree : ∀ s i j,
      let n := movingReduced b (PhysicalReference.rulingRatio b) l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (s : Fin 2) (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (diagonalIndex s i) j*
        actualDerivativeVector b (PhysicalReference.rulingRatio b) l m h g j)=0 := by
  let p := PhysicalReference.rulingRatio b
  let x := Fin.ofNat 8 (4*g.val+i.val/4)
  let y := Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4)
  let n := movingReduced b p l m h s x y
  obtain ⟨hc,hd,hcc,hcd,hdd⟩ := hGraph s x y
  have he := derivative_eval n (diagonalChartJet b l m)
    (diagonalChartJet b m l) hc hd hcc hcd hdd (hDegree s x y)
  have hz : (CubicReduction.eval n (diagonalChartJet b l m)
      (diagonalChartJet b m l)).snd=0 := by
    change (CubicReduction.eval (reduceJet (movingRaw b p l m h s x y)
      (movingCubic b p l m)) (diagonalChartJet b l m)
      (diagonalChartJet b m l)).snd=0
    rw [reduceJet_on_cubic _ _ _ _ hC]
    exact hRaw s x y
  rw [hz,diagonalChartJet_fst,diagonalChartJet_fst] at he
  simp_rw [actual_diagonal_row]
  unfold actualDerivativeVector
  rw [diagonal_row_action]
  exact he.symm

end
end Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
