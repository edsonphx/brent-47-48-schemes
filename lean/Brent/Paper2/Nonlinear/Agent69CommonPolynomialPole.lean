import Brent.Paper2.Nonlinear.Agent49CrossRigidityQuadratic
import Brent.Paper2.Nonlinear.Agent54CommonQuadraticGraphBridge

/-! Homogeneous companion-pole reduction. Unlike a specialization at
-1/p, this is valid even when p = 0. The constant donor slot V0 cancels.
The surviving matrix uses only V1 (the actual eta correction), the
reference coefficient Y, and fixed compound/adjugate matrices. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent69CommonPolynomial
open PhysicalSource Agent35CrossComplement ActualDonorCancellation
open Agent49CrossRigidity Agent26CrossBoundary
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def poleResidual (d : AxisData K) (p n : K) : M4 :=
  p • b01 d - b11 d + (d.ec*(1+p*n)) • c2 d

/-- Exact homogeneous evaluation at [-1:p]. In particular the
bilinear donor term must not be discarded at the companion pole. -/
theorem homogeneous_pole (d : AxisData K) (p n : K) (i j : Fin 4) :
    p^2 * coeff0 d n i j - p * coeff1 d p n i j +
      coeff2 d p i j =
      (1+p*n)*poleResidual d p n i j := by
  simp only [poleResidual,coeff0,coeff1,coeff2,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def actualPole (b : GraphBase K) (h g k : Fin 2) : M4 :=
  poleResidual (actualAxisData b h g k) (rulingRatio b)
    (-(cg b.physical+b.A*rulingRatio b))

/-- The two graph-root values determine the leading coefficient
by a single fixed-source pole matrix. No derivative rank or
additional generic-root evaluation is used. -/
theorem leading_eq_actualPole (b : GraphBase K) (h g k : Fin 2)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hL : 1+rulingRatio b*l≠0) (hM : 1+rulingRatio b*m≠0)
    (hl : ∀ i j, (actualCommonPoly b h g k i j).eval l=0)
    (hm : ∀ i j, (actualCommonPoly b h g k i j).eval m=0) :
    leading b h g k=actualPole b h g k := by
  let d := actualAxisData b h g k
  let p := rulingRatio b
  let n := -(cg b.physical+b.A*p)
  have hprod : 1+p*n=(1+p*l)*(1+p*m) := by
    dsimp [n]
    linear_combination -p*hs-p^2*hp
  have hu : 1+p*n≠0 := by
    rw [hprod]
    exact mul_ne_zero hL hM
  ext i j
  have e (x : K) (hx : (actualCommonPoly b h g k i j).eval x=0) :
      coeff0 d n i j+x*coeff1 d p n i j+x^2*coeff2 d p i j=0 := by
    change (commonPoly d p n i j).eval x=0 at hx
    simp only [commonPoly,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow] at hx
    linear_combination hx
  obtain ⟨hd,ha⟩ := quadratic_coefficients
    (coeff0 d n i j) (coeff1 d p n i j) (coeff2 d p i j)
    l m (cg b.physical) b.A hne hs hp (e l (hl i j)) (e m (hm i j))
  have h := homogeneous_pole d p n i j
  rw [ha,hd] at h
  change coeff2 d p i j=poleResidual d p n i j
  apply mul_left_cancel₀ hu
  calc
    (1+p*n)*coeff2 d p i j =
        p^2*(-b.A*coeff2 d p i j)-
          p*(cg b.physical*coeff2 d p i j)+coeff2 d p i j := by
      dsimp [n]
      ring
    _ = _ := h

theorem actual_zero_of_pole (b : GraphBase K) (h g k : Fin 2)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hL : 1+rulingRatio b*l≠0) (hM : 1+rulingRatio b*m≠0)
    (hl : ∀ i j, (actualCommonPoly b h g k i j).eval l=0)
    (hm : ∀ i j, (actualCommonPoly b h g k i j).eval m=0)
    (hz : actualPole b h g k=0) :
    actualCommonPoly b h g k=0 := by
  have hl' : (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0 := by
    ext i j
    change (actualCommonPoly b h g k i j).eval l=0
    exact hl i j
  have hm' : (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=0 := by
    ext i j
    change (actualCommonPoly b h g k i j).eval m=0
    exact hm i j
  have hc : leading b h g k=0 :=
    (leading_eq_actualPole b h g k l m hne hs hp hL hM hl hm).trans hz
  ext i j
  rw [actual_factor b h g k l m hne hs hp hl' hm' i j,hc]
  simp

end

section Graph
open Agent27RankSource (K base)
open Agent27RankGraph (baseFieldMap graphRoot graphOther graphCg)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase graphCg_binding physical_root_left)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- The alternative actual physical bridge: replace the full graph
derivative system by the eta-only fixed-source pole identity.
The root evaluations remain explicit hypotheses. -/
theorem crossZeros_of_graph_pole
    (h0 : ∀ h g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) h g
        (CrossPolynomialOperator.other g) i j).eval (graphRoot o)=0)
    (h1 : ∀ h g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) h g
        (CrossPolynomialOperator.other g) i j).eval (graphOther o)=0)
    (hz : ∀ h g : Fin 2,
      actualPole (physicalBase o) h g (CrossPolynomialOperator.other g)=0) :
    Agent33MarkedDescentChart.CrossZeros := by
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have ha := physical_root_left o
  unfold qscalar at ha
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    linear_combination graphRoot o*hs-ha
  have hL : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have hM : 1+rulingRatio (physicalBase o)*graphOther o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.right_den_ne o
  apply generic_crossZeros_of_commonPoly
  intro h g
  have hgraph := actual_zero_of_pole (physicalBase o) h g
    (CrossPolynomialOperator.other g) (graphRoot o) (graphOther o)
    (Agent31GraphRankLocal.distinct o) hs hp hL hM (h0 h g) (h1 h g) (hz h g)
  have hg := agent54_actualCommonPoly_descend (baseFieldMap o) base h g
    (CrossPolynomialOperator.other g) hgraph
  rw [hg]
  simp

end
end Graph
end Brent.Paper2.Nonlinear.Receiving.Agent69CommonPolynomial
