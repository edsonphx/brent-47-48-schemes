import Brent.Paper2.Residual.ActualRulingDirection
import Brent.Paper2.Residual.ActualReceiverAffine

/-! Bind the graph-only remainder ratio to the actual ruling
parameters.  The scalar odd denominator is constant in the ruling
direction: E_a p_0 + E_b p_1 = 0.  No receiving commutator
identity is used here. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDirection
open PhysicalSource GraphReflection DonorDivisionBoundary
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def B0 (p : Base K) : K := BN p 0 0
def B1 (p : Base K) : K := BN p 1 1

theorem trace_graph (p : Base K) : hn p=hs (B0 p) (B1 p) := by
  simp [hn,tr,hs,B0,B1]

theorem determinant_graph (p : Base K) : dn p=ds p.A (B0 p) (B1 p) (xN p) := by
  simp [dn,det,ds,B0,B1,BN01_relation,xN]
  <;> ring

theorem F_graph (p : Base K) :
    F p=fs p.A (B0 p) (B1 p) (xN p) p.z := by
  rw [F,trace_graph,determinant_graph]
  unfold fs
  ring

theorem lv_graph (p : Base K) :
    lvN p=ls p.A (B0 p) (B1 p) (xN p) p.z := by
  rw [lvN,F_graph,trace_graph,determinant_graph]
  unfold ls
  ring

theorem ell_graph (p : Base K) :
    ellN p=ea p.A (B0 p) (B1 p) (xN p) p.z := by
  unfold ellN alphaN betaN aN bN ea va vb
  rw [trace_graph,determinant_graph,F_graph]
  rfl

def graphDen (p : Base K) : K := p.A*denB p*F p
def ellDen (p : Base K) : K := xN p*lvN p

theorem graphDen_ne (b : GraphBase K) (u : GraphOpen b) :
    graphDen b.physical≠0 :=
  mul_ne_zero (mul_ne_zero u.physical.A (denB_ne _ u.physical u.plus)) u.refl

theorem ellDen_ne (b : GraphBase K) (u : GraphOpen b) :
    ellDen b.physical≠0 :=
  mul_ne_zero (xN_ne b u) u.oddScalar

theorem cg_graph (b : GraphBase K) (u : GraphOpen b) :
    cg b.physical=(B0 b.physical-B1 b.physical)/xN b.physical := by
  change cn b.physical/cd b.physical=_
  rw [cn_B,cd_x]
  unfold B0 B1
  ring

theorem tangent_den_graph (b : GraphBase K) (u : GraphOpen b) :
    GraphTangentClosed.den (hn b.physical/denB b.physical)
      (dn b.physical/(denB b.physical)^2) b.z =
        F b.physical/(denB b.physical)^2 := by
  unfold GraphTangentClosed.den F
  field_simp [denB_ne _ u.physical u.plus]
  <;> ring

theorem t0_graph (b : GraphBase K) (u : GraphOpen b) :
    RulingClosed.t0 b =
      t0 b.A (B0 b.physical) (B1 b.physical) (xN b.physical) b.z/
        graphDen b.physical := by
  rw [RulingClosed.t0,RulingClosed.beta,gauge_h b u,gauge_d b u,
    gaugeB_binding b u]
  unfold GraphTangentClosed.c1
  rw [tangent_den_graph b u]
  simp only [Matrix.smul_apply,smul_eq_mul,BN01_relation]
  unfold t0 k1 graphDen
  rw [← F_graph,← trace_graph,← determinant_graph]
  field_simp [u.physical.A,denB_ne _ u.physical u.plus,u.refl]
  <;> ring

theorem t1_graph (b : GraphBase K) (u : GraphOpen b) :
    RulingClosed.t1 b =
      t1 b.A (B0 b.physical) (B1 b.physical) (xN b.physical) b.z/
        graphDen b.physical := by
  rw [RulingClosed.t1,RulingClosed.alpha,RulingClosed.beta,
    gauge_h b u,gauge_d b u,gaugeB_binding b u]
  unfold GraphTangentClosed.c0 GraphTangentClosed.c1
  rw [tangent_den_graph b u]
  simp only [Matrix.smul_apply,smul_eq_mul]
  unfold t1 k0 k1 graphDen B0
  rw [← trace_graph,← determinant_graph]
  field_simp [u.physical.A,denB_ne _ u.physical u.plus,u.refl]
  <;> ring

theorem ea_graph (b : GraphBase K) (u : GraphOpen b) :
    boundaryRow b (gauge b) 0 0 =
      ea b.A (B0 b.physical) (B1 b.physical) (xN b.physical) b.z/
        ellDen b.physical := by
  rw [boundary_a b u]
  change ellN b.physical/(xN b.physical*lvN b.physical)=_
  rw [ell_graph]
  rfl

theorem eb_graph (b : GraphBase K) (u : GraphOpen b) :
    boundaryRow b (gauge b) 2 0 =
      eb b.A (B0 b.physical) (B1 b.physical) (xN b.physical) b.z/
        ellDen b.physical := by
  rw [boundary_b b u]
  change -b.A*(1+(gauge b).lv)/(gauge b).lv=_
  rw [gauge_lv b u]
  unfold eb ellDen
  rw [← F_graph,← lv_graph]
  field_simp [xN_ne b u,u.refl,u.oddScalar,u.physical.z1]
  <;> ring

/-- Exact scalar descent of the two coefficient identities.  The
quartic remainder has already been proved proportional to (d,-n).
The inverse ruling matrix and the two odd scalar coefficients are
now eliminated by multiplication with their explicit denominators. -/
theorem scalar_annihilator (A B C x z r0 r1 td ed detH : K)
    (hx : x≠0) (htd : td≠0) (hed : ed≠0) (hh : detH≠0)
    (hr : B*(2*A*x^2+B^2-B*C)*r0+
      A*x*(A*x^2+B^2)*r1=0) :
    (ea A B C x z/ed)*
      (((t0 A B C x z/td-(B-C)/x*(t1 A B C x z/td))*r0-
        A*(t1 A B C x z/td)*r1)/detH)+
    (eb A B C x z/ed)*
      ((-(t1 A B C x z/td)*r0+t0 A B C x z/td*r1)/detH)=0 := by
  let e0:=ea A B C x z
  let e1:=eb A B C x z
  let q0:=t0 A B C x z
  let q1:=t1 A B C x z
  let v:=e0/ed*(((q0/td-(B-C)/x*(q1/td))*r0-A*(q1/td)*r1)/detH)+
    e1/ed*((-(q1/td)*r0+q0/td*r1)/detH)
  change v=0
  have he : v*(detH*td*x*ed)=
      (x*e0*q0-(e0*(B-C)+x*e1)*q1)*r0+
        (x*(e1*q0-e0*A*q1))*r1 := by
    dsimp only [v]
    field_simp [hx,htd,hed,hh]
    <;> ring
  change v*(detH*td*x*ed)=
      (x*ea A B C x z*t0 A B C x z-
        (ea A B C x z*(B-C)+x*eb A B C x z)*t1 A B C x z)*r0+
      (x*(eb A B C x z*t0 A B C x z-
        ea A B C x z*A*t1 A B C x z))*r1 at he
  rw [scalar0,scalar1] at he
  have hz : v*(detH*td*x*ed)=0 := by
    linear_combination he+z*(z+2)*(fs A B C x z)^2*hr
  exact (mul_eq_zero.mp hz).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hh htd) hx) hed)

theorem ruling_annihilator (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hH : RulingClosed.delta b≠0) :
    boundaryRow b (gauge b) 0 0 * ruling b (gauge b) 0+
      boundaryRow b (gauge b) 2 0 * ruling b (gauge b) 1=0 := by
  rw [RulingClosed.ruling_binding b u hH,ea_graph b u,eb_graph b u]
  change _*RulingClosed.p0 b+_*RulingClosed.p1 b=0
  unfold RulingClosed.p0 RulingClosed.p1
  rw [t0_graph b u,t1_graph b u,cg_graph b u]
  exact scalar_annihilator b.A (B0 b.physical) (B1 b.physical)
    (xN b.physical) b.z (quarticRemainder b 0) (quarticRemainder b 1)
    (graphDen b.physical) (ellDen b.physical) (RulingClosed.delta b)
    (xN_ne b u) (graphDen_ne b u) (ellDen_ne b u) hH
    (actual_remainder b u hd hδ)

end Brent.Paper2.Nonlinear.Receiving.RulingDirection

namespace Brent.Paper2.Residual.ActualRulingDirection
open Nonlinear RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeReceivingRoot (actualInput)
open Receiving.RulingDirection
open Receiving.ActualOddElimination
noncomputable section

def ellA : K := Receiving.boundaryRow movingBase (Receiving.gauge movingBase) 0 0
def ellB : K := Receiving.boundaryRow movingBase (Receiving.gauge movingBase) 2 0

theorem ellB_nonzero : ellB≠0 :=
  ne_of_regular (RelativeAggregateRegular.boundaryRow_regular 2 0) (by decide)

theorem actual_annihilator :
    ellA*p movingBase 0+ellB*p movingBase 1=0 :=
  ruling_annihilator movingBase (ActualReflectedTarget.graphOpen _ moving_marked)
    RelativeActualPair.donor_det_nonzero
    (ActualDonorWordSpan.delta_nonzero movingBase moving_marked)
    ActualRulingClosed.delta_nonzero

/-- The actual rescaled parameter.  Neither a quartic determinant
nor its inverse occurs in either coefficient after this change. -/
def uReduced : K := actualInput.u*p movingBase 0/ellB

theorem ruling0 : actualInput.u*p movingBase 0=uReduced*ellB := by
  unfold uReduced
  field_simp [ellB_nonzero]

theorem ruling1 : actualInput.u*p movingBase 1= -uReduced*ellA := by
  unfold uReduced
  field_simp [ellB_nonzero]
  linear_combination actualInput.u*actual_annihilator

end
end Brent.Paper2.Residual.ActualRulingDirection
