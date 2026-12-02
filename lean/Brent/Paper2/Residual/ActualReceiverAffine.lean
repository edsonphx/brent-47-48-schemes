import Brent.Paper2.Residual.ActualOddElimination
import Brent.Paper2.Geometry.GenericCompatibleComponent

/-! Root-free receiving numerator. The four slices become affine
polynomial matrices after multiplication by S and, for the odd
slices only, by qo. The large eta archive has been eliminated using
ActualDonorDivision. This gives a direct exact certificate route
for the remaining receiving commutators. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceiverAffine
open PhysicalSource ActualOddElimination
open ActualDonorDivision
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def s0 (b : GraphBase K) (u a : K) : Source K :=
  EtaArchive.actualSource b

def evenS (b : GraphBase K) (u a : K) : M8 (K:=K) :=
  S (s0 b u a) ⟨u,a,0⟩

def t0 (b : GraphBase K) (u a : K) : K :=
  a*(-cg b.physical-u*p b 1)
def t1 (b : GraphBase K) (u : K) : K :=
  u*p b 0-b.A

def q0 (b : GraphBase K) (a : K) : K :=
  1+a*boundaryRow b (gauge b) 0 0
def q1 (b : GraphBase K) : K := boundaryRow b (gauge b) 2 0

def combination (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  p b 0 • B b 0 h+p b 1 • B b 2 h

def odd0 (b : GraphBase K) (u a : K) (h : Fin 2) : M8 (K:=K) :=
  q0 b a • (evenS b u a*R b.physical (ActualNumerators.oddIndex h))+
    evenS b u a*(a • B b 0 h)-(u*a) • combination b h

def odd1 (b : GraphBase K) (u a : K) (h : Fin 2) : M8 (K:=K) :=
  q1 b • (evenS b u a*R b.physical (ActualNumerators.oddIndex h))+
    evenS b u a*B b 2 h+u • (X b*combination b h)

def A (b : GraphBase K) (u a : K) (h : Fin 4) : M8 (K:=K) :=
  if h=0 then evenS b u a*R b.physical 0+
    Q b*(a • D b.physical 0+t0 b u a • D b.physical 1)
  else if h=1 then evenS b u a*R b.physical 1-Q b*(a • D b.physical 1)
  else odd0 b u a (if h=2 then 0 else 1)

def C (b : GraphBase K) (u a : K) (h : Fin 4) : M8 (K:=K) :=
  if h=0 then Q b*(t1 b u • D b.physical 1)
  else if h=1 then Q b*D b.physical 0
  else odd1 b u a (if h=2 then 0 else 1)

def P (b : GraphBase K) (u a : K) (h : Fin 4) :
    Matrix (Fin 8) (Fin 8) (Polynomial K) :=
  Residual.RelativeReceivingRoot.pencil (A b u a h) (C b u a h)

def scale (s : Source K) (v : Input K) (h : Fin 4) : K :=
  if h.val<2 then 1 else qo s v

theorem scale_nonzero (s : Source K) (v : Input K) (hq : qo s v≠0) (h : Fin 4) :
    scale s v h≠0 := by unfold scale; split; exact one_ne_zero; exact hq

theorem eval_P (b : GraphBase K) (u a x : K) (h : Fin 4) :
    (P b u a h).map (Polynomial.evalRingHom x)=A b u a h+x • C b u a h := by
  ext i j
  simp [P,Residual.RelativeReceivingRoot.pencil,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem mn_affine (b : GraphBase K) (v : Input K) :
    mn (EtaArchive.actualSource b) v=t0 b v.u v.a+v.b*t1 b v.u := rfl

theorem qo_affine (b : GraphBase K) (v : Input K) :
    qo (EtaArchive.actualSource b) v=q0 b v.a+v.b*q1 b := by
  rw [qo_boundary]
  rfl

theorem even_binding (b : GraphBase K) (v : Input K)
    (hS : (S (EtaArchive.actualSource b) v).det≠0)
    (h : Fin 4) (hh : h.val<2) :
    A b v.u v.a h+v.b • C b v.u v.a h=
      S (EtaArchive.actualSource b) v*receiving (EtaArchive.actualSource b) v h := by
  have hmul := ActualCubic.S_mul_L (EtaArchive.actualSource b) v hS
  have hs : evenS b v.u v.a=S (EtaArchive.actualSource b) v := rfl
  fin_cases h
  · simp only [A,C,if_pos rfl,hs,receiving,cache_eq]
    rw [Matrix.mul_add,← mul_assoc,hmul,mn_affine]
    simp only [Matrix.mul_add,Matrix.mul_smul,add_smul,smul_add,smul_smul]
    module
  · simp only [A,C,show (1:Fin 4)≠0 by decide,if_false,if_true,hs,receiving,cache_eq]
    rw [Matrix.mul_add,← mul_assoc,hmul]
    simp only [Matrix.mul_sub,Matrix.mul_smul,smul_add,smul_smul]
    module
  · omega
  · omega

theorem odd_binding (b : GraphBase K) (v : Input K)
    (u : GraphReflection.GraphOpen b) (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0)
    (hq : qo (EtaArchive.actualSource b) v≠0) (h : Fin 2) :
    odd0 b v.u v.a h+v.b • odd1 b v.u v.a h=
      qo (EtaArchive.actualSource b) v •
        (S (EtaArchive.actualSource b) v*
          receiving (EtaArchive.actualSource b) v (ActualNumerators.oddIndex h)) := by
  let s := EtaArchive.actualSource b
  have hs : evenS b v.u v.a=S s v := rfl
  have hclear := cleared_odd b v h u hd hl hr he
  rw [← Matrix.mul_smul,odd_slice b v h u hd hl hr he hS]
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,
    mul_inv_cancel₀ hq,one_smul]
  rw [show S s v*reducedOdd b v h=
    S s v*(v.a • B b 0 h+v.b • B b 2 h)+
      v.u • ((v.b • X b-v.a • (1 : M8))*combination b h) by
        unfold reducedOdd combination
        rw [Matrix.mul_add,Matrix.mul_smul,← mul_assoc (S s v),inv_right _ hS,one_mul]]
  rw [qo_affine]
  simp only [odd0,odd1,hs,combination,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul,smul_add,
    smul_sub,add_smul,sub_smul]
  module

theorem all_binding (b : GraphBase K) (v : Input K)
    (u : GraphReflection.GraphOpen b) (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0)
    (hq : qo (EtaArchive.actualSource b) v≠0) (h : Fin 4) :
    (P b v.u v.a h).map (Polynomial.evalRingHom v.b)=
      scale (EtaArchive.actualSource b) v h •
        (S (EtaArchive.actualSource b) v*receiving (EtaArchive.actualSource b) v h) := by
  rw [eval_P]
  fin_cases h
  · simpa [scale] using even_binding b v hS 0 (by decide)
  · simpa [scale] using even_binding b v hS 1 (by decide)
  · simpa [A,C,scale,ActualNumerators.oddIndex] using odd_binding b v u hd hl hr he hS hq 0
  · simpa [A,C,scale,ActualNumerators.oddIndex] using odd_binding b v u hd hl hr he hS hq 1

end Brent.Paper2.Nonlinear.Receiving.ReceiverAffine

namespace Brent.Paper2.Residual.ActualReceiverAffine
open Nonlinear RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeReceivingRoot (actualSource actualInput)
open Receiving.ReceiverAffine
noncomputable section

theorem qo_nonzero : Receiving.qo actualSource actualInput≠0 :=
  ne_of_regular RelativeAggregateRegular.qo_regular Receiving.anchor_units.2.2

def N (h : Fin 4) : Matrix (Fin 8) (Fin 8) (Polynomial K) :=
  P movingBase actualInput.u actualInput.a h

theorem N_eval (h : Fin 4) :
    (N h).map (Polynomial.evalRingHom actualInput.b)=
      scale actualSource actualInput h •
        (Receiving.S actualSource actualInput*Receiving.receiving actualSource actualInput h) :=
  all_binding movingBase actualInput (ActualReflectedTarget.graphOpen movingBase moving_marked)
    RelativeActualPair.donor_det_nonzero ActualOddElimination.Lrow_nonzero
    (ne_of_regular RelativeMovingRegular.r_regular (by decide))
    ActualOddElimination.etaDen_nonzero RelativeActualPair.S_det_nonzero qo_nonzero h

def cubic : Polynomial K := RelativeReceivingRoot.p.map ctx.emb

theorem cubic_eval_zero : cubic.eval actualInput.b=0 := by
  unfold cubic
  rw [Polynomial.eval_map_apply]
  change ctx.emb (RelativeReceivingRoot.p.eval RelativeReceivingRoot.receivingB)=0
  rw [RelativeReceivingRoot.receivingB_root,map_zero]

theorem reference_eval : (N 1).map (Polynomial.evalRingHom actualInput.b)=
    Receiving.S actualSource actualInput*Receiving.receiving actualSource actualInput 1 := by
  rw [N_eval]
  simp [scale]

end
end Brent.Paper2.Residual.ActualReceiverAffine
