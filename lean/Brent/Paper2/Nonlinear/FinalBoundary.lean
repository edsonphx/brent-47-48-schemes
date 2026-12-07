import Brent.Paper2.Nonlinear.ActualCrossReduction
import Brent.Paper2.Nonlinear.ActualFiniteBoundaryClosure
import Brent.Paper2.Nonlinear.BoundaryQuadraticRankTransfer
import Brent.Paper2.Nonlinear.ModularRegularAt
import Brent.Paper2.Nonlinear.PhysicalParityTransport

/-! The physical finite-boundary quadratic, with its normalization
computed from the archived reference matrices rather than stipulated
from the two roots. Three determinant evaluations determine the exact
quadratic because the actual pure and mixed cubic identities have
already been proved. No modular vanishing is lifted to characteristic
zero. The remaining inputs are regularity of the physical references
and mixing scalars over a common mixed-characteristic source. -/
namespace Brent.Paper2.Nonlinear.Receiving.FinalBoundary

open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualCrossReduction ActualOddInfinity
open PhysicalReference (refR refU refJ0 refJ1)
open ModularRegularAt
open scoped BigOperators

section Interpolation
variable {K : Type*} [Field K]

def partner (a b x : K) : K := -(1+a*x)/b

def boundaryValue (rl ul rm um : M8 (K:=K)) (a b x : K) : K :=
  let H := rm-rl+x • (-ul)+partner a b x • um
  SmallDet.det4 (Receiving.block H 0)-SmallDet.det4 (Receiving.block H 1)

def q0 (f : K → K) : K := 2*f 0
def q1 (f : K → K) : K := f 1-f (-1)
def q2 (f : K → K) : K := f 1+f (-1)-2*f 0

theorem interpolate (f : K → K) (scale A B C : K)
    (hs : scale≠0)
    (h : ∀ x, scale*f x=A+B*x+C*x^2) (x : K) :
    2*f x=q0 f+q1 f*x+q2 f*x^2 := by
  have h0 := h 0
  have h1 := h 1
  have hn := h (-1)
  have hx := h x
  unfold q0 q1 q2
  apply mul_left_cancel₀ hs
  linear_combination 2*hx-2*(1-x^2)*h0-(x+x^2)*h1-
    (x^2-x)*hn

end Interpolation


section Witness
open OddRuling (F)
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def witnessValue (x : F) : F :=
  boundaryValue OddRuling.leftRef.r OddRuling.leftRef.u
    OddRuling.rightRef.r OddRuling.rightRef.u OddRuling.el OddRuling.em x

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_values :
    witnessValue 0=476 ∧ witnessValue 1=977 ∧ witnessValue (-1)=782 := by
  decide +kernel

theorem witness_coefficients :
    q0 witnessValue=952 ∧ q1 witnessValue=195 ∧ q2 witnessValue=807 := by
  obtain ⟨h0,h1,hn⟩ := witness_values
  simp only [q0,q1,q2,h0,h1,hn]
  decide +kernel

theorem witness_q2_nonzero : q2 witnessValue≠0 := by
  rw [witness_coefficients.2.2]
  decide

theorem witness_sum :
    (OddRuling.boundaryPoints 0).1+(OddRuling.boundaryPoints 1).1=
      -(q1 witnessValue/q2 witnessValue) := by
  rw [witness_coefficients.2.1,witness_coefficients.2.2]
  decide

theorem witness_prod :
    (OddRuling.boundaryPoints 0).1*(OddRuling.boundaryPoints 1).1=
      q0 witnessValue/q2 witnessValue := by
  rw [witness_coefficients.1,witness_coefficients.2.2]
  decide

end Witness

section Actual
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def actualValue (b : GraphBase K) (l m : K) : K → K :=
  boundaryValue (refR b l) (refU b l) (refR b m) (refU b m)
    (mixLeft (EtaArchive.actualSource b) l m 0)
    (mixRight (EtaArchive.actualSource b) l m 0)

theorem actual_interpolation {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (x : K) :
    2*actualValue b l m x=q0 (actualValue b l m)+
      q1 (actualValue b l m)*x+q2 (actualValue b l m)*x^2 := by
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let d := mixRight s l m 0
  let q := chartCoeff b l m
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs o
  have hdu : d≠0 := (mix_nonzero o).2
  apply interpolate (actualValue b l m) (d^3)
    (FiniteBoundaryCubic.B0 q d) (FiniteBoundaryCubic.B1 q a d) (FiniteBoundaryCubic.B2 q a d)
    (pow_ne_zero _ hdu) _ x
  intro z
  have hline : 1+a*z+d*partner a d z=0 := by
    unfold partner
    field_simp [hdu] <;> ring
  have h := FiniteBoundaryCubic.cleared_quadratic q a d z (partner a d z)
    hdu hline hc hd hm
  have he := chart_expansion s v l m z (partner a d z)
    o.graph.physical o.donor o.intertwiner
    (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR o.gramL o.gramR
  change detDiff (chart b l m z (partner a d z))=
    CubicReduction.eval q z (partner a d z) at he
  have hv : actualValue b l m z=detDiff (chart b l m z (partner a d z)) := rfl
  rw [hv,he,h]
  simp [FiniteBoundaryCubic.boundaryPoly]

/-- The actual finite boundary is the normalized quadratic, with
no assumption that its roots belong to the unordered source field. -/
theorem actual_root {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (c d : K)
    (hq : q2 (actualValue b l m)≠0)
    (hline : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hc : CubicReduction.eval (chartCoeff b l m) c d=0) :
    c^2+(q1 (actualValue b l m)/q2 (actualValue b l m))*c+
      q0 (actualValue b l m)/q2 (actualValue b l m)=0 := by
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let e := mixRight s l m 0
  have he : e≠0 := (mix_nonzero o).2
  have hl : 1+a*c+e*d=0 := by simpa [combined,s,a,e,mul_comm] using hline
  have hd : d=partner a e c := FiniteBoundaryCubic.boundary_coordinate _ _ _ _ he hl
  have h := chart_expansion s v l m c d o.graph.physical o.donor o.intertwiner
    (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR o.gramL o.gramR
  rw [hc,hd] at h
  have hz : actualValue b l m c=0 := h
  have hi := actual_interpolation o c
  rw [hz,mul_zero] at hi
  field_simp [hq]
  linear_combination -hi

end Actual

end Brent.Paper2.Nonlinear.Receiving.FinalBoundary
