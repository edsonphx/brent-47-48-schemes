import Brent.Paper2.Nonlinear.Agent30OddRankCentralizer
import Brent.Paper2.Nonlinear.Agent30OddRankDonorUnits
import Brent.Paper2.Nonlinear.Agent34PhysicalUnitsCubic
import Brent.Paper2.Nonlinear.MappedActualCubic

/-! Exact binding of the normalized finite boundary algebra to the
receiving cubic. No characteristic-zero sample root is required.
All scalar denominators are cleared in the source field before the
identity is transported to a commutative ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent43OddBoundary
open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualCrossReduction ActualOddInfinity
open Agent29FinalBoundary Agent29FinalBoundaryTransfer
open scoped BigOperators
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

def lineC0 (q : CubicReduction.Coeff K) (u : K) : K :=
  q.d*u+q.dd*u^2

def lineC1 (q : CubicReduction.Coeff K) (u w : K) : K :=
  q.c+q.d*w+q.cd*u+2*q.dd*u*w+q.cdd*u^2

def lineC2 (q : CubicReduction.Coeff K) (u w : K) : K :=
  q.cc+q.cd*w+q.dd*w^2+q.ccd*u+2*q.cdd*u*w

/-- The cubic term in the line restriction is identically zero.
This holds in the source field, so the equality can be mapped into
the entire boundary algebra, not merely to field-valued points. -/
theorem line_cubic_coefficient (q : CubicReduction.Coeff K) (a e : K)
    (he : e≠0) (hm : q.ccd*e=q.cdd*a) :
    q.ccd*line1 a e+q.cdd*(line1 a e)^2=0 := by
  unfold line1
  field_simp [he]
  linear_combination -a*hm

theorem line_expand_map (f : K →+* A) (q : CubicReduction.Coeff K)
    (a e : K) (he : e≠0) (hc : q.ccc=0) (hd : q.ddd=0)
    (hm : q.ccd*e=q.cdd*a) (z : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f q) z
      (f (line0 e)+f (line1 a e)*z)=
    f (lineC0 q (line0 e))+f (lineC1 q (line0 e) (line1 a e))*z+
      f (lineC2 q (line0 e) (line1 a e))*z^2 := by
  have h := congrArg f (line_cubic_coefficient q a e he hm)
  simp only [map_add,map_mul,map_pow,map_zero] at h
  simp only [CubicReduction.eval,CubicReduction.mapCoeff,lineC0,lineC1,lineC2,
    map_add,map_mul,map_pow,map_ofNat,hc,hd,map_zero]
  linear_combination z^3*h

theorem physical_value_line {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (z : K) :
    let s := EtaArchive.actualSource b
    let a := mixLeft s l m 0
    let e := mixRight s l m 0
    actualValue b l m z =
      CubicReduction.eval (chartCoeff b l m) z (line0 e+line1 a e*z) := by
  dsimp only
  rw [← partner_affine]
  exact chart_expansion (EtaArchive.actualSource b) v l m z
    (partner (mixLeft (EtaArchive.actualSource b) l m 0)
      (mixRight (EtaArchive.actualSource b) l m 0) z)
    o.graph.physical o.donor o.intertwiner
    (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod)
    o.shiftL o.shiftR o.gramL o.gramR

/-- All three normalized quadratic coefficients are the true
coefficients of the line restriction, recovered by exact algebra. -/
theorem actual_line_coefficients {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    let s := EtaArchive.actualSource b
    let a := mixLeft s l m 0
    let e := mixRight s l m 0
    let q := chartCoeff b l m
    let u := line0 e
    let w := line1 a e
    q0 (actualValue b l m)=2*lineC0 q u ∧
      q1 (actualValue b l m)=2*lineC1 q u w ∧
      q2 (actualValue b l m)=2*lineC2 q u w := by
  dsimp only
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let e := mixRight s l m 0
  let q := chartCoeff b l m
  let u := line0 e
  let w := line1 a e
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs o
  have h (z : K) : actualValue b l m z=
      lineC0 q u+lineC1 q u w*z+lineC2 q u w*z^2 := by
    rw [physical_value_line o z]
    simpa [q,u,w,a,e,s,CubicReduction.mapCoeff] using
      line_expand_map (RingHom.id K) q a e (mix_nonzero o).2 hc hd hm z
  change q0 (actualValue b l m)=2*lineC0 q u ∧
    q1 (actualValue b l m)=2*lineC1 q u w ∧
    q2 (actualValue b l m)=2*lineC2 q u w
  refine ⟨?_,?_,?_⟩
  · unfold q0
    rw [h 0]
    ring
  · unfold q1
    rw [h 1,h (-1)]
    ring
  · unfold q2
    rw [h 1,h (-1),h 0]
    ring

/-- Converse to the field-only actual_root theorem. The normalized
quadratic implies the receiving cubic in EVERY target commutative
ring. No cancellation in that target ring is used. -/
theorem mapped_boundary_cubic (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : q2 (actualValue b l m)≠0)
    (z : A)
    (hz : z^2+f (q1 (actualValue b l m)/q2 (actualValue b l m))*z+
      f (q0 (actualValue b l m)/q2 (actualValue b l m))=0) :
    let s := EtaArchive.actualSource b
    let a := mixLeft s l m 0
    let e := mixRight s l m 0
    CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) z
      (f (line0 e)+f (line1 a e)*z)=0 := by
  dsimp only
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let e := mixRight s l m 0
  let q := chartCoeff b l m
  let u := line0 e
  let w := line1 a e
  let P := actualValue b l m
  obtain ⟨hc,hd,hm⟩ := cubic_coeffs o
  obtain ⟨h0,h1,h2⟩ := actual_line_coefficients o
  change q0 P=2*lineC0 q u at h0
  change q1 P=2*lineC1 q u w at h1
  change q2 P=2*lineC2 q u w at h2
  have h2' : lineC2 q u w≠0 := by
    intro h
    exact hq (by change q2 P=0; rw [h2,h,mul_zero])
  have hA : lineC2 q u w*(q0 P/q2 P)=lineC0 q u := by
    rw [h0,h2]
    field_simp [h2']
    <;> ring
  have hB : lineC2 q u w*(q1 P/q2 P)=lineC1 q u w := by
    rw [h1,h2]
    field_simp [h2']
    <;> ring
  change CubicReduction.eval (CubicReduction.mapCoeff f q) z
    (f u+f w*z)=0
  rw [line_expand_map f q a e (mix_nonzero o).2 hc hd hm z]
  change f (lineC0 q u)+f (lineC1 q u w)*z+f (lineC2 q u w)*z^2=0
  rw [← hA,← hB,map_mul,map_mul]
  linear_combination f (lineC2 q u w)*hz

theorem mapped_boundary_line (f : K →+* A) (a e : K) (he : e≠0)
    (z : A) :
    1+f a*z+f e*(f (line0 e)+f (line1 a e)*z)=0 := by
  have h0 : e*line0 e= -1 := by
    unfold line0
    field_simp [he]
  have h1 : e*line1 a e= -a := by
    unfold line1
    field_simp [he]
  have H0 := congrArg f h0
  have H1 := congrArg f h1
  simp only [map_mul,map_neg,map_one] at H0 H1
  linear_combination H0+z*H1

end
end Brent.Paper2.Nonlinear.Receiving.Agent43OddBoundary

namespace Brent.Paper2.Nonlinear.Agent43OddBoundary
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankBoundary
open Agent30OddRankCentralizer
open Receiving Receiving.ActualCubic Receiving.ActualNumerators
open Receiving.Agent29FinalBoundaryTransfer
open Receiving.Agent43OddBoundary (mapped_boundary_cubic mapped_boundary_line)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩

def boundaryHom : K →+* GenericBoundary := AdjoinRoot.of genericQuadratic
def firstBoundary : GenericBoundary := AdjoinRoot.root genericQuadratic

theorem actual_boundary_root_relation :
    firstBoundary^2+boundaryHom boundaryS*firstBoundary+
      boundaryHom boundaryT=0 := by
  have h := AdjoinRoot.eval₂_root genericQuadratic
  simpa [genericQuadratic,BoundaryQuadraticRankTransfer.quad,boundaryHom,
    firstBoundary] using h

theorem actual_boundary_second :
    secondGeneric=boundaryHom (line0 aRight)+
      boundaryHom (line1 aLeft aRight)*firstBoundary := rfl

/-- The canonical root of the genuine physical boundary algebra
satisfies the receiving cubic; no splitting or extension hypothesis. -/
theorem actual_boundary_cubic_zero :
    CubicReduction.eval (CubicReduction.mapCoeff boundaryHom
      (chartCoeff base firstRoot secondRoot)) firstBoundary secondGeneric=0 := by
  have o := Agent34PhysicalUnits.actual_openChart 0 0
  have hq := ne_of_at (ctx ())
    (coefficients_regular (ctx ()) (Agent30OddRankInterfaces.referenceAt ())).2.2
      Receiving.Agent29FinalBoundary.witness_q2_nonzero
  rw [actual_boundary_second]
  exact mapped_boundary_cubic boundaryHom o hq firstBoundary
    actual_boundary_root_relation

theorem actual_boundary_scalar_zero :
    1+boundaryHom aLeft*firstBoundary+boundaryHom aRight*secondGeneric=0 := by
  rw [actual_boundary_second]
  exact mapped_boundary_line boundaryHom aLeft aRight
    ((Receiving.ActualCrossReduction.mix_nonzero
      (Agent34PhysicalUnits.actual_openChart 0 0)).2) firstBoundary

end
end Brent.Paper2.Nonlinear.Agent43OddBoundary
