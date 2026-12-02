import Brent.Paper2.Nonlinear.Agent62BoundaryJetRows

/-! Replace the field-only scalar centralizer argument by the
actual unit-minor argument over a commutative ring. The physical
graph rank-15 minors then remain valid at a moving boundary point. -/
namespace Brent.Paper2.Nonlinear.Agent62BoundaryJet
open scoped BigOperators
open CrossProjectorBinding (vec vec_injective)
open BoundaryCentralizerRank (M minor operator selected operator_annihilates)
noncomputable section

theorem scalar_of_unit_minor {A : Type*} [CommRing A] (x a z : M A 4)
    (hm : IsUnit (minor x a)) (hx : Commute x z) (ha : Commute a z) :
    z=z 0 0 • (1 : M A 4) := by
  let w := z-z 0 0 • (1 : M A 4)
  have hw0 : w 0 0=0 := by simp [w,Matrix.sub_apply,Matrix.smul_apply]
  have hcomm (b : M A 4) (h : Commute b z) : Commute b w := by
    apply h.sub_right
    show b*(z 0 0 • (1 : M A 4))=(z 0 0 • (1 : M A 4))*b
    simp [Matrix.mul_smul,Matrix.smul_mul]
  have hv := operator_annihilates x a w (hcomm x hx) (hcomm a ha)
  let v : Fin 15 → A := fun j => vec w j.succ
  have hz : (minor x a).mulVec v=0 := by
    funext i
    have hi := congrFun hv (selected i)
    change (∑ j : Fin 16,operator x a (selected i) j*vec w j)=0 at hi
    rw [Fin.sum_univ_succ] at hi
    have h0 : vec w 0=0 := hw0
    rw [h0,mul_zero,zero_add] at hi
    exact hi
  have hv0 := Closure.mulVec_zero_of_unit_det (minor x a)
    ((Matrix.isUnit_iff_isUnit_det _).mp hm) v hz
  have hflat : vec w=0 := by
    funext i
    refine Fin.cases ?_ (fun j => congrFun hv0 j) i
    exact hw0
  have hw : w=0 := vec_injective (by simpa using hflat)
  exact sub_eq_zero.mp hw

section Graph
open Agent27RankGraph Agent31GraphRankLocal Agent51GraphBoundary
open Agent31GraphRankPhysical (physicalBase)
open Receiving.Agent32OddInterior (graphReference)
open CrossPolynomialOperator (H J block other)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0

def referenceJet (ch : Fin 2) : CrossPolynomialOperator.Ref (DualNumber (L o)) :=
  if ch=0 then graphReference (physicalBase o) (Agent31GraphRankJet.p o)
    (graphRoot o) (graphOther o)
  else graphReference (physicalBase o) (Agent31GraphRankJet.p o)
    (graphOther o) (graphRoot o)

def movedH (ch : Fin 2) (x : BJ o) :=
  H ((referenceJet o ch).map (liftCoeffs o)) x

def movedJ (ch : Fin 2) (x : BJ o) :=
  J ((referenceJet o ch).map (liftCoeffs o)) x

theorem reference_value_map (ch : Fin 2)
    (h : (referenceJet o ch).map Receiving.Agent26CrossBoundary.jetFst=graphRef o ch) :
    ((referenceJet o ch).map (liftCoeffs o)).map valueHom=
      (graphRef o ch).map (ofGraph o) := by
  rw [ref_map_map,← h,ref_map_map]
  congr 1
  ext x
  rfl

theorem movedH_value (ch : Fin 2) (x : BJ o)
    (hx : x.fst=graphCoord o ch)
    (h : (referenceJet o ch).map Receiving.Agent26CrossBoundary.jetFst=graphRef o ch) :
    (movedH o ch x).map valueHom=graphH o ch := by
  rw [movedH,CrossPolynomialOperator.map_H,reference_value_map o ch h]
  exact congrArg (H ((graphRef o ch).map (ofGraph o))) hx

theorem movedJ_value (ch : Fin 2) (x : BJ o)
    (hx : x.fst=graphCoord o ch)
    (h : (referenceJet o ch).map Receiving.Agent26CrossBoundary.jetFst=graphRef o ch) :
    (movedJ o ch x).map valueHom=graphJ o ch := by
  rw [movedJ,CrossPolynomialOperator.map_J,reference_value_map o ch h]
  exact congrArg (J ((graphRef o ch).map (ofGraph o))) hx

theorem movedH_unit (ch : Fin 2) (x : BJ o)
    (hx : x.fst=graphCoord o ch)
    (h : (referenceJet o ch).map Receiving.Agent26CrossBoundary.jetFst=graphRef o ch) :
    IsUnit (movedH o ch x) := by
  apply dual_matrix_unit
  rw [movedH_value o ch x hx h]
  exact graphH_unit o ch

theorem movedJ_unit (ch : Fin 2) (x : BJ o)
    (hx : x.fst=graphCoord o ch)
    (h : (referenceJet o ch).map Receiving.Agent26CrossBoundary.jetFst=graphRef o ch) :
    IsUnit (movedJ o ch x) := by
  apply dual_matrix_unit
  rw [movedJ_value o ch x hx h]
  exact graphJ_unit o ch

def donorXBlock (g : Fin 2) : M (BJ o) 4 :=
  ((block (Receiving.X (physicalBase o)) g).map (ofGraph o)).map
    (fun x => (⟨x,0⟩ : BJ o))

theorem donorXBlock_value (g : Fin 2) :
    (donorXBlock o g).map valueHom=
      (block (Receiving.X (physicalBase o)) g).map (ofGraph o) := by
  ext i j
  rfl

theorem moving_minor_unit (ch g : Fin 2) (x y : BJ o)
    (hx : x.fst=graphCoord o ch) (hy : y.fst=graphCoord o (other ch))
    (h : ∀ k : Fin 2,
      (referenceJet o k).map Receiving.Agent26CrossBoundary.jetFst=graphRef o k) :
    IsUnit (minor (donorXBlock o g)
      (block (movedH o (other ch) y*movedJ o ch x) g)) := by
  apply dual_matrix_unit
  rw [BoundaryCentralizerRank.minor_map,donorXBlock_value,
    CrossPolynomialOperator.map_block,Matrix.map_mul,
    movedH_value o _ _ hy (h _),movedJ_value o _ _ hx (h _)]
  exact centralizer_minor_unit o ch g

end Graph
end
end Brent.Paper2.Nonlinear.Agent62BoundaryJet
