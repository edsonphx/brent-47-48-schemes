import Brent.Paper2.Spectral.MovingTargetFunctor
import Brent.Paper2.Spectral.FormalGraphRecovery

/-! Canonical frame witness for the invariant graph family. Unlike
the earlier existential chart interface, the inverse graph is
explicitly bound to the projector transport. -/
namespace Brent.Paper2.Spectral.CanonicalMovingGraph
open scoped BigOperators
open MvPowerSeries GraphTransport JointProjectors
open BlockCoefficientMap (BM map map_top map_bottom)
open IntertwinerFormalCoordinates

variable {K σ : Type*} [Field K] [CharZero K] [Algebra Rat K]

theorem chart (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hm : m*m=algebraMap Rat K (MarkedJointOperators.muSq g))
    (p : Label → BM (Fin 8) (R σ K))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (hmark : ∀ i, map constantCoeff (p i)=ActualMovingGraph.q g e l m i) :
    let q := ActualMovingGraph.q g e l m
    let t := ActualMovingGraph.t g e
    let A := ActualMovingGraph.A g e l m
    let D := ActualMovingGraph.D g e l m
    let b := ActualMovingGraph.basis g e l m he hl hm
    let W := MovingGraphChart.movingFrame q t p
    let x := family (σ:=σ) A D b
    IsUnit W ∧ ∃ u : (Matrix (Fin 8) (Fin 8) (R σ K))ˣ,
      top W x=(u : Matrix (Fin 8) (Fin 8) (R σ K)) ∧
      (transform W x u).map constantCoeff=t ∧
      (∀ i, invariant (p i) (transform W x u)) ∧
      (∀ i, recover A D b x i=X (Sum.inr i)) := by
  dsimp only
  let q := ActualMovingGraph.q g e l m
  let t := ActualMovingGraph.t g e
  let A := ActualMovingGraph.A g e l m
  let D := ActualMovingGraph.D g e l m
  let b := ActualMovingGraph.basis g e l m he hl hm
  let W := MovingGraphChart.movingFrame q t p
  let x := family (σ:=σ) A D b
  obtain ⟨ho,hc,hi⟩ := InvariantProjectors.marked_projectors g e l m he hl hm
  have hw : IsUnit W := MovingGraphChart.frame_unit q t p hmark ho hc
  obtain ⟨u,hu⟩ := MovingGraphChart.top_unit q t p hmark ho hc b
  have hu' : top W x=(u : Matrix (Fin 8) (Fin 8) (R σ K)) := hu.symm
  have hW := MovingGraphChart.frame_mark q t p hmark ho hc
  have hx := family_mark (σ:=σ) A D b
  have htop : (top W x).map constantCoeff=1 := by
    rw [map_top,hW,hx,MarkedGraphSplit.frame_zero_top]
  have hbottom : (bottom W x).map constantCoeff=t := by
    rw [map_bottom,hW,hx,MarkedGraphSplit.frame_zero_bottom]
  have hT : (transform W x u).map constantCoeff=t := by
    have h := congrArg (fun m : Matrix (Fin 8) (Fin 8) (R σ K) =>
      m.map constantCoeff) (transform_mul W x u hu')
    rw [Matrix.map_mul,htop,hbottom,mul_one] at h
    exact h
  obtain ⟨ha,hd⟩ := MarkedGraphSplit.diagonal_orthogonal q t ho hi
  obtain ⟨_,hD⟩ := MarkedGraphSplit.diagonal_complete q t hc hi
  have hproj : LinearMap.IsProj (E A D) (F A D) :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr
      (IntertwinerDimension.projection_idempotent _ _ ha hd hD)
  refine ⟨hw,u,hu',hT,?_,recover_family A D b hproj⟩
  intro i
  apply ProjectorTransport.move_invariant (p i) _ W x u hu'
    (MovingGraphChart.frame_relation q t p hp ho hc hi i)
  simpa [invariant,top,bottom,diag,block] using
    family_intertwines (σ:=σ) A D b ha hd i

end Brent.Paper2.Spectral.CanonicalMovingGraph
