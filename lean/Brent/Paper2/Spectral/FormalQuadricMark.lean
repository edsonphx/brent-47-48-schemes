import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Spectral.FormalQuadricGraph

/-! Marked specialization of the moving spectral operators. The
only anchor hypotheses concern the actual target coefficients, not
the projectors or a moving eigenspace. -/
namespace Brent.Paper2.Spectral.FormalQuadricMark
open scoped BigOperators
open MvPowerSeries GraphTransport
open FormalQuadricGraph
open FormalSpectralRoots (Roots unit_inverse_mark)
open Residual.RationalAnchor (group eta delta kappa chi quadCoeff)
open ActualGraphAnchor (lift)
open QuadricOperatorFamily (scalar scalarUnit um up)
variable {σ K : Type} [Field K] [CharZero K] [Algebra Rat K] [Fintype σ]

structure AtMark (g : Fin 9) (d : Target (σ:=σ) (K:=K)) : Prop where
  a : d.a.map constantCoeff=lift (group g).a
  b : d.b.map constantCoeff=lift (group g).b
  c : d.c.map constantCoeff=lift (group g).c
  gamma : d.gamma.map constantCoeff=ActualGraphAnchor.gamma
  alpha : constantCoeff d.alpha=algebraMap Rat K (quadCoeff g 0/2)
  delta : constantCoeff d.delta=algebraMap Rat K (Residual.RationalAnchor.delta g)
  eta : constantCoeff d.eta=algebraMap Rat K (Residual.RationalAnchor.eta g)
  chi : constantCoeff d.chi=algebraMap Rat K (Residual.RationalAnchor.chi g)
  k : constantCoeff (d.k : P)=algebraMap Rat K (kappa g)

theorem map_scalar_matrix (x : P (σ:=σ) (K:=K)) :
    (scalar (I:=Fin 8) x).map constantCoeff=scalar (constantCoeff x) := by
  ext i j
  simp [scalar,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    apply_ite (constantCoeff : P (σ:=σ) (K:=K) → K)]

theorem map_smul_matrix (x : P (σ:=σ) (K:=K)) (m : N) :
    (x • m).map constantCoeff=constantCoeff x • m.map constantCoeff := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem mark_um (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (h : AtMark g d) (r : Roots d.eta d.chi d.k) (e : K)
    (he : constantCoeff (r.eps : P)=e) :
    (um d.a d.b d.c d.alpha d.delta r.eps).map constantCoeff=
      ActualGraphAnchor.Um g e := by
  rw [um,Matrix.map_sub,Matrix.map_add,map_scalar_matrix,map_smul_matrix,
    Matrix.map_add,map_smul_matrix,h.a,h.b,h.c,h.alpha,h.delta,he]
  simp [ActualGraphAnchor.Um,ActualGraphAnchor.evaluate,
    Residual.RationalAnchor.graphUm,ActualGraphAnchor.lift_add,
    ActualGraphAnchor.lift_neg,ActualGraphAnchor.lift_smul,
    ActualGraphAnchor.lift_one,scalar,smul_neg,sub_eq_add_neg]

theorem mark_up (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (h : AtMark g d) (r : Roots d.eta d.chi d.k) (e : K)
    (he : constantCoeff (r.eps : P)=e) :
    (up d.a d.b d.c d.alpha d.delta r.eps).map constantCoeff=
      ActualGraphAnchor.Up g e := by
  rw [up,Matrix.map_add,Matrix.map_add,map_scalar_matrix,map_smul_matrix,
    Matrix.map_add,map_smul_matrix,h.a,h.b,h.c,h.alpha,h.delta,he]
  simp [ActualGraphAnchor.Up,ActualGraphAnchor.evaluate,
    Residual.RationalAnchor.graphUp,ActualGraphAnchor.lift_add,
    ActualGraphAnchor.lift_smul,ActualGraphAnchor.lift_one,scalar]

theorem mark_S (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (h : AtMark g d) (r : Roots d.eta d.chi d.k) (e : K)
    (he : constantCoeff (r.eps : P)=e) :
    BlockCoefficientMap.map constantCoeff (S d r)=MarkedJointOperators.S g e := by
  rw [S,QuadricOperatorFamily.S,GraphOperators.S,BlockCoefficientMap.map_block,
    MatrixScalarMap.map_neg,Matrix.map_mul,MatrixScalarMap.map_neg,h.b,mark_um g d h r e he,
    mark_up g d h r e he,MarkedJointOperators.S_shape]
  rw [QuadricOperatorFamily.scalarUnit_inv,map_scalar_matrix,unit_inverse_mark d.k _ h.k,
    QuadricOperatorFamily.scalar_mul_left]
  rfl

theorem mark_J (g : Fin 9) (d : Target (σ:=σ) (K:=K)) (h : AtMark g d)
    (e : K) :
    BlockCoefficientMap.map constantCoeff (J d)=MarkedJointOperators.J g e := by
  rw [J,QuadricOperatorFamily.J,GraphOperators.J,BlockCoefficientMap.map_block,
    Matrix.map_zero,Matrix.map_zero,Matrix.map_mul,MatrixScalarMap.map_neg,
    QuadricOperatorFamily.scalarUnit_val,map_scalar_matrix,h.k,h.gamma,
    MarkedJointOperators.J_shape]
  rw [neg_mul,QuadricOperatorFamily.scalar_mul_left]

theorem mark_projectors (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (h : AtMark g d) (r : Roots d.eta d.chi d.k) (e l m : K)
    (he : constantCoeff (r.eps : P)=e)
    (hl : constantCoeff (r.lam : P)=l)
    (hm : constantCoeff (r.mu : P)=m) (i : JointProjectors.Label) :
    BlockCoefficientMap.map constantCoeff (projectors d r i)=
      ActualMovingGraph.q g e l m i := by
  rw [projectors,FormalJointProjectors.map_projectors,mark_S g d h r e he,
    mark_J g d h e]
  have hhalf : constantCoeff (FormalSpectralRoots.half : P)=1/2 := by
    simp [FormalSpectralRoots.half]
  have hli : (↑(Units.map constantCoeff.toMonoidHom r.lam)⁻¹ : K)=l⁻¹ :=
    unit_inverse_mark r.lam l hl
  have hmi : (↑(Units.map constantCoeff.toMonoidHom r.mu)⁻¹ : K)=m⁻¹ :=
    unit_inverse_mark r.mu m hm
  rw [hhalf]
  unfold FormalJointProjectors.projectors FormalJointProjectors.norm
    ActualMovingGraph.q InvariantProjectors.markedP
    InvariantProjectors.normalizedS InvariantProjectors.normalizedJ
  rw [hli,hmi]
  have hs (x : K) : FormalJointProjectors.blockScalar (I:=Fin 8) x=
      InvariantProjectors.scalar x := by
    rw [FormalJointProjectors.scalar_diag]
    rfl
  rw [hs,← FormalJointProjectors.scalar_left l⁻¹,
    ← FormalJointProjectors.scalar_left m⁻¹,hs,hs]

/-- The actual target binding now implies the existence of the
moving graph and both physical transfer equations. The three
moving roots and the joint projectors are no longer hypotheses. -/
theorem graph_of_mark (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (h : AtMark g d) (e l m : K)
    (he : e*e= -algebraMap Rat K (eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hm : m*m=algebraMap Rat K (MarkedJointOperators.muSq g)) :
    ∃ r : Roots d.eta d.chi d.k, ∃ T X Z : N, ∃ Q : B8, ∃ u : Nˣ,
      constantCoeff (r.eps : P)=e ∧
      T.map constantCoeff=ActualMovingGraph.t g e ∧
      d.gamma*X*d.gamma= -X ∧ d.gamma*Z*d.gamma=Z ∧
      X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
        (d.eta*d.delta*d.delta-(d.k : P)) • (1 : N)=0 ∧
      bracket X Z=0 ∧
      bracket d.a Z+bracket X d.c+Z*d.b*X-X*d.b*Z=0 ∧
      T=X+(r.eps : P) • (Z+scalar d.delta) ∧
      top Q T=(↑u⁻¹ : N) ∧
      (∀ i, IntertwinerFormalCoordinates.recover
        (ActualMovingGraph.A g e l m) (ActualMovingGraph.D g e l m)
        (ActualMovingGraph.basis g e l m he hl hm) (transform Q T u⁻¹) i=
          MvPowerSeries.X (Sum.inr i)) := by
  have he0 : e≠0 := by
    intro hz
    apply (Residual.RationalAnchor.quad_units g).1
    apply (algebraMap Rat K).injective
    have hh := he
    rw [hz,zero_mul,eq_neg_iff_add_eq_zero] at hh
    simpa using hh
  have hl0 : l≠0 := by
    intro hz
    apply MarkedJointOperators.lambdaSq_ne g
    apply (algebraMap Rat K).injective
    simpa [hz] using hl.symm
  have hm0 : m≠0 := by
    intro hz
    apply MarkedJointOperators.muSq_ne g
    apply (algebraMap Rat K).injective
    simpa [hz] using hm.symm
  have hl' : l*l= -(constantCoeff (d.k : P))⁻¹*constantCoeff d.chi := by
    rw [h.k,h.chi,← map_inv₀,← map_neg,← map_mul]
    simpa [MarkedJointOperators.lambdaSq,div_eq_mul_inv,mul_comm,neg_mul] using hl
  obtain ⟨r,hr,hrl,hrm⟩ := FormalSpectralRoots.exists_roots d.eta d.chi d.k e l m
    (by rw [h.eta]; exact he) hl' (by rw [h.k]; simpa [MarkedJointOperators.muSq] using hm)
    he0 hl0 hm0
  obtain ⟨T,X,Z,Q,u,hT,hX,hZ,hq,hf,hg,hTZ,hu,hrec⟩ :=
    actual_graph g e l m he hl hm d r (mark_projectors g d h r e l m hr hrl hrm)
  exact ⟨r,T,X,Z,Q,u,hr,hT,hX,hZ,hq,hf,hg,hTZ,hu,hrec⟩

end Brent.Paper2.Spectral.FormalQuadricMark
