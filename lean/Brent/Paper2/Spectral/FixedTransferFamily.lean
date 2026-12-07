import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Spectral.FixedTargetFamily
import Brent.Paper2.Spectral.QuadricRecovery

/-! Recover the transfer variables at the mark and the two free
quadric parameters from their actual five-row combined minor.
This supplies genuine physical recovery of two of the eighteen
coordinates, independently of the choice of spectral roots. -/
namespace Brent.Paper2.Spectral.FixedTransferFamily
open scoped BigOperators
open MvPowerSeries
open FormalQuadricGraph
open FixedTargetFamily (R M a b c gamma params mat mark)
open Residual.RationalAnchor (group quadCoeff eta delta kappa quadRows)
open ActualGraphAnchor (lift)
variable {K : Type} [Field K] [CharZero K] [Algebra Rat K]

theorem mark_transfer (g : Fin 9) (e : K) (he : e≠0)
    (X Z : M (K:=K)) (T : M (K:=K))
    (eps d : R (K:=K))
    (heps : constantCoeff eps=e)
    (hd : constantCoeff d=algebraMap Rat K (delta g))
    (hT : T.map constantCoeff=ActualGraphAnchor.T g e)
    (hX : gamma*X*gamma= -X) (hZ : gamma*Z*gamma=Z)
    (hTZ : T=X+eps • (Z+QuadricOperatorFamily.scalar d)) :
    X.map constantCoeff=lift (group g).X ∧
      Z.map constantCoeff=lift (group g).Z := by
  let G := ActualGraphAnchor.gamma (K:=K)
  let X₀ := lift (K:=K) (group g).X
  let Z₀ := lift (K:=K) (group g).Z
  let X' := X.map constantCoeff
  let Z' := Z.map constantCoeff
  have hp := ActualGraphAnchor.transfer_parity g
  have hX₀ : G*X₀*G= -X₀ := by
    change lift (K:=K) _*lift _*lift _= -lift _
    rw [← ActualGraphAnchor.lift_mul,← ActualGraphAnchor.lift_mul,
      hp.1,ActualGraphAnchor.lift_neg]
  have hZ₀ : G*Z₀*G=Z₀ := by
    change lift (K:=K) _*lift _*lift _=lift _
    rw [← ActualGraphAnchor.lift_mul,← ActualGraphAnchor.lift_mul,hp.2]
  have hX' : G*X'*G= -X' := by
    have h := congrArg (fun A : M (K:=K) => A.map constantCoeff) hX
    simpa [gamma,Matrix.map_mul,MatrixScalarMap.map_neg,mark,G,X',
      ActualGraphAnchor.gamma] using h
  have hZ' : G*Z'*G=Z' := by
    have h := congrArg (fun A : M (K:=K) => A.map constantCoeff) hZ
    simpa [gamma,Matrix.map_mul,mark,G,Z',ActualGraphAnchor.gamma] using h
  have h := congrArg (fun A : M (K:=K) => A.map constantCoeff) hTZ
  rw [hT,ActualGraphAnchor.graph_T_formula,Matrix.map_add,
    FormalQuadricMark.map_smul_matrix,Matrix.map_add,
    FormalQuadricMark.map_scalar_matrix,heps,hd] at h
  have hs : X'+e • Z'=X₀+e • Z₀ := by
    change X₀+e • (Z₀+_)=X'+e • (Z'+_) at h
    simp only [QuadricOperatorFamily.scalar,smul_add] at h
    exact add_right_cancel h.symm
  have hs' := congrArg (fun A => G*A*G) hs
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,hX',hZ',hX₀,hZ₀] at hs'
  have hxx : X'=X₀ := by
    ext i j
    have h1 := congrFun (congrFun hs i) j
    have h2 := congrFun (congrFun hs' i) j
    simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2
    linear_combination (h1-h2)/2
  have hzz : Z'=Z₀ := by
    rw [hxx] at hs
    have hh := add_left_cancel hs
    ext i j
    apply mul_left_cancel₀ he
    simpa [Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hh i) j
  exact ⟨hxx,hzz⟩

def coefficientVector (d : Target (σ:=Fin 2) (K:=K)) : Fin 5 → R (K:=K) :=
  ![2*d.alpha,d.alpha*d.alpha-d.chi,d.eta,
    2*d.eta*d.delta,d.eta*d.delta*d.delta-(d.k : R)]

theorem recovered_coefficients (g : Fin 9)
    (d : Target (σ:=Fin 2) (K:=K)) (hd : FormalQuadricMark.AtMark g d)
    (X Z : M (K:=K))
    (hX : X.map constantCoeff=lift (group g).X)
    (hZ : Z.map constantCoeff=lift (group g).Z)
    (hq : X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
      (d.eta*d.delta*d.delta-(d.k : R)) • (1 : M)=0) :
    QuadricRecovery.recover d.a d.b d.c X Z (quadRows g)=coefficientVector d := by
  apply QuadricRecovery.recover_eq
  · apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    have hm : (QuadricRecovery.pivot d.a d.b d.c Z (quadRows g)).map constantCoeff=
        (Residual.RationalAnchor.quadMinor g).map (algebraMap Rat K) := by
      rw [← QuadricRecovery.Anchor.pivot_binding]
      ext i j
      fin_cases j <;>
        simp [QuadricRecovery.pivot,QuadricRecovery.words,Matrix.submatrix_apply,
          ← Matrix.map_mul,hd.a,hd.b,hd.c,hZ,ActualGraphAnchor.lift,
          apply_ite]
    rw [hm,← RingHom.map_det]
    exact (Residual.RationalAnchor.quad_minor_ne_zero g).isUnit.map (algebraMap Rat K)
  · apply QuadricRecovery.equations_of_quadrics
    · simpa [coefficientVector] using d.quadric
    · simpa [coefficientVector] using hq

theorem recover_free (g : Fin 9) (d : Target (σ:=Fin 2) (K:=K))
    (hd : FormalQuadricMark.AtMark g d)
    (X Z : M (K:=K))
    (hX : X.map constantCoeff=lift (group g).X)
    (hZ : Z.map constantCoeff=lift (group g).Z)
    (hq : X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
      (d.eta*d.delta*d.delta-(d.k : R)) • (1 : M)=0)
    (h3 : 2*d.eta*d.delta=params g 0)
    (h4 : d.eta*d.delta*d.delta-(d.k : R)=params g 1) (i : Fin 2) :
    QuadricRecovery.free (QuadricRecovery.recover d.a d.b d.c X Z (quadRows g)) i-
      FixedTargetFamily.liftScalar (QuadricPlane.Anchor.free g i)=
      MvPowerSeries.X (Sum.inl i) := by
  rw [recovered_coefficients g d hd X Z hX hZ hq]
  fin_cases i <;> simp [QuadricRecovery.free,coefficientVector,h3,h4,params]

/-- Concrete all-orders fixed-target transfer family at each group,
with the actual mark and the two recovered common-quadric parameters. -/
theorem exists_family (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hm : m*m=algebraMap Rat K (MarkedJointOperators.muSq g)) :
    ∃ X Z : M (K:=K),
      X.map constantCoeff=lift (group g).X ∧ Z.map constantCoeff=lift (group g).Z ∧
      gamma*X*gamma= -X ∧ gamma*Z*gamma=Z ∧
      bracket X Z=0 ∧
      bracket (a g) Z+bracket X (c g)+Z*b g*X-X*b g*Z=0 ∧
      (∀ i : Fin 2, QuadricRecovery.free (QuadricRecovery.recover
        (a g) (b g) (c g) X Z (quadRows g)) i-
          FixedTargetFamily.liftScalar (QuadricPlane.Anchor.free g i)=
        MvPowerSeries.X (Sum.inl i)) := by
  obtain ⟨d,hd,ha,hb,hc,hgamma,h3,h4⟩ := FixedTargetFamily.target (K:=K) g
  obtain ⟨r,T,X,Z,Q,u,hr,hT,hX,hZ,hq,hf,hg,hTZ,hu,hrec⟩ :=
    FormalQuadricMark.graph_of_mark g d hd e l m he hl hm
  have he0 : e≠0 := by
    intro hz
    have hz' : algebraMap Rat K (eta g)=0 := by simpa [hz] using he.symm
    exact (Residual.RationalAnchor.quad_units g).1
      ((algebraMap Rat K).injective (by simpa using hz'))
  obtain ⟨hXm,hZm⟩ := mark_transfer g e he0 X Z T (r.eps : R) d.delta
    hr hd.delta hT (by simpa [hgamma] using hX) (by simpa [hgamma] using hZ) hTZ
  refine ⟨X,Z,hXm,hZm,by simpa [hgamma] using hX,
    by simpa [hgamma] using hZ,hf,by simpa [ha,hb,hc] using hg,?_⟩
  intro i
  simpa [ha,hb,hc] using recover_free g d hd X Z hXm hZm hq h3 h4 i

end Brent.Paper2.Spectral.FixedTransferFamily
