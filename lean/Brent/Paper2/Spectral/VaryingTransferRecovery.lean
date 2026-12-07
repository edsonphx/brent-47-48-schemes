import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Spectral.FixedTransferFamily
import Brent.Paper2.Spectral.MovingTargetFunctor

/-! The marked parity splitting and five-row recovery are independent
of the number of moving base variables. Reuse the fixed-target proof
over the varying parameter ring, and make the recovered coefficients
functorial on the entire unit-minor open. -/
namespace Brent.Paper2.Spectral.VaryingTransferRecovery
open scoped BigOperators
open MvPowerSeries FormalQuadricGraph
open Residual.RationalAnchor (group quadCoeff eta delta kappa quadRows grading)
open ActualGraphAnchor (lift)
variable {K σ : Type} [Field K] [CharZero K] [Algebra Rat K] [Fintype σ]

abbrev R := P (σ:=σ) (K:=K)
abbrev M := N (σ:=σ) (K:=K)

noncomputable def liftScalar : Rat →+* R (σ:=σ) (K:=K) :=
  (MvPowerSeries.C : K →+* R).comp (algebraMap Rat K)

noncomputable def mat (A : Matrix (Fin 8) (Fin 8) Rat) : M (σ:=σ) (K:=K) :=
  A.map liftScalar

theorem mark (A : Matrix (Fin 8) (Fin 8) Rat) :
    (mat (σ:=σ) (K:=K) A).map constantCoeff=ActualGraphAnchor.lift A := by
  ext i j
  simp [mat,liftScalar,ActualGraphAnchor.lift]

noncomputable def gamma : M (σ:=σ) (K:=K) := mat grading

theorem mark_transfer (g : Fin 9) (e : K) (he : e≠0)
    (X Z : M (σ:=σ) (K:=K)) (T : M (σ:=σ) (K:=K))
    (eps d : R (σ:=σ) (K:=K))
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
    have h := congrArg (fun A : M (σ:=σ) (K:=K) => A.map constantCoeff) hX
    simpa [gamma,Matrix.map_mul,MatrixScalarMap.map_neg,mark,G,X',
      ActualGraphAnchor.gamma] using h
  have hZ' : G*Z'*G=Z' := by
    have h := congrArg (fun A : M (σ:=σ) (K:=K) => A.map constantCoeff) hZ
    simpa [gamma,Matrix.map_mul,mark,G,Z',ActualGraphAnchor.gamma] using h
  have h := congrArg (fun A : M (σ:=σ) (K:=K) => A.map constantCoeff) hTZ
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

def coefficientVector (d : Target (σ:=σ) (K:=K)) : Fin 5 → R (σ:=σ) (K:=K) :=
  ![2*d.alpha,d.alpha*d.alpha-d.chi,d.eta,
    2*d.eta*d.delta,d.eta*d.delta*d.delta-(d.k : R)]

theorem recovered_coefficients (g : Fin 9)
    (d : Target (σ:=σ) (K:=K)) (hd : FormalQuadricMark.AtMark g d)
    (X Z : M (σ:=σ) (K:=K))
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


section Map
variable {A B : Type*} [CommRing A] [CommRing B]

theorem matrix_inverse_map (f : A →+* B)
    (M : Matrix (Fin 5) (Fin 5) A) (hu : IsUnit M.det) :
    (M⁻¹).map f=(M.map f)⁻¹ := by
  have hu' : IsUnit (M.map f).det := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact hu.map f
  have h : (M⁻¹).map f*(M.map f)=1 := by
    rw [← Matrix.map_mul,Matrix.nonsing_inv_mul _ hu,Matrix.map_one]
  calc
    _ = (M⁻¹).map f*((M.map f)*(M.map f)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hu',mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem pivot_map (f : A →+* B) (a b c z : QuadricRecovery.M A)
    (rows : Fin 5 → Fin 128) :
    (QuadricRecovery.pivot a b c z rows).map f=
      QuadricRecovery.pivot (a.map f) (b.map f) (c.map f) (z.map f) rows := by
  ext i j
  unfold QuadricRecovery.pivot QuadricRecovery.words
  simp only [Matrix.map_apply,Matrix.submatrix_apply,Matrix.of_apply]
  split <;> fin_cases j <;>
    simp [← Matrix.map_mul,Matrix.one_apply,apply_ite]

theorem recover_map (f : A →+* B) (a b c x z : QuadricRecovery.M A)
    (rows : Fin 5 → Fin 128)
    (hu : IsUnit (QuadricRecovery.pivot a b c z rows).det) :
    (fun i => f (QuadricRecovery.recover a b c x z rows i))=
      QuadricRecovery.recover (a.map f) (b.map f) (c.map f) (x.map f) (z.map f) rows := by
  funext i
  unfold QuadricRecovery.recover
  have h := matrix_inverse_map f _ hu
  rw [pivot_map] at h
  simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hj := congrFun (congrFun h i) j
  change f (((QuadricRecovery.pivot a b c z rows)⁻¹) i j)=_ at hj
  rw [hj]
  congr 1
  unfold QuadricRecovery.rhs
  split <;> simp [← Matrix.map_mul]

end Map
end Brent.Paper2.Spectral.VaryingTransferRecovery
