import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Spectral.FormalTargetData

/-! A concrete eighteen-variable target at each of the nine rational
reference groups. This is the fixed-target spectral family; the
additional varying physical target parameters are deliberately not
identified with this constant-target specialization. -/
namespace Brent.Paper2.Spectral.FixedTargetFamily
open scoped BigOperators
open MvPowerSeries
open FormalQuadricGraph
open Residual.RationalAnchor (group quadCoeff grading)
open QuadricPlane.Anchor
variable {K : Type} [Field K] [CharZero K] [Algebra Rat K]

abbrev R := P (σ:=Fin 2) (K:=K)
abbrev M := N (σ:=Fin 2) (K:=K)

noncomputable def liftScalar : Rat →+* R (K:=K) :=
  (MvPowerSeries.C : K →+* R).comp (algebraMap Rat K)

noncomputable def mat (A : Matrix (Fin 8) (Fin 8) Rat) : M (K:=K) :=
  A.map liftScalar

theorem mark (A : Matrix (Fin 8) (Fin 8) Rat) :
    (mat (K:=K) A).map constantCoeff=ActualGraphAnchor.lift A := by
  ext i j
  simp [mat,liftScalar,ActualGraphAnchor.lift]

noncomputable def a (g : Fin 9) : M (K:=K) := mat (group g).a
noncomputable def b (g : Fin 9) : M (K:=K) := mat (group g).b
noncomputable def c (g : Fin 9) : M (K:=K) := mat (group g).c
noncomputable def gamma : M (K:=K) := mat grading

noncomputable def params (g : Fin 9) (i : Fin 2) : R (K:=K) :=
  liftScalar (free g i)+MvPowerSeries.X (Sum.inl i)

theorem params_mark (g : Fin 9) (i : Fin 2) :
    constantCoeff (params (K:=K) g i)=algebraMap Rat K (free g i) := by
  simp [params,liftScalar]

theorem mark_parity : ∀ g : Fin 9, ∀ i j : Fin 8,
    (grading*(group g).a) i j=((group g).a*grading) i j ∧
    (grading*(group g).b) i j=(-((group g).b*grading)) i j ∧
    (grading*(group g).c) i j=(-((group g).c*grading)) i j := by decide

theorem target_commutes (g : Fin 9) :
    Commute (a (K:=K) g) (b g) ∧ Commute (a (K:=K) g) (c g) ∧
      Commute (b (K:=K) g) (c g) := by
  have h := Residual.RationalAnchor.target_commutation g
  have hab : (group g).a*(group g).b=(group g).b*(group g).a :=
    Matrix.ext fun i j => sub_eq_zero.mp (h i j).1
  have hac : (group g).a*(group g).c=(group g).c*(group g).a :=
    Matrix.ext fun i j => sub_eq_zero.mp (h i j).2.1
  have hbc : (group g).b*(group g).c=(group g).c*(group g).b :=
    Matrix.ext fun i j => sub_eq_zero.mp (h i j).2.2
  refine ⟨?_,?_,?_⟩
  · show a g*b g=b g*a g
    simp only [a,b,mat,← Matrix.map_mul,hab]
  · show a g*c g=c g*a g
    simp only [a,c,mat,← Matrix.map_mul,hac]
  · show b g*c g=c g*b g
    simp only [b,c,mat,← Matrix.map_mul,hbc]

theorem parity (g : Fin 9) :
    gamma (K:=K)*a g=a g*gamma ∧
    gamma (K:=K)*b g= -b g*gamma ∧
    gamma (K:=K)*c g= -c g*gamma ∧ gamma (K:=K)*gamma=1 := by
  have h1 : grading*(group g).a=(group g).a*grading :=
    Matrix.ext fun i j => (mark_parity g i j).1
  have h2 : grading*(group g).b= -((group g).b*grading) :=
    Matrix.ext fun i j => (mark_parity g i j).2.1
  have h3 : grading*(group g).c= -((group g).c*grading) :=
    Matrix.ext fun i j => (mark_parity g i j).2.2
  have h4 : grading*grading=1 := by decide
  refine ⟨?_,?_,?_,?_⟩
  · simp only [gamma,a,mat,← Matrix.map_mul,h1]
  · simp only [gamma,b,mat,← Matrix.map_mul,h2,MatrixScalarMap.map_neg,neg_mul]
  · simp only [gamma,c,mat,← Matrix.map_mul,h3,MatrixScalarMap.map_neg,neg_mul]
  · simp only [gamma,mat,← Matrix.map_mul,h4,Matrix.map_one]

theorem base_eq (g : Fin 9) :
    FormalTargetPlane.base (a (K:=K) g) (c g)=
      (QuadricPlane.Anchor.base g).map liftScalar := by
  ext i j
  fin_cases j <;> simp [FormalTargetPlane.base,FormalTargetPlane.baseWords,
    FormalTargetPlane.rowIndex,a,c,mat,← Matrix.map_mul,
    QuadricPlane.Anchor.base,Residual.RationalAnchor.quadMatrix,
    Residual.RationalAnchor.quadWords,Residual.RationalAnchor.quadIndex]

theorem extra_eq (g : Fin 9) :
    FormalTargetPlane.extra (b (K:=K) g) (c g)=
      (QuadricPlane.Anchor.extra g).map liftScalar := by
  ext i j
  fin_cases j <;> simp [FormalTargetPlane.extra,FormalTargetPlane.extraWords,
    FormalTargetPlane.rowIndex,b,c,mat,← Matrix.map_mul,
    QuadricPlane.Anchor.extra,Residual.RationalAnchor.quadMatrix,
    Residual.RationalAnchor.quadWords,Residual.RationalAnchor.quadIndex]

theorem rhs_eq (g : Fin 9) :
    FormalTargetPlane.rhs (a (K:=K) g)=
      fun i => liftScalar (QuadricPlane.Anchor.rhs g i) := by
  funext i
  simp [FormalTargetPlane.rhs,FormalTargetPlane.rowIndex,a,mat,
    ← Matrix.map_mul,QuadricPlane.Anchor.rhs,
    Residual.RationalAnchor.quadRhs,Residual.RationalAnchor.quadIndex]

theorem span (g : Fin 9) :
    ∃ d : Fin 3 → R (K:=K), ∃ C : Matrix (Fin 3) (Fin 2) (R (K:=K)),
      (FormalTargetPlane.base (a g) (c g)).mulVec d=FormalTargetPlane.rhs (a g) ∧
      FormalTargetPlane.base (a g) (c g)*C=FormalTargetPlane.extra (b g) (c g) := by
  refine ⟨fun i => liftScalar (QuadricPlane.Anchor.d g i),
    (QuadricPlane.Anchor.C g).map liftScalar,?_,?_⟩
  · rw [base_eq,rhs_eq]
    funext i
    have h := congrArg (liftScalar (K:=K)) (rhs_binding g i)
    simpa [Matrix.mulVec,dotProduct,map_sum,map_mul] using h
  · rw [base_eq,extra_eq,← Matrix.map_mul,extra_binding]

theorem pivot_unit (g : Fin 9) :
    IsUnit (FormalTargetPlane.pivot g (a (K:=K) g) (c g)).det := by
  rw [FormalTargetPlane.pivot,base_eq]
  change IsUnit (((QuadricPlane.Anchor.base g).submatrix
    (FormalTargetPlane.rows g) id).map liftScalar).det
  rw [FormalTargetPlane.rows,pivot_binding,← RingHom.map_det]
  exact (Residual.RationalAnchor.target_minor_nonzero g).isUnit.map liftScalar

/-- No target-span or parity assumptions remain for the actual
fixed-target eighteen-parameter family. -/
theorem target (g : Fin 9) :
    ∃ d : Target (σ:=Fin 2) (K:=K), FormalQuadricMark.AtMark g d ∧
      d.a=a g ∧ d.b=b g ∧ d.c=c g ∧ d.gamma=gamma ∧
      2*d.eta*d.delta=params g 0 ∧
      d.eta*d.delta*d.delta-(d.k : R)=params g 1 := by
  obtain ⟨hab,hac,hbc⟩ := target_commutes (K:=K) g
  obtain ⟨ha,hb,hc,hg⟩ := parity (K:=K) g
  exact FormalTargetData.from_plane g (a g) (b g) (c g) gamma (params g)
    hab hac hbc ha hb hc hg (mark _) (mark _) (mark _) (mark _)
    (params_mark g) (pivot_unit g) (span g)

end Brent.Paper2.Spectral.FixedTargetFamily
