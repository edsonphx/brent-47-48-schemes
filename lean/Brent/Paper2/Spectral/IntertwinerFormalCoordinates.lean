import Brent.Paper2.Spectral.MarkedProjectorTrace
import Brent.Paper2.Spectral.AdicRoot

/-! Sixteen actual formal graph directions obtained from the basis
of the marked intertwiner space. Recover their coordinates with
the linear projection onto that space followed by basis expansion.
This avoids any unverified choice of sixteen entries. -/
namespace Brent.Paper2.Spectral.IntertwinerFormalCoordinates
open scoped BigOperators
open MvPowerSeries
open IntertwinerDimension GraphComplement

variable {K I L σ : Type*} [Field K] [CharZero K]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

abbrev R (σ K : Type*) := MvPowerSeries (σ ⊕ Fin 16) K

variable (a d : L → Matrix I I K)
abbrev F := (coefficient a d).mulVecLin
abbrev E := LinearMap.range (F a d)

noncomputable def direction (b : Module.Basis (Fin 16) K (E a d))
    (i : Fin 16) : Matrix I I K := unflatten (b i).1

noncomputable def coordinateMap (b : Module.Basis (Fin 16) K (E a d)) :
    (I × I → K) →ₗ[K] (Fin 16 →₀ K) :=
  b.repr.toLinearMap.comp (F a d).rangeRestrict

theorem coordinate_direction (b : Module.Basis (Fin 16) K (E a d))
    (hp : LinearMap.IsProj (E a d) (F a d)) (i : Fin 16) :
    coordinateMap a d b (b i).1=Finsupp.single i 1 := by
  have h : (F a d).rangeRestrict (b i).1=b i := by
    apply Subtype.ext
    exact hp.map_id _ (b i).2
  change b.repr ((F a d).rangeRestrict (b i).1)=_
  rw [h,Module.Basis.repr_self]

noncomputable def weight (b : Module.Basis (Fin 16) K (E a d))
    (i : Fin 16) (j : I × I) : K :=
  coordinateMap a d b (Pi.single j 1) i

theorem coordinate_expansion (b : Module.Basis (Fin 16) K (E a d))
    (x : I × I → K) (i : Fin 16) :
    (∑ j : I × I, weight a d b i j*x j)=coordinateMap a d b x i := by
  classical
  have hx : (∑ j : I × I, x j • Pi.single j (1 : K))=x := by
    funext k
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  have h := congrArg (coordinateMap a d b) hx
  have hi := congrArg (fun y : Fin 16 →₀ K => y i) h
  simpa [weight,map_sum,map_smul,Finsupp.smul_apply,smul_eq_mul,
    mul_comm] using hi

noncomputable def family (b : Module.Basis (Fin 16) K (E a d)) :
    Matrix I I (R σ K) :=
  ∑ i : Fin 16, X (Sum.inr i) • (direction a d b i).map MvPowerSeries.C

noncomputable def recover (b : Module.Basis (Fin 16) K (E a d))
    (x : Matrix I I (R σ K)) (i : Fin 16) : R σ K :=
  ∑ j : I × I, MvPowerSeries.C (weight a d b i j)*x j.1 j.2

theorem family_mark (b : Module.Basis (Fin 16) K (E a d)) :
    (family (σ:=σ) a d b).map constantCoeff=0 := by
  ext i j
  simp [family,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem family_intertwines (b : Module.Basis (Fin 16) K (E a d))
    (ha : ∀ i j, a i*a j=if i=j then a i else 0)
    (hd : ∀ i j, d i*d j=if i=j then d i else 0) (l : L) :
    (d l).map (MvPowerSeries.C : K →+* R σ K)*family a d b=
      family a d b*(a l).map MvPowerSeries.C := by
  unfold family
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.map_mul,← Matrix.map_mul]
  rw [direction,range_intertwines a d ha hd (b i) l]

theorem recover_family (b : Module.Basis (Fin 16) K (E a d))
    (hp : LinearMap.IsProj (E a d) (F a d)) (i : Fin 16) :
    recover a d b (family (σ:=σ) a d b) i=X (Sum.inr i) := by
  classical
  have h (k : Fin 16) :
      (∑ j : I × I, weight a d b i j*direction a d b k j.1 j.2)=
        if k=i then 1 else 0 := by
    rw [show (fun j : I × I => direction a d b k j.1 j.2)=(b k).1 by
      funext j; cases j; rfl]
    rw [coordinate_expansion,coordinate_direction a d b hp]
    simp [Finsupp.single_apply,eq_comm]
  unfold recover family
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k : Fin 16, X (Sum.inr k) *
      MvPowerSeries.C (∑ j : I × I, weight a d b i j*direction a d b k j.1 j.2) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_mul]
      ring
    _ = _ := by simp [h]

/-- The nine actual anchors supply the basis without an additional
rank or eigenframe assumption. -/
noncomputable def actualBasis [Algebra Rat K]
    (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hm : m*m=algebraMap Rat K (MarkedJointOperators.muSq g)) :=
  coordinateBasis
    (MarkedGraphSplit.upper (InvariantProjectors.markedP g e l m)
      (ActualGraphAnchor.T g e))
    (MarkedGraphSplit.lower (InvariantProjectors.markedP g e l m)
      (ActualGraphAnchor.T g e))
    (MarkedProjectorTrace.actual_dimension g e l m he hl hm)

end Brent.Paper2.Spectral.IntertwinerFormalCoordinates
