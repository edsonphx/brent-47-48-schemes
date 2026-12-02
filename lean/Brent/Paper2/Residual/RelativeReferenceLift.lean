import Brent.Paper2.Residual.RelativeNormal

/-! Exact lifting from the actual relative divisor with prescribed
rational normal derivative. The same normalized receiver parameter
is used for all reference and column divisions. No finite-order
condition is used to infer divisibility. -/
namespace Brent.Paper2.Residual.RelativeReferenceLift
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart (Free)
open RelativePivotHull (Hull Divisor divisor)
open RelativeParameter (parameter normalScale)
open RelativeNormal (hullJet hullJet_fst hullJet_C hullJet_parameter_snd)
open Ambient.NormalSlice Ambient.NormalCoefficients

noncomputable def lift (f : Divisor) : Hull :=
  rename (sourceEmbedding (σ:=Free) (ν:=Fin 1)) f

theorem restrict_lift (f : Divisor) : divisor (lift f)=f :=
  killCompl_rename_app f

theorem divisor_mark (f : Hull) :
    constantCoeff (divisor f)=constantCoeff f :=
  Spectral.GraphFamilyMembership.restrict_constant f

theorem divisor_parameter : divisor parameter=0 := by
  rw [RelativeParameter.parameter,map_mul,
    RelativePivotHull.divisor_h RelativeTarget.target RelativeTarget.target_mark
      RelativeTarget.target_normal,mul_zero]

/-- The lift keeps its entire restriction, while the scalar
correction fixes its derivative along the supplied normal. -/
noncomputable def liftWithJet (f : Divisor) (q : Rat) : Hull :=
  lift f+parameter*C (q-(hullJet (lift f)).snd)

theorem restrict_liftWithJet (f : Divisor) (q : Rat) :
    divisor (liftWithJet f q)=f := by
  rw [liftWithJet,map_add,map_mul,divisor_parameter,zero_mul,add_zero,restrict_lift]

theorem liftWithJet_mark (f : Divisor) (q : Rat) :
    constantCoeff (liftWithJet f q)=constantCoeff f := by
  rw [← divisor_mark,restrict_liftWithJet]

theorem liftWithJet_snd (f : Divisor) (q : Rat) :
    (hullJet (liftWithJet f q)).snd=q := by
  rw [liftWithJet,map_add,map_mul]
  change (hullJet (lift f)).snd+
    (hullJet parameter*hullJet (C (q-(hullJet (lift f)).snd))).snd=q
  rw [DualNumber.snd_mul,hullJet_parameter_snd,hullJet_C]
  change (hullJet (lift f)).snd+
    ((hullJet parameter).fst*0+1*(q-(hullJet (lift f)).snd))=q
  ring

/-- Exact division in the ten-variable formal hull, not in a
truncation or a Laurent series ring. -/
theorem exists_divided (f : Hull) (hf : divisor f=0) :
    ∃ g : Hull, f=parameter*g := by
  obtain ⟨c,hc⟩ := combination_of_mem (normal (k:=Rat) (σ:=Free) (ν:=Fin 1))
    f (mem_normal_of_restrict_zero f hf)
  refine ⟨C normalScale*c 0,?_⟩
  rw [← mul_assoc,RelativeParameter.parameter_scale,RelativeTarget.solution_h]
  simpa [normal,Fin.sum_univ_one,mul_comm] using hc

noncomputable def divided (f : Hull) (hf : divisor f=0) : Hull :=
  Classical.choose (exists_divided f hf)

theorem divided_spec (f : Hull) (hf : divisor f=0) :
    f=parameter*divided f hf :=
  Classical.choose_spec (exists_divided f hf)

theorem divided_unique (f : Hull) (hf : divisor f=0) (g : Hull)
    (hg : f=parameter*g) : divided f hf=g := by
  apply mul_left_cancel₀ RelativeParameter.parameter_nonzero
  rw [← divided_spec f hf,← hg]

theorem divided_mark (f : Hull) (hf : divisor f=0) :
    constantCoeff (divided f hf)=(hullJet f).snd := by
  have hj := congrArg (fun x : DualNumber Rat => x.snd)
    (congrArg hullJet (divided_spec f hf))
  rw [map_mul,DualNumber.snd_mul,hullJet_fst parameter,
    RelativeParameter.parameter_mark,hullJet_parameter_snd,
    hullJet_fst (divided f hf)] at hj
  simpa using hj.symm

section Matrix
variable {ι κ : Type*}

noncomputable def liftFrame (W : Matrix ι κ Divisor) (dW : Matrix ι κ Rat) :
    Matrix ι κ Hull :=
  fun i j => liftWithJet (W i j) (dW i j)

theorem liftFrame_restrict (W : Matrix ι κ Divisor) (dW : Matrix ι κ Rat) :
    (liftFrame W dW).map divisor=W := by
  ext i j
  exact restrict_liftWithJet _ _

theorem liftFrame_mark (W : Matrix ι κ Divisor) (dW : Matrix ι κ Rat) :
    (liftFrame W dW).map constantCoeff=W.map constantCoeff := by
  ext i j
  exact liftWithJet_mark _ _

theorem liftFrame_snd (W : Matrix ι κ Divisor) (dW : Matrix ι κ Rat) :
    ∀ i j, (hullJet (liftFrame W dW i j)).snd=dW i j :=
  fun i j => liftWithJet_snd _ _

noncomputable def dividedMatrix (A : Matrix ι κ Hull)
    (ha : A.map divisor=0) : Matrix ι κ Hull :=
  fun i j => divided (A i j) (congrFun (congrFun ha i) j)

theorem dividedMatrix_spec (A : Matrix ι κ Hull) (ha : A.map divisor=0) :
    A=parameter • dividedMatrix A ha := by
  ext i j
  exact divided_spec _ _

theorem dividedMatrix_mark (A : Matrix ι κ Hull) (ha : A.map divisor=0) :
    (dividedMatrix A ha).map constantCoeff=
      fun i j => (hullJet (A i j)).snd := by
  ext i j
  exact divided_mark _ _

/-- If a divisor frame annihilates the restricted physical receiver,
its arbitrary prescribed-jet lift yields an exactly divisible
reference matrix. -/
theorem annihilation_divisible {μ : Type*} [Fintype κ]
    (W : Matrix ι κ Divisor) (dW : Matrix ι κ Rat)
    (R : Matrix κ μ Hull) (hR : W*R.map divisor=0) :
    (liftFrame W dW*R).map divisor=0 := by
  rw [Matrix.map_mul,liftFrame_restrict,hR]

/-- The alternate groups divide precisely their first four
columns, leaving all other columns unchanged. -/
noncomputable def regularColumns (A : Matrix ι (Fin 8) Hull)
    (ha : ∀ i j, j.val<4 → divisor (A i j)=0) : Matrix ι (Fin 8) Hull :=
  fun i j => if hj : j.val<4 then divided (A i j) (ha i j hj) else A i j

noncomputable def columnScale : Fin 8 → Hull :=
  fun j => if j.val<4 then parameter else 1

theorem regularColumns_spec (A : Matrix ι (Fin 8) Hull)
    (ha : ∀ i j, j.val<4 → divisor (A i j)=0) :
    regularColumns A ha*Matrix.diagonal columnScale=A := by
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases hj : j.val<4
  · simpa [regularColumns,columnScale,hj,mul_comm] using
      (divided_spec (A i j) (ha i j hj)).symm
  · simp [regularColumns,columnScale,hj]

theorem regularColumns_mark (A : Matrix ι (Fin 8) Hull)
    (ha : ∀ i j, j.val<4 → divisor (A i j)=0) :
    (regularColumns A ha).map constantCoeff=
      fun i j => if j.val<4 then (hullJet (A i j)).snd else constantCoeff (A i j) := by
  ext i j
  by_cases hj : j.val<4
  · simpa [regularColumns,hj] using divided_mark (A i j) (ha i j hj)
  · simp [regularColumns,hj]

end Matrix

/-- Any normalized reference with invertible marked matrix is
already a unit over the completed physical ring. -/
theorem reference_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Hull) (ha : IsUnit (A.map constantCoeff)) :
    IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_constantCoeff.mpr
  rw [← RingHom.map_det]
  exact (Matrix.isUnit_iff_isUnit_det _).mp ha

end Brent.Paper2.Residual.RelativeReferenceLift
