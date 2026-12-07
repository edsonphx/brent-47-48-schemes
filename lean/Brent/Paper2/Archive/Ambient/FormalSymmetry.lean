import Brent.Paper2.Archive.Ambient.SourceJets
import Brent.FamilyTangents

/-! Actual 141 selected symmetries of the sparse-catalogue chart.
The original scale directions are (+1,-1,0) and (+1,0,-1);
the three vertex matrices use exactly the generator numbering of
Differential.symDerivative. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential SeriesJets
open scoped BigOperators

abbrev Mat := Matrix (Fin 4) (Fin 4) S
abbrev QMat := Matrix (Fin 4) (Fin 4) Rat

def direction (j : Fin 141) (h : Fin 3) : QMat :=
  let n := symIndex j
  if n<96 then 0 else
    Brent.Decomposition.vertexUnit (Fin.ofNat 3 ((n-96)/16)) h
      (Fin.ofNat 4 ((n-96)/4)) (Fin.ofNat 4 (n-96))

def scalarDirection (j : Fin 141) (s : Fin 48) (m : Fin 2) : Rat :=
  let n := symIndex j
  if n<96 ∧ n/2=s.val then
    if m=0 then 1 else if n%2=0 then -1 else 0
  else 0

noncomputable def vertexMatrix (h : Fin 3) : Mat :=
  1+∑ j : Fin 141,X (Sum.inl (symParam j)) • (direction j h).map C

theorem vertex_mark (h : Fin 3) : (vertexMatrix h).map constantCoeff=1 := by
  ext a b
  simp [vertexMatrix,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    map_sum,Matrix.one_apply,apply_ite constantCoeff]

noncomputable def vertexUnit (h : Fin 3) : Matˣ :=
  (show IsUnit (vertexMatrix h) by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det,RingHom.mapMatrix_apply,vertex_mark,Matrix.det_one]
    exact isUnit_one).unit

theorem vertex_val (h : Fin 3) : (vertexUnit h).val=vertexMatrix h := IsUnit.unit_spec _

noncomputable def scalar (s : Fin 48) (m : Fin 2) : S :=
  1+∑ j : Fin 141,X (Sum.inl (symParam j))*C (scalarDirection j s m)

theorem scalar_mark (s : Fin 48) (m : Fin 2) : constantCoeff (scalar s m)=1 := by
  simp [scalar,map_sum]

noncomputable def scalarUnit (s : Fin 48) (m : Fin 2) : Sˣ :=
  (isUnit_iff_constantCoeff.mpr (by rw [scalar_mark]; exact isUnit_one)).unit

theorem scalar_val (s : Fin 48) (m : Fin 2) :
    (scalarUnit s m).val=scalar s m := IsUnit.unit_spec _

def flatIndex (a : Fin 4 × Fin 4) : Fin 16 :=
  ⟨4*a.1.val+a.2.val,by have h1 := a.1.isLt; have h2 := a.2.isLt; omega⟩

def unflat (i : Fin 16) : Fin 4 × Fin 4 :=
  (Fin.ofNat 4 (i.val/4),Fin.ofNat 4 i.val)

theorem flat_unflat : ∀ i : Fin 16,flatIndex (unflat i)=i := by decide
theorem unflat_flat : ∀ i : Fin 4 × Fin 4,unflat (flatIndex i)=i := by decide

def factor {R : Type*} (d : Brent.Decomposition R (Fin 4) (Fin 48))
    (s : Fin 48) (m : Fin 3) (i : Fin 16) : R :=
  if m=0 then d.u s (unflat i)
  else if m=1 then d.v s (unflat i) else d.w s (unflat i)

noncomputable def unacted : Brent.Decomposition S (Fin 4) (Fin 48) :=
  ⟨fun s a => extended s 0 (flatIndex a),
   fun s a => extended s 1 (flatIndex a),
   fun s a => extended s 2 (flatIndex a)⟩

noncomputable def acted : Brent.Decomposition S (Fin 4) (Fin 48) :=
  (unacted.changeBasis (vertexUnit 0) (vertexUnit 1) (vertexUnit 2)).rescale
    (fun s => scalarUnit s 0) (fun s => scalarUnit s 1)

def marked : Brent.Decomposition Rat (Fin 4) (Fin 48) :=
  ⟨fun s a => sparseMark s 0 (flatIndex a),
   fun s a => sparseMark s 1 (flatIndex a),
   fun s a => sparseMark s 2 (flatIndex a)⟩

theorem factor_unacted (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    factor unacted s m i=extended s m i := by
  fin_cases m <;> simp [factor,unacted,flat_unflat]

theorem factor_marked (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    factor marked s m i=sparseMark s m i := by
  fin_cases m <;> simp [factor,marked,flat_unflat]

theorem map_factor {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (d : Brent.Decomposition R (Fin 4) (Fin 48)) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    factor (d.map f) s m i=f (factor d s m i) := by
  fin_cases m <;> rfl

theorem unacted_mark : unacted.map constantCoeff=marked := by
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    exact extended_mark _ _ _

theorem unit_vertex_mark (h : Fin 3) :
    Units.map constantCoeff.mapMatrix.toMonoidHom (vertexUnit h)=1 := by
  apply Units.ext
  change (vertexUnit h).val.map constantCoeff=1
  rw [vertex_val,vertex_mark]

theorem unit_scalar_mark (s : Fin 48) (m : Fin 2) :
    Units.map constantCoeff.toMonoidHom (scalarUnit s m)=1 := by
  apply Units.ext
  change constantCoeff (scalarUnit s m).val=1
  rw [scalar_val,scalar_mark]

theorem acted_mark : acted.map constantCoeff=marked := by
  rw [acted,Brent.Decomposition.map_rescale,Brent.Decomposition.map_changeBasis,
    unacted_mark]
  simp only [unit_vertex_mark,unit_scalar_mark,Brent.Decomposition.changeBasis_identity]
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    simp [Brent.Decomposition.rescale]

end Brent.Paper2.Archive.AmbientChart.FormalSource
