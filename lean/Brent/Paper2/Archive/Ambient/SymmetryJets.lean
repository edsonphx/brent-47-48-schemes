import Brent.Paper2.Archive.Ambient.FormalSymmetry

/-! Exact first jets of all symmetry units. In a nonsymmetry
direction they specialize to the identity as dual-number units,
not only as scalar values. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries SeriesJets
open scoped BigOperators

theorem vertex_first (l : Params) (h : Fin 3) (a b : Fin 4) :
    first l (vertexMatrix h a b)=∑ j : Fin 141,
      if l=Sum.inl (symParam j) then direction j h a b else 0 := by
  classical
  unfold vertexMatrix
  simp only [Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
    first,map_add,map_sum,coeff_mul_C,coeff_index_single_X,ite_mul,one_mul,zero_mul]
  have hz : coeff (Finsupp.single l 1) ((1 : Mat) a b)=0 := by
    by_cases h : a=b <;> simp [Matrix.one_apply,h,coeff_one,Finsupp.single_eq_zero]
  rw [hz,zero_add]

theorem scalar_first (l : Params) (s : Fin 48) (m : Fin 2) :
    first l (scalar s m)=∑ j : Fin 141,
      if l=Sum.inl (symParam j) then scalarDirection j s m else 0 := by
  simp [scalar,first,map_sum,coeff_one,Finsupp.single_eq_zero,
    coeff_mul_C,coeff_index_single_X,ite_mul]

theorem sum_sym {R : Type*} [AddCommMonoid R]
    (j : Fin 141) (f : Fin 141 → R) :
    (∑ i : Fin 141,if (Sum.inl (symParam j) : Params)=Sum.inl (symParam i)
      then f i else 0)=f j := by
  simp only [Sum.inl.injEq,symParam_inj.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem vertex_unit_jet (j : Fin 141) (h : Fin 3) :
    Units.map (jet (Sum.inl (symParam j))).mapMatrix.toMonoidHom (vertexUnit h)=
      Brent.matrixJet (direction j h) := by
  apply Units.ext
  ext a b
  change jet (Sum.inl (symParam j)) ((vertexUnit h).val a b)=_
  rw [vertex_val,Brent.matrixJet_val]
  apply TrivSqZeroExt.ext
  · exact congrFun (congrFun (vertex_mark h) a) b
  · change first (Sum.inl (symParam j) : Params) (vertexMatrix h a b)=_
    rw [vertex_first,sum_sym]

theorem scalar_unit_jet (j : Fin 141) (s : Fin 48) (m : Fin 2) :
    Units.map (jet (Sum.inl (symParam j))).toMonoidHom (scalarUnit s m)=
      Brent.Jets.scalarJet (scalarDirection j s m) := by
  apply Units.ext
  change jet (Sum.inl (symParam j)) (scalarUnit s m).val=_
  rw [scalar_val]
  apply TrivSqZeroExt.ext
  · exact scalar_mark s m
  · change first (Sum.inl (symParam j) : Params) (scalar s m)=_
    rw [scalar_first,sum_sym]

theorem vertex_unit_other (l : Params) (hl : ∀ j : Fin 141,l≠Sum.inl (symParam j))
    (h : Fin 3) :
    Units.map (jet l).mapMatrix.toMonoidHom (vertexUnit h)=1 := by
  apply Units.ext
  ext a b
  change jet l ((vertexUnit h).val a b)=_
  rw [vertex_val]
  apply TrivSqZeroExt.ext
  · have he := congrFun (congrFun (vertex_mark h) a) b
    simpa [Matrix.one_apply] using he
  · change first l (vertexMatrix h a b)=_
    rw [vertex_first]
    simp [hl,Matrix.one_apply]

theorem scalar_unit_other (l : Params) (hl : ∀ j : Fin 141,l≠Sum.inl (symParam j))
    (s : Fin 48) (m : Fin 2) :
    Units.map (jet l).toMonoidHom (scalarUnit s m)=1 := by
  apply Units.ext
  change jet l (scalarUnit s m).val=1
  rw [scalar_val]
  apply TrivSqZeroExt.ext
  · exact scalar_mark s m
  · change first l (scalar s m)=0
    rw [scalar_first]
    simp [hl]

theorem acted_jet_other (l : Params) (hl : ∀ j : Fin 141,l≠Sum.inl (symParam j)) :
    acted.map (jet l)=unacted.map (jet l) := by
  rw [acted,Brent.Decomposition.map_rescale,Brent.Decomposition.map_changeBasis]
  simp only [vertex_unit_other l hl,scalar_unit_other l hl,
    Brent.Decomposition.changeBasis_identity]
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    simp [Brent.Decomposition.rescale]

theorem acted_first_other (l : Params) (hl : ∀ j : Fin 141,l≠Sum.inl (symParam j))
    (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first l (factor acted s m i)=first l (extended s m i) := by
  have h := congrArg (fun d => (factor d s m i).snd) (acted_jet_other l hl)
  simpa only [map_factor,jet_snd,factor_unacted] using h

end Brent.Paper2.Archive.AmbientChart.FormalSource
