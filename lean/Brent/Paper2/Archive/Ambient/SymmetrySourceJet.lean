import Brent.Paper2.Archive.Ambient.SymmetryJets

/-! The symmetry columns are the actual derivatives of the formal
source action. This completes the identification of every source
and normal direction with the previously checked differential. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential SeriesJets
open scoped BigOperators

theorem unacted_sym_jet (j : Fin 141) :
    unacted.map (jet (Sum.inl (symParam j)))=marked.map (Brent.Jets.constant Rat) := by
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    apply TrivSqZeroExt.ext
  all_goals first
    | exact extended_mark _ _ _
    | exact (extended_source_jet (symParam j) _ _ _).trans (source_sym_jet j _ _ _)

theorem zero_matrixJet : Brent.matrixJet (0 : QMat)=1 := by
  apply Units.ext
  ext a b
  simp [Brent.matrixJet_val,Matrix.one_apply]

theorem zero_scalarJet : Brent.Jets.scalarJet (0 : Rat)=1 := by
  apply Units.ext
  rfl

theorem acted_sym_jet (j : Fin 141) :
    acted.map (jet (Sum.inl (symParam j))) =
      ((marked.map (Brent.Jets.constant Rat)).changeBasis
        (Brent.matrixJet (direction j 0)) (Brent.matrixJet (direction j 1))
        (Brent.matrixJet (direction j 2))).rescale
        (fun s => Brent.Jets.scalarJet (scalarDirection j s 0))
        (fun s => Brent.Jets.scalarJet (scalarDirection j s 1)) := by
  rw [acted,Brent.Decomposition.map_rescale,Brent.Decomposition.map_changeBasis,
    unacted_sym_jet]
  simp only [vertex_unit_jet,scalar_unit_jet]

theorem first_symmetry (j : Fin 141) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    first (Sum.inl (symParam j) : Params) (factor acted s m i)=symDerivative j s m i := by
  have h := congrArg (fun d => (factor d s m i).snd) (acted_sym_jet j)
  rw [map_factor,jet_snd] at h
  rw [h]
  by_cases hscale : symIndex j<96
  · simp only [direction,hscale,if_true,zero_matrixJet,Brent.Decomposition.changeBasis_identity]
    unfold symDerivative scalarDirection
    simp only [hscale,if_true]
    fin_cases m <;>
      simp [factor,Brent.Decomposition.rescale,Brent.Decomposition.map,marked,
        flat_unflat,Brent.Jets.scalarJet,Brent.Jets.constant,DualNumber.snd_mul,
        TrivSqZeroExt.fst_mul] <;>
      split_ifs <;> try omega <;> ring
  · have hz (s : Fin 48) (m : Fin 2) : scalarDirection j s m=0 := by
      simp [scalarDirection,hscale]
    simp only [hz,zero_scalarJet]
    have hr (d : Brent.Decomposition (DualNumber Rat) (Fin 4) (Fin 48)) :
        d.rescale (fun _ => 1) (fun _ => 1)=d := by
      apply Brent.Decomposition.eq_of_components <;> funext s a <;>
        simp [Brent.Decomposition.rescale]
    rw [hr]
    have ht := Brent.Decomposition.tangent_changeBasis marked
      (direction j 0) (direction j 1) (direction j 2)
    have he := congrArg (fun d => factor d s m i) ht
    have hh (d : Brent.Decomposition (DualNumber Rat) (Fin 4) (Fin 48)) :
        factor d.tangentPart s m i=(factor d s m i).snd := by
      fin_cases m <;> rfl
    rw [hh] at he
    rw [he]
    let g : Fin 3 := Fin.ofNat 3 ((symIndex j-96)/16)
    let x : Fin 4 := Fin.ofNat 4 ((symIndex j-96)/4)
    let y : Fin 4 := Fin.ofNat 4 (symIndex j-96)
    have hdir (h : Fin 3) : direction j h=Brent.Decomposition.vertexUnit g h x y := by
      simp [direction,hscale,g,x,y]
    simp only [hdir]
    have hg : (symIndex j-96)/16<3 := by
      have h : symIndex j<144 := by
        unfold symIndex; split_ifs <;> omega
      omega
    have hx0 := Brent.Decomposition.vertexVariation_unit marked g x y s Brent.Mode.u
      (unflat i).1 (unflat i).2
    have hx1 := Brent.Decomposition.vertexVariation_unit marked g x y s Brent.Mode.v
      (unflat i).1 (unflat i).2
    have hx2 := Brent.Decomposition.vertexVariation_unit marked g x y s Brent.Mode.w
      (unflat i).1 (unflat i).2
    fin_cases m
    · change _ = _
      rw [show factor (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)) s 0 i =
          (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)).coordinates
            (s,Brent.Mode.u,unflat i) from rfl,hx0]
      simp [Brent.Decomposition.vertexUnitCoefficient,marked,symDerivative,hscale,g,x,y,
        unflat,factorAt,flatIndex,Fin.ofNat,Nat.mod_eq_of_lt hg]
      split_ifs <;> simp_all <;> try omega
    · rw [show factor (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)) s 1 i =
          (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)).coordinates
            (s,Brent.Mode.v,unflat i) from rfl,hx1]
      simp [Brent.Decomposition.vertexUnitCoefficient,marked,symDerivative,hscale,g,x,y,
        unflat,factorAt,flatIndex,Fin.ofNat,Nat.mod_eq_of_lt hg]
      split_ifs <;> simp_all <;> try omega
    · rw [show factor (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)) s 2 i =
          (marked.vertexVariation (Brent.Decomposition.vertexUnit g 0 x y)
          (Brent.Decomposition.vertexUnit g 1 x y) (Brent.Decomposition.vertexUnit g 2 x y)).coordinates
            (s,Brent.Mode.w,unflat i) from rfl,hx2]
      simp [Brent.Decomposition.vertexUnitCoefficient,marked,symDerivative,hscale,g,x,y,
        unflat,factorAt,flatIndex,Fin.ofNat,Nat.mod_eq_of_lt hg]
      split_ifs <;> simp_all <;> try omega

end Brent.Paper2.Archive.AmbientChart.FormalSource
