import Brent.Paper2.Archive.Ambient.CoordinateInverse
import Brent.Paper2.Archive.Ambient.FormalElimination
import Brent.Paper2.Archive.Ambient.ScaledSymmetryIdeal

/-! The completed-coordinate residual ideal at the actual sparse mark.
The inverse formal chart, symmetry ideal invariance, and exact
normal elimination compose into a ring equivalence with the
six-base anchored core equations and the free symmetry variables.

This is a statement about the explicitly centered power-series
presentation. Identifying it with the completion of the catalogue
local ring is a separate comparison. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential TransportCheck SparseRat
open scoped AmbientChart BigOperators

theorem mm_index (i : Large) :
    Brent.matrixMultiplicationEntry Rat (unflat i.1) (unflat i.2.1)
      (unflat i.2.2) =
      if i.1.val%4=i.2.1.val/4 ∧ i.1.val/4=i.2.2.val/4 ∧
        i.2.1.val%4=i.2.2.val%4 then 1 else 0 := by
  obtain ⟨a,b,c⟩ := i
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp [Brent.matrixMultiplicationEntry,unflat,Fin.ofNat,Fin.ext_iff,
    Nat.mod_eq_of_lt (show a.val/4<4 by omega),
    Nat.mod_eq_of_lt (show b.val/4<4 by omega),
    Nat.mod_eq_of_lt (show c.val/4<4 by omega)]

theorem target_eval (i : Large) :
    evaluation (denote (tensorEntry i.1 i.2.1 i.2.2))=
      C (4*Brent.matrixMultiplicationEntry Rat (unflat i.1) (unflat i.2.1)
        (unflat i.2.2)) := by
  rw [mm_index]
  unfold tensorEntry
  split_ifs <;> simp [denote_nat,evaluation]

theorem target_constant (i : Large) :
    evaluation (denote (tensorEntry i.1 i.2.1 i.2.2))=
      C 4*Brent.matrixMultiplicationEntry S (unflat i.1) (unflat i.2.1)
        (unflat i.2.2) := by
  rw [target_eval,map_mul]
  unfold Brent.matrixMultiplicationEntry
  split_ifs <;> simp

noncomputable def errorLarge (d : Brent.Decomposition S (Fin 4) (Fin 48))
    (i : Large) : S :=
  (∑ s : Fin 48,factor d s 0 i.1*factor d s 1 i.2.1*factor d s 2 i.2.2)-
    evaluation (denote (tensorEntry i.1 i.2.1 i.2.2))

theorem errorLarge_eq (d : Brent.Decomposition S (Fin 4) (Fin 48)) (i : Large) :
    errorLarge d i=ScaledSymmetry.error (C 4) d
      (unflat i.1,unflat i.2.1,unflat i.2.2) := by
  rw [errorLarge,target_constant]
  rfl

theorem error_range (d : Brent.Decomposition S (Fin 4) (Fin 48)) :
    Set.range (errorLarge d)=Set.range (ScaledSymmetry.error (C 4) d) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(unflat i.1,unflat i.2.1,unflat i.2.2),(errorLarge_eq d i).symm⟩
  · rintro ⟨⟨a,b,c⟩,rfl⟩
    refine ⟨(flatIndex a,flatIndex b,flatIndex c),?_⟩
    simp [errorLarge_eq,unflat_flat]

theorem F_eq : F=errorLarge unacted := by
  funext i
  simp [F,errorLarge,factor_unacted]

theorem acted_ideal :
    Closure.equationsIdeal (errorLarge acted)=Closure.equationsIdeal F := by
  rw [F_eq,Closure.equationsIdeal,Closure.equationsIdeal,error_range,error_range]
  have h : (C (1/4 : Rat) : S)*C 4=1 := by
    rw [← map_mul]
    norm_num
  exact ScaledSymmetry.ideal_eq (C 4) (C (1/4)) h unacted
    (vertexUnit 0) (vertexUnit 1) (vertexUnit 2)
    (fun s => scalarUnit s 0) (fun s => scalarUnit s 1)

noncomputable def rawFactor (s : Fin 48) (m : Fin 3) (i : Fin 16) : AmbientSeries :=
  C (sparseMark s m i)+X (slot s m i)

noncomputable def rawError (i : Large) : AmbientSeries :=
  (∑ s : Fin 48,rawFactor s 0 i.1*rawFactor s 1 i.2.1*rawFactor s 2 i.2.2)-
    C (4*Brent.matrixMultiplicationEntry Rat (unflat i.1) (unflat i.2.1)
      (unflat i.2.2))

theorem substitution_factor (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    substitution (rawFactor s m i)=factor acted s m i := by
  rw [rawFactor,map_add,substitution_C,substitution_X,coordinates,
    slot_term,slot_mode,slot_entry]
  ring

theorem substitution_error (i : Large) :
    substitution (rawError i)=errorLarge acted i := by
  simp [rawError,errorLarge,map_sum,map_mul,substitution_factor,substitution_C,target_eval]

theorem substitution_ideal :
    (Closure.equationsIdeal rawError).map substitution=Closure.equationsIdeal F := by
  rw [Ambient.SliceIdeal.map_equations]
  have h : substitution ∘ rawError=errorLarge acted := funext substitution_error
  rw [h,acted_ideal]

/-- Exact normal elimination in the original sparse-centered
2304-variable formal residual presentation. -/
noncomputable def ambientFormalEquiv :
    (AmbientSeries ⧸ Closure.equationsIdeal rawError) ≃+*
      (MvPowerSeries Source Rat ⧸ Closure.equationsIdeal (q ∘ c0)) := by
  let e : (AmbientSeries ⧸ Closure.equationsIdeal rawError) ≃+*
      (S ⧸ Closure.equationsIdeal F) :=
    Ideal.quotientEquiv _ _ coordinateEquiv substitution_ideal.symm
  exact e.trans eliminated

end Brent.Paper2.Archive.AmbientChart.FormalSource
