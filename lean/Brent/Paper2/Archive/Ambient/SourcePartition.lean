import Brent.Paper2.Archive.Ambient.NormalJets
import Brent.Paper2.Ambient.NormalJacobian

/-! Partition of the ordered source, and the normal-coordinate
restriction on all 2304 factors. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential TransportCheck
open scoped BigOperators
open Brent.Paper2.Ambient.NormalSlice

noncomputable def q : S →+* MvPowerSeries Source Rat := restrict

def labels : Fin 32 ⊕ Fin 16 → Fin 48 := Sum.elim exteriorLabels coreLabels
theorem labels_bijective : Function.Bijective labels := by decide
def labelsEquiv : Fin 32 ⊕ Fin 16 ≃ Fin 48 := Equiv.ofBijective labels labels_bijective

theorem partition_sum {R : Type*} [AddCommMonoid R] (f : Fin 48 → R) :
    (∑ s : Fin 48,f s)=(∑ s : Fin 32,f (exteriorLabels s))+
      ∑ s : Fin 16,f (coreLabels s) := by
  classical
  calc
    _ = ∑ s : Fin 32 ⊕ Fin 16, f (labelsEquiv s) :=
      (Fintype.sum_equiv labelsEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by rw [Fintype.sum_sum_type]; rfl

theorem q_normal (i : Normal) : q (X (Sum.inr i))=0 := by
  change killCompl (sourceEmbedding (σ:=Source) (ν:=Normal)) (X (Sum.inr i))=0
  apply killCompl_X_eq_zero
  rintro ⟨j,h⟩
  cases h

theorem q_extended (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    q (extended s m i)=q (source s m i) := by
  simp [extended,map_sum,q_normal]

theorem source_core (s : Fin 16) (m : Fin 3) (i : Fin 16) :
    source (coreLabels s) m i=mappedCore v core s m i := by
  simp [source,coreAt_label]

theorem source_outer (s : Fin 32) (m : Fin 3) (i : Fin 16) :
    source (exteriorLabels s) m i=o s m i := by
  simp [source,(exteriorAt_label s).1,(exteriorAt_label s).2]

noncomputable def F (i : Large) : S :=
  (∑ s : Fin 48, extended s 0 i.1*extended s 1 i.2.1*extended s 2 i.2.2)-
    evaluation (SparseRat.denote (tensorEntry i.1 i.2.1 i.2.2))

noncomputable def f0 (i : Large) : S := ambientError evaluation v o core i
noncomputable def c0 (e : Equation) : S := coreError core target e

theorem restrict_F (i : Large) : q (F i)=q (f0 i) := by
  unfold F f0 ambientError
  rw [partition_sum]
  simp only [map_sub,map_add,map_sum,map_mul,q_extended,source_core,source_outer]

theorem restricted_pivot (e : Equation) :
    q (F (pivotTensor e))=q (c0 e) := by
  rw [restrict_F]
  exact congrArg q (pivot_error evaluation v o core target pivots_exact offshell e)

theorem restricted_full (i : Large) :
    q (F i)=∑ e : Equation,q (embedTensor v i e)*q (c0 e) := by
  rw [restrict_F]
  have hh := congrArg q (offshell i)
  simpa [f0,c0,Matrix.mulVec,dotProduct] using hh

theorem restricted_ideal_eq :
    (Closure.equationsIdeal F).map q=Closure.equationsIdeal (q ∘ c0) := by
  rw [Ambient.SliceIdeal.map_equations]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change q (F i)∈_
    rw [restricted_full]
    exact Ideal.sum_mem _ fun e _ =>
      Ideal.mul_mem_left _ _ (Closure.mem_equationsIdeal (q ∘ c0) e)
  · apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change q (c0 e)∈_
    rw [← restricted_pivot]
    exact Closure.mem_equationsIdeal (q ∘ F) _

end Brent.Paper2.Archive.AmbientChart.FormalSource
