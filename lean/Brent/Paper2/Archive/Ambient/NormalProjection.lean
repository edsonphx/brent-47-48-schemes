import Brent.Paper2.Archive.Ambient.SourcePartition

/-! A moving projection away from the embedded core residual space.
It is defined from the actual embedding, rather than a frozen
projection at the marked point. Its selected rows are the 1805
normal equations. -/
namespace Brent.Paper2.Archive.AmbientChart.FormalSource
open MvPowerSeries Differential TransportCheck SeriesJets
open scoped BigOperators

def decodeLarge (k : Fin 4096) : Large :=
  (tensorIndex k 0,tensorIndex k 1,tensorIndex k 2)

def encodeLarge (i : Large) : Fin 4096 :=
  ⟨256*i.1.val+16*i.2.1.val+i.2.2.val,by
    have ha := i.1.isLt; have hb := i.2.1.isLt; have hc := i.2.2.isLt
    omega⟩
theorem large_decode_encode : ∀ i : Large, decodeLarge (encodeLarge i)=i := by decide
theorem large_encode_decode : ∀ k : Fin 4096, encodeLarge (decodeLarge k)=k := by decide

noncomputable def selectedEquation (j : Normal) : Large := decodeLarge (normalCols j)

noncomputable def projection (j : Normal) : S :=
  F (selectedEquation j)-∑ e : Equation,
    embedTensor v (selectedEquation j) e * F (pivotTensor e)

theorem projection_restrict (j : Normal) : q (projection j)=0 := by
  unfold projection
  simp only [map_sub,map_sum,map_mul,restricted_pivot,restricted_full,sub_self]

theorem projection_mem (j : Normal) : projection j∈Closure.equationsIdeal F := by
  apply Ideal.sub_mem _ (Closure.mem_equationsIdeal F _)
  exact Ideal.sum_mem _ fun e _ =>
    Ideal.mul_mem_left _ _ (Closure.mem_equationsIdeal F _)

/-- Projection of a rank-one residual tensor, as three separate
one-mode contractions. This is the algebraic reason that the
packed projected Jacobian calculation is the correct one. -/
theorem project_rank_one {R : Type*} [CommRing R]
    (w : Fin 3 → Fin 16 → Fin 8 → R) (a : Fin 3 → Fin 16 → R) (i : Large) :
    (∑ e : Equation,embedTensor w i e*
      (a 0 (pivots 0 e.1)*a 1 (pivots 1 e.2.1)*a 2 (pivots 2 e.2.2)))=
    (∑ j : Fin 8,w 0 i.1 j*a 0 (pivots 0 j))*
      (∑ j : Fin 8,w 1 i.2.1 j*a 1 (pivots 1 j))*
      (∑ j : Fin 8,w 2 i.2.2 j*a 2 (pivots 2 j)) := by
  simp only [Fintype.sum_prod_type,embedTensor,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Brent.Paper2.Archive.AmbientChart.FormalSource
