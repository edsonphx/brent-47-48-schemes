import Brent.Paper2.Archive.Ambient.SourceRank
import Brent.Paper2.Archive.Ambient.ProjectedRank
import Brent.Paper2.Residual.ModularMinor
import Brent.Census.Minors

/-! The independent modular witnesses apply to the rational
matrices themselves: every marked coefficient here is integral.
No undefined homomorphism from Q to F3 is used. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open scoped BigOperators

theorem rank_rat_ge_of_rank3 {m n r : Nat}
    (A : Matrix (Fin m) (Fin n) Int)
    (h : r≤(A.map (Int.castRingHom (ZMod 3))).rank) :
    r≤(A.map (Int.castRingHom Rat)).rank := by
  obtain ⟨i,j,hij⟩ := Census.Minors.exists_minor_ne_zero
    (A.map (Int.castRingHom (ZMod 3))) (n:=r) h
  have hi : ((A.submatrix i j).map (Int.castRingHom (ZMod 3))).det≠0 := hij
  have hr := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hi)
  by_contra hn
  exact hr (Census.Minors.det_submatrix_eq_zero
    (A.map (Int.castRingHom Rat)) i j (by omega))

def sourceZ : Matrix (Fin 499) (Fin 2304) Int := fun i j => (sourceEntry i j).num
def sourceQ : Matrix (Fin 499) (Fin 2304) Rat := sourceEntry

theorem sourceQ_eq : sourceZ.map (Int.castRingHom Rat)=sourceQ := by
  ext i j
  exact Rat.coe_int_num_of_den_eq_one (source_integral i j)

theorem source_rank : sourceQ.rank=499 := by
  have h : (sourceZ.map (Int.castRingHom (ZMod 3))).rank=499 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact source_mod3
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height sourceQ
  · rw [← sourceQ_eq]
    exact rank_rat_ge_of_rank3 sourceZ (by rw [h])

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem variation_integral : ∀ j : Fin 2304, ∀ m : Fin 3, ∀ i : Fin 16,
    (factorVariation j m i).den=1 ∧ (projectedFactor j m i).den=1 := by decide +kernel

def normalZ : Matrix (Fin 2304) (Fin 4096) Int := normalInt
def normalQ : Matrix (Fin 2304) (Fin 4096) Rat := normalEntry

theorem normalQ_eq : normalZ.map (Int.castRingHom Rat)=normalQ := by
  ext j k
  simp only [normalZ,normalQ,normalInt,normalEntry,Matrix.map_apply,red,Int.coe_castRingHom,
    Int.cast_sub,Int.cast_mul]
  simp only [Rat.coe_int_num_of_den_eq_one (variation_integral j _ _).1,
    Rat.coe_int_num_of_den_eq_one (variation_integral j _ _).2]

theorem normal_row_entry (i : Fin 2304) (k : Fin 4096) :
    Brent.SparseRow.coefficient k.val (normalRow i)=normalInt i k := by
  rw [normalRow,Brent.SparseRow.coefficient_ofIndexed]
  simp [normalInt,Fin.val_inj]

theorem normal_rank_ge : 1805≤normalQ.rank := by
  have h : (normalZ.map (Int.castRingHom (ZMod 3))).rank=1805 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have he : (fun i : Fin 2304 => Brent.SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 4096 => k.val) (normalRow i)) =
        (normalZ.map (Int.castRingHom (ZMod 3))).row := by
      funext i k
      rw [Brent.SparseRow.decode,normal_row_entry]
      rfl
    rw [← he]
    exact normal_mod3
  rw [← normalQ_eq]
  exact rank_rat_ge_of_rank3 normalZ (by rw [h])

end Brent.Paper2.Archive.AmbientChart.Differential
