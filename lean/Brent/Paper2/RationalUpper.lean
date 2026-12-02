import Brent.Paper2.Rank.DPS
import Brent.EmbeddingDimension
import Brent.Census.Minors

/-! Unit minor in the actual Jacobian of the integral representative and
the characteristic-zero upper bound. A modular nonzero determinant is
only used to prove nonvanishing, never to prove a polynomial zero. -/
namespace Brent.Paper2
open scoped BigOperators

abbrev V48 := Variable Vertex Term48
abbrev E48 := EquationIndex Vertex

def JInt : Matrix E48 V48 Int :=
  fun e x => dps48Int.jacobianColumn x e.1 e.2.1 e.2.2

theorem exists_integral_minor :
    ∃ (eqn : Fin 2153 → E48) (col : Fin 2153 → V48),
      Function.Injective eqn ∧ Function.Injective col ∧
      ¬ (3 : Int) ∣ (JInt.submatrix eqn col).det := by
  classical
  let M : Matrix E48 V48 (ZMod 3) := JInt.map (Int.cast : Int → ZMod 3)
  have hr : 2153 ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have he : M.col = (fun x : V48 => fun e : E48 =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by
      funext x e
      exact (jacobianColumn_cast dps48Int x e).symm
    rw [he,dps48_scaled_jacobian_rank_mod3]
  obtain ⟨eqn,col,hdet⟩ := Census.Minors.exists_minor_ne_zero M hr
  have heqn : Function.Injective eqn := by
    intro i j hij
    by_contra hne
    apply hdet
    apply Matrix.det_zero_of_row_eq hne
    funext a
    simp [Matrix.submatrix_apply,hij]
  have hcol : Function.Injective col := by
    intro i j hij
    by_contra hne
    apply hdet
    apply Matrix.det_zero_of_column_eq hne
    intro a
    simp [Matrix.submatrix_apply,hij]
  refine ⟨eqn,col,heqn,hcol,?_⟩
  intro hd
  apply hdet
  change ((JInt.submatrix eqn col).map (Int.cast : Int → ZMod 3)).det = 0
  rw [← Int.cast_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hd

theorem scaled_jacobian_rank_rat_ge :
    2153 ≤ (JInt.map (Int.cast : Int → Rat)).rank := by
  obtain ⟨eqn,col,_,_,h⟩ := exists_integral_minor
  by_contra hbad
  have hz := Census.Minors.det_submatrix_eq_zero
    (JInt.map (Int.cast : Int → Rat)) eqn col (by omega)
  change ((JInt.submatrix eqn col).map (Int.cast : Int → Rat)).det = 0 at hz
  rw [← Int.cast_det] at hz
  have hint : (JInt.submatrix eqn col).det = 0 := by exact_mod_cast hz
  apply h
  rw [hint]
  exact dvd_zero (3 : Int)

def jacScale (x : V48) : Rat :=
  match x.2.1 with | .u => 16 | .v => 16 | .w => 1

theorem scaled_column_eq (x : V48) :
    (JInt.map (Int.cast : Int → Rat)).col x =
      jacScale x • (fun e : E48 => (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2) := by
  funext e
  obtain ⟨s,m,a⟩ := x
  cases m <;> simp [JInt,jacScale,Decomposition.jacobianColumn_eq,dps48,
    Matrix.col,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,apply_ite] <;> ring

theorem dps48_jacobian_rank_rat_ge :
    2153 ≤ Module.finrank Rat (Submodule.span Rat (Set.range
      (fun x : V48 => fun e : E48 => (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2))) := by
  have hle : Submodule.span Rat (Set.range (JInt.map (Int.cast : Int → Rat)).col) ≤
      Submodule.span Rat (Set.range (fun x : V48 => fun e : E48 =>
        (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    rw [scaled_column_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
  exact (by rw [← Matrix.rank_eq_finrank_span_cols]; exact scaled_jacobian_rank_rat_ge :
      2153 ≤ Module.finrank Rat (Submodule.span Rat
        (Set.range (JInt.map (Int.cast : Int → Rat)).col))).trans (Submodule.finrank_mono hle)

theorem dps48_localDimension_le_151 :
    ringKrullDim DPS48LocalRing ≤ 151 := by
  have h := pointLocalDimension_le (dps48 Rat) dps48_rat_solves
  rw [variable_count_48] at h
  exact h.trans (WithBot.coe_le_coe.mpr (ENat.coe_le_coe.mpr
    (by have := dps48_jacobian_rank_rat_ge; omega)))

end Brent.Paper2
