import Brent.Paper2.CoreData.AnchoredTangentChecks
import Brent.Census.Minors

/-! Exact characteristic-zero fixed-target tangent dimension four.
The upper bound on rank is obtained by exact integral relations,
and the lower bound by a checked modular minor. -/
namespace Brent.Paper2.ActualCore.AnchoredTangent

def JQ := J.map (Int.castRingHom Rat)
def TQ := T.map (Int.castRingHom Rat)

def P : Matrix (Fin 4) (Fin 352) Rat :=
  fun i j => if j=pivot i then 1/4 else 0

theorem left_inverse : P*TQ=1 := by
  ext i j
  simp [P,Matrix.mul_apply,TQ,Matrix.map_apply,Finset.sum_ite_eq',pivot_entries,
    Matrix.one_apply]
  split_ifs <;> norm_num

theorem T_rank : TQ.rank=4 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width TQ
  · have h := Matrix.rank_mul_le_right P TQ
    rw [left_inverse,Matrix.rank_one,Fintype.card_fin] at h
    exact h

theorem JQ_rank_ge : 348≤JQ.rank := by
  obtain ⟨f,g,hdet⟩ := Census.Minors.exists_minor_ne_zero
    (J.map (Int.castRingHom (ZMod 3))) (n:=348) (by rw [rank_mod3])
  have hz : ((J.submatrix f g).map (Int.castRingHom (ZMod 3))).det≠0 := hdet
  have hr := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hz)
  by_contra hn
  exact hr (Census.Minors.det_submatrix_eq_zero JQ f g (by omega))

theorem JQ_TQ_zero : JQ*TQ=0 := by
  simpa only [JQ,TQ,Matrix.map_mul,Matrix.map_zero] using
    congrArg (fun M : Matrix (Fin 512) (Fin 4) Int => M.map (Int.castRingHom Rat))
      product_zero

theorem rank_rat : JQ.rank=348 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero JQ_TQ_zero
  rw [T_rank,Fintype.card_fin] at h
  have hl := JQ_rank_ge
  omega

theorem nullity_rat : Module.finrank Rat (LinearMap.ker JQ.mulVecLin)=4 := by
  have h := JQ.mulVecLin.finrank_range_add_finrank_ker
  change JQ.rank + _ = _ at h
  rw [rank_rat,Module.finrank_fin_fun] at h
  omega

end Brent.Paper2.ActualCore.AnchoredTangent
