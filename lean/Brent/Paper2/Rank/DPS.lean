import Brent.Paper2.Rank.DPSLower
import Brent.Paper2.Geometry.ActualJacobianRank.KernelInverse
import Brent.Paper2.Geometry.ActualJacobianRank.IntegralKernel

/-! Exact DPS48 modular Jacobian rank: inverse lower bound and 151
independent original integral kernel directions for the upper bound. -/
namespace Brent.Paper2

theorem dps48_scaled_jacobian_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun x : Variable Vertex Term48 => fun e : EquationIndex Vertex =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2))) =
      2153 := by
  classical
  let A := JInt.map (Int.castRingHom (ZMod 3))
  let B := ActualJacobianKernel.KInt.transpose.map (Int.castRingHom (ZMod 3))
  have hB : B.rank = 151 := by
    change (ActualJacobianKernel.KInt.transpose.map (Int.castRingHom (ZMod 3))).rank = 151
    rw [← Matrix.transpose_map, Matrix.rank_transpose, ActualJacobianKernel.rank_mod3]
  have hAB : A * B = 0 := by
    have h := congrArg (fun M : Matrix E48 (Fin 151) Int =>
      M.map (Int.castRingHom (ZMod 3))) ActualJacobianKernel.kernel_product
    simpa only [Matrix.map_mul, Matrix.map_zero] using h
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    change A.mulVec (B.mulVec v) = 0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hle : B.rank ≤ Module.finrank (ZMod 3) (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hsub
  have hd : A.rank + Module.finrank (ZMod 3) (LinearMap.ker A.mulVecLin) = 2304 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa only [Matrix.rank,Module.finrank_pi,variable_count_48] using h
  have hspan : A.rank = Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun x : Variable Vertex Term48 => fun e : EquationIndex Vertex =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2))) := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have he : A.col = (fun x : V48 => fun e : E48 =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by
      funext x e
      exact (jacobianColumn_cast dps48Int x e).symm
    rw [he]
  rw [hB] at hle
  rw [hspan] at hd
  have hl := dps48_scaled_jacobian_rank_mod3_lower
  omega

theorem dps48_scaled_tangent_dimension_mod3 :
    Module.finrank (ZMod 3) (LinearMap.ker
      (differential (dps48Int.map (Int.castRingHom (ZMod 3))))) = 151 :=
  nullity_of_rank _ dps48_scaled_jacobian_rank_mod3


end Brent.Paper2
