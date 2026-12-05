import Brent.Paper2.Geometry.ActualJacobianRank.IntegralKernel
import Brent.Paper2.Geometry.ActualJacobianRank.KernelInverse
import Brent.Paper2.RationalUpper
import Brent.Paper2.Residual.ModularMinor

/-! Rank equality on the original DPS48 catalogue, independent of the
dimension lower bound and nonlinear source. The upper rank certificate
is a family of 151 exact integral kernel directions. Modular arithmetic
is used only to certify their linear independence. -/
namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

theorem rank_rat : (KInt.map (Int.castRingHom Rat)).rank=151 := by
  let N := KInt.map (Int.castRingHom (ZMod 3))
  have hN : N.rank=151 := rank_mod3
  obtain ⟨f,g,hdet⟩ := Census.Minors.exists_minor_ne_zero N
    (n:=151) (by rw [hN])
  have hz : ((KInt.submatrix f g).map (Int.castRingHom (ZMod 3))).det≠0 := hdet
  have hrat := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hz)
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (KInt.map (Int.castRingHom Rat))
  · by_contra hn
    exact hrat (Census.Minors.det_submatrix_eq_zero _ f g (by omega))

theorem rational_product :
    JInt.map (Int.castRingHom Rat)*(KInt.transpose.map (Int.castRingHom Rat))=0 := by
  have h := congrArg (fun M : Matrix E48 (Fin 151) Int =>
    M.map (Int.castRingHom Rat)) kernel_product
  simpa only [Matrix.map_mul,Matrix.map_zero] using h

theorem scaled_rank_le : (JInt.map (Int.castRingHom Rat)).rank≤2153 := by
  classical
  let A := JInt.map (Int.castRingHom Rat)
  let B := KInt.transpose.map (Int.castRingHom Rat)
  have hB : B.rank=151 := by
    change (KInt.transpose.map (Int.castRingHom Rat)).rank=151
    rw [← Matrix.transpose_map,Matrix.rank_transpose,rank_rat]
  have hAB : A*B=0 := rational_product
  -- The image of the 151 independent integral directions lies in
  -- the actual rational Jacobian kernel. Use rank-nullity directly.
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    change A.mulVec (B.mulVec v)=0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hle : B.rank ≤ Module.finrank Rat (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hsub
  have hdim : A.rank+Module.finrank Rat (LinearMap.ker A.mulVecLin)=2304 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hc : Fintype.card V48=2304 := by decide +kernel
    simpa only [Matrix.rank,Module.finrank_pi,hc] using h
  rw [hB] at hle
  change A.rank≤2153
  omega

theorem scaled_rank_eq : (JInt.map (Int.castRingHom Rat)).rank=2153 :=
  le_antisymm scaled_rank_le scaled_jacobian_rank_rat_ge

end Brent.Paper2.ActualJacobianKernel

namespace Brent.Paper2

theorem jacScale_ne_zero (x : V48) : jacScale x≠0 := by
  obtain ⟨s,m,a⟩ := x
  cases m <;> norm_num [jacScale]

theorem dps48_jacobian_rank_rat :
    Module.finrank Rat (Submodule.span Rat (Set.range
      (fun x : V48 => fun e : E48 =>
        (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2)))=2153 := by
  apply le_antisymm _ dps48_jacobian_rank_rat_ge
  have hle : Submodule.span Rat (Set.range actualJacobian.col)≤
      Submodule.span Rat (Set.range (JInt.map (Int.castRingHom Rat)).col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let S := Submodule.span Rat (Set.range (JInt.map (Int.castRingHom Rat)).col)
    have hx : (JInt.map (Int.castRingHom Rat)).col x∈S :=
      Submodule.subset_span ⟨x,rfl⟩
    rw [scaled_column_eq] at hx
    have hy := S.smul_mem (jacScale x)⁻¹ hx
    simpa [actualJacobian,Matrix.col,smul_smul,inv_mul_cancel₀ (jacScale_ne_zero x)]
      using hy
  have h := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_cols,ActualJacobianKernel.scaled_rank_eq] at h
  exact h

theorem dps48_actual_jacobian_rank : actualJacobian.rank=2153 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  exact dps48_jacobian_rank_rat

theorem dps48_tangent_dimension_rat :
    Module.finrank Rat (LinearMap.ker (differential (dps48 Rat)))=151 :=
  nullity_of_rank _ dps48_jacobian_rank_rat

end Brent.Paper2
