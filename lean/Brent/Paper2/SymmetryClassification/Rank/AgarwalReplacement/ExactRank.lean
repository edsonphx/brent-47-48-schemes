import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacChecks
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerChecks
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Products

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open Brent.PackedRank Brent.Paper2.Orbit

theorem ker_rank_mod3 :
    ((kernelMatrix point dir tail).map (Int.castRingHom (ZMod 3))).rank = 151 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height
      ((kernelMatrix point dir tail).map (Int.castRingHom (ZMod 3)))
  · rw [Matrix.rank_eq_finrank_span_row]
    have h := RightInverse.rank_lower (p:=3) (by decide) (variableNumber 48)
      kerOriginal KerCert.witness KerCert.checked
    have he : (fun i : Fin 151 => SparseRow.decode (K:=ZMod 3)
        (fun x : V48 => (variableNumber 48 x).val) (kerOriginal i)) =
        fun i x => (kernelRow point dir tail i x : ZMod 3) := by
      funext i x
      rw [SparseRow.decode,kerOriginal,kernelOriginal_entry]
    rw [he] at h
    exact h

theorem jac_rank_mod3 :
    ((integralJac point).map (Int.castRingHom (ZMod 3))).rank = 2153 := by
  let A := (integralJac point).map (Int.castRingHom (ZMod 3))
  let B := (kernelMatrix point dir tail).transpose.map (Int.castRingHom (ZMod 3))
  have hA : 2153 ≤ A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h := rank_ge_of_sparse_trace point
      (RightInverse.rank_lower (p:=3) (by decide) equationNumber
        jacOriginal JacCert.witness JacCert.checked)
    have he : A.col =
        (fun x : V48 => fun e : E48 =>
          (point.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by
      funext x e
      exact (jacobianColumn_cast point x e).symm
    rw [he]
    exact h
  have hB : B.rank = 151 := by
    change ((kernelMatrix point dir tail).transpose.map (Int.castRingHom (ZMod 3))).rank = 151
    rw [← Matrix.transpose_map,Matrix.rank_transpose,ker_rank_mod3]
  have hAB : A*B=0 := by
    have h := congrArg (fun M : Matrix E48 (Fin 151) Int =>
      M.map (Int.castRingHom (ZMod 3))) exact_kernel
    simpa only [Matrix.map_mul,Matrix.map_zero] using h
  have hsum := Matrix.rank_add_rank_le_card_of_mul_eq_zero hAB
  rw [hB,variable_count_48] at hsum
  change A.rank = 2153
  omega

theorem jac_rank_rat :
    ((integralJac point).map (Int.castRingHom Rat)).rank = 2153 :=
  integral_jacobian_rank_rat point dir tail jac_rank_mod3 ker_rank_mod3 exact_kernel

theorem actual_rank_rat :
    Module.finrank Rat (Submodule.span Rat (Set.range (fun x : V48 => fun e : E48 =>
      (normalPoint Rat point 1024).jacobianColumn x e.1 e.2.1 e.2.2))) = 2153 := by
  rw [normalized_jacobian_rank point (1024 : Rat) (by norm_num)]
  exact jac_rank_rat

theorem actual_rank_mod3 :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun x : V48 => fun e : E48 =>
        (normalPoint (ZMod 3) point 1024).jacobianColumn x e.1 e.2.1 e.2.2))) = 2153 := by
  rw [normalized_jacobian_rank point (1024 : ZMod 3) (by decide)]
  exact jac_rank_mod3

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
