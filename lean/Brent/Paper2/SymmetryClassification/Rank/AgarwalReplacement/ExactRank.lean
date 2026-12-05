import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacChecks
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.KerChecks
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Products

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open Brent.PackedRank Brent.Paper2.Orbit

theorem jac_rank_mod3 :
    ((integralJac point).map (Int.castRingHom (ZMod 3))).rank = 2153 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h := rank_of_sparse_trace point
    (rank_of_checks (p:=3) (by decide) equationNumber jacOriginal JacCert.trace
      JacCert.steps JacCert.pivot_checks JacCert.cover_checks
      (order_of_checks _ JacCert.order_checks))
  have he : ((integralJac point).map (Int.castRingHom (ZMod 3))).col =
      (fun x : V48 => fun e : E48 =>
        (point.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2) := by
    funext x e
    exact (jacobianColumn_cast point x e).symm
  rw [he]
  exact h

theorem ker_rank_mod3 :
    ((kernelMatrix point dir tail).map (Int.castRingHom (ZMod 3))).rank = 151 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h := rank_of_checks (p:=3) (by decide) (variableNumber 48)
    kerOriginal KerCert.trace KerCert.steps KerCert.pivot_checks KerCert.cover_checks
    (order_of_checks _ KerCert.order_checks)
  have he : (fun i : Fin 151 => SparseRow.decode (K:=ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (kerOriginal i)) =
      fun i x => (kernelRow point dir tail i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,kerOriginal,kernelOriginal_entry]
  rw [he] at h
  exact h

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
