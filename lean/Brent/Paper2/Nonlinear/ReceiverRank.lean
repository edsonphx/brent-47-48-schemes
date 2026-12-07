import Brent.Paper2.Nonlinear.ActualBoundaryCorrection
import Brent.Census.Minors

/-! Rank-four receiver condition on the entire root-free compatible
image. This is a structural support statement: no specialization
to one point, no cubic equation, and no denominator nonvanishing
hypothesis is needed. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K]

def receiverFlatten (s : Source K) (v : Input K) : Matrix (Fin 8) (Fin 64) K :=
  fun h i => aggregate s v 0 h (Fin.ofNat 8 (i.val/8)) (Fin.ofNat 8 i.val)

def lowerEmbedding : Matrix (Fin 8) (Fin 4) K :=
  fun i j => if i.val=4+j.val then 1 else 0

def receiverRows (s : Source K) (v : Input K) : Matrix (Fin 4) (Fin 64) K :=
  fun h i => receiving s v h (Fin.ofNat 8 (i.val/8)) (Fin.ofNat 8 i.val)

theorem receiver_factor (s : Source K) (v : Input K) :
    receiverFlatten s v=lowerEmbedding*receiverRows s v := by
  ext h i
  fin_cases h <;>
    simp [receiverFlatten,aggregate,lowerEmbedding,receiverRows,
      Matrix.mul_apply,Fin.sum_univ_four,Fin.ofNat]

theorem receiver_rank_le (s : Source K) (v : Input K) :
    (receiverFlatten s v).rank≤4 := by
  rw [receiver_factor]
  calc
    _ ≤ (lowerEmbedding (K:=K)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ 4 := by simpa using Matrix.rank_le_card_width (lowerEmbedding (K:=K))

theorem receiver_five_minor (s : Source K) (v : Input K)
    (i : Fin 5 → Fin 8) (j : Fin 5 → Fin 64) :
    ((receiverFlatten s v).submatrix i j).det=0 :=
  Census.Minors.det_submatrix_eq_zero _ i j (by
    have h := receiver_rank_le s v
    omega)

end Brent.Paper2.Nonlinear.Receiving
