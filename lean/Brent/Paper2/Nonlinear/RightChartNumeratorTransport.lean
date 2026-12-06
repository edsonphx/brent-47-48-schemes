import Brent.Paper2.Nonlinear.ActualDonorCancellation
import Brent.Paper2.Nonlinear.OddBoundaryLeadingCross

/-! Exact transport of the actual numerator coefficients to the
right chart, keeping the original c,d coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving.RightChartNumeratorTransport
open PhysicalSource ActualNumerators
open ActualDonorCancellation (mix_swap)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def swapSlots (A : Fin 3 → M8 (K:=K)) : Fin 3 → M8 (K:=K) :=
  ![A 0,A 2,A 1]

def swapCoeff (a : CubicReduction.Coeff K) : CubicReduction.Coeff K :=
  ⟨a.d,a.c,a.dd,a.cd,a.cc,a.ddd,a.cdd,a.ccd,a.ccc⟩

theorem swap_eval (a : CubicReduction.Coeff K) (c d : K) :
    CubicReduction.eval (swapCoeff a) c d=CubicReduction.eval a d c := by
  simp [swapCoeff,CubicReduction.eval] <;> ring

theorem triple_swap (A B C : Fin 3 → M8 (K:=K)) (i j : Fin 8) :
    tripleCoeff (swapSlots A) (swapSlots B) (swapSlots C) i j=
      swapCoeff (tripleCoeff A B C i j) := by
  simp [tripleCoeff,swapSlots,swapCoeff] <;> ring

theorem comm_swap (A B C : Fin 3 → M8 (K:=K)) (i j : Fin 8) :
    commCoeff (swapSlots A) (swapSlots B) (swapSlots C) i j=
      swapCoeff (commCoeff A B C i j) := by
  unfold commCoeff
  rw [triple_swap,triple_swap]
  rfl

theorem odd_swap (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m) (h : Fin 2) :
    swapSlots (oddAffine s v m l h)=oddAffine s v l m h := by
  have h1 := mix_swap s l m hne
  have h2 := mix_swap s m l hne.symm
  funext k
  fin_cases k <;> simp [swapSlots,oddAffine,h1,← h2]

theorem even_swap (b : GraphBase K) (x : K) (r : Bool) :
    swapSlots (evenAffine b x r)=evenAffine b x (!r) := by
  cases r <;> rfl

theorem inverse_swap (b : GraphBase K) (x : K) (r : Bool) :
    swapSlots (inverseAffine b x r)=inverseAffine b x (!r) := by
  cases r <;> rfl

def rightCross (s : Source K) (v : Input K) (l m : K) (h : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  commCoeff (evenAffine s.base l false) (inverseAffine s.base m true)
    (oddAffine s v l m h) i j

def rightOdd (s : Source K) (v : Input K) (l m : K)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  commCoeff (oddAffine s v l m 0) (inverseAffine s.base m true)
    (oddAffine s v l m 1) i j

theorem rightCross_swap (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m) (h : Fin 2) (i j : Fin 8) :
    rightCross s v l m h i j=swapCoeff (crossCoeff s v m l h i j) := by
  unfold crossCoeff rightCross
  rw [← comm_swap,even_swap,inverse_swap,odd_swap s v l m hne]

theorem rightOdd_swap (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m) (i j : Fin 8) :
    rightOdd s v l m i j=swapCoeff (oddOddCoeff s v m l i j) := by
  unfold oddOddCoeff rightOdd
  rw [← comm_swap,inverse_swap,odd_swap s v l m hne,odd_swap s v l m hne]

theorem rightOdd_ccc (s : Source K) (v : Input K) (l m : K)
    (i j : Fin 8) : (rightOdd s v l m i j).ccc=0 := by
  simp [rightOdd,commCoeff,ActualCubic.difference,tripleCoeff,inverseAffine]

theorem leftOdd_ddd (s : Source K) (v : Input K) (l m : K)
    (i j : Fin 8) : (oddOddCoeff s v l m i j).ddd=0 := by
  simp [oddOddCoeff,commCoeff,ActualCubic.difference,tripleCoeff,inverseAffine]

theorem rightCross_pure (s : Source K) (v : Input K) (l m : K)
    (h : Fin 2) (i j : Fin 8) :
    (rightCross s v l m h i j).ccc=0 ∧
    (rightCross s v l m h i j).ddd=0 := by
  constructor <;>
    simp [rightCross,commCoeff,ActualCubic.difference,tripleCoeff,
      evenAffine,inverseAffine]

end Brent.Paper2.Nonlinear.Receiving.RightChartNumeratorTransport
