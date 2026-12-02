import Brent.Paper2.Residual.UnitMinor
import Mathlib.Data.Rat.Lemmas

/-! Denominator-safe reduction of a rational matrix. A common
integer denominator is constructed inside Lean. No map ℚ → 𝔽_p
is postulated, and no rank claim is obtained from a modular zero. -/
namespace Brent.Paper2.Residual.RationalReduction
open scoped BigOperators
variable {p : Nat} [Fact (Nat.Prime p)] {n : Nat}

def red (q : Rat) : ZMod p := (q.num : ZMod p)/(q.den : ZMod p)
def good (q : Rat) : Prop := (q.den : ZMod p)≠0

def denominator (M : Matrix (Fin n) (Fin n) Rat) : Nat :=
  ∏ i : Fin n, ∏ j : Fin n, (M i j).den

theorem den_dvd (M : Matrix (Fin n) (Fin n) Rat) (i j : Fin n) :
    (M i j).den ∣ denominator M := by
  apply dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (M i k).den)
    (Finset.mem_univ j))
  exact Finset.dvd_prod_of_mem (fun k : Fin n => ∏ l : Fin n, (M k l).den)
    (Finset.mem_univ i)

theorem denominator_good (M : Matrix (Fin n) (Fin n) Rat)
    (h : ∀ i j, good (p:=p) (M i j)) :
    (denominator M : ZMod p)≠0 := by
  simp only [denominator,Nat.cast_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => h i j

def cleared (M : Matrix (Fin n) (Fin n) Rat) : Matrix (Fin n) (Fin n) Int :=
  fun i j => (M i j).num * (denominator M / (M i j).den : Nat)

theorem quotient_product (M : Matrix (Fin n) (Fin n) Rat) (i j : Fin n) :
    denominator M / (M i j).den * (M i j).den=denominator M :=
  Nat.div_mul_cancel (den_dvd M i j)

theorem cleared_rat (M : Matrix (Fin n) (Fin n) Rat) :
    (cleared M).map (Int.castRingHom Rat)=(denominator M : Rat) • M := by
  ext i j
  have hd : ((M i j).den : Rat)≠0 := by exact_mod_cast (M i j).den_ne_zero
  have hp := congrArg (fun x : Nat => (x : Rat)) (quotient_product M i j)
  simp only [Nat.cast_mul] at hp
  have hq := Rat.num_div_den (M i j)
  change ((M i j).num : Rat)/((M i j).den : Rat)=M i j at hq
  change (((M i j).num * ((denominator M / (M i j).den : Nat) : Int) : Int) : Rat) =
    (denominator M : Rat) * M i j
  simp only [Int.cast_mul, Int.cast_natCast]
  have hq' : M i j * ((M i j).den : Rat) = ((M i j).num : Rat) :=
    (eq_div_iff hd).mp hq.symm
  apply mul_right_cancel₀ hd
  calc
    _ = ((M i j).num : Rat)*(denominator M : Rat) := by rw [mul_assoc,hp]
    _ = (denominator M : Rat)*(M i j*((M i j).den : Rat)) := by rw [hq']; ring
    _ = _ := by ring

theorem cleared_mod (M : Matrix (Fin n) (Fin n) Rat)
    (h : ∀ i j, good (p:=p) (M i j)) :
    (cleared M).map (Int.castRingHom (ZMod p))=
      (denominator M : ZMod p) • M.map (red (p:=p)) := by
  ext i j
  have hp := congrArg (fun x : Nat => (x : ZMod p)) (quotient_product M i j)
  simp only [Nat.cast_mul] at hp
  change (((M i j).num * ((denominator M / (M i j).den : Nat) : Int) : Int) : ZMod p) =
    (denominator M : ZMod p) * ((M i j).num / ((M i j).den : ZMod p))
  simp only [Int.cast_mul, Int.cast_natCast]
  have hd : ((M i j).den : ZMod p) ≠ 0 := h i j
  apply mul_right_cancel₀ hd
  calc
    _ = ((M i j).num : ZMod p) * (denominator M : ZMod p) := by rw [mul_assoc,hp]
    _ = _ := by field_simp [hd] <;> ring

theorem det_nonzero (M : Matrix (Fin n) (Fin n) Rat)
    (h : ∀ i j, good (p:=p) (M i j))
    (hm : (M.map (red (p:=p))).det≠0) : M.det≠0 := by
  apply UnitMinor.marked_det_ne_zero M (RingHom.id Rat) (denominator M : Rat)
    (cleared M)
  · simpa using cleared_rat M
  · apply ModularMinor.det_int_ne_zero_of_modular (p:=p)
    rw [cleared_mod M h,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (denominator_good M h)) hm

theorem det_nonzero_of_binding (M : Matrix (Fin n) (Fin n) Rat)
    (N : Matrix (Fin n) (Fin n) (ZMod p))
    (h : ∀ i j, good (p:=p) (M i j) ∧ red (p:=p) (M i j)=N i j)
    (hn : N.det≠0) : M.det≠0 := by
  apply det_nonzero M (fun i j => (h i j).1)
  rw [show M.map (red (p:=p))=N from Matrix.ext (fun i j => (h i j).2)]
  exact hn

end Brent.Paper2.Residual.RationalReduction
