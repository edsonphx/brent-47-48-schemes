import Brent.Paper2.Early.Catalogue18.PackedTable

namespace Brent.Paper2.Early.Catalogue18.Boreas

abbrev ZM := Matrix (Fin 4) (Fin 4) Int

def castM (A : ZM) : M := fun i j => (A i j : ℚ)

def packedZ (rows : Array Nat) (s : Fin 48) (m : Fin 3) : ZM :=
  fun i j =>
    if m = 2 then packedEntry rows (48 * s.val + 32 + 4 * j.val + i.val)
    else packedEntry rows (48 * s.val + 16 * m.val + 4 * i.val + j.val)

theorem cast_packedZ (rows : Array Nat) (s : Fin 48) (m : Fin 3) :
    castM (packedZ rows s m) = packedCycRaw rows s m := by
  ext i j
  simp only [castM, packedZ, packedCycRaw]
  split_ifs <;> rfl

theorem restore (G A B H : ZM) (k : Int) (l : ℚ)
    (hl : l = (k : ℚ) / 4) (i j : Fin 4)
    (h : k * (G * A) i j = 4 * (B * H) i j) :
    (l • (castM G * castM A)) i j = (castM B * castM H) i j := by
  have hc := congrArg (fun z : Int => (z : ℚ)) h
  push_cast at hc
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, castM] at *
  push_cast at hc
  rw [hl]
  linarith only [hc]

theorem restoreScale (a b c : Int) (h : a * b * c = 16) :
    ((a : ℚ) / 4) * ((b : ℚ) / 4) * ((c : ℚ) / 4) = 4 / 16 := by
  have hc := congrArg (fun z : Int => (z : ℚ)) h
  push_cast at hc
  linear_combination hc / 64

end Brent.Paper2.Early.Catalogue18.Boreas
