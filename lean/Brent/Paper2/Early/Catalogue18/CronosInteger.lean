import Brent.Paper2.Early.Catalogue18.PackedTable

/-! Generic denominator clearing for generated CRONOS integer certificates.
All witness and arithmetic facts are hypotheses or kernel-checked lemmas. -/
namespace Brent.Paper2.Early.Catalogue18.CronosInteger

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

theorem cast_mul_entry (A B : ZM) (i j : Fin 4) :
    ((A * B) i j : ℚ) = (castM A * castM B) i j := by
  simp only [Matrix.mul_apply, castM] <;> push_cast <;> rfl

theorem restore (G A B H : ZM) (d k : Int) (l : ℚ)
    (hd : (d : ℚ) ≠ 0) (hl : l = (k : ℚ) / (d : ℚ)) (i j : Fin 4)
    (h : k * (G * A) i j = d * (B * H) i j) :
    (l • (castM G * castM A)) i j = (castM B * castM H) i j := by
  have hc := congrArg (fun z : Int => (z : ℚ)) h
  simp only [Int.cast_mul, cast_mul_entry] at hc
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hl, div_mul_eq_mul_div]
  exact (div_eq_iff hd).2 (hc.trans (mul_comm _ _))

end Brent.Paper2.Early.Catalogue18.CronosInteger
