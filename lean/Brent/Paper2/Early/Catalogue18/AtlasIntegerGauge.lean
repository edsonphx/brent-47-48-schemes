import Brent.Paper2.Early.Catalogue18.PackedTable

/-!
# ATLAS: denominator-cleared gauge verification

The packed tables already have exact bindings to their authoritative flat
integer arrays. Here we compute their cyclic matrices directly over Int.
The forward vertex matrices have integral entries, and four times each
scale is integral. The soundness lemma transports a checked integer
identity to the original rational gauge equality, without evaluating any
rational matrix product in the certificate.
-/
namespace Brent.Paper2.Early.Catalogue18

open scoped BigOperators

abbrev AtlasIM := Matrix (Fin 4) (Fin 4) Int

/-- Same layout as `packedCycRaw`, including the mode-two transpose. -/
def atlasPackedCycInt (rows : Array Nat) (s : Fin 48) (m : Fin 3) : AtlasIM :=
  fun i j =>
    if m = 2 then packedEntry rows (48 * s.val + 32 + 4 * j.val + i.val)
    else packedEntry rows (48 * s.val + 16 * m.val + 4 * i.val + j.val)

/-- Exact connection between the integer lookup and the existing rational lookup. -/
theorem atlasPackedCycRaw_eq_cast (rows : Array Nat) (s : Fin 48) (m : Fin 3)
    (i j : Fin 4) :
    packedCycRaw rows s m i j = (atlasPackedCycInt rows s m i j : ℚ) := by
  unfold packedCycRaw atlasPackedCycInt
  split_ifs <;> rfl

/-- Casting a dot product is a symbolic operation, independent of the data. -/
theorem atlasCastMulEntry (X Y : AtlasIM) (x y : M)
    (hx : ∀ i j, x i j = (X i j : ℚ))
    (hy : ∀ i j, y i j = (Y i j : ℚ)) (i j : Fin 4) :
    ((X * Y) i j : ℚ) = (x * y) i j := by
  simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hx, hy]

/-- Soundness of the integer certificate, with no assumptions about the
actual table contents beyond the explicit bindings. The integer scale
numerator is mu = 4 * l. The final cancellation is over ℚ, where 4 is nonzero. -/
theorem atlasPackedGaugeSound
    (src dst : Array Nat) (s t : Fin 48) (m r : Fin 3)
    (G : Fin 3 → M) (Z : Fin 3 → AtlasIM) (l : ℚ) (mu : Int)
    (hG : ∀ k i j, G k i j = (Z k i j : ℚ))
    (hl : l = (mu : ℚ) / 4) (i j : Fin 4)
    (hc : mu * (Z m * atlasPackedCycInt src s (m + r)) i j =
      4 * (atlasPackedCycInt dst t m * Z (m + 1)) i j) :
    (l • (G m * packedCycRaw src s (m + r))) i j =
      (packedCycRaw dst t m * G (m + 1)) i j := by
  have hleft := atlasCastMulEntry (Z m) (atlasPackedCycInt src s (m + r))
    (G m) (packedCycRaw src s (m + r)) (hG m)
    (atlasPackedCycRaw_eq_cast src s (m + r)) i j
  have hright := atlasCastMulEntry (atlasPackedCycInt dst t m) (Z (m + 1))
    (packedCycRaw dst t m) (G (m + 1))
    (atlasPackedCycRaw_eq_cast dst t m) (hG (m + 1)) i j
  have hfour : ((4 : Int) : ℚ) = 4 := by norm_num
  have hq := congrArg (fun z : Int => (z : ℚ)) hc
  simp only [Int.cast_mul, hfour, hleft, hright] at hq
  change l * (G m * packedCycRaw src s (m + r)) i j =
    (packedCycRaw dst t m * G (m + 1)) i j
  rw [hl]
  calc
    (mu : ℚ) / 4 * (G m * packedCycRaw src s (m + r)) i j =
        ((mu : ℚ) * (G m * packedCycRaw src s (m + r)) i j) / 4 := by ring
    _ = (4 * (packedCycRaw dst t m * G (m + 1)) i j) / 4 := by rw [hq]
    _ = (packedCycRaw dst t m * G (m + 1)) i j := by ring

end Brent.Paper2.Early.Catalogue18
