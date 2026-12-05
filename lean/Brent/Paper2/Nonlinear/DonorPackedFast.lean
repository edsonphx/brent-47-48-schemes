import Brent.Paper2.Nonlinear.DonorPackedFlat

/-! Exact mantissa shortcuts for a power-of-two radix. Packed values
may use a different offset from the original representation, but
their unpacked integer is identical. In particular, a zero never
needs to retain a large exponent offset. -/
namespace Brent.Paper2.Nonlinear.DonorPackedFast
open DonorPackedTree (Tree Packed unpack)
open DonorPackedSoundness (coordinates)
set_option Elab.async false

def zero : Packed := ⟨0,0⟩

def normalize (p : Packed) : Packed :=
  if p.value=0 then zero else p

theorem unpack_normalize (B : ℤ) (p : Packed) :
    unpack B (normalize p) = unpack B p := by
  unfold normalize
  split
  · rename_i h
    simp [unpack,zero,h]
  · rfl

def neg (p : Packed) : Packed := ⟨-p.value,p.offset⟩

theorem unpack_neg (B : ℤ) (p : Packed) :
    unpack B (neg p) = -unpack B p := by
  simp [unpack,neg]

def add (bits : Nat) (a b : Packed) : Packed :=
  if a.value=0 then normalize b
  else if b.value=0 then normalize a
  else normalize (DonorPackedTree.packedAddBits bits a b)

def sub (bits : Nat) (a b : Packed) : Packed :=
  if a.value=0 then normalize (neg b)
  else if b.value=0 then normalize a
  else normalize (DonorPackedTree.packedSubBits bits a b)

def mul (a b : Packed) : Packed :=
  if a.value=0 ∨ b.value=0 then zero
  else if a.value=1 then ⟨b.value,a.offset+b.offset⟩
  else if b.value=1 then ⟨a.value,a.offset+b.offset⟩
  else if a.value = -1 then ⟨-b.value,a.offset+b.offset⟩
  else if b.value = -1 then ⟨-a.value,a.offset+b.offset⟩
  else DonorPackedTree.packedMul a b

theorem unpack_add (bits : Nat) (a b : Packed) :
    unpack ((2:ℤ)^bits) (add bits a b) =
      unpack ((2:ℤ)^bits) a + unpack ((2:ℤ)^bits) b := by
  unfold add
  split
  · rename_i h
    rw [unpack_normalize]
    simp [unpack,h]
  · split
    · rename_i h
      rw [unpack_normalize]
      simp [unpack,h]
    · rw [unpack_normalize,DonorPackedTree.packedAddBits_eq,
        DonorPackedTree.unpack_add]

theorem unpack_sub (bits : Nat) (a b : Packed) :
    unpack ((2:ℤ)^bits) (sub bits a b) =
      unpack ((2:ℤ)^bits) a - unpack ((2:ℤ)^bits) b := by
  unfold sub
  split
  · rename_i h
    rw [unpack_normalize,unpack_neg]
    simp [unpack,h]
  · split
    · rename_i h
      rw [unpack_normalize]
      simp [unpack,h]
    · rw [unpack_normalize,DonorPackedTree.packedSubBits_eq,
        DonorPackedTree.unpack_sub]

theorem unpack_mul (B : ℤ) (a b : Packed) :
    unpack B (mul a b) = unpack B a * unpack B b := by
  unfold mul
  split
  · rename_i h
    rcases h with h | h <;> simp [unpack,zero,h]
  · split
    · rename_i h
      simp [unpack,h,pow_add] <;> ring
    · split
      · rename_i h
        simp [unpack,h,pow_add] <;> ring
      · split
        · rename_i h
          simp [unpack,h,pow_add] <;> ring
        · split
          · rename_i h
            simp [unpack,h,pow_add] <;> ring
          · exact DonorPackedTree.unpack_mul B a b

def packing (bits : Nat) : DonorPackedFlat.Algebra Packed :=
  ⟨fun p => normalize (DonorPackedTree.packLeafBits bits p),
    add bits,sub bits,mul⟩

theorem fold_unpack (bits : Nat) (t : Tree) :
    unpack ((2:ℤ)^bits) (DonorPackedFlat.fold (packing bits) t) =
      DonorPackedTree.evaluate (coordinates ((2:ℤ)^bits)) t := by
  induction t with
  | leaf p =>
    change unpack ((2:ℤ)^bits) (normalize (DonorPackedTree.packLeafBits bits p)) = _
    rw [unpack_normalize,DonorPackedTree.packLeafBits_eq]
    exact DonorPackedTree.unpack_leaf _ p
  | add a b ha hb =>
    change unpack ((2:ℤ)^bits) (add bits
      (DonorPackedFlat.fold (packing bits) a) (DonorPackedFlat.fold (packing bits) b)) = _
    rw [unpack_add,ha,hb] <;> rfl
  | sub a b ha hb =>
    change unpack ((2:ℤ)^bits) (sub bits
      (DonorPackedFlat.fold (packing bits) a) (DonorPackedFlat.fold (packing bits) b)) = _
    rw [unpack_sub,ha,hb] <;> rfl
  | mul a b ha hb =>
    change unpack ((2:ℤ)^bits) (mul
      (DonorPackedFlat.fold (packing bits) a) (DonorPackedFlat.fold (packing bits) b)) = _
    rw [unpack_mul,ha,hb] <;> rfl

end Brent.Paper2.Nonlinear.DonorPackedFast
