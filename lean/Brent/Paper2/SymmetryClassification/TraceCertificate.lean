import Brent.Paper2.SymmetryClassification.TraceInvariant
import Brent.Paper2.Early.Catalogue18.AtlasIntegerGauge

/-! Exact denominator-cleared trace certificate. Packed integer loops
are checked against the actual stored raw factors. Each normalized pair
trace is the raw integer pair trace divided by the square of the scale. -/
namespace Brent.Paper2.SymmetryClassification
open Brent.Paper2.Early.Catalogue18 Brent.Paper2.Early.Invariants
open scoped BigOperators

abbrev ZMat := Matrix (Fin 4) (Fin 4) Int

def rawInt (table : Array Int) (s : Fin 48) (m : Fin 3) : ZMat :=
  fun i j => if m = 2 then table.getD (48*s.val+32+4*j.val+i.val) 0
    else table.getD (48*s.val+16*m.val+4*i.val+j.val) 0

theorem cycRaw_cast (table : Array Int) (s : Fin 48) (m : Fin 3) :
    cycRaw table s m = (rawInt table s m).map (Int.castRingHom Rat) := by
  ext i j
  unfold cycRaw rawInt
  split_ifs <;> rfl

theorem loop_cast (table : Array Int) (s : Fin 48) (m : Fin 3) :
    loop (cycRaw table) s m =
      (loop (rawInt table) s m).map (Int.castRingHom Rat) := by
  simp only [loop,cycRaw_cast,Matrix.map_mul]

theorem pairTrace_cast (table : Array Int) (s t : Fin 48) (m : Fin 3) :
    pairTrace (cycRaw table) s t m = (pairTrace (rawInt table) s t m : Rat) := by
  unfold pairTrace
  rw [loop_cast,loop_cast,← Matrix.map_mul]
  simp [Matrix.trace,Matrix.map_apply]

theorem loop_ratCyc (A : CyclicTable) (c : Rat) (s : Fin 48) (m : Fin 3) :
    loop (ratCyc A c) s m = c⁻¹ • loop A s m := by
  fin_cases m <;>
    simp [loop,ratCyc,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

theorem normalized_pairTrace (table : Array Int) (c : Rat)
    (s t : Fin 48) (m : Fin 3) :
    pairTrace (ratCyc (cycRaw table) c) s t m =
      (pairTrace (rawInt table) s t m : Rat) / c^2 := by
  unfold pairTrace
  rw [loop_ratCyc,loop_ratCyc]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul]
  change (c⁻¹*c⁻¹) * pairTrace (cycRaw table) s t m = _
  rw [pairTrace_cast]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp [hc] <;> ring

theorem normalized_absTrace (table : Array Int) (c : Int)
    (s t : Fin 48) (m : Fin 3) :
    |pairTrace (ratCyc (cycRaw table) (c : Rat)) s t m| =
      (|pairTrace (rawInt table) s t m| : Rat) / (c : Rat)^2 := by
  rw [normalized_pairTrace,abs_div,abs_of_nonneg (sq_nonneg (c : Rat))]
  norm_cast

theorem hasB_of_integer (table : Array Int) (c bound : Int) (hc : 0 < c)
    (hle : ∀ s t m, s ≠ t → |pairTrace (rawInt table) s t m| ≤ bound)
    (hex : ∃ s t m, s ≠ t ∧ |pairTrace (rawInt table) s t m| = bound) :
    HasB (ratCyc (cycRaw table) (c : Rat)) ((bound : Rat)/(c : Rat)^2) := by
  constructor
  · obtain ⟨s,t,m,hst,he⟩ := hex
    refine ⟨s,t,m,hst,?_⟩
    rw [normalized_absTrace table c hc s t m,he]
  · intro z hz
    obtain ⟨s,t,m,hst,rfl⟩ := hz
    rw [normalized_absTrace table c hc s t m]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast hle s t m hst

/-- Signed 32-bit entries: a 16-bit representation is insufficient
for the largest loop coefficient of the replacement table. -/
def packed32 (rows : Array Nat) (s : Fin 48) (k : Nat) : Int :=
  Int.ofNat ((rows.getD s.val 0 >>> (32*k)) % 4294967296)-2147483648

def unpack32 (rows : Array Nat) : Array Int :=
  Array.ofFn (fun k : Fin 2304 =>
    packed32 rows ⟨k.val/48,by omega⟩ (k.val%48))

theorem unpack32_getD (rows : Array Nat) (k : Nat) (hk : k < 2304) :
    (unpack32 rows).getD k 0 =
      packed32 rows ⟨k/48,by omega⟩ (k%48) := by
  simp [unpack32,Array.getElem?_ofFn,hk]

def loopWitness (rows : Array Nat) (s : Fin 48) (m : Fin 3) : ZMat :=
  fun i j => packed32 rows s (16*m.val+4*i.val+j.val)

def rawPacked (rows : Array Nat) (s : Fin 48) (m : Fin 3) : ZMat :=
  fun i j => if m = 2 then packed32 rows s (32+4*j.val+i.val)
    else packed32 rows s (16*m.val+4*i.val+j.val)

theorem rawInt_unpack32 (rows : Array Nat) :
    rawInt (unpack32 rows) = rawPacked rows := by
  funext s m
  ext i j
  have hs := s.isLt
  have hm := m.isLt
  have hi := i.isLt
  have hj := j.isLt
  unfold rawInt rawPacked
  split_ifs <;> rw [unpack32_getD _ _ (by omega)] <;>
    congr 2 <;> omega

/-- Reuse checked integer loops, instead of recomputing them in
each of the distinct-pair comparisons. -/
theorem hasB_of_packed (rows loops : Array Nat) (c bound : Int) (hc : 0 < c)
    (hloop : ∀ s m i j, loopWitness loops s m i j = loop (rawPacked rows) s m i j)
    (hle : ∀ s t m, s ≠ t →
      |Matrix.trace (loopWitness loops s m * loopWitness loops t m)| ≤ bound)
    (hex : ∃ s t m, s ≠ t ∧
      |Matrix.trace (loopWitness loops s m * loopWitness loops t m)| = bound) :
    HasB (ratCyc (cycRaw (unpack32 rows)) (c : Rat)) ((bound : Rat)/(c : Rat)^2) := by
  have h (s : Fin 48) (m : Fin 3) :
      loopWitness loops s m = loop (rawPacked rows) s m := by
    ext i j
    exact hloop s m i j
  apply hasB_of_integer _ c bound hc
  · intro s t m hst
    unfold pairTrace
    rw [rawInt_unpack32,← h,← h]
    exact hle s t m hst
  · obtain ⟨s,t,m,hst,he⟩ := hex
    refine ⟨s,t,m,hst,?_⟩
    unfold pairTrace
    rw [rawInt_unpack32,← h,← h]
    exact he

end Brent.Paper2.SymmetryClassification
