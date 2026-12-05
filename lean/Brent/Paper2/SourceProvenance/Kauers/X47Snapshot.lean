import Brent.Paper2.SourceProvenance.Kauers.CatalogueSnapshot
import Brent.Paper2.SourceProvenance.Kauers.X47SnapshotData

/-! Actual original term order for every expression in the received x47
snapshot. Each permutation is an equivalence by construction (47 swaps),
so the generic coverage proof never enumerates 99,101 injectivity checks.
The external exact replay binds these definitions to the source bytes. -/
namespace Brent.Paper2.CatalogueExtension
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue Brent.Paper2.SourceProvenance.Kauers

def x47SnapshotDigit (i : Fin 99101) (s : Term47) : Term47 :=
  let block := x47SnapshotBlocks.getD (i.val / 1024) #[]
  let c := block.getD (47 * (i.val % 1024) + s.val) 'A'
  let n := if c.toNat < 91 then c.toNat - 65 else c.toNat - 97 + 26
  ⟨n % 47, Nat.mod_lt _ (by decide)⟩

/-- Strict source decoder. Missing blocks, missing characters and
characters outside A-Z,a-u are rejected rather than normalized. -/
def x47SnapshotDigit? (i : Fin 99101) (s : Term47) : Option Term47 := do
  let block ← x47SnapshotBlocks[i.val / 1024]?
  let c ← block[47 * (i.val % 1024) + s.val]?
  if h : 65 ≤ c.toNat ∧ c.toNat < 91 then
    some ⟨c.toNat - 65, by omega⟩
  else if h : 97 ≤ c.toNat ∧ c.toNat < 118 then
    some ⟨c.toNat - 97 + 26, by omega⟩
  else none

/-- A successful strict access recovers exactly the original digit. -/
theorem x47SnapshotDigit?_sound (i : Fin 99101) (s d : Term47)
    (h : x47SnapshotDigit? i s = some d) : d = x47SnapshotDigit i s := by
  unfold x47SnapshotDigit? at h
  cases hb : x47SnapshotBlocks[i.val / 1024]? with
  | none => simp [hb] at h
  | some block =>
    cases hc : block[47 * (i.val % 1024) + s.val]? with
    | none => simp [hb,hc] at h
    | some c =>
      have hblock : x47SnapshotBlocks.getD (i.val / 1024) #[] = block := by
        simp [Array.getD_eq_getD_getElem?,hb]
      have hchar : block.getD (47 * (i.val % 1024) + s.val) 'A' = c := by
        simp [Array.getD_eq_getD_getElem?,hc]
      unfold x47SnapshotDigit
      simp only [hblock,hchar]
      by_cases hu : 65 ≤ c.toNat ∧ c.toNat < 91
      · have hn : c.toNat - 65 < 47 := by omega
        have he : (⟨c.toNat - 65, hn⟩ : Term47) = d := by
          simpa [hb,hc,hu] using h
        apply Fin.ext
        rw [← he]
        simp [if_pos hu.2, Nat.mod_eq_of_lt hn]
      · by_cases hl : 97 ≤ c.toNat ∧ c.toNat < 118
        · have hn : c.toNat - 97 + 26 < 47 := by omega
          have he : (⟨c.toNat - 97 + 26, hn⟩ : Term47) = d := by
            simpa [hb,hc,hu,hl] using h
          have hupper : ¬ c.toNat < 91 := by omega
          apply Fin.ext
          rw [← he]
          simp [if_neg hupper, Nat.mod_eq_of_lt hn]
        · simp [hb,hc,hu,hl] at h

/-- The upstream swap encoding uses only positions at or after the
current term. A valid alphabet character alone is not sufficient. -/
def x47SnapshotSwapValid (i : Fin 99101) (s : Term47) : Bool :=
  match x47SnapshotDigit? i s with
  | none => false
  | some d => decide (s.val ≤ d.val)

/-- Validate the exact 97-block layout at the requested record and all
47 forward swap indices. This is a per-record check; it never walks the
other 99,100 catalogue entries. -/
def x47SnapshotRecordValid (i : Fin 99101) : Bool :=
  let b := i.val / 1024
  let expected := if b = 96 then 797 * 47 else 1024 * 47
  (decide (x47SnapshotBlocks.size = 97) &&
    (match x47SnapshotBlocks[b]? with
    | none => false
    | some block => decide (block.size = expected))) &&
    (Array.ofFn (x47SnapshotSwapValid i)).all id

theorem x47SnapshotRecordValid_swap (i : Fin 99101)
    (h : x47SnapshotRecordValid i = true) (s : Term47) :
    ∃ d : Term47, x47SnapshotDigit? i s = some d ∧ s.val ≤ d.val := by
  have ha : (Array.ofFn (x47SnapshotSwapValid i)).all id = true :=
    (Bool.and_eq_true_iff.mp h).2
  let a := Array.ofFn (x47SnapshotSwapValid i)
  have hi : s.val < a.size := by simpa only [a,Array.size_ofFn] using s.isLt
  have hs : x47SnapshotSwapValid i s = true := by
    have he := Array.all_eq_true.mp ha s.val hi
    simpa only [a,Array.getElem_ofFn,id_eq] using he
  cases he : x47SnapshotDigit? i s with
  | none => simp [x47SnapshotSwapValid,he] at hs
  | some d =>
    refine ⟨d,rfl,?_⟩
    simpa [x47SnapshotSwapValid,he] using hs

theorem x47SnapshotRecordValid_sound (i : Fin 99101)
    (h : x47SnapshotRecordValid i = true) (s : Term47) :
    x47SnapshotDigit? i s = some (x47SnapshotDigit i s) := by
  obtain ⟨d,hd,_⟩ := x47SnapshotRecordValid_swap i h s
  rw [hd,x47SnapshotDigit?_sound i s d hd]

theorem x47SnapshotRecordValid_order (i : Fin 99101)
    (h : x47SnapshotRecordValid i = true) (s : Term47) :
    s.val ≤ (x47SnapshotDigit i s).val := by
  obtain ⟨d,hd,hs⟩ := x47SnapshotRecordValid_swap i h s
  rw [← x47SnapshotDigit?_sound i s d hd]
  exact hs

def x47SnapshotPermutation (i : Fin 99101) : Equiv.Perm Term47 :=
  decodeSwaps (x47SnapshotDigit i)

/-- Fail-closed entry point for archive consumers. Keep the historical
total permutation definition unchanged for existing mathematical proofs. -/
def x47SnapshotPermutation? (i : Fin 99101) : Option (Equiv.Perm Term47) :=
  if x47SnapshotRecordValid i then some (x47SnapshotPermutation i) else none

theorem x47SnapshotPermutation?_sound (i : Fin 99101) (p : Equiv.Perm Term47)
    (h : x47SnapshotPermutation? i = some p) :
    p = x47SnapshotPermutation i ∧
      ∀ s : Term47, x47SnapshotDigit? i s = some (x47SnapshotDigit i s) := by
  by_cases hv : x47SnapshotRecordValid i = true
  · have he : x47SnapshotPermutation i = p := by
      simpa [x47SnapshotPermutation?,hv] using h
    exact ⟨he.symm, x47SnapshotRecordValid_sound i hv⟩
  · simp [x47SnapshotPermutation?,hv] at h

noncomputable def x47SnapshotTable : Fin 99101 → BinaryTable :=
  x47Ordered x47SnapshotPermutation

noncomputable def x47SnapshotCoverage :
    X47Coverage x47SnapshotTable x47Canonical :=
  x47OrderedCoverage x47SnapshotPermutation

/-- Public source-reading interface: a malformed source record yields
none, never a synthetic permutation or a defaulted table. The historical
total definitions remain mathematical specifications for existing proofs. -/
noncomputable def x47SnapshotTable? (i : Fin 99101) : Option BinaryTable :=
  if x47SnapshotRecordValid i then some (x47SnapshotTable i) else none

theorem x47SnapshotTable?_sound (i : Fin 99101) (t : BinaryTable)
    (h : x47SnapshotTable? i = some t) :
    t = x47SnapshotTable i ∧
      ∀ s : Term47, x47SnapshotDigit? i s = some (x47SnapshotDigit i s) ∧
        s.val ≤ (x47SnapshotDigit i s).val := by
  by_cases hv : x47SnapshotRecordValid i = true
  · have he : x47SnapshotTable i = t := by
      simpa [x47SnapshotTable?,hv] using h
    exact ⟨he.symm,fun s => ⟨x47SnapshotRecordValid_sound i hv s,
      x47SnapshotRecordValid_order i hv s⟩⟩
  · simp [x47SnapshotTable?,hv] at h

theorem x47SnapshotTable?_none_iff (i : Fin 99101) :
    x47SnapshotTable? i = none ↔ x47SnapshotRecordValid i = false := by
  cases h : x47SnapshotRecordValid i <;> simp [x47SnapshotTable?,h]

theorem x47_snapshot_extension (i : Fin 99101) :
    ∃ p : BinaryPoint, (p = .at47 ∨ p = .km47) ∧
      ActualEquivalence (x47SnapshotTable i) (binary p) :=
  x47_extension x47SnapshotCoverage x47_canonical_classes i

/-- Classification of a strictly validated original-order record. -/
theorem x47_snapshot_checked_extension (i : Fin 99101) (p : Equiv.Perm Term47)
    (h : x47SnapshotPermutation? i = some p) :
    ∃ q : BinaryPoint, (q = .at47 ∨ q = .km47) ∧
      ActualEquivalence
        ((termPermutation (ZMod 2) Vertex Term47 p).pullPoint (x47Normalized i))
        (binary q) := by
  rw [(x47SnapshotPermutation?_sound i p h).1]
  exact x47_snapshot_extension i

theorem x47_snapshot_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (i : Fin 99101) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (x47SnapshotTable i).map f :=
  file_no_lift x47SnapshotCoverage rho f hunit i

theorem original47_no_lift {R K : Type*} [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a) (i : Directory47Index) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = (original47SourceTable i).map f :=
  file_no_lift original47SourceCoverage rho f hunit i

/-- Transport the integral geometry to each concrete ordered snapshot. -/
theorem x47_snapshot_integral_geometry (i : Fin 99101) :
    (2 : IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) = 0 ∧
    ringKrullDim (IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) = 139 ∧
    IsRegularLocalRing (IntegerLocal (x47SnapshotTable i)
      (file_solves x47SnapshotCoverage i)) :=
  file_integral_geometry x47SnapshotCoverage i

/-- The publication classification for a successfully decoded original
record, with the full original-order table rather than just a permutation. -/
theorem x47_snapshot_checked_table_extension (i : Fin 99101) (t : BinaryTable)
    (h : x47SnapshotTable? i = some t) :
    ∃ q : BinaryPoint, (q = .at47 ∨ q = .km47) ∧
      ActualEquivalence t (binary q) := by
  rw [(x47SnapshotTable?_sound i t h).1]
  exact x47_snapshot_extension i

/-- The strict source API also exposes the no-lift consequence. -/
theorem x47_snapshot_checked_table_no_lift {R K : Type*}
    [CommRing R] [CharZero R] [Field K]
    (rho : R →+* K) (f : ZMod 2 →+* K)
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)
    (i : Fin 99101) (t : BinaryTable) (h : x47SnapshotTable? i = some t) :
    ¬ ∃ D : Decomposition R Vertex Term47,
      D.Solves ∧ D.map rho = t.map f := by
  rw [(x47SnapshotTable?_sound i t h).1]
  exact x47_snapshot_no_lift rho f hunit i

end Brent.Paper2.CatalogueExtension
