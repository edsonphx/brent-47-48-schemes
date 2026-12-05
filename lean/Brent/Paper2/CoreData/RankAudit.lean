import Brent.Paper2.Spectral.Marked.Bind01
import Brent.Paper2.PackedTrace
import Brent.Paper2.CoreData.RankAuditWitness

/-! Fixed-target differential of the unanchored 16-term, 8×8×8
ordered core. The legacy table is reconstructed from the repaired
table by reversing the two-entry transposition. The candidate name
now denotes the corrected actual Lean mark.

The mark factors in both cases are integers. A modular rank 350
for the legacy table is incompatible with a rational rank 348 for
that same fixed-target differential. -/
namespace Brent.Paper2.ActualCore.RankAudit
open Brent.PackedRank

def mode (m : Nat) : Mode := if m=0 then .u else if m=1 then .v else .w

def slot (c : Fin 384) : Core.FactorSlot :=
  (Fin.ofNat 16 (c.val/24),mode ((c.val/8)%3),Fin.ofNat 8 c.val)

def raw (s : Fin 16) (m : Mode) (i : Fin 8) : Int :=
  (MarkedSpectral.legacyMarkFactor (s,m,i)).num

def candidate (s : Fin 16) (m : Mode) (i : Fin 8) : Int :=
  (ActualCore.markFactor (s,m,i)).num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem raw_integer : ∀ s : Fin 16, ∀ i : Fin 8,
    (raw s .u i : Rat)=MarkedSpectral.legacyMarkFactor (s,.u,i) ∧
    (raw s .v i : Rat)=MarkedSpectral.legacyMarkFactor (s,.v,i) ∧
    (raw s .w i : Rat)=MarkedSpectral.legacyMarkFactor (s,.w,i) := by
  intro s
  fin_cases s <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem candidate_integer : ∀ s : Fin 16, ∀ i : Fin 8,
    (candidate s .u i : Rat)=ActualCore.markFactor (s,.u,i) ∧
    (candidate s .v i : Rat)=ActualCore.markFactor (s,.v,i) ∧
    (candidate s .w i : Rat)=ActualCore.markFactor (s,.w,i) := by
  intro s
  fin_cases s <;> decide +kernel

def equation (e : Fin 512) : Fin 8 × Fin 8 × Fin 8 :=
  (Fin.ofNat 8 (e.val/64),Fin.ofNat 8 (e.val/8),Fin.ofNat 8 e.val)

def jacEntry (f : Fin 16 → Mode → Fin 8 → Int)
    (c : Fin 384) (e : Fin 512) : Int :=
  let (s,m,i) := slot c
  let (a,b,d) := equation e
  match m with
  | .u => if i=a then f s .v b*f s .w d else 0
  | .v => if i=b then f s .u a*f s .w d else 0
  | .w => if i=d then f s .u a*f s .v b else 0

def original (f : Fin 16 → Mode → Fin 8 → Int)
    (c : Fin 384) : SparseRow.Row :=
  SparseRow.ofIndexed fun e : Fin 512 => (e.val,jacEntry f c e)

theorem original_entry (f : Fin 16 → Mode → Fin 8 → Int)
    (c : Fin 384) (e : Fin 512) :
    SparseRow.coefficient e.val (original f c)=jacEntry f c e := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def rawTrace : Trace 384 512 350 := RankAuditWitness.raw
def candidateTrace : Trace 384 512 348 := RankAuditWitness.candidate

end Brent.Paper2.ActualCore.RankAudit
