import Brent.Paper2.Nonlinear.WeightedCyclicity
import Brent.Paper2.Nonlinear.ReceivingAnchor
import Brent.Paper2.Residual.ActualAnchorData

/-! Independent small-field replay of the weighted cyclicity test.
This is a nonzero test, never a modular proof of vanishing.
The characteristic-zero regularity/descent uses the exact rational
anchor in WeightedCyclicity. -/
namespace Brent.Paper2.Nonlinear.WeightedCyclicity.Residue
open Receiving
open MarkedDescentFinal (sum0 prod0)
open WeightedCyclicity (powerPair pairLeft pairRight)
open scoped BigOperators

abbrev F := ZMod 3943
abbrev Mat := Matrix (Fin 8) (Fin 8) F
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩

def rawRef : Mat := Residual.ActualAnchor.T 0 5
def rawEven : Mat := Residual.ActualAnchor.T 0 4
/-- Slice 6 in the archive includes the slice change +3*slice 7.
Undo it before using the normalized generator. -/
def rawOdd : Mat := Residual.ActualAnchor.T 0 6-3 • Residual.ActualAnchor.T 0 7

def A : Mat := rawEven*inv rawRef
def B : Mat := rawOdd*inv rawRef
def s : F := 1422
def p : F := 3179

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rawRef_binding :
    rawRef=receiving anchorSourceF anchorInputF 1 := by
  ext i j
  have h := actual_anchor_binding 0 5 i j
  simpa [rawRef,anchorAggregateF,cache_eq,sliceChange,aggregate] using h.symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rawEven_binding :
    rawEven=receiving anchorSourceF anchorInputF 0 := by
  ext i j
  have h := actual_anchor_binding 0 4 i j
  simpa [rawEven,anchorAggregateF,cache_eq,sliceChange,aggregate] using h.symm

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rawOdd_binding :
    rawOdd=receiving anchorSourceF anchorInputF 2 := by
  have h6 : Residual.ActualAnchor.T 0 6=
      receiving anchorSourceF anchorInputF 2+
        (3 : F) • receiving anchorSourceF anchorInputF 3 := by
    ext i j
    have h := actual_anchor_binding 0 6 i j
    simpa [anchorAggregateF,cache_eq,sliceChange,aggregate] using h.symm
  have h7 : Residual.ActualAnchor.T 0 7=
      receiving anchorSourceF anchorInputF 3 := by
    ext i j
    have h := actual_anchor_binding 0 7 i j
    simpa [anchorAggregateF,cache_eq,sliceChange,aggregate] using h.symm
  rw [rawOdd,h6,h7]
  change _ + _ - _ = _
  abel

theorem s_binding : red sum0=s := by
  unfold sum0 s
  rw [anchor_cg,anchor_ruling]
  decide

theorem p_binding : red prod0=p := by
  unfold prod0 p
  rw [anchor_ruling]
  decide

def N : Mat := A*A+s • A+p • (1 : Mat)
def P : Mat := B*(A+s • (1 : Mat))*inv N
def Q : Mat := -(B*inv N)
def L : Mat := pairLeft s p P Q
def R : Mat := pairRight s p P Q
def D : Mat := inv L*R
def KNorm : Mat := 1+s • D+p • (D*D)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pencil_norm_det : N.det=(3210 : F) := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem constant_krylov_det : L.det=(3813 : F) := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem krylov_norm_det : KNorm.det=(1749 : F) := by decide

theorem nonzero_replay : N.det≠0 ∧ L.det≠0 ∧ KNorm.det≠0 := by
  rw [pencil_norm_det,constant_krylov_det,krylov_norm_det]
  decide

/-- The root polynomial is irreducible at this mark: checking just a
single root in the base residue field would not certify the norm. -/
theorem no_base_residue_root : ∀ x : F,x*x-s*x+p≠0 := by decide

end Brent.Paper2.Nonlinear.WeightedCyclicity.Residue
