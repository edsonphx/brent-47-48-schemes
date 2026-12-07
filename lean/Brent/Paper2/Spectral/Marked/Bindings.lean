import Brent.Paper2.Spectral.Marked.Bind00
import Brent.Paper2.Spectral.Marked.Bind01
import Brent.Paper2.Spectral.Marked.Bind02
import Brent.Paper2.Spectral.Marked.Bind10
import Brent.Paper2.Spectral.Marked.Bind11
import Brent.Paper2.Spectral.Marked.Bind12
import Brent.Paper2.Spectral.Projectors

/-! Actual marked spectral input. The canonical groups, eigenbases,
reference inverses and all raw ordered factors are now explicit.
This does not assert existence of the ordered etale cover in a
neighbourhood of the mark. -/
namespace Brent.Paper2.MarkedSpectral

def orderedLabel (g : Fin 2) : Fin 8 → Fin 16 :=
  if g=0 then labels0 else labels1

def factor (g : Fin 2) (m : Mode) : Fin 8 → Fin 8 → Rat :=
  if g=0 then
    match m with
    | .u => a0
    | .v => b0
    | .w => c0
  else
    match m with
    | .u => a1
    | .v => b1
    | .w => c1

def frame (m : Mode) : Matrix (Fin 8) (Fin 8) Rat :=
  match m with
  | .u => frame0
  | .v => frame1
  | .w => frame2

theorem label_partition :
    ∀ s : Fin 16, ∃ g : Fin 2, ∃ i : Fin 8, orderedLabel g i=s := by
  decide

theorem label_unique :
    ∀ g h : Fin 2, ∀ i j : Fin 8,
      orderedLabel g i=orderedLabel h j → g=h ∧ i=j := by
  decide

theorem raw_factor_binding (g : Fin 2) (m : Mode) (s k : Fin 8) :
    (frame m).mulVec (factor g m s) k =
      ActualCore.markFactor (orderedLabel g s,m,k) := by
  fin_cases g
  · cases m
    · exact bind00 s k
    · exact bind01 s k
    · exact bind02 s k
  · cases m
    · exact bind10 s k
    · exact bind11 s k
    · exact bind12 s k

/-- Recovery of every ordered factor at the corrected raw mark.
Generic provenance of the corrected section is a separate obligation. -/
theorem ordered_mark_recovered (x : Core.FactorSlot) :
    ∃ g : Fin 2, ∃ i : Fin 8,
      orderedLabel g i=x.1 ∧
      (frame x.2.1).mulVec (factor g x.2.1 i) x.2.2 =
        ActualCore.markFactor x := by
  obtain ⟨s,m,k⟩ := x
  obtain ⟨g,i,h⟩ := label_partition s
  exact ⟨g,i,h,by simpa [h] using raw_factor_binding g m i k⟩

/-- Backward-compatible names for the pre-repair audit. -/
theorem candidate_factor_binding (g : Fin 2) (m : Mode) (s k : Fin 8) :
    (frame m).mulVec (factor g m s) k =
      ActualCore.markFactor (orderedLabel g s,m,k) := raw_factor_binding g m s k

theorem ordered_candidate_recovered (x : Core.FactorSlot) :
    ∃ g : Fin 2, ∃ i : Fin 8,
      orderedLabel g i=x.1 ∧
      (frame x.2.1).mulVec (factor g x.2.1 i) x.2.2 =
        ActualCore.markFactor x := ordered_mark_recovered x

end Brent.Paper2.MarkedSpectral
