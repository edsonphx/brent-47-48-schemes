import Brent.Paper2.Nonlinear.ReceivingMap

/-! Original receiving anchor parameters and correction slots.
These definitions retain the exact rational source coefficients;
the closed anchor theorems remain in `ReceivingAnchor`. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
def anchorBase : GraphBase Rat := ⟨3,5,6,3,-6,-5/2⟩
def anchorSlots : Fin 4 → Fin 4 → Rat :=
  ![![-483421153995/67153396,-46242332233173/671533960,
      929656065375/134306792,483421153995/67153396],
    ![-3956891667885/33576698,188006205412917/671533960,
      585339004125/134306792,3956891667885/33576698],
    ![3956891667885/33576698,-319885148944647/671533960,
      447612179625/134306792,-3956891667885/33576698],
    ![483421153995/67153396,-85636611298557/671533960,
      103295118375/134306792,-483421153995/67153396]]
def anchorDen : Rat := -380890107/4
def anchorEta (j : Fin 3) : Rat :=
  (∑ i : Fin 4, (![3,6,54,108] : Fin 4 → Rat) i*
    anchorSlots i (Fin.ofNat 4 j.val))/anchorDen
def anchorSource : Source Rat := ⟨anchorBase,anchorEta⟩

end Brent.Paper2.Nonlinear.Receiving
