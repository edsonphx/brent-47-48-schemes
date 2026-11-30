import Brent.Paper2.Nonlinear.ReceivingMap
import Brent.Paper2.Residual.ActualAnchorData

/-! Rational anchor from the original small_sources.json and four
correction slots evaluated directly from the original sparse
polynomial inputs. The target is independently stored by the
rank-84 certificate; no aggregate entry is used as a map input. -/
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
theorem anchorEta_entries : ∀ j : Fin 3,
    anchorEta j=(![-408946648895/6072664811931,
      2694232544843/6747405346590,-39532699625/12145329623862] : Fin 3 → Rat) j := by decide
theorem slot_trace : ∀ i : Fin 4, anchorSlots i 0+anchorSlots i 3=0 := by decide
def anchorSource : Source Rat := ⟨anchorBase,anchorEta⟩
def anchorInput : Input Rat :=
  ⟨1,172706241473318759298685749241737031/10054147900766366186364443907421250,
    637100704404095693124683239938735551/235267060877932968760927987433657250⟩
def anchorRuling : Fin 2 → Rat :=
  ![356855882442617781792/46778233683544375,
    153361199990274918048/121623407577215375]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_ruling : ∀ i : Fin 2, ruling anchorBase (gauge anchorBase) i=anchorRuling i := by decide
theorem anchor_c : anchorBase.c= -2275/5696 := by decide
theorem anchor_cg : cg anchorBase.physical= -4778/325 := by decide
def anchorAggregate (g : Fin 2) (h : Fin 8) : M8 (K:=Rat) :=
  cache (sliceChange (aggregate anchorSource anchorInput g) h)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_cubic : cubic anchorSource anchorInput=0 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_units :
    (inv (D anchorBase.physical 1)*D anchorBase.physical 1=1) ∧
    (inv (S anchorSource anchorInput)*S anchorSource anchorInput=1) ∧
    qo anchorSource anchorInput≠0 := by
  refine ⟨Matrix.ext ?_,Matrix.ext ?_,?_⟩
  · have h : ∀ i j : Fin 8, (inv (D anchorBase.physical 1)*D anchorBase.physical 1) i j=
        (1 : M8 (K:=Rat)) i j := by decide
    exact h
  · have h : ∀ i j : Fin 8, (inv (S anchorSource anchorInput)*S anchorSource anchorInput) i j=
        (1 : M8 (K:=Rat)) i j := by decide
    exact h
  · decide
abbrev F := ZMod 3943
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩
def red (q : Rat) : F := (q.num : F)/(q.den : F)
def anchorSourceF : Source F :=
  ⟨⟨3,5,6,3,-6,-5/2⟩,fun j => red (anchorEta j)⟩
def anchorInputF : Input F := ⟨1,red anchorInput.a,red anchorInput.b⟩
def anchorAggregateF (g : Fin 2) (h : Fin 8) : M8 (K:=F) :=
  cache (sliceChange (aggregate anchorSourceF anchorInputF g) h)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem actual_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    anchorAggregateF g h i j=Residual.ActualAnchor.T g h i j := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rational_anchor_binding : ∀ g : Fin 2, ∀ h i j : Fin 8,
    let q := anchorAggregate g h i j
    (q.den : F)≠0 ∧ red q=Residual.ActualAnchor.T g h i j := by decide
end Brent.Paper2.Nonlinear.Receiving
