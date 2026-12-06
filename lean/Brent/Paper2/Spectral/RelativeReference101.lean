import Brent.Paper2.CoreData.RelativeGrading
import Brent.Paper2.CoreData.RelativeRankNormal
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Independent finite-field reconstruction of the undeformed
relative reference section. The square roots split at 101.
This is a diagnostic chart, NOT the archived u=1 receiving pair. -/
namespace Brent.Paper2.Spectral.RelativeReference101
open ActualCore
open scoped BigOperators

abbrev F := ZMod 101
abbrev I := Fin 8
abbrev M := Matrix I I F
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def red (x : Rat) : F := (x.num : F)/(x.den : F)

def basis0 : M := !![1,0,27,35,1,0,74,66;
    0,1,0,0,0,1,0,0;
    6,0,1,66,95,0,1,35;
    85,0,29,1,16,0,72,1;
    26,0,26,35,75,0,75,66;
    0,74,0,0,0,27,0,0;
    67,74,0,63,34,27,0,38;
    74,0,0,88,27,0,0,13]
def basis1 : M := !![1,57,0,0,1,44,0,0;
    29,1,0,0,72,1,0,0;
    0,0,1,0,0,0,1,0;
    0,0,29,30,0,0,72,73;
    0,0,97,0,0,0,4,0;
    29,57,0,0,72,44,0,0;
    0,0,29,17,0,0,72,84;
    82,82,0,0,19,19,0,0]
def basis2 : M := !![1,0,96,62,1,0,5,39;
    6,13,78,37,95,90,23,64;
    3,85,1,3,98,16,1,98;
    58,0,34,1,43,0,67,1;
    6,0,45,98,95,0,56,3;
    87,8,67,0,14,93,34,0;
    0,89,25,61,0,12,76,40;
    64,89,0,64,37,12,0,37]

def basis (m : Mode) : M := match m with
  | .u => basis0
  | .v => basis1
  | .w => basis2

def inverse (m : Mode) : M := Residual.InverseReplay.inverse (basis m)

theorem bases_unit : ∀ m : Mode, ∀ i j : I,
    (inverse m*basis m) i j=(1 : M) i j := by decide

def grade (m : Mode) : M := match m with
  | .u => RelativeGrade.M0.map red
  | .v => RelativeGrade.M1.map red
  | .w => RelativeGrade.M2.map red

def root (m : Mode) : F := match m with
  | .u => 79
  | .v => 29
  | .w => 41

def sign (i : I) : F := if i.val<4 then 1 else -1

theorem grade_basis : ∀ m : Mode, ∀ i j : I,
    (grade m*basis m) i j=root m*sign j*basis m i j := by decide

def factor (g : Fin 2) (s : I) (m : Mode) : I → F :=
  (inverse m).mulVec (fun i => red (RelativeGrade.vec g s m i))

def velocityRaw (g : Fin 2) (s : I) (m : Mode) (i : I) : F :=
  ∑ c : Fin 352,
    if AnchoredTangent.freeSlot c=(MarkedSpectral.orderedLabel g s,m,i)
    then red (RelativeTangent.v0 c) else 0

def velocity (g : Fin 2) (s : I) (m : Mode) : I → F :=
  (inverse m).mulVec (velocityRaw g s m)

def slice (g : Fin 2) (k : I) : M :=
  fun i j => ∑ s : I, factor g s .u k*factor g s .v i*factor g s .w j

def allowed (k i j : I) : Prop := (k.val/4+i.val/4+j.val/4)%2=0

instance (k i j : I) : Decidable (allowed k i j) :=
  inferInstanceAs (Decidable ((k.val/4+i.val/4+j.val/4)%2=0))

def derivative (g : Fin 2) (k : I) : M :=
  fun i j => if allowed k i j then
    ∑ s : I, velocity g s .u k*factor g s .v i*factor g s .w j+
      factor g s .u k*velocity g s .v i*factor g s .w j+
      factor g s .u k*factor g s .v i*velocity g s .w j
  else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem structural_zeros : ∀ g : Fin 2, ∀ k i j : I,
    ¬allowed k i j → slice g k i j=0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivative_total_zero : ∀ k i j : I,
    derivative 0 k i j+derivative 1 k i j=0 := by decide +kernel

end Brent.Paper2.Spectral.RelativeReference101
