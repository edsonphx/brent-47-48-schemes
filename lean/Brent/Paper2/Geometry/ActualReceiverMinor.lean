import Brent.Paper2.Nonlinear.ReceiverRank
import Brent.Paper2.Geometry.SchurWitness
import Brent.Paper2.Residual.ActualAnchorPhysical
import Brent.FamilyTangents

/-! The separating polynomial is the actual order-five receiver
minor, using precisely the four pivot rows/columns and the additional
row 0 and column 2 from the normal certificate. The rank-four image
kills it identically. Its first jet in the supplied normal direction
is checked on the original modular physical source. -/
namespace Brent.Paper2.Geometry.ActualReceiverMinor
open Residual.ActualAnchor
open scoped BigOperators

def extraRow : I := 0
def extraCol : Fin 64 := 2
def rows : Fin 5 → I := ![4,5,6,7,0]
def cols : Fin 5 → Fin 64 := ![0,1,4,5,2]

def minor {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) : R :=
  (A.submatrix rows cols).det

def pivot {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) :
    Matrix (Fin 4) (Fin 4) R := A.submatrix schurRows schurCols

def column {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) :
    Matrix (Fin 4) (Fin 1) R := fun i _ => A (schurRows i) extraCol

def row {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) :
    Matrix (Fin 1) (Fin 4) R := fun _ j => A extraRow (schurCols j)

def corner {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) : R :=
  A extraRow extraCol

def splitIndex : Fin 4 ⊕ Fin 1 → Fin 5 :=
  Sum.elim (fun i => ⟨i.val,by omega⟩) (fun _ => 4)

theorem splitIndex_bijective : Function.Bijective splitIndex := by decide

def indexEquiv : Fin 4 ⊕ Fin 1 ≃ Fin 5 :=
  Equiv.ofBijective splitIndex splitIndex_bijective

theorem minor_bordered {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R) :
    (A.submatrix rows cols).submatrix indexEquiv indexEquiv=
      SchurWitness.bordered (pivot A) (column A) (row A) (corner A) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    fin_cases i <;> fin_cases j <;> rfl

theorem minor_schur {R : Type*} [CommRing R] (A : Matrix I (Fin 64) R)
    [Invertible (pivot A)] :
    minor A=(pivot A).det*SchurWitness.schur (pivot A) (column A) (row A) (corner A) := by
  rw [minor,← Matrix.det_submatrix_equiv_self indexEquiv (A.submatrix rows cols),
    minor_bordered,SchurWitness.determinant]

/-- The minor remains identically zero after arbitrary left and
right physical frame changes of the compatible receiver. -/
theorem gauge_minor_zero {K : Type*} [Field K] [DecidableEq K]
    (s : Nonlinear.Receiving.Source K) (v : Nonlinear.Receiving.Input K)
    (P : Matrix I I K) (Q : Matrix (Fin 64) (Fin 64) K) :
    minor (P*Nonlinear.Receiving.receiverFlatten s v*Q)=0 := by
  apply Census.Minors.det_submatrix_eq_zero
  have h := Nonlinear.Receiving.receiver_rank_le s v
  have h1 := Matrix.rank_mul_le_right P (Nonlinear.Receiving.receiverFlatten s v)
  have h2 := Matrix.rank_mul_le_left (P*Nonlinear.Receiving.receiverFlatten s v) Q
  omega

theorem schur_separates {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix I (Fin 64) R) [Invertible (pivot A)]
    (hp : IsUnit (pivot A).det)
    (hs : SchurWitness.schur (pivot A) (column A) (row A) (corner A)≠0) :
    minor A≠0 := by
  rw [minor_schur]
  exact mul_ne_zero hp.ne_zero hs

local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def markedFlatten : Matrix I (Fin 64) F := flatten (T 0)
def normalFlatten : Matrix I (Fin 64) F := flatten normalReceiver

def markedJet : Matrix I (Fin 64) (DualNumber F) :=
  fun i j => ⟨markedFlatten i j,normalFlatten i j⟩

theorem mark_minor_zero : minor markedFlatten=0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Direct first jet of the actual five-minor. This check does not
assume the Schur derivative is nonzero: the determinant is evaluated
in the dual-number ring, so all higher-order terms are discarded
by its multiplication law. -/
theorem actual_minor_jet : (minor markedJet).snd=2332 := by decide +kernel

theorem actual_minor_nonzero_jet : (minor markedJet).snd≠0 := by
  rw [actual_minor_jet]
  decide +kernel

theorem actual_minor_jet_binding :
    (minor markedJet).snd=(pivot markedFlatten).det*schurDerivative normalReceiver 0 2 := by
  rw [actual_minor_jet,show (pivot markedFlatten).det=schurPivot.det from rfl,
    schur_minor,normal_derivative]
  decide +kernel

end Brent.Paper2.Geometry.ActualReceiverMinor
