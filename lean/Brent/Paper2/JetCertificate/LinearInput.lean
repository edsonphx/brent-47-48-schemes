import Brent.Paper2.JetCertificate.LinearData
import Brent.Paper2.Orbit.DPS48Lower
import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions
import Brent.Paper2.Residual.ModularMinor

/-! Item 46: the ten rows selected by the independent archive verifier,
not the unrelated transverse directions of the all-orders construction.
The sparse modular duals certify independence modulo the actual 141
orbit rows. A nonzero minor transfers this independence to characteristic
zero; the first-order tensor identities themselves are checked over Z. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

abbrev V := Variable Vertex Term48
abbrev E := EquationIndex Vertex
abbrev F := ZMod 3
abbrev RowId := Fin 141 ⊕ Fin 10

def linearInt (i : Fin 10) (x : V) : Int :=
  linearAt i (variableNumber 48 x)

/-- The fast coefficient accessor is the original dense coefficient. -/
theorem linearInt_eq_dense (i : Fin 10) (x : V) :
    linearInt i x = (linearRows i).getD (variableNumber 48 x).val 0 :=
  (linearRows_getD i (variableNumber 48 x)).symm

def combinedInt : Matrix RowId V Int :=
  fun i x => Sum.elim (fun j => Orbit.DPS48.rowInt j x)
    (fun j => linearInt j x) i

def orbitMod (i : Fin 141) : V → F :=
  fun x => (Orbit.DPS48.rowInt i x : F)

def transverseMod (i : Fin 10) : V → F :=
  fun x => (linearInt i x : F)

/-- The candidate dual is evaluated on original ordered coordinates;
the support and integer weights are untrusted certificate data. -/
def dualPair (j : Fin 10) (v : V → F) : F :=
  ∑ k : Fin (dualRows j).size,
    (((dualRows j)[k.val]'k.isLt).2 : F) *
      v ((variableNumber 48).symm ((dualRows j)[k.val]'k.isLt).1)

def dual (j : Fin 10) : (V → F) →ₗ[F] F where
  toFun := dualPair j
  map_add' x y := by
    simp [dualPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    simp [dualPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Exact first residual using the original integral representative,
including the target scaling 16 in its constant coefficient. -/
def linearResidual (i : Fin 10) (e : E) : Int :=
  ∑ s : Fin 48,
    (dps48Int.v s e.2.1 * dps48Int.w s e.2.2 *
        linearInt i (s,.u,e.1) +
     dps48Int.u s e.1 * dps48Int.w s e.2.2 *
        linearInt i (s,.v,e.2.1) +
     dps48Int.u s e.1 * dps48Int.v s e.2.1 *
        linearInt i (s,.w,e.2.2))

/-- The new computation has the original exact integral residual semantics. -/
theorem linearResidual_eq_dense (i : Fin 10) (e : E) :
    linearResidual i e = ActualJacobianKernel.evaluatedDense (linearRows i) e := by
  simp only [linearResidual, ActualJacobianKernel.evaluatedDense, linearInt_eq_dense]


end Brent.Paper2.JetCertificate
