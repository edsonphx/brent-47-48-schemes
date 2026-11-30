import Brent.Paper2.PackedTrace
import Brent.FamilyTangents

/-! Symmetry orbit lower bound through the actual binary decompositions.
A generator is a vertex matrix unit or one of the two term scalings.
The parameter family is exact, not a formal addition of tangent vectors. -/
namespace Brent.Paper2.Orbit
open Brent.PackedRank

abbrev Generator (r : Nat) := Fin (48+2*r)

def matrixDirection {R : Type*} [CommRing R] {r : Nat}
    (g : Generator r) (h : Fin 3) : Matrix Vertex Vertex R :=
  if g.val < 48 then
    Decomposition.vertexUnit (Fin.ofNat 3 (g.val/16)) h
      (Fin.ofNat 4 (g.val/4)) (Fin.ofNat 4 g.val)
  else 0

def scalarDirection {R : Type*} [CommRing R] {r : Nat}
    (g : Generator r) (s : Fin r) (m : Fin 2) : R :=
  if 48 ≤ g.val ∧ (g.val-48)/2 = s.val ∧ (g.val-48)%2 = m.val then 1 else 0

def coefficient {R : Type*} [CommRing R] {r : Nat}
    (p : Decomposition R Vertex (Fin r)) (g : Generator r)
    (x : Variable Vertex (Fin r)) : R :=
  let (s,m,(a,b)) := x
  if g.val < 48 then p.vertexUnitCoefficient (Fin.ofNat 3 (g.val/16))
    (Fin.ofNat 4 (g.val/4)) (Fin.ofNat 4 g.val) s m a b
  else
    match m with
    | .u => scalarDirection g s 0 * p.u s (a,b)
    | .v => scalarDirection g s 1 * p.v s (a,b)
    | .w => -(scalarDirection g s 0 + scalarDirection g s 1) * p.w s (a,b)

theorem coefficient_map {R S : Type*} [CommRing R] [CommRing S] {r : Nat}
    (f : R →+* S) (p : Decomposition R Vertex (Fin r))
    (g : Generator r) (x : Variable Vertex (Fin r)) :
    coefficient (p.map f) g x = f (coefficient p g x) := by
  obtain ⟨s,m,a,b⟩ := x
  cases m <;> simp [coefficient,scalarDirection,Decomposition.vertexUnitCoefficient,
    Decomposition.map,apply_ite f]

def original (p : BinaryPoint) (g : Generator 47) : SparseRow.Row :=
  SparseRow.ofIndexed (fun i : Fin 2256 =>
    (i.val,coefficient (binaryInt p) g ((variableNumber 47).symm i)))

theorem original_correct (p : BinaryPoint) (g : Generator 47) (x : Variable Vertex Term47) :
    SparseRow.coefficient (variableNumber 47 x).val (original p g) =
      coefficient (binaryInt p) g x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def orbitTrace (p : BinaryPoint) : Trace 142 2256 139 := build 2 (original p)


end Brent.Paper2.Orbit
