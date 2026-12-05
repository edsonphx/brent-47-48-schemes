import Brent.Paper2.Nonlinear.DonorPackedFrame
import Brent.Paper2.Nonlinear.DonorPackedLive
import Brent.Paper2.Nonlinear.DonorPackedIndex

/-! Source-expression DAG compilation. Intern the actual reified
arithmetic before constructing coefficient frames. The topology has
unit payloads. One reference-counted pass constructs a frame for each
distinct source operation, shared across every scalar matrix entry.
No source-coordinate evaluation or coefficient is trusted from outside
Lean; the semantic theorem relates each compiled frame to the original
reified expression. -/
namespace Brent.Paper2.Nonlinear.DonorPackedSourceDag
open Brent.Paper2.Archive
open SparseExpression (Expression)
open DonorPackedTree (Tree)
open DonorPackedFrame (Frame FrameTerm)
set_option Elab.async false

def clearFrame (e : DonorSparseInteger.Exponent) : DonorSparseInteger.Exponent :=
  ⟨e.a,e.b,e.c,e.d,0,0⟩

def leafTerm (t : DonorSparseInteger.Term) : FrameTerm :=
  ⟨t.exponent.e,t.exponent.f,
    .leaf [DonorSparseInteger.mkTerm (clearFrame t.exponent) t.coeff]⟩

def leafFrame (p : DonorSparseInteger.Sparse) : Frame :=
  p.map leafTerm

theorem evaluate_leafTerm {R : Type*} [CommRing R] (x : Fin 6 → R)
    (t : DonorSparseInteger.Term) :
    DonorPackedFrame.evaluateTerm x (leafTerm t) =
      DonorSparseInteger.evalTerm x t := by
  cases t with
  | mk e k c =>
    cases e
    simp [leafTerm,clearFrame,DonorPackedFrame.evaluateTerm,DonorPackedTree.evaluate,
      DonorSparseInteger.mkTerm,DonorSparseInteger.evalTerm,
      DonorSparseInteger.monomial] <;> ring

theorem evaluate_leafFrame {R : Type*} [CommRing R] (x : Fin 6 → R)
    (p : DonorSparseInteger.Sparse) :
    DonorPackedFrame.evaluate x (leafFrame p) = DonorSparseInteger.denote x p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    change DonorPackedFrame.evaluateTerm x (leafTerm t) +
      DonorPackedFrame.evaluate x (leafFrame p) =
        DonorSparseInteger.evalTerm x t + DonorSparseInteger.denote x p
    rw [evaluate_leafTerm,ih]

def sourceAlgebra : DonorPackedFlat.Algebra Frame :=
  ⟨leafFrame,DonorPackedFrame.add,
    fun a b => DonorPackedFrame.add a (DonorPackedFrame.neg b),DonorPackedFrame.mul⟩

theorem evaluate_fold {R : Type*} [CommRing R] (x : Fin 6 → R) (t : Tree) :
    DonorPackedFrame.evaluate x (DonorPackedFlat.fold sourceAlgebra t) =
      DonorPackedTree.evaluate x t := by
  induction t with
  | leaf p => exact evaluate_leafFrame x p
  | add a b ha hb =>
    simp only [DonorPackedFlat.fold,sourceAlgebra,DonorPackedFrame.evaluate_add,
      ha,hb,DonorPackedTree.evaluate]
  | sub a b ha hb =>
    simp only [DonorPackedFlat.fold,sourceAlgebra,DonorPackedFrame.evaluate_add,
      DonorPackedFrame.evaluate_neg,ha,hb,DonorPackedTree.evaluate,sub_eq_add_neg]
  | mul a b ha hb =>
    simp only [DonorPackedFlat.fold,sourceAlgebra,DonorPackedFrame.evaluate_mul,
      ha,hb,DonorPackedTree.evaluate]

def powerTree (a : Tree) : Nat → Tree
  | 0 => DonorPackedTree.one
  | n+1 => .mul (powerTree a n) a

theorem evaluate_powerTree {R : Type*} [CommRing R] (x : Fin 6 → R)
    (a : Tree) (n : Nat) :
    DonorPackedTree.evaluate x (powerTree a n) = (DonorPackedTree.evaluate x a)^n := by
  induction n with
  | zero =>
    simpa [powerTree,DonorPackedTree.one,DonorPackedTree.evaluate] using
      DonorSparseInteger.denote_natural x 1
  | succ n ih => simp only [powerTree,DonorPackedTree.evaluate,ih,pow_succ]

/-- The source tree may contain all six coordinates; only the output
coefficient trees of its frame compilation enter physical packing. -/
def sourceTree : Expression 6 → Tree
  | .atom i => DonorPackedTree.atom i
  | .zero => DonorPackedTree.zero
  | .one => DonorPackedTree.one
  | .natural n => DonorPackedTree.natural n
  | .add a b => .add (sourceTree a) (sourceTree b)
  | .subtract a b => .sub (sourceTree a) (sourceTree b)
  | .multiply a b => .mul (sourceTree a) (sourceTree b)
  | .negate a => .sub DonorPackedTree.zero (sourceTree a)
  | .power a n => powerTree (sourceTree a) n

theorem evaluate_sourceTree {R : Type*} [CommRing R] (x : Fin 6 → R)
    (e : Expression 6) :
    DonorPackedTree.evaluate x (sourceTree e) = SparseExpression.evaluate x e := by
  induction e with
  | atom i => exact DonorSparseInteger.denote_atom x i
  | zero => rfl
  | one =>
    simpa [sourceTree,DonorPackedTree.one,DonorPackedTree.evaluate,
      SparseExpression.evaluate] using DonorSparseInteger.denote_natural x 1
  | natural n => exact DonorSparseInteger.denote_natural x n
  | add a b ha hb =>
    simp only [sourceTree,DonorPackedTree.evaluate,SparseExpression.evaluate,ha,hb]
  | subtract a b ha hb =>
    simp only [sourceTree,DonorPackedTree.evaluate,SparseExpression.evaluate,ha,hb]
  | multiply a b ha hb =>
    simp only [sourceTree,DonorPackedTree.evaluate,SparseExpression.evaluate,ha,hb]
  | negate a ha =>
    simp only [sourceTree,DonorPackedTree.evaluate,SparseExpression.evaluate,
      DonorPackedTree.zero,DonorSparseInteger.denote_nil,zero_sub,ha]
  | power a n ha =>
    simp only [sourceTree,evaluate_powerTree,SparseExpression.evaluate,ha]

def compileOne (e : Expression 6) : Frame :=
  DonorPackedFlat.fold sourceAlgebra (sourceTree e)

theorem compileOne_sound {R : Type*} [CommRing R] (x : Fin 6 → R)
    (e : Expression 6) :
    DonorPackedFrame.evaluate x (compileOne e) = SparseExpression.evaluate x e :=
  (evaluate_fold x (sourceTree e)).trans (evaluate_sourceTree x e)

def unitAlgebra : DonorPackedFlat.Algebra Unit :=
  ⟨fun _ => (),fun _ _ => (),fun _ _ => (),fun _ _ => ()⟩

def topology (es : List (Expression 6)) :
    List Nat × DonorPackedFlat.Graph Unit :=
  DonorPackedIndex.build unitAlgebra (es.map sourceTree)

def compile (es : List (Expression 6)) : Option (List Frame) :=
  let g := topology es
  DonorPackedLive.replay sourceAlgebra g.1 g.2

theorem compile_sound (es : List (Expression 6)) (ps : List Frame)
    (h : compile es = some ps) : ps = es.map compileOne := by
  have hp := DonorPackedLive.replay_sound sourceAlgebra (topology es).1
    (topology es).2 ps h
  have hf := DonorPackedIndex.replayRoots_sound sourceAlgebra unitAlgebra
    (es.map sourceTree)
  change (topology es).1.map
    (DonorPackedFlat.read sourceAlgebra
      (DonorPackedFlat.replayGraph sourceAlgebra (topology es).2)) =
        (es.map sourceTree).map (DonorPackedFlat.fold sourceAlgebra) at hf
  rw [hf,List.map_map] at hp
  exact hp

end Brent.Paper2.Nonlinear.DonorPackedSourceDag
