import Brent.Paper2.Early.Catalogue18.Base
import Brent.Paper2.Early.Invariants

/-! Actual symmetry invariant, including reversal and arbitrary finite
compositions of all generators. No invariant equality is used to infer
equivalence. The value set avoids any dependence on a term ordering. -/
namespace Brent.Paper2.Vectrix
open Brent.Paper2.Early.Catalogue18 Brent.Paper2.Early.Invariants
open scoped BigOperators

abbrev CyclicTable := Fin 48 → Fin 3 → M

def shiftCyclic (r : Fin 3) (X : CyclicTable) : CyclicTable :=
  fun s m => X s (m+r)

theorem loop_shift (r : Fin 3) (X : CyclicTable) (s : Fin 48) (m : Fin 3) :
    loop (shiftCyclic r X) s m = loop X s (m+r) := by
  unfold loop shiftCyclic
  congr 1 <;> congr 1 <;> congr 1 <;> abel

theorem pairTrace_shift (r : Fin 3) (X : CyclicTable) (s t : Fin 48) (m : Fin 3) :
    pairTrace (shiftCyclic r X) s t m = pairTrace X s t (m+r) := by
  simp only [pairTrace, loop_shift]

def reverseMode (m : Fin 3) : Fin 3 :=
  if m = 0 then 0 else if m = 1 then 2 else 1

def reverseStart (m : Fin 3) : Fin 3 :=
  if m = 0 then 1 else if m = 1 then 0 else 2

theorem reverseStart_involutive (m : Fin 3) :
    reverseStart (reverseStart m) = m := by
  fin_cases m <;> rfl

def reverseCyclic (X : CyclicTable) : CyclicTable :=
  fun s m => (X s (reverseMode m)).transpose

theorem loop_reverse (X : CyclicTable) (s : Fin 48) (m : Fin 3) :
    loop (reverseCyclic X) s m = (loop X s (reverseStart m)).transpose := by
  fin_cases m <;>
    simp [loop, reverseCyclic, reverseMode, reverseStart,
      Matrix.transpose_mul, Matrix.mul_assoc]

theorem pairTrace_reverse (X : CyclicTable) (s t : Fin 48) (m : Fin 3) :
    pairTrace (reverseCyclic X) s t m = pairTrace X t s (reverseStart m) := by
  unfold pairTrace
  rw [loop_reverse, loop_reverse]
  exact trace_reverse_pair _ _

/-- Values for all distinct ordered pairs: their maximum is the
unordered-pair absolute-trace maximum in the manuscript. -/
def traceValues (X : CyclicTable) : Set Rat :=
  {z | ∃ (s t : Fin 48) (m : Fin 3), s ≠ t ∧ |pairTrace X s t m| = z}

def HasB (X : CyclicTable) (b : Rat) : Prop :=
  IsGreatest (traceValues X) b

theorem HasB.unique {X : CyclicTable} {a b : Rat}
    (ha : HasB X a) (hb : HasB X b) : a = b :=
  le_antisymm (hb.2 ha.1) (ha.2 hb.1)

/-- Every connected/rotation/term certificate preserves the entire trace
value set, not merely the maximum. -/
theorem rawEquivalent_traceValues (A B : CyclicTable) (r : Fin 3)
    (h : RawEquivalent A B r 1) : traceValues A = traceValues B := by
  obtain ⟨G,l,σ,hl,hf⟩ := h
  have he : (fun s m => B (σ s) m) = act G l (shiftCyclic r A) := by
    funext s m
    exact hf s m
  have ht (s t : Fin 48) (m : Fin 3) :
      pairTrace B (σ s) (σ t) m = pairTrace A s t (m+r) := by
    rw [← pairTrace_perm σ B, he, pairTrace_act G l hl, pairTrace_shift]
  ext z
  constructor
  · rintro ⟨s,t,m,hst,hz⟩
    refine ⟨σ s,σ t,m-r,fun h => hst (σ.injective h),?_⟩
    rw [ht, sub_add_cancel]
    exact hz
  · rintro ⟨s,t,m,hst,hz⟩
    obtain ⟨s,rfl⟩ := σ.surjective s
    obtain ⟨t,rfl⟩ := σ.surjective t
    refine ⟨s,t,m+r,fun h => hst (congrArg σ h),?_⟩
    rw [← ht]
    exact hz

theorem reverse_traceValues (X : CyclicTable) :
    traceValues (reverseCyclic X) = traceValues X := by
  ext z
  constructor
  · rintro ⟨s,t,m,hst,hz⟩
    exact ⟨t,s,reverseStart m,Ne.symm hst,by rwa [pairTrace_reverse] at hz⟩
  · rintro ⟨s,t,m,hst,hz⟩
    refine ⟨t,s,reverseStart m,Ne.symm hst,?_⟩
    rw [pairTrace_reverse, reverseStart_involutive]
    exact hz

/-- The generated full symmetry relation, including the reversing
generator of S3. Reflexive, symmetric, transitive closure is explicit. -/
inductive FullEquivalent : CyclicTable → CyclicTable → Prop
  | gauge {X Y : CyclicTable} {r : Fin 3} :
      RawEquivalent X Y r 1 → FullEquivalent X Y
  | reverse (X : CyclicTable) : FullEquivalent X (reverseCyclic X)
  | refl (X : CyclicTable) : FullEquivalent X X
  | symm {X Y : CyclicTable} : FullEquivalent X Y → FullEquivalent Y X
  | trans {X Y Z : CyclicTable} :
      FullEquivalent X Y → FullEquivalent Y Z → FullEquivalent X Z

theorem FullEquivalent.traceValues_eq {X Y : CyclicTable}
    (h : FullEquivalent X Y) : traceValues X = traceValues Y := by
  induction h with
  | gauge h => exact rawEquivalent_traceValues _ _ _ h
  | reverse X => exact (reverse_traceValues X).symm
  | refl X => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem FullEquivalent.hasB {X Y : CyclicTable} {b : Rat}
    (h : FullEquivalent X Y) (hb : HasB X b) : HasB Y b := by
  unfold HasB at *
  rwa [← h.traceValues_eq]

theorem inequivalent_of_hasB_ne {X Y : CyclicTable} {a b : Rat}
    (ha : HasB X a) (hb : HasB Y b) (hne : a ≠ b) :
    ¬ FullEquivalent X Y := by
  intro h
  exact hne ((h.hasB ha).unique hb)

end Brent.Paper2.Vectrix
