import Brent.Paper2.Ambient.MarkedTensorMap
import Brent.Paper2.TensorSlices.DPS

/-! Actual off-shell substitution on the fixed-base core slice.
The 32 exterior terms remain exactly the original DPS48 terms.
The core is not required to satisfy any equations in this definition. -/
namespace Brent.Paper2.Ambient.MarkedEmbedding
open scoped BigOperators

variable {R : Type*} [CommRing R]

abbrev Tuple (R : Type*) := Core.FactorSlot → R

def markedTuple (f : Rat →+* R) : Tuple R := f ∘ ActualCore.markFactor

def coreTensor (x : Tuple R) (e : Small) : R :=
  ∑ s : Fin 16, x (s,.u,e.1)*x (s,.v,e.2.1)*x (s,.w,e.2.2)

def coreFactor (x : Tuple R) (s : Fin 16) (m : Mode) : Fin 8 → R :=
  fun i => x (s,m,i)

def modeU (f : Rat →+* R) (x : Tuple R) (s : Fin 16) (i : Fin 16) :=
  f (scale2 s)*((E2.map f).mulVec (coreFactor x s .w)) i

def modeV (f : Rat →+* R) (x : Tuple R) (s : Fin 16) (i : Fin 16) :=
  f (scale0 s)*((E0.map f).mulVec (coreFactor x s .u)) i

def modeW (f : Rat →+* R) (x : Tuple R) (s : Fin 16) (i : Fin 16) :=
  f (scale1 s)*((E1.map f).mulVec (coreFactor x s .v)) i

noncomputable def replace (g : Fin 16 → R) (old : Term48 → R) (s : Term48) : R := by
  classical
  exact if h : s∈Set.range labels then g (Classical.choose h) else old s

theorem replace_label (g : Fin 16 → R) (old : Term48 → R) (s : Fin 16) :
    replace g old (labels s)=g s := by
  classical
  have h : labels s∈Set.range labels := ⟨s,rfl⟩
  rw [replace,dif_pos h]
  congr 1
  exact labels_injective (Classical.choose_spec h)

theorem replace_exterior (g : Fin 16 → R) (old : Term48 → R) (s : Term48)
    (hs : s∉Set.range labels) : replace g old s=old s := by
  simp [replace,hs]

noncomputable def liftTuple (f : Rat →+* R) (x : Tuple R) :
    Decomposition R Vertex Term48 where
  u s a := replace (fun j => modeU f x j (entryEquiv a))
    (fun j => f ((dps48 Rat).u j a)) s
  v s a := replace (fun j => modeV f x j (entryEquiv a))
    (fun j => f ((dps48 Rat).v j a)) s
  w s a := replace (fun j => modeW f x j (entryEquiv a))
    (fun j => f ((dps48 Rat).w j a)) s

theorem markU (f : Rat →+* R) (s : Fin 16) (i : Fin 16) :
    modeU f (markedTuple f) s i=f ((dps48 Rat).u (labels s) (entry i)) := by
  rw [← factor_binding2]
  simp [modeU,markedTuple,coreFactor,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem markV (f : Rat →+* R) (s : Fin 16) (i : Fin 16) :
    modeV f (markedTuple f) s i=f ((dps48 Rat).v (labels s) (entry i)) := by
  rw [← factor_binding0]
  simp [modeV,markedTuple,coreFactor,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem markW (f : Rat →+* R) (s : Fin 16) (i : Fin 16) :
    modeW f (markedTuple f) s i=f ((dps48 Rat).w (labels s) (entry i)) := by
  rw [← factor_binding1]
  simp [modeW,markedTuple,coreFactor,Matrix.mulVec,dotProduct,map_sum,map_mul]

theorem entry_roundtrip (a : MatEntry) : entry (entryEquiv a)=a := by
  rw [← entry_inverse,Equiv.symm_apply_apply]

theorem mark_solves_lift (f : Rat →+* R) :
    (liftTuple f (markedTuple f)).Solves := by
  have hu : ∀ s a, (liftTuple f (markedTuple f)).u s a=f ((dps48 Rat).u s a) := by
    intro s a
    by_cases hs : s∈Set.range labels
    · obtain ⟨j,rfl⟩ := hs
      simp only [liftTuple,replace_label,markU,entry_roundtrip]
    · simp only [liftTuple, replace, dif_neg hs]
  have hv : ∀ s a, (liftTuple f (markedTuple f)).v s a=f ((dps48 Rat).v s a) := by
    intro s a
    by_cases hs : s∈Set.range labels
    · obtain ⟨j,rfl⟩ := hs
      simp only [liftTuple,replace_label,markV,entry_roundtrip]
    · simp only [liftTuple, replace, dif_neg hs]
  have hw : ∀ s a, (liftTuple f (markedTuple f)).w s a=f ((dps48 Rat).w s a) := by
    intro s a
    by_cases hs : s∈Set.range labels
    · obtain ⟨j,rfl⟩ := hs
      simp only [liftTuple,replace_label,markW,entry_roundtrip]
    · simp only [liftTuple, replace, dif_neg hs]
  intro a b c
  simpa [Decomposition.entry,Decomposition.map,hu,hv,hw] using
    (Decomposition.solves_map f dps48_rat_solves a b c)

end Brent.Paper2.Ambient.MarkedEmbedding
