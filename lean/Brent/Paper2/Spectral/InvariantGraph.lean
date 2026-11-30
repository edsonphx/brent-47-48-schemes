import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-! The split affine chart for the four joint eigenspaces.
Each input and output eigenspace has rank two. The chart describes
graphs transverse to the chosen output summand. This is a coordinate
lemma over a ring; it does not assert that the actual spectral pencils
admit the indicated splitting or that the marked point is in this chart. -/

namespace Brent.Paper2.Spectral.InvariantGraph

abbrev Joint := Fin 4
abbrev Side := Fin 2
abbrev Index := Joint × Side
abbrev Coeff := Joint × Side × Side

variable {R : Type*} [CommRing R]

/-- In a split frame, the two operators act by scalars on each joint
eigenspace, with the same eigenvalue on its input and output halves. -/
def scalarMatrix (a : Joint → R) : Matrix Index Index R :=
  Matrix.diagonal (fun i : Index => a i.1)

def intertwines (a : Joint → R) (X : Matrix Index Index R) : Prop :=
  scalarMatrix a * X = X * scalarMatrix a

def splitMatrix (f : Coeff → R) : Matrix Index Index R :=
  fun i j => if i.1 = j.1 then f (i.1,i.2,j.2) else 0

def restrictMatrix (X : Matrix Index Index R) : Coeff → R :=
  fun i => X (i.1,i.2.1) (i.1,i.2.2)

theorem restrict_split (f : Coeff → R) :
    restrictMatrix (splitMatrix f) = f := by
  funext i
  simp [restrictMatrix,splitMatrix]

theorem split_intertwines (a : Joint → R) (f : Coeff → R) :
    intertwines a (splitMatrix f) := by
  ext i j
  change (scalarMatrix a * splitMatrix f) i j =
    (splitMatrix f * scalarMatrix a) i j
  simp only [scalarMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : i.1 = j.1
  · simp [splitMatrix,h,mul_comm]
  · simp [splitMatrix,h]

/-- The two operators together separate the four joint labels.
A single operator need not have four distinct eigenvalues. -/
def separated (a b : Joint → R) : Prop :=
  ∀ i j, i ≠ j → IsUnit (a i-a j) ∨ IsUnit (b i-b j)

theorem entry_zero_of_separation (a : Joint → R)
    (X : Matrix Index Index R) (hX : intertwines a X)
    (i j : Index) (hu : IsUnit (a i.1-a j.1)) : X i j = 0 := by
  have h := congrArg (fun M : Matrix Index Index R => M i j) hX
  change (scalarMatrix a * X) i j = (X * scalarMatrix a) i j at h
  simp only [scalarMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  have hz : (a i.1-a j.1)*X i j = 0 := by
    rw [sub_mul,mul_comm (a j.1) (X i j),h,sub_self]
  obtain ⟨u,hu'⟩ := hu
  rw [← hu'] at hz
  have hh := congrArg (fun x : R => (↑u⁻¹ : R)*x) hz
  simpa [← mul_assoc] using hh

theorem split_of_intertwines (a b : Joint → R)
    (hs : separated a b) (X : Matrix Index Index R)
    (ha : intertwines a X) (hb : intertwines b X) :
    splitMatrix (restrictMatrix X) = X := by
  ext i j
  by_cases h : i.1 = j.1
  · obtain ⟨i₁,i₂⟩ := i
    obtain ⟨j₁,j₂⟩ := j
    change i₁ = j₁ at h
    subst j₁
    simp [splitMatrix,restrictMatrix]
  · have hz : X i j = 0 := by
      rcases hs i.1 j.1 h with hu | hu
      · exact entry_zero_of_separation a X ha i j hu
      · exact entry_zero_of_separation b X hb i j hu
    simp [splitMatrix,h,hz]

/-- The functorial split graph chart has exactly sixteen coordinates;
the two free scalar coefficients of the common quadric are independent
of them. This equivalence is the explicit chart, not merely a tangent
dimension count. -/
def chart (a b : Joint → R) (hs : separated a b) :
    (Coeff → R) ≃ {X : Matrix Index Index R //
      intertwines a X ∧ intertwines b X} where
  toFun f := ⟨splitMatrix f,split_intertwines a f,split_intertwines b f⟩
  invFun X := restrictMatrix X.val
  left_inv := restrict_split
  right_inv X := Subtype.ext (split_of_intertwines a b hs X.val X.property.1 X.property.2)

def chartWithScalars (a b : Joint → R) (hs : separated a b) :
    ((Coeff → R) × (Fin 2 → R)) ≃
      ({X : Matrix Index Index R // intertwines a X ∧ intertwines b X} ×
        (Fin 2 → R)) :=
  Equiv.prodCongr (chart a b hs) (Equiv.refl _)

theorem coordinate_count : Fintype.card Coeff + Fintype.card (Fin 2) = 18 := by
  decide

/-- Intertwining is exactly invariance of the graph of X under the
diagonal action on input plus output. No field or reducedness is used. -/
def graphInvariant (a : Joint → R) (X : Matrix Index Index R) : Prop :=
  ∀ v : Index → R, (scalarMatrix a).mulVec (X.mulVec v) =
    X.mulVec ((scalarMatrix a).mulVec v)

theorem graphInvariant_of_intertwines (a : Joint → R)
    (X : Matrix Index Index R) (hX : intertwines a X) :
    graphInvariant a X := by
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hX]

/-- Scalar extension commutes with constructing the split graph. -/
theorem map_splitMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (x : Coeff → R) :
    (splitMatrix x).map f = splitMatrix (fun i => f (x i)) := by
  ext i j
  by_cases h : i.1=j.1 <;> simp [splitMatrix,h]

end Brent.Paper2.Spectral.InvariantGraph
