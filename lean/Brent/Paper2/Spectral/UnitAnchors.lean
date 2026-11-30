import Mathlib.Tactic

/-! Rank-one factor recovery with unit anchors, over arbitrary commutative
rings. In particular these formulas do not use cancellation by a merely
nonzero element of an Artin ring. -/
namespace Brent.Paper2.Spectral.UnitAnchors

variable {R A B C : Type*} [CommRing R]

def tensor (a : A → R) (b : B → R) (c : C → R) (i : A) (j : B) (k : C) :=
  a i * b j * c k

theorem cancel_unit_right (u : Rˣ) (x y : R)
    (h : x * (u : R) = y * (u : R)) : x = y := by
  have hh := congrArg (fun z : R => z * (↑u⁻¹ : R)) h
  simpa [mul_assoc] using hh

/-- Reconstruct normalized factors by three coordinate slices. The third
anchor is supplied as a unit, not selected by a nonconstructive field
division. -/
def first (T : A → B → C → R) (j₀ : B) (k₀ : C)
    (u v : Rˣ) (i : A) : R :=
  T i j₀ k₀ * (↑v⁻¹ : R) * (↑u⁻¹ : R)

def second (T : A → B → C → R) (i₀ : A) (k₀ : C)
    (u w : Rˣ) (j : B) : R :=
  T i₀ j k₀ * (↑w⁻¹ : R) * (↑u⁻¹ : R)

def third (T : A → B → C → R) (i₀ : A) (j₀ : B)
    (v w : Rˣ) (k : C) : R :=
  T i₀ j₀ k * (↑v⁻¹ : R) * (↑w⁻¹ : R)

theorem first_recover (a : A → R) (b : B → R) (c : C → R)
    (j₀ : B) (k₀ : C) (u v : Rˣ)
    (hb : b j₀ = v) (hc : c k₀ = u) :
    first (tensor a b c) j₀ k₀ u v = a := by
  funext i
  simp only [first,tensor,hb,hc]
  calc
    _ = a i * ((v : R)*(↑v⁻¹ : R))*((u : R)*(↑u⁻¹ : R)) := by ring
    _ = a i := by simp

theorem second_recover (a : A → R) (b : B → R) (c : C → R)
    (i₀ : A) (k₀ : C) (u w : Rˣ)
    (ha : a i₀ = w) (hc : c k₀ = u) :
    second (tensor a b c) i₀ k₀ u w = b := by
  funext j
  simp only [second,tensor,ha,hc]
  calc
    _ = b j * ((w : R)*(↑w⁻¹ : R))*((u : R)*(↑u⁻¹ : R)) := by ring
    _ = b j := by simp

theorem third_recover (a : A → R) (b : B → R) (c : C → R)
    (i₀ : A) (j₀ : B) (v w : Rˣ)
    (ha : a i₀ = v) (hb : b j₀ = w) :
    third (tensor a b c) i₀ j₀ v w = c := by
  funext k
  simp only [third,tensor,ha,hb]
  calc
    _ = c k * ((v : R)*(↑v⁻¹ : R))*((w : R)*(↑w⁻¹ : R)) := by ring
    _ = c k := by simp

/-- Ordered factors with the two prescribed anchors are unique even
over a nonreduced ring, provided one third-factor coordinate is a unit. -/
theorem anchored_unique (a a' : A → R) (b b' : B → R) (c c' : C → R)
    (i₀ : A) (j₀ : B) (k₀ : C) (v w u : Rˣ)
    (ha : a i₀ = v) (ha' : a' i₀ = v)
    (hb : b j₀ = w) (hb' : b' j₀ = w)
    (hc : c k₀ = u) (h : tensor a b c = tensor a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hcc : c = c' := by
    rw [← third_recover a b c i₀ j₀ v w ha hb,h]
    exact third_recover a' b' c' i₀ j₀ v w ha' hb'
  have hc' : c' k₀ = u := by rw [← hcc,hc]
  refine ⟨?_,?_,hcc⟩
  · rw [← first_recover a b c j₀ k₀ u w hb hc,h]
    exact first_recover a' b' c' j₀ k₀ u w hb' hc'
  · rw [← second_recover a b c i₀ k₀ u v ha hc,h]
    exact second_recover a' b' c' i₀ k₀ u v ha' hc'

end Brent.Paper2.Spectral.UnitAnchors
