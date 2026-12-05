import Brent.Paper2.Spectral.Recovery
import Brent.Paper2.Spectral.Marked.Bindings
import Brent.Paper2.CoreData.Section

/-! Ordered rank-one recovery with two prescribed anchors over a
commutative ring. Only inverses of explicitly supplied units are used.
The normalization preserves the whole tensor, including nilpotents. -/
namespace Brent.Paper2.Geometry.AnchoredRecovery
open scoped BigOperators

variable {R I J K : Type*} [CommRing R]

def firstScale (a α : Rˣ) : Rˣ := α * a⁻¹
def secondScale (b β : Rˣ) : Rˣ := β * b⁻¹

def normalizeU (a α : Rˣ) (u : I → R) : I → R :=
  fun i => (firstScale a α : R) * u i

def normalizeV (b β : Rˣ) (v : J → R) : J → R :=
  fun j => (secondScale b β : R) * v j

def normalizeW (a α b β : Rˣ) (w : K → R) : K → R :=
  fun k => (↑(firstScale a α * secondScale b β)⁻¹ : R) * w k

theorem first_anchor (a α : Rˣ) (u : I → R) (i : I)
    (ha : u i = (a : R)) : normalizeU a α u i = (α : R) := by
  rw [normalizeU,ha]
  simp [firstScale,mul_assoc]

theorem second_anchor (b β : Rˣ) (v : J → R) (j : J)
    (hb : v j = (b : R)) : normalizeV b β v j = (β : R) := by
  rw [normalizeV,hb]
  simp [secondScale,mul_assoc]

theorem term_preserved (a α b β : Rˣ)
    (u : I → R) (v : J → R) (w : K → R)
    (i : I) (j : J) (k : K) :
    normalizeU a α u i * normalizeV b β v j * normalizeW a α b β w k =
      u i * v j * w k := by
  let p := firstScale a α * secondScale b β
  calc
    _ = ((p : R) * (↑p⁻¹ : R)) * (u i * v j * w k) := by
      simp only [normalizeU,normalizeV,normalizeW,p,Units.val_mul]
      ring
    _ = _ := by simp

/-- Explicit reconstruction from a single rank-one tensor, using the
first and second prescribed anchor values. The marked third coordinate
is only a pivot, not an additional normalization condition. -/
def fromTensorU (T : I → J → K → R) (b : J) (c : K)
    (α d : Rˣ) (i : I) : R := (α : R) * T i b c * (↑d⁻¹ : R)

def fromTensorV (T : I → J → K → R) (a : I) (c : K)
    (β d : Rˣ) (j : J) : R := (β : R) * T a j c * (↑d⁻¹ : R)

def fromTensorW (T : I → J → K → R) (a : I) (b : J)
    (α β : Rˣ) (k : K) : R :=
  (↑(α * β)⁻¹ : R) * T a b k

theorem tensor_first_anchor (T : I → J → K → R) (a : I) (b : J) (c : K)
    (α d : Rˣ) (hd : T a b c = (d : R)) :
    fromTensorU T b c α d a = (α : R) := by
  simp [fromTensorU,hd,mul_assoc]

theorem tensor_second_anchor (T : I → J → K → R) (a : I) (b : J) (c : K)
    (β d : Rˣ) (hd : T a b c = (d : R)) :
    fromTensorV T a c β d b = (β : R) := by
  simp [fromTensorV,hd,mul_assoc]

theorem rank_one_pivot_identity (T : I → J → K → R)
    (u : I → R) (v : J → R) (w : K → R)
    (hT : ∀ i j k, T i j k = u i * v j * w k)
    (a i : I) (b j : J) (c k : K) :
    T i b c * T a j c * T a b k = (T a b c)^2 * T i j k := by
  simp only [hT]
  ring

theorem tensor_reconstruction (T : I → J → K → R)
    (a i : I) (b j : J) (c k : K) (α β d : Rˣ)
    (hd : T a b c = (d : R))
    (h : T i b c * T a j c * T a b k = (T a b c)^2 * T i j k) :
    fromTensorU T b c α d i * fromTensorV T a c β d j *
      fromTensorW T a b α β k = T i j k := by
  have hαβ : (α : R) * (β : R) * (↑(α*β)⁻¹ : R) = 1 := by
    have hu : (α*β)*(α*β)⁻¹ = (1 : Rˣ) := by simp
    exact congrArg (fun x : Rˣ => (x : R)) hu
  have hd' : (d : R)^2 * (↑d⁻¹ : R)^2 = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((α : R) * (β : R) * (↑(α*β)⁻¹ : R)) *
        ((T i b c * T a j c * T a b k) * (↑d⁻¹ : R)^2) := by
      unfold fromTensorU fromTensorV fromTensorW
      ring
    _ = T i j k := by
      rw [hαβ,one_mul,h,hd]
      calc
        _ = ((d : R)^2 * (↑d⁻¹ : R)^2) * T i j k := by ring
        _ = _ := by rw [hd',one_mul]

/-- The 32 actual ordered core anchor values are nonzero. This is a
closed rational table check in the corrected five-base section. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem actual_anchor_nonzero :
    ∀ s : Fin 16, ∀ j : Fin 2,
      ActualCore.markFactor (ActualCore.anchor (s,j)) ≠ 0 := by
  intro s
  fin_cases s <;> decide +kernel

end Brent.Paper2.Geometry.AnchoredRecovery
