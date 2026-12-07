import Brent.Paper2.Nonlinear.PhysicalSource
import Mathlib.Tactic.Ring

/-! The original source160 polynomial gauge differs from the physical
source by fixed row and column signs. The archive coefficient comparison
is external provenance; the following identities prove the corresponding
coordinate transport over an arbitrary coefficient field. -/
namespace Brent.Paper2.Nonlinear.ArchiveCoordinateGauge

open PhysicalSource

variable {K : Type*} [Field K]

def rowSign (i : Fin 8) : K :=
  if i.val = 4 ∨ i.val = 5 then -1 else 1

def colSign (j : Fin 8) : K :=
  if j.val = 6 ∨ j.val = 7 then -1 else 1

def rationalRowSign (i : Fin 8) : K :=
  rowSign i * (if i.val < 4 then 1 else -1)

theorem rowSign_sq (i : Fin 8) : (rowSign i : K)^2 = 1 := by
  unfold rowSign
  split <;> simp

theorem colSign_sq (j : Fin 8) : (colSign j : K)^2 = 1 := by
  unfold colSign
  split <;> simp

theorem sourceDen_flip (b : Base K) :
    sourceDen (flip b) = -sourceDen b := by
  simp [sourceDen, flip, k] <;> ring

/-- Archive row-major polynomial entry, after its fixed sign transport.
The coefficients are compared against the actual archived sparse lists
by the independent source-coefficient verifier. -/
def archivePolynomial (b : Base K) (h : Fin 4) : M8 (K:=K) :=
  fun i j => rowSign i * graded b h Hpoly i j * colSign j

def archiveRational (b : Base K) (h : Fin 4) : M8 (K:=K) :=
  fun i j => archivePolynomial b h i j / sourceDen b

/-- The lower block changes the source denominator's sign as well.
Do not silently apply the polynomial gauge to a rational source. -/
theorem archive_rational_binding (b : Base K) (h : Fin 4) (i j : Fin 8) :
    archiveRational b h i j =
      rationalRowSign i * graded b h H i j * colSign j := by
  unfold archiveRational archivePolynomial rationalRowSign graded
  by_cases hs : (i.val/4+j.val/4)%2=h.val/2
  · by_cases hi : i.val<4
    · simp only [if_pos hs, if_pos hi, H, mul_one, div_eq_mul_inv]
      ring
    · simp only [if_pos hs, if_neg hi, H, sourceDen_flip, div_eq_mul_inv, inv_neg]
      ring
  · simp [hs]

/-- Recovery of the untransported physical polynomial entry. -/
theorem physical_polynomial_recovered (b : Base K) (h : Fin 4) (i j : Fin 8) :
    rowSign i * archivePolynomial b h i j * colSign j =
      graded b h Hpoly i j := by
  unfold archivePolynomial
  have hr := rowSign_sq (K:=K) i
  have hc := colSign_sq (K:=K) j
  calc
    _ = (rowSign i : K)^2 * graded b h Hpoly i j * (colSign j : K)^2 := by ring
    _ = _ := by rw [hr,hc,one_mul,mul_one]

end Brent.Paper2.Nonlinear.ArchiveCoordinateGauge
