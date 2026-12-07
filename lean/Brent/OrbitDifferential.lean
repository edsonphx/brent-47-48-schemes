import Brent.VertexCoefficients
import Mathlib.Tactic.FinCases

/-! Algebraic kernel certificates for the symmetry directions of a Brent
decomposition. The vertex argument also applies to an integral representative
whose tensor is a scalar multiple of matrix multiplication. -/
namespace Brent.Decomposition
open scoped BigOperators

variable {R α ι : Type*} [CommRing R] [DecidableEq α] [Fintype ι]

/-- A matrix-unit change of basis annihilates the differential, including
when the represented multiplication tensor has been scaled. -/
theorem vertexUnitCoefficient_differential
    (p : Decomposition R α ι) (q : R)
    (hp : ∀ a b c, p.entry a b c = q * matrixMultiplicationEntry R a b c)
    (g : Fin 3) (i j : α) (a b c : α × α) :
    (∑ s, (p.vertexUnitCoefficient g i j s .u a.1 a.2 * p.v s b * p.w s c +
      p.u s a * p.vertexUnitCoefficient g i j s .v b.1 b.2 * p.w s c +
      p.u s a * p.v s b * p.vertexUnitCoefficient g i j s .w c.1 c.2)) = 0 := by
  fin_cases g <;> dsimp only
  · have he :
        (∑ s, (p.vertexUnitCoefficient 0 i j s .u a.1 a.2 * p.v s b * p.w s c +
          p.u s a * p.vertexUnitCoefficient 0 i j s .v b.1 b.2 * p.w s c +
          p.u s a * p.v s b * p.vertexUnitCoefficient 0 i j s .w c.1 c.2)) =
        (if a.1 = j then p.entry (i, a.2) b c else 0) -
          (if c.1 = i then p.entry a b (j, c.2) else 0) := by
      by_cases ha : a.1 = j <;> by_cases hc : c.1 = i <;>
        simp [vertexUnitCoefficient, entry, ha, hc, Finset.sum_add_distrib,
          sub_eq_add_neg]
    refine he.trans ?_
    rw [hp, hp]
    clear he hp
    by_cases ha : a.1 = j <;> by_cases hc : c.1 = i <;>
      simp_all [matrixMultiplicationEntry, eq_comm]
  · have he :
        (∑ s, (p.vertexUnitCoefficient 1 i j s .u a.1 a.2 * p.v s b * p.w s c +
          p.u s a * p.vertexUnitCoefficient 1 i j s .v b.1 b.2 * p.w s c +
          p.u s a * p.v s b * p.vertexUnitCoefficient 1 i j s .w c.1 c.2)) =
        -(if a.2 = i then p.entry (a.1, j) b c else 0) +
          (if b.1 = j then p.entry a (i, b.2) c else 0) := by
      by_cases ha : a.2 = i <;> by_cases hb : b.1 = j <;>
        simp [vertexUnitCoefficient, entry, ha, hb, Finset.sum_add_distrib]
    refine he.trans ?_
    rw [hp, hp]
    clear he hp
    by_cases ha : a.2 = i <;> by_cases hb : b.1 = j <;>
      simp_all [matrixMultiplicationEntry, eq_comm]
  · have he :
        (∑ s, (p.vertexUnitCoefficient 2 i j s .u a.1 a.2 * p.v s b * p.w s c +
          p.u s a * p.vertexUnitCoefficient 2 i j s .v b.1 b.2 * p.w s c +
          p.u s a * p.v s b * p.vertexUnitCoefficient 2 i j s .w c.1 c.2)) =
        -(if b.2 = i then p.entry a (b.1, j) c else 0) +
          (if c.2 = j then p.entry a b (c.1, i) else 0) := by
      by_cases hb : b.2 = i <;> by_cases hc : c.2 = j <;>
        simp [vertexUnitCoefficient, entry, hb, hc, Finset.sum_add_distrib]
    refine he.trans ?_
    rw [hp, hp]
    clear he hp
    by_cases hb : b.2 = i <;> by_cases hc : c.2 = j <;>
      simp_all [matrixMultiplicationEntry, eq_comm]

omit [DecidableEq α] in
/-- Rescaling the two inputs of each summand and inversely rescaling its
output preserves every tensor entry to first order. -/
theorem rescaling_differential
    (p : Decomposition R α ι) (u v : ι → R) (a b c : α × α) :
    (∑ s, ((u s * p.u s a) * p.v s b * p.w s c +
      p.u s a * (v s * p.v s b) * p.w s c +
      p.u s a * p.v s b * (-(u s + v s) * p.w s c))) = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  ring

end Brent.Decomposition
