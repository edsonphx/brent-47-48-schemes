import Brent.Paper2.Orbit.Coefficients
import Brent.OrbitDifferential

/-! The numbered orbit directions are exact Jacobian kernel vectors. This
uses their existing vertex/scaling definition and applies equally to the
original integral representative and to rational decompositions. -/
namespace Brent.Paper2.Orbit
open scoped BigOperators

variable {R : Type*} [CommRing R] {r : Nat}

/-- Every existing orbit generator has zero first-order tensor variation.
The input tensor may be a scalar multiple of matrix multiplication. -/
theorem coefficient_differential
    (p : Decomposition R Vertex (Fin r)) (q : R)
    (hp : ∀ a b c, p.entry a b c = q * matrixMultiplicationEntry R a b c)
    (g : Generator r) (a b c : MatEntry) :
    (∑ s : Fin r,
      (p.v s b * p.w s c * coefficient p g (s, .u, a) +
        p.u s a * p.w s c * coefficient p g (s, .v, b) +
        p.u s a * p.v s b * coefficient p g (s, .w, c))) = 0 := by
  by_cases hg : g.val < 48
  · have h := p.vertexUnitCoefficient_differential q hp
      (Fin.ofNat 3 (g.val / 16)) (Fin.ofNat 4 (g.val / 4))
      (Fin.ofNat 4 g.val) a b c
    calc
      _ = ∑ s : Fin r,
          (p.vertexUnitCoefficient (Fin.ofNat 3 (g.val / 16))
              (Fin.ofNat 4 (g.val / 4)) (Fin.ofNat 4 g.val) s .u a.1 a.2 *
              p.v s b * p.w s c +
            p.u s a * p.vertexUnitCoefficient (Fin.ofNat 3 (g.val / 16))
              (Fin.ofNat 4 (g.val / 4)) (Fin.ofNat 4 g.val) s .v b.1 b.2 *
              p.w s c +
            p.u s a * p.v s b * p.vertexUnitCoefficient
              (Fin.ofNat 3 (g.val / 16)) (Fin.ofNat 4 (g.val / 4))
              (Fin.ofNat 4 g.val) s .w c.1 c.2) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [coefficient, if_pos hg]
        ring
      _ = 0 := h
  · have h := p.rescaling_differential
      (fun s => scalarDirection g s 0) (fun s => scalarDirection g s 1) a b c
    calc
      _ = ∑ s : Fin r,
          ((scalarDirection g s 0 * p.u s a) * p.v s b * p.w s c +
            p.u s a * (scalarDirection g s 1 * p.v s b) * p.w s c +
            p.u s a * p.v s b *
              (-(scalarDirection g s 0 + scalarDirection g s 1) * p.w s c)) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [coefficient, if_neg hg]
        ring
      _ = 0 := h

end Brent.Paper2.Orbit
