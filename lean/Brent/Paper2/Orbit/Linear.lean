import Brent.Paper2.Jacobian
import Brent.Paper2.Orbit.CoefficientKernel

/-! Orbit differential and tangent inclusion, independent of numerical ranks. -/
namespace Brent.Paper2.BinaryScheme
open Brent.Paper2.Orbit
open scoped BigOperators

section OrbitDifferential
variable {K : Type*} [Field K] {r : Nat}

noncomputable def orbitDifferential (d : Decomposition K Vertex (Fin r)) :
    (Generator r → K) →ₗ[K] (Variable Vertex (Fin r) → K) :=
  Matrix.mulVecLin (fun x g => coefficient d g x)

theorem orbitDifferential_range (d : Decomposition K Vertex (Fin r)) :
    LinearMap.range (orbitDifferential d) =
      Submodule.span K (Set.range (coefficient d)) := by
  unfold orbitDifferential
  exact Matrix.range_mulVecLin _

theorem coefficient_mem_tangent (d : Decomposition K Vertex (Fin r))
    (hd : d.Solves) (g : Generator r) :
    coefficient d g ∈ LinearMap.ker (differential d) := by
  let v : Decomposition K Vertex (Fin r) :=
    ⟨fun s a => coefficient d g (s,.u,a),
     fun s a => coefficient d g (s,.v,a),
     fun s a => coefficient d g (s,.w,a)⟩
  have hv : v.coordinates = coefficient d g := by
    funext x
    rcases x with ⟨s,m,a⟩
    cases m <;> rfl
  apply LinearMap.mem_ker.mpr
  funext e
  change ∑ x, d.jacobianColumn x e.1 e.2.1 e.2.2 * coefficient d g x = 0
  simp_rw [← hv, mul_comm (d.jacobianColumn _ _ _ _)]
  rw [← Decomposition.jacobianEntry_eq_sum]
  have h := coefficient_differential d 1
    (fun a b c => by rw [one_mul]; exact hd a b c) g e.1 e.2.1 e.2.2
  rw [Decomposition.jacobianEntry]
  convert h using 1
  apply Finset.sum_congr rfl
  intro s _
  dsimp [v]
  ring

theorem orbit_range_le_tangent (d : Decomposition K Vertex (Fin r)) (hd : d.Solves) :
    LinearMap.range (orbitDifferential d) ≤ LinearMap.ker (differential d) := by
  rw [orbitDifferential_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact coefficient_mem_tangent d hd g

end OrbitDifferential

end Brent.Paper2.BinaryScheme
