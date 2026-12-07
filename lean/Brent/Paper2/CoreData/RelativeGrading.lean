import Brent.Paper2.CoreData.RelativeGrade0
import Brent.Paper2.CoreData.RelativeGrade1
import Brent.Paper2.CoreData.RelativeGrade2
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Exact invariant term pairing. The combined tensor action is the
identity on each aggregate after permutation; it is not inferred from
the three projective squares alone. -/
namespace Brent.Paper2.ActualCore.RelativeGrade
open scoped BigOperators

theorem squares_product : d0*d1*d2=1 := by decide
theorem scales_product : ∀ g : Fin 2, ∀ s : Fin 8, w0 g s*w1 g s*w2 g s=1 := by decide

def swapEquiv (g : Fin 2) : Fin 8 ≃ Fin 8 where
  toFun := swap g
  invFun := swap g
  left_inv := swap_square g
  right_inv := swap_square g

theorem term_product (g : Fin 2) (s i j k : Fin 8) :
    M0.mulVec (vec g s .u) i*M1.mulVec (vec g s .v) j*M2.mulVec (vec g s .w) k =
      vec g (swap g s) .u i*vec g (swap g s) .v j*vec g (swap g s) .w k := by
  rw [binding0,binding1,binding2]
  calc
    _ = (w0 g s*w1 g s*w2 g s)*
      (vec g (swap g s) .u i*vec g (swap g s) .v j*vec g (swap g s) .w k) := by ring
    _ = _ := by rw [scales_product,one_mul]

theorem aggregate_invariant (g : Fin 2) (i j k : Fin 8) :
    (∑ s : Fin 8,
      M0.mulVec (vec g s .u) i*M1.mulVec (vec g s .v) j*M2.mulVec (vec g s .w) k) =
    ∑ s : Fin 8, vec g s .u i*vec g s .v j*vec g s .w k := by
  simp_rw [term_product]
  exact (swapEquiv g).sum_comp (fun s => vec g s .u i*vec g s .v j*vec g s .w k)

/-- Normalize a projective involution after adjoining its square root. -/
theorem split_square {K : Type*} [Field K] (f : Rat →+* K)
    (M : Matrix (Fin 8) (Fin 8) Rat) (d : Rat) (t : K)
    (ht : t≠0) (hroot : t*t=f d)
    (hM : M*M=d • (1 : Matrix (Fin 8) (Fin 8) Rat)) :
    (t⁻¹ • M.map f)*(t⁻¹ • M.map f)=1 := by
  have hm : M.map f*M.map f=f d • (1 : Matrix (Fin 8) (Fin 8) K) := by
    simpa [Matrix.map_mul,Matrix.map_smul] using
      congrArg (fun A : Matrix (Fin 8) (Fin 8) Rat => A.map f) hM
  rw [Matrix.smul_mul,Matrix.mul_smul,hm,smul_smul,smul_smul,← hroot]
  have ht' : t⁻¹*(t⁻¹*(t*t))=1 := by field_simp
  rw [ht',one_smul]

end Brent.Paper2.ActualCore.RelativeGrade
