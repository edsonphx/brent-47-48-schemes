import Brent.Paper2.Nonlinear.ReceivingMap
import Brent.Paper2.Boundary

/-! Exact zero-boundary plane. These identities prove that the
four-slot correction drops out before specializing any base
coordinate, even if its generic rational formula is expensive. -/
namespace Brent.Paper2.Nonlinear.Receiving
open scoped BigOperators
variable {K : Type*} [Field K]
abbrev B2 := Matrix (Fin 2) (Fin 2) K
def evenB (A c x y : K) : B2 (K := K) := !![y+c*x,A*x;x,y]
def vertexJ (A : K) : B2 (K := K) := !![0,-A;1,0]
def vertexJinv (A : K) : B2 (K := K) := !![0,1;-1/A,0]
def reflectedV (A c x y av bv : K) : B2 (K := K) :=
  (1+av) • (1 : B2 (K := K))+bv • evenB A c x y
def zeroAe (A c x y av bv : K) : B2 (K := K) :=
  let v := reflectedV A c x y av bv
  vertexJinv A*((det v)⁻¹ • adj v-1)
theorem zero_plane (A c x y av bv : K) (hA : A≠0) :
    let a := zeroAe A c x y av bv
    a 0 0+a 1 1=0 ∧ c*a 0 0+a 0 1+A*a 1 0=0 := by
  dsimp [zeroAe,vertexJinv,reflectedV,evenB,adj,det]
  constructor <;>
    simp [Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;>
    field_simp [hA] <;> ring
theorem zero_odd_scalar (z h av bv : K)
    (hl : 1+2*av+z*h*bv/(z+1)≠0) :
    1+(-2*av-z*h*bv/(z+1))/(1+2*av+z*h*bv/(z+1))=
      (1+2*av+z*h*bv/(z+1))⁻¹ := by
  field_simp [hl] <;> ring
theorem zero_odd_vertex (N : B2 (K := K)) (lv : K) (hl : lv≠0) :
    lv⁻¹ • adj (1-N)-(lv⁻¹-1) • (lv⁻¹ • adj N)=
      lv⁻¹ • (1-lv⁻¹ • adj N) := by
  have h : adj (1-N)=1-adj N := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adj,Matrix.one_apply] <;> ring
  rw [h]
  ext i j
  simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring
end Brent.Paper2.Nonlinear.Receiving
