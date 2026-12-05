import Brent.Paper2.Nonlinear.VertexBinding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Undo the certified column denominators and the primitive
normalization. This is the vertex relation used in the receiving
source, not merely its specialization at the rational anchor. -/
namespace Brent.Paper2.Nonlinear.Vertex
open scoped BigOperators
open Base
variable {K : Type*} [Field K]

def graph (b : Base K) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => b.E i j/b.L j
def reflected (b : Base K) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => b.Eprime i j/(b.M*b.L j)
def mix (b : Base K) : Matrix (Fin 2) (Fin 2) K :=
  b.delta⁻¹ • b.V

theorem binding (b : Base K) (hd : b.delta≠0) (hm : b.M≠0)
    (hL : ∀ j, b.L j≠0) :
    mix b*reflected b=(mix b-1)*graph b := by
  have hv := cleared_binding b
  ext i j
  have he := congrFun (congrFun hv i) j
  simp only [Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at he
  simp only [mix,reflected,graph,Matrix.mul_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,sub_mul]
  rw [Finset.sum_sub_distrib]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hh := he
  rw [Fin.sum_univ_two] at hh
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  field_simp [hd,hm,hL j]
  linear_combination -hh

end Brent.Paper2.Nonlinear.Vertex
