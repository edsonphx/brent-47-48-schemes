import Brent.Paper2.Graph.MarkedBaseLines

/-! The marked six-by-six coordinate Jacobian is derived from the
actual line fractions. Its explicit inverse avoids a permutation
determinant expansion in the certificate checker. -/
namespace Brent.Paper2.Graph.MarkedBaseLines
open Polynomial

def jacobian : Matrix (Fin 6) (Fin 6) Rat :=
  !![1/2,0,0,0,0,0; 1/2,0,1/2,1,0,0; 0,0,0,0,0,-1/2;
     0,0,0,1,0,0; 1/2,1,1,0,0,0; 0,0,0,0,1,0]

def jacInv : Matrix (Fin 6) (Fin 6) Rat :=
  !![2,0,0,0,0,0; 1,-2,0,2,1,0; -2,2,0,-2,0,0;
     0,0,0,1,0,0; 0,0,0,0,0,1; 0,0,-2,0,0,0]

/-- The exact first derivative of each original coordinate line. -/
theorem derivative_line (j i : Fin 6) :
    (line j i).derivative = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [line,h]

private theorem mark_zero : mark 0=1 := rfl
private theorem mark_one : mark 1=1 := rfl
private theorem mark_two : mark 2=1 := rfl
private theorem mark_three : mark 3=1 := rfl
private theorem mark_four : mark 4=0 := rfl
private theorem mark_five : mark 5= -2 := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem denominators_nonzero (j i : Fin 6) : (den j i).eval 0≠0 := by
  fin_cases j <;> fin_cases i <;>
    norm_num [den,lineG1,lineQ,lineK,lineZ,linePencil,eval_line,coordinate,
      mark_zero,mark_one,mark_two,mark_three,mark_four,mark_five,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,
      Fin.reduceFinMk,Fin.reduceEq,Fin.ext_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem jacobian_binding (i j : Fin 6) : slope j i=jacobian i j := by
  fin_cases j <;> fin_cases i <;>
    norm_num [slope,num,den,lineG0,lineG1,lineQ,lineK,lineZ,linePencil,
      eval_line,coordinate,derivative_line,jacobian,
      mark_zero,mark_one,mark_two,mark_three,mark_four,mark_five,
      Polynomial.derivative_add,Polynomial.derivative_sub,
      Polynomial.derivative_mul,Polynomial.derivative_pow,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,
      Fin.reduceFinMk,Fin.reduceEq,Fin.ext_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ i j : Fin 6,
    (jacobian*jacInv) i j=(1 : Matrix (Fin 6) (Fin 6) Rat) i j ∧
    (jacInv*jacobian) i j=(1 : Matrix (Fin 6) (Fin 6) Rat) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jacobian,jacInv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const,
      Fin.reduceFinMk,Fin.reduceEq]

def jacUnit : (Matrix (Fin 6) (Fin 6) Rat)ˣ where
  val := jacobian
  inv := jacInv
  val_inv := Matrix.ext fun i j => (inverse_entries i j).1
  inv_val := Matrix.ext fun i j => (inverse_entries i j).2

theorem marked_jacobian_isUnit :
    IsUnit (Matrix.of (fun i j : Fin 6 => slope j i)) := by
  have h : Matrix.of (fun i j : Fin 6 => slope j i)=jacobian :=
    Matrix.ext jacobian_binding
  rw [h]
  exact jacUnit.isUnit

end Brent.Paper2.Graph.MarkedBaseLines
