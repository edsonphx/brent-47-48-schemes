import Brent.Paper2.Ambient.QSeriesUniqueness
import Brent.Paper2.Ambient.QSeriesRational
import Brent.Paper2.Closure

/-! A causal linear differential system over any Q-algebra has a
fundamental matrix with identity constant term. Its unit property
gives an all-orders equivalence of residual ideals, not merely a
bijection on field-valued solutions. -/
namespace Brent.Paper2.Ambient.FundamentalMatrix
open PowerSeries QSeriesODE QSeriesRational QSeriesIntegral QSeriesUniqueness
open scoped BigOperators

variable {K I : Type*} [CommRing K] [Algebra Rat K]
  [Fintype I] [DecidableEq I]
abbrev PS := PowerSeries K
abbrev Mat := Matrix I I (PowerSeries K)

noncomputable def field (A : Mat (K:=K) (I:=I)) : State K I → State K I := A.mulVec

theorem causal (A : Mat (K:=K) (I:=I)) : Causal (field A) := by
  intro n x y h i m hm
  simp only [field,Matrix.mulVec,dotProduct,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_close (fun _ _ => rfl) (h j) m hm

def axis (j : I) (i : I) : K := if i=j then 1 else 0

noncomputable def fundamental (A : Mat (K:=K) (I:=I)) : Mat (K:=K) (I:=I) :=
  fun i j => solution (field A) (axis j) i

theorem initial (A : Mat (K:=K) (I:=I)) :
    (fundamental A).map constantCoeff=1 := by
  ext i j
  have h := congrFun (solution_fixed (field A) (causal A) (axis j)) i
  change constantCoeff (solution (field A) (axis j) i)=_
  rw [h]
  simp [step,axis,Matrix.one_apply]

theorem derivative_entry (A : Mat (K:=K) (I:=I)) (i j : I) :
    (fundamental A i j).derivativeFun=(A*fundamental A) i j := by
  have h := congrFun (solution_fixed (field A) (causal A) (axis j)) i
  change (solution (field A) (axis j) i).derivativeFun=_
  conv_lhs => rw [h]
  simp [step,PowerSeries.derivativeFun_add,PowerSeries.derivativeFun_C,
    derivative_integrate,field,Matrix.mulVec,dotProduct,Matrix.mul_apply,fundamental]

theorem unit (A : Mat (K:=K) (I:=I)) : IsUnit (fundamental A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,RingHom.mapMatrix_apply,initial,Matrix.det_one]
  exact isUnit_one

noncomputable def lifted (a : I → K) : I → PowerSeries K := fun i => C (a i)

theorem fundamental_solution (A : Mat (K:=K) (I:=I)) (a : I → K)
    (z : State K I) (h0 : ∀ i, coeff 0 (z i)=a i)
    (hd : ∀ i, (z i).derivativeFun=A.mulVec z i) :
    z=(fundamental A).mulVec (lifted a) := by
  apply initial_value_unique (field A) (causal A) a z _
  · exact h0
  · intro i
    rw [coeff_zero_eq_constantCoeff_apply]
    have h : constantCoeff ((fundamental A).mulVec (lifted a) i)=
        ((fundamental A).map constantCoeff).mulVec a i := by
      simp [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,lifted]
    rw [h,initial,Matrix.one_mulVec]
  · exact hd
  · intro i
    change (PowerSeries.derivative K (∑ j, fundamental A i j*C (a j)))=_
    rw [map_sum]
    change (∑ j, (fundamental A i j*C (a j)).derivativeFun)=_
    simp only [PowerSeries.derivativeFun_mul,smul_eq_mul,PowerSeries.derivativeFun_C,
      mul_zero,zero_add,derivative_entry]
    change _=A.mulVec ((fundamental A).mulVec (lifted a)) i
    rw [Matrix.mulVec_mulVec]
    simp only [field,Matrix.mulVec,dotProduct,lifted]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem equationsIdeal_unit_matrix {R : Type*} [CommRing R]
    (M : Matrix I I R) (hM : IsUnit M) (a : I → R) :
    Closure.equationsIdeal (M.mulVec a)=Closure.equationsIdeal a := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Closure.matrix_combination_mem _ _ _ (Closure.mem_equationsIdeal a) i
  · obtain ⟨u,hu⟩ := hM
    have he : a=(↑u⁻¹ : Matrix I I R).mulVec (M.mulVec a) := by
      rw [Matrix.mulVec_mulVec,← hu,Units.inv_mul,Matrix.one_mulVec]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [congrFun he i]
    exact Closure.matrix_combination_mem _ _ _
      (Closure.mem_equationsIdeal (M.mulVec a)) i

theorem ideal_transport (A : Mat (K:=K) (I:=I)) (a : I → K)
    (z : State K I) (h0 : ∀ i, coeff 0 (z i)=a i)
    (hd : ∀ i, (z i).derivativeFun=A.mulVec z i) :
    Closure.equationsIdeal z=Closure.equationsIdeal (lifted a) := by
  rw [fundamental_solution A a z h0 hd]
  exact equationsIdeal_unit_matrix _ (unit A) _

end Brent.Paper2.Ambient.FundamentalMatrix
