import Brent.Paper2.Ambient.NormalSlice
import Brent.Formal.FormalInverse

/-! Exact normal division and the first normal coefficients.
The full matrix D exists from the vanishing identity on the source;
its constant matrix is the projected normal Jacobian, independent
of the choice of division coefficients. -/
namespace Brent.Paper2.Ambient.NormalCoefficients
open NormalSlice Brent.Formal MvPowerSeries
open scoped BigOperators

section Span
variable {R ν : Type*} [CommRing R] [Fintype ν] [DecidableEq ν]

def combinationIdeal (n : ν → R) : Ideal R where
  carrier := {x | ∃ c : ν → R, x=∑ j, c j*n j}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a+b,?_⟩
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro a x ⟨c,rfl⟩
    refine ⟨fun j => a*c j,?_⟩
    simp [smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem combination_of_mem (n : ν → R) (x : R)
    (hx : x∈Closure.equationsIdeal n) :
    ∃ c : ν → R, x=∑ j, c j*n j := by
  have hle : Closure.equationsIdeal n ≤ combinationIdeal n := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change ∃ c : ν → R, n j=∑ i, c i*n i
    refine ⟨Pi.single j 1,?_⟩
    simp [Pi.single_apply,Finset.sum_ite_eq']
  exact hle hx

end Span

section Series
variable {k σ ν ι : Type} [CommRing k] [Fintype σ] [Fintype ν] [DecidableEq ν]
  [DecidableEq σ]

theorem normal_division (f : ι → MvPowerSeries (σ ⊕ ν) k)
    (hf : ∀ i, restrict (f i)=0) :
    ∃ D : Matrix ι ν (MvPowerSeries (σ ⊕ ν) k),
      D.mulVec (normal (k:=k) (σ:=σ) (ν:=ν))=f := by
  classical
  choose c hc using fun i =>
    combination_of_mem (normal (k:=k) (σ:=σ) (ν:=ν)) (f i)
      (mem_normal_of_restrict_zero (f i) (hf i))
  refine ⟨fun i j => c i j,?_⟩
  funext i
  exact (hc i).symm

theorem coefficient_mul_normal (f : MvPowerSeries (σ ⊕ ν) k) (j l : ν) :
    coeff (Finsupp.single (Sum.inr l) 1)
      (f*normal (k:=k) (σ:=σ) j) =
      if j=l then constantCoeff f else 0 := by
  classical
  unfold normal
  rw [MvPowerSeries.X,MvPowerSeries.coeff_mul_monomial]
  by_cases h : j=l
  · subst j
    simp [coeff_zero_eq_constantCoeff_apply]
  · have hn : ¬ Finsupp.single (Sum.inr j : σ ⊕ ν) 1 ≤
          Finsupp.single (Sum.inr l : σ ⊕ ν) 1 := by
      intro hh
      have ht := hh (Sum.inr j)
      simp [Finsupp.single_apply,h,Ne.symm h] at ht
    simp [hn,h]

theorem constant_matrix (f : ι → MvPowerSeries (σ ⊕ ν) k)
    (D : Matrix ι ν (MvPowerSeries (σ ⊕ ν) k))
    (hD : D.mulVec (normal (k:=k) (σ:=σ) (ν:=ν))=f) :
    D.map constantCoeff =
      fun i j => coeff (Finsupp.single (Sum.inr j) 1) (f i) := by
  classical
  ext i j
  rw [← hD]
  simp only [Matrix.map_apply,Matrix.mulVec,dotProduct,map_sum,
    coefficient_mul_normal]
  simp

end Series
end Brent.Paper2.Ambient.NormalCoefficients
