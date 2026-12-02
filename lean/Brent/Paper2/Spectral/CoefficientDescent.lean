import Brent.Paper2.Ambient.NormalCoefficients
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Coefficientwise faithful descent of the exact spectral ideal
membership. A splitting field is used only to construct the graph.
An arbitrary linear retraction onto the ground field transports
the coefficients of the membership equation back. It is not a
ring homomorphism and is not required to preserve products of two
extension-valued coefficients. -/
namespace Brent.Paper2.Spectral.CoefficientDescent
open MvPowerSeries
open scoped BigOperators

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]
abbrev PS (σ k : Type*) [CommRing k] := MvPowerSeries σ k

noncomputable def descend (l : K →ₗ[k] k) :
    PS σ K →ₗ[k] PS σ k where
  toFun f := fun m => l (coeff m f)
  map_add' f g := by
    ext m
    change l (coeff m (f+g))=l (coeff m f)+l (coeff m g)
    rw [map_add,map_add]
  map_smul' r f := by
    ext m
    -- Both series scalar actions and the coefficient projection are pointwise.
    change l (r • coeff m f)=r • l (coeff m f)
    exact l.map_smul r _

@[simp] theorem coeff_descend (l : K →ₗ[k] k) (f : PS σ K) (m : σ →₀ Nat) :
    coeff m (descend l f)=l (coeff m f) := rfl

theorem retraction_exists :
    ∃ l : K →ₗ[k] k, ∀ r : k, l (algebraMap k K r)=r := by
  let f : k →ₗ[k] K := Algebra.linearMap k K
  have h : LinearMap.ker f=⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap k K))
  obtain ⟨l,hl⟩ := f.exists_leftInverse_of_injective h
  exact ⟨l,fun r => LinearMap.congr_fun hl r⟩

theorem descend_map (l : K →ₗ[k] k)
    (hl : ∀ r : k, l (algebraMap k K r)=r) (f : PS σ k) :
    descend l (MvPowerSeries.map (algebraMap k K) f)=f := by
  ext m
  simp [coeff_descend,coeff_map,hl]

theorem descend_mul_base (l : K →ₗ[k] k)
    (f : PS σ k) (g : PS σ K) :
    descend l (MvPowerSeries.map (algebraMap k K) f*g)=f*descend l g := by
  classical
  ext m
  rw [coeff_descend,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_map,coeff_descend]
  change l (algebraMap k K (coeff a.1 f)*coeff a.2 g)=_
  rw [← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul]

theorem descend_mul_base_right (l : K →ₗ[k] k)
    (f : PS σ k) (g : PS σ K) :
    descend l (g*MvPowerSeries.map (algebraMap k K) f)=descend l g*f := by
  rw [mul_comm,descend_mul_base,mul_comm f]

theorem descend_constant (l : K →ₗ[k] k) (g : PS σ K) :
    constantCoeff (descend l g)=l (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply,← coeff_zero_eq_constantCoeff_apply,coeff_descend]

/-- The coefficient matrix, including its exact prescribed marked
value, descends through any field extension. This gives membership
over Q, not just after adjoining the three square roots. -/
theorem matrix_membership {ι ν : Type*} [Fintype ν]
    (f : ι → PS σ k) (sel : ν → ι)
    (L : Matrix ι ν (PS σ K)) (L₀ : Matrix ι ν k)
    (hL : ∀ i, MvPowerSeries.map (algebraMap k K) (f i)=
      L.mulVec (fun j => MvPowerSeries.map (algebraMap k K) (f (sel j))) i)
    (hL₀ : ∀ i j, constantCoeff (L i j)=algebraMap k K (L₀ i j)) :
    ∃ L' : Matrix ι ν (PS σ k),
      (∀ i, f i=L'.mulVec (f ∘ sel) i) ∧ L'.map constantCoeff=L₀ := by
  obtain ⟨l,hl⟩ := retraction_exists (k:=k) (K:=K)
  refine ⟨L.map (descend l),?_,?_⟩
  · intro i
    have h := congrArg (descend l) (hL i)
    rw [descend_map l hl] at h
    simpa only [Matrix.mulVec,dotProduct,map_sum,descend_mul_base_right,
      Matrix.map_apply,Function.comp_apply] using h
  · ext i j
    rw [Matrix.map_apply,Matrix.map_apply,descend_constant,hL₀,hl]

end Brent.Paper2.Spectral.CoefficientDescent
