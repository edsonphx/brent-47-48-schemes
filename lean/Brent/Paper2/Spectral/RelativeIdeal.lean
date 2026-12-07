import Brent.Paper2.Ambient.NormalCoefficients
import Brent.Paper2.Residual.ActualAnchorRank84
import Brent.Formal.FormalInverse

/-! All-orders spectral ideal closure in formal coordinates.
The source is the 18-coordinate invariant graph chart (with any
number of additional target parameters). Once its 46 selected
normal derivatives are units, every spectral equation has a
regular coefficient expression in those selected equations.
The coefficient matrix at the mark is forced, not chosen by fit. -/
namespace Brent.Paper2.Spectral.RelativeIdeal
open MvPowerSeries Brent.Formal Ambient.NormalSlice Ambient.NormalCoefficients
open scoped BigOperators
variable {K σ ν ι : Type*} [Field K] [Fintype σ] [Fintype ν]
  [DecidableEq σ] [DecidableEq ν] [DecidableEq ι]

abbrev PS := MvPowerSeries (σ ⊕ ν) K

def normalJac (f : ι → PS (σ:=σ) (ν:=ν) (K:=K)) : Matrix ι ν K :=
  fun i j => coeff (Finsupp.single (Sum.inr j) 1) (f i)

theorem exact_membership (f : ι → PS (σ:=σ) (ν:=ν) (K:=K))
    (sel : ν → ι) (hf : ∀ i, restrict (f i)=0)
    (hJ : IsUnit ((normalJac f).submatrix sel id).det) :
    ∃ L : Matrix ι ν (PS (σ:=σ) (ν:=ν) (K:=K)),
      f=L.mulVec (f ∘ sel) ∧
      L.map constantCoeff*((normalJac f).submatrix sel id)=normalJac f := by
  obtain ⟨D,hD⟩ := normal_division f hf
  let P := D.submatrix sel id
  have hconst : D.map constantCoeff=normalJac f :=
    constant_matrix f D hD
  have hP : P.map constantCoeff=(normalJac f).submatrix sel id := by
    ext i j
    exact congrFun (congrFun hconst (sel i)) j
  have hunit : IsUnit P.det := by
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hP]
    exact hJ
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hunit
  let L := D*(↑u⁻¹ : Matrix ν ν (PS (σ:=σ) (ν:=ν) (K:=K)))
  have hp : P.mulVec normal=f ∘ sel := by
    funext i
    exact congrFun hD (sel i)
  have hLP : L*P=D := by
    dsimp [L]
    rw [mul_assoc,← hu,Units.inv_mul,mul_one]
  refine ⟨L,?_,?_⟩
  · rw [← hp,← Matrix.mulVec_mulVec,hLP,hD]
  · have hh := congrArg (fun M : Matrix ι ν (PS (σ:=σ) (ν:=ν) (K:=K)) =>
      M.map constantCoeff) hLP
    rwa [Matrix.map_mul,hP,hconst] at hh

theorem coefficient_at_mark (f : ι → PS (σ:=σ) (ν:=ν) (K:=K))
    (sel : ν → ι) (hf : ∀ i, restrict (f i)=0)
    (hJ : IsUnit ((normalJac f).submatrix sel id).det) :
    ∃ L : Matrix ι ν (PS (σ:=σ) (ν:=ν) (K:=K)),
      f=L.mulVec (f ∘ sel) ∧
      L.map constantCoeff=normalJac f*((normalJac f).submatrix sel id)⁻¹ := by
  obtain ⟨L,hL,hmark⟩ := exact_membership f sel hf hJ
  refine ⟨L,hL,?_⟩
  have h := congrArg (fun A : Matrix ι ν K =>
    A*((normalJac f).submatrix sel id)⁻¹) hmark
  rwa [mul_assoc,Matrix.mul_nonsing_inv _ hJ,mul_one] at h

/-- A change of normal coordinates cancels out of the marked
coefficient matrix. Thus the result agrees with the original
46 physical pivot columns rather than an arbitrary graph frame. -/
theorem normal_change (J : Matrix ι ν K) (B : Matrix ν ν K)
    (sel : ν → ι) (hB : IsUnit B.det)
    (hJ : IsUnit (J.submatrix sel id).det)
    (L : Matrix ι ν K)
    (h : L*(J*B).submatrix sel id=J*B) :
    L=J*(J.submatrix sel id)⁻¹ := by
  have he : (J*B).submatrix sel id=J.submatrix sel id*B := by
    ext i j
    rfl
  rw [he,← mul_assoc] at h
  have hh := congrArg (fun A : Matrix ι ν K => A*B⁻¹) h
  rw [mul_assoc,mul_assoc,Matrix.mul_nonsing_inv _ hB,mul_one,mul_one] at hh
  have hg := congrArg (fun A : Matrix ι ν K => A*(J.submatrix sel id)⁻¹) hh
  rwa [mul_assoc,Matrix.mul_nonsing_inv _ hJ,mul_one] at hg

end Brent.Paper2.Spectral.RelativeIdeal
