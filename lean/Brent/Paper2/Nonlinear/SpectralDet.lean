import Brent.Paper2.Nonlinear.SpectralComplement
import Brent.Paper2.Nonlinear.SpectralTrace
import Brent.Paper2.Nonlinear.ActualSpectralReferenceDet
import Mathlib.Algebra.MvPolynomial.Funext

/-! The actual reference determinant is a square times the
constant receiver determinant. The inverse determinant is the
same square times the inverse constant receiver determinant.
The latter is proved in the free two-variable polynomial ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralDet
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualSpectralReferenceDet ActualCrossSpectralRows
open ActualCrossQuotient
open PhysicalReference (refR refU refJ0 refJ1 refA refS refB weightedZ)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

theorem refB_pf_block (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) (g : Fin 2) :
    refB b x=pf (block (weightedZ b) g)/pf (block (Gfull b x) g) := by
  have h := congrArg (fun M : M8 (K:=K) => block M g)
    (actual_quadratic b u x hd hc hr hR hL)
  rw [block_mul _ _ (A_even b u x hd hR hL),block_sub,block_smul,block_smul,block_one] at h
  rw [refS_pf_block b u x hd hc hr hR hL g,
    (actual_block b u x hd hc hr hR hL g).1] at h
  have e := congrArg (fun M : M4 (K:=K) => M 0 0) h
  simp [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at e
  linear_combination e

theorem gram_pf_square (b : GraphBase K) (x : K) (g : Fin 2) :
    (pf (block (Gfull b x) g))^2=
      (block (Lfull b x) g).det*(block (refR b x) g).det := by
  have hs : (block (Gfull b x) g).transpose= -block (Gfull b x) g := by
    rw [← block_transpose,G_skew]
    rfl
  have he := SkewProduct.pfaffian_square (entries (block (Gfull b x) g))
  rw [← skew_of_transpose _ hs,SmallDet.det4_eq] at he
  have hg : block (Gfull b x) g=block (Lfull b x) g*block (refR b x) g :=
    block_mul _ _ (L_even b x) g
  calc
    _ = (block (Gfull b x) g).det := by simpa [pf,pow_two] using he.symm
    _ = _ := by rw [hg,Matrix.det_mul]

theorem reference_det_square (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) (t : A)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) (g : Fin 2) :
    (CrossPolynomialOperator.block (referenceH f b x t) g).det=
      f ((block (refR b x) g).det)*(referenceQ f b x t)^2 := by
  let G := block (Gfull b x) g
  let Z := block (weightedZ b) g
  let p := pf G
  let L := (block (Lfull b x) g).det
  let D := (block (refR b x) g).det
  have hG : G.transpose= -G := by
    dsimp [G]
    rw [← block_transpose,G_skew]
    rfl
  have hZ : Z.transpose= -Z := Z_block_skew b u hd hc hr g
  have hp : p≠0 := pfG_ne b x hR hL g
  have hs : p*refS b x=mixed G Z := by
    rw [refS_pf_block b u x hd hc hr hR hL g]
    change p*(mixed G Z/p)=mixed G Z
    field_simp [hp]
  have hb : p*refB b x=pf Z := by
    rw [refB_pf_block b u x hd hc hr hR hL g]
    change p*(pf Z/p)=pf Z
    field_simp [hp]
  have hdet := mapped_pfaffian_pencil f G Z hG hZ t
  change ((block (Gfull b x) g).map f+t • (block (weightedZ b) g).map f).det=
    (f p+t*f (mixed G Z)+t^2*f (pf Z))^2 at hdet
  rw [← mapped_gram_binding f b x t hL g,Matrix.det_mul,mapped_det,
    ← hs,← hb,map_mul,map_mul] at hdet
  change f L*(CrossPolynomialOperator.block (referenceH f b x t) g).det=_
    at hdet
  have hq : f p+t*(f p*f (refS b x))+t^2*(f p*f (refB b x))=
      f p*referenceQ f b x t := by
    unfold referenceQ AffineReferenceInverse.q
    ring
  rw [hq,mul_pow,← map_pow,show p^2=L*D from gram_pf_square b x g,map_mul] at hdet
  have hL' : L≠0 := block_det_ne _ (L_even b x) hL g
  have hi : f (L⁻¹)*f L=1 := by rw [← map_mul,inv_mul_cancel₀ hL',map_one]
  have he := congrArg (fun z : A => f (L⁻¹)*z) hdet
  calc
    _ = f (L⁻¹)*(f L*(CrossPolynomialOperator.block (referenceH f b x t) g).det) := by
      rw [← mul_assoc,hi,one_mul]
    _ = f (L⁻¹)*(f L*f D*(referenceQ f b x t)^2) := he
    _ = _ := by
      rw [show f (L⁻¹)*(f L*f D*(referenceQ f b x t)^2)=
        (f (L⁻¹)*f L)*(f D*(referenceQ f b x t)^2) by ring,hi,one_mul]

/-- Extraction of either affine equation into a diagonal block. -/
theorem block_inverse (H J : Mat8 A) (q : A)
    (hH : CrossProjectorBinding.Even8 H)
    (h : H*J=q • (1 : Mat8 A)) (g : Fin 2) :
    CrossPolynomialOperator.block H g*CrossPolynomialOperator.block J g=
      q • (1 : Matrix (Fin 4) (Fin 4) A) := by
  have e := congrArg (fun M : Mat8 A => CrossProjectorBinding.blockAt8 M g g) h
  rw [CrossProjectorBinding.blockAt8_left H J hH g g,
    CrossProjectorBinding.blockAt8_smul] at e
  have h1 : CrossProjectorBinding.blockAt8 (1 : Mat8 A) g g=1 := by
    ext i j
    fin_cases g <;> fin_cases i <;> fin_cases j <;>
      norm_num [CrossProjectorBinding.blockAt8,Matrix.one_apply,Fin.ofNat]
  rw [h1] at e
  exact e

section Free
open MvPolynomial
abbrev Free (K : Type*) [Field K] := MvPolynomial (Fin 2) K

theorem free_q_ne (b : GraphBase K) (x : K) (i : Fin 2) :
    referenceQ (MvPolynomial.C : K →+* Free K) b x (MvPolynomial.X i)≠0 := by
  intro hz
  have e := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : K))) hz
  simp [referenceQ,AffineReferenceInverse.q] at e

theorem free_inverse_det (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) (i g : Fin 2) :
    let f : K →+* Free K := MvPolynomial.C
    let t := MvPolynomial.X i
    let q := referenceQ f b x t
    (CrossPolynomialOperator.block (referenceJ f b x t) g).det=
      f ((block (refR b x) 0).det⁻¹)*q^2 := by
  dsimp only
  let f : K →+* Free K := MvPolynomial.C
  let t := MvPolynomial.X i
  let q := referenceQ f b x t
  let H := referenceH f b x t
  let J := referenceJ f b x t
  let D := (block (refR b x) 0).det
  have h := block_inverse H J q
    (referenceH_even f b u x t hd hL)
    (reference_lift f b u x t hd hc hr hR hL).1 g
  have hdet := congrArg Matrix.det h
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] at hdet
  have hbal (g : Fin 2) : (block (refR b x) g).det=D := by
    fin_cases g
    · rfl
    · exact (reference_balanced b u x).symm
  have hs := reference_det_square f b u x t hd hc hr hR hL g
  rw [hbal] at hs
  change (CrossPolynomialOperator.block H g).det*(CrossPolynomialOperator.block J g).det=q^4 at hdet
  rw [hs] at hdet
  have hn : D≠0 := block_det_ne _ (reference_even b x) hR 0
  have hi : f (D⁻¹)*f D=1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  change (CrossPolynomialOperator.block J g).det=f (D⁻¹)*q^2
  apply mul_left_cancel₀ (pow_ne_zero 2 (free_q_ne b x i))
  have e := congrArg (fun z : Free K => f (D⁻¹)*z) hdet
  calc
    _ = f (D⁻¹)*((f D*q^2)*(CrossPolynomialOperator.block J g).det) := by
      rw [show f (D⁻¹)*((f D*q^2)*(CrossPolynomialOperator.block J g).det)=
        (f (D⁻¹)*f D)*(q^2*(CrossPolynomialOperator.block J g).det) by ring,hi,one_mul]
    _ = f (D⁻¹)*q^4 := e
    _ = _ := by ring

end Free
end Brent.Paper2.Nonlinear.Receiving.SpectralDet
