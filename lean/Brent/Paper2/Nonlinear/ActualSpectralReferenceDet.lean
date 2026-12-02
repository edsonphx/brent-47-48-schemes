import Brent.Paper2.Nonlinear.ActualSpectralTrace

/-! The reference determinant balance in the actual spectral gate
is a Pfaffian polynomial identity. It survives arbitrary base change,
including the cubic quotient, without a reducedness assumption or
the regularity of the affine scalar q. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualSpectralReferenceDet
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualPureCubic ActualMixedCubic
open ActualCrossSpectralRows
open PhysicalReference (refR refU weightedZ)
open scoped BigOperators
variable {K A : Type*} [Field K] [CharZero K] [DecidableEq K] [CommRing A]

theorem map_skew (f : K →+* A) (k : Fin 6 → K) :
    (SkewProduct.skew k).map f=SkewProduct.skew (fun i => f (k i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SkewProduct.skew,Matrix.map_apply]

theorem mapped_pfaffian_pencil (f : K →+* A)
    (G Z : M4 (K:=K)) (hG : G.transpose= -G) (hZ : Z.transpose= -Z)
    (t : A) :
    (G.map f+t • Z.map f).det=
      (f (pf G)+t*f (mixed G Z)+t^2*f (pf Z))^2 := by
  have hg := congrArg (fun M : M4 (K:=K) => M.map f)
    (skew_of_transpose G hG)
  have hz := congrArg (fun M : M4 (K:=K) => M.map f)
    (skew_of_transpose Z hZ)
  rw [map_skew] at hg hz
  rw [hg,hz,← PfaffianAdjugate.skew_add,← SmallDet.det4_eq,
    SkewProduct.pfaffian_square]
  simp [SkewProduct.pf,entries,pf,mixed]
  ring

theorem mapped_gram_det (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) (t : A)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0) :
    ((block (Gfull b x) 0).map f+t • (block (weightedZ b) 0).map f).det=
      ((block (Gfull b x) 1).map f+t • (block (weightedZ b) 1).map f).det := by
  have hG (g : Fin 2) : (block (Gfull b x) g).transpose= -block (Gfull b x) g := by
    rw [← block_transpose,G_skew]
    rfl
  rw [mapped_pfaffian_pencil f _ _ (hG 0) (Z_block_skew b u hd hc hr 0),
    mapped_pfaffian_pencil f _ _ (hG 1) (Z_block_skew b u hd hc hr 1),
    pfG_common b u x,pfZ_common b u hd hc hr,mixed_common b u hd hc hr x]

theorem mapped_gram_binding (f : K →+* A) (b : GraphBase K)
    (x : K) (t : A) (hL : (Lfull b x).det≠0) (g : Fin 2) :
    (block (Lfull b x) g).map f*
      CrossPolynomialOperator.block (referenceH f b x t) g=
      (block (Gfull b x) g).map f+t • (block (weightedZ b) g).map f := by
  have hu := congrArg (fun M : M8 (K:=K) => block M g)
    (PhysicalReference.reference_pairing b x hL)
  change block (Lfull b x*refU b x) g=block (weightedZ b) g at hu
  rw [block_mul _ _ (L_even b x)] at hu
  have hg : block (Lfull b x) g*block (refR b x) g=block (Gfull b x) g :=
    (block_mul _ _ (L_even b x) g).symm
  change (block (Lfull b x) g).map f*
      ((block (refR b x) g).map f+t • (block (refU b x) g).map f)=_
  rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.map_mul,← Matrix.map_mul,hg,hu]

theorem mapped_det (f : K →+* A) (M : M4 (K:=K)) :
    (M.map f).det=f M.det := by
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]

/-- Discharges PencilOpen.refdet for every actual reference on its
original physical unit open, independently of the cubic or q. -/
theorem reference_det_equal (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K) (t : A)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    (CrossPolynomialOperator.block (referenceH f b x t) 0).det=
      (CrossPolynomialOperator.block (referenceH f b x t) 1).det := by
  have h := mapped_gram_det f b u x t hd hc hr
  rw [← mapped_gram_binding f b x t hL 0,
    ← mapped_gram_binding f b x t hL 1,Matrix.det_mul,Matrix.det_mul,
    mapped_det,mapped_det] at h
  have hb : (block (Lfull b x) 0).det=(block (Lfull b x) 1).det :=
    L_balanced b u x hR
  rw [← hb] at h
  have hn := block_det_ne (Lfull b x) (L_even b x) hL 0
  have hi : f (((block (Lfull b x) 0).det)⁻¹) * f ((block (Lfull b x) 0).det)=1 := by
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  have he := congrArg (fun z : A => f (((block (Lfull b x) 0).det)⁻¹)*z) h
  simpa only [← mul_assoc,hi,one_mul] using he

/-- The old three-premise spectral gate now has only the full
pencil balance and regularity premises: reference balance is
proved directly from the actual Gram matrices. -/
theorem physical_pencil_open (f : K →+* A) (b : GraphBase K)
    (u : UnitOpen b.physical) (x y : K) (c d : A)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0)
    (hp : (CrossSpectralPencil.pencil
        (CrossPolynomialOperator.block (referenceH f b x c) 0)
        (CrossPolynomialOperator.block (referenceH f b y d) 0)).det=
      (CrossSpectralPencil.pencil
        (CrossPolynomialOperator.block (referenceH f b x c) 1)
        (CrossPolynomialOperator.block (referenceH f b y d) 1)).det)
    (hq : Function.Injective (fun z : A => referenceQ f b x c*z)) :
    PencilOpen (referenceH f b x c) (referenceH f b y d)
      (referenceQ f b x c) :=
  ⟨hp,reference_det_equal f b u x c hd hc hr hR hL,hq⟩

end Brent.Paper2.Nonlinear.Receiving.ActualSpectralReferenceDet
