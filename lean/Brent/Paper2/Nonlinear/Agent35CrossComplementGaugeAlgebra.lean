import Brent.Paper2.Nonlinear.Agent35CrossComplementNormalization

/-! Equation (4) to equation (5), in the two independent parity
blocks. The two factors of root separation are canceled by
actual inverse identities, not by coefficient interpolation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource
open SpectralCofactorSource
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The donor term in the gauged linear cross coefficient. -/
theorem donor_gauge_cancel (A B Ai Ar Br Air O Zr V : M4 (K:=K))
    (delta : K) (hd : delta≠0)
    (hB : B=A+delta • (1 : M4 (K:=K)))
    (hBr : Br=Ar+delta • (1 : M4 (K:=K)))
    (hi : Ai*A=1) (hir : Ar*Air=1)
    (hV : V*Air=Ai*V) :
    delta⁻¹ •
      (B.transpose*Ai.transpose*O*V*Air*Zr-
        O*V*Air*Zr*Air.transpose*Br.transpose)=
      Ai.transpose*O*Ai*V*Zr-O*V*Air*Zr*Air.transpose := by
  have hleft : B.transpose*Ai.transpose=1+delta • Ai.transpose := by
    rw [← Matrix.transpose_mul,hB,Matrix.mul_add,Matrix.mul_smul,
      hi,mul_one,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]
  have hright : Air.transpose*Br.transpose=1+delta • Air.transpose := by
    rw [← Matrix.transpose_mul,hBr,Matrix.add_mul,Matrix.smul_mul,
      hir,one_mul,Matrix.transpose_add,Matrix.transpose_one,Matrix.transpose_smul]
  calc
    _ = delta⁻¹ •
        ((B.transpose*Ai.transpose)*O*V*Air*Zr-
          O*V*Air*Zr*(Air.transpose*Br.transpose)) := by noncomm_ring
    _ = delta⁻¹ •
        ((1+delta • Ai.transpose)*O*V*Air*Zr-
          O*V*Air*Zr*(1+delta • Air.transpose)) := by rw [hleft,hright]
    _ = Ai.transpose*O*V*Air*Zr-O*V*Air*Zr*Air.transpose := by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        smul_sub,smul_add,smul_smul,inv_mul_cancel₀ hd,one_smul,one_mul,mul_one]
      module
    _ = _ := by
      calc
        _ = Ai.transpose*O*(V*Air)*Zr-O*V*Air*Zr*Air.transpose := by noncomm_ring
        _ = _ := by rw [hV]; noncomm_ring

/-- The cubic-subtraction term. It is essential that the scalar
on this term is the common cubic multiplier, rather than a
separately chosen reduction in the other root order. -/
theorem subtraction_gauge_cancel
    (A B Bi Ar Br Bir O Oi Z Zi Zr Zir Y : M4 (K:=K))
    (delta : K)
    (hA : A=B-delta • (1 : M4 (K:=K)))
    (hAr : Ar=Br-delta • (1 : M4 (K:=K)))
    (hi : Bi*B=1) (hir : Br*Bir=1)
    (hO : O*Oi=1) (hZ : Z*Zi=1) (hZr : Zir*Zr=1) :
    O*Bi*Z*Zi*A*Oi*Y-Y*Zir*Ar*Bir*Zr=
      (-delta) • (O*Bi*Oi*Y-Y*Zir*Bir*Zr) := by
  have hleft : Bi*A=1-delta • Bi := by
    rw [hA,Matrix.mul_sub,Matrix.mul_smul,hi,mul_one]
  have hright : Ar*Bir=1-delta • Bir := by
    rw [hAr,Matrix.sub_mul,Matrix.smul_mul,hir,one_mul]
  calc
    _ = O*Bi*(Z*Zi)*A*Oi*Y-Y*Zir*(Ar*Bir)*Zr := by noncomm_ring
    _ = O*(Bi*A)*Oi*Y-Y*Zir*(Ar*Bir)*Zr := by rw [hZ,mul_one]; noncomm_ring
    _ = O*(1-delta • Bi)*Oi*Y-Y*Zir*(1-delta • Bir)*Zr := by rw [hleft,hright]
    _ = _ := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one,smul_sub,neg_smul,← mul_assoc]
      rw [hO,one_mul,show Y*Zir*Zr=Y by rw [mul_assoc,hZr,mul_one]]
      module

/-- All three terms of equation (4) after the fixed right gauge
and multiplication on the left by Omega. The scalar b is the
physical scalar refB(x); the scalar a is the subtraction factor
ell_d/refB(y). -/
def gaugedLinear (d : AxisData K) (x y b a : K) : M4 :=
  let A := shifted d x
  let Ar := shiftedR d x
  let B := shifted d y
  let Br := shiftedR d y
  let V := mixV d y
  b • (B.transpose*d.Zi*A*d.Oi*d.Y-
    d.Y*d.Zir*Ar*d.Oir*Br.transpose)+
  (y-x)⁻¹ • (B.transpose*(inv A).transpose*d.O*V*inv Ar*d.Zr-
    d.O*V*inv Ar*d.Zr*(inv Ar).transpose*Br.transpose)-
  (a*b) • (d.O*inv B*d.Z*d.Zi*A*d.Oi*d.Y-
    d.Y*d.Zir*Ar*inv Br*d.Zr)

/-- Exact archive normalization. The determinant on each compound
is its four-dimensional determinant, and the common determinant
identities are explicitly charged. -/
theorem gauge_to_archive (d : AxisData K) (x y a b : K)
    (hne : x≠y)
    (hx : (shifted d x).det≠0) (hxr : (shiftedR d x).det≠0)
    (hy : (shifted d y).det≠0) (hyr : (shiftedR d y).det≠0)
    (hfx : (shifted d x).det=(shiftedR d x).det)
    (hfy : (shifted d y).det=(shiftedR d y).det)
    (hO : d.O*d.Oi=1) (hZ : d.Z*d.Zi=1) (hZr : d.Zir*d.Zr=1)
    (hV : mixV d y*inv (shiftedR d x)=inv (shifted d x)*mixV d y)
    (hb : (shifted d x).det*b=d.rho)
    (ha : (shifted d x).det*(a*b)*(y-x)=
      (d.ec-x*d.ea)*(shifted d y).det) :
    (shifted d x).det • gaugedLinear d x y b a=archiveExpression d x y := by
  let A := shifted d x
  let Ar := shiftedR d x
  let B := shifted d y
  let Br := shiftedR d y
  let V := mixV d y
  let delta := y-x
  have hd : delta≠0 := sub_ne_zero.mpr hne.symm
  have hB : B=A+delta • (1 : M4 (K:=K)) := by
    dsimp [A,B,delta,shifted]
    rw [sub_smul]
    abel
  have hBr : Br=Ar+delta • (1 : M4 (K:=K)) := by
    dsimp [Ar,Br,delta,shiftedR]
    rw [sub_smul]
    abel
  have hA : A=B-delta • (1 : M4 (K:=K)) := by
    rw [hB]; abel
  have hAr : Ar=Br-delta • (1 : M4 (K:=K)) := by
    rw [hBr]; abel
  have h1 := donor_gauge_cancel A B (inv A) Ar Br (inv Ar) d.O d.Zr V
    delta hd hB hBr (inv_left _ hx) (inv_right _ hxr) hV
  have h2 := subtraction_gauge_cancel A B (inv B) Ar Br (inv Br)
    d.O d.Oi d.Z d.Zi d.Zr d.Zir d.Y delta hA hAr
    (inv_left _ hy) (inv_right _ hyr) hO hZ hZr
  change A.det • (b • (B.transpose*d.Zi*A*d.Oi*d.Y-
      d.Y*d.Zir*Ar*d.Oir*Br.transpose)+
    delta⁻¹ • (B.transpose*(inv A).transpose*d.O*V*inv Ar*d.Zr-
      d.O*V*inv Ar*d.Zr*(inv Ar).transpose*Br.transpose)-
    (a*b) • (d.O*inv B*d.Z*d.Zi*A*d.Oi*d.Y-
      d.Y*d.Zir*Ar*inv Br*d.Zr))=_
  rw [h1,h2]
  change A.det*b=d.rho at hb
  change A.det*(a*b)*delta=(d.ec-x*d.ea)*B.det at ha
  unfold archiveExpression first adjDiff
  change _=d.rho • (B.transpose*d.Zi*A*d.Oi*d.Y-
      d.Y*d.Zir*Ar*d.Oir*Br.transpose)+
    (A.det • ((inv A).transpose*d.O*inv A))*V*d.Zr-
    d.O*V*(Ar.det • (inv Ar*d.Zr*(inv Ar).transpose))+
    (d.ec-x*d.ea) •
      (d.O*adj4 B*d.Oi*d.Y-d.Y*d.Zir*adj4 Br*d.Zr)
  rw [adj4_inverse B hy,adj4_inverse Br hyr,← hfx,← hfy]
  simp only [smul_add,smul_sub,smul_smul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hb]
  have hs : A.det*(a*b*(-delta))=
      -((d.ec-x*d.ea)*B.det) := by linear_combination -ha
  rw [hs]
  simp only [neg_smul,mul_assoc]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
