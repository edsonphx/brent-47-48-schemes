import Brent.Paper2.Spectral.TargetSpanRebase

/-! Descend a target word span through an injective coefficient map.
The actual selected three-row minor is already a unit in the
formal local ring, so the coefficients of a fraction-field identity
are recovered inside that local ring without denominator guesses. -/
namespace Brent.Paper2.Spectral.TargetSpanDescent
open scoped BigOperators
variable {R F ι κ : Type*} [CommRing R] [CommRing F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem injective_matrix (f : R →+* F) (hf : Function.Injective f)
    {m n : Type*} : Function.Injective (fun A : Matrix m n R => A.map f) := by
  intro A B h
  ext i j
  exact hf (congrFun (congrFun h i) j)

theorem span_descend (f : R →+* F) (hf : Function.Injective f)
    (B : Matrix ι (Fin 3) R) (W : Matrix ι κ R) (rows : Fin 3 → ι)
    (hu : IsUnit (B.submatrix rows id).det)
    (C : Matrix (Fin 3) κ F)
    (hC : B.map f*C=W.map f) :
    B*((B.submatrix rows id)⁻¹*W.submatrix rows id)=W := by
  let P := B.submatrix rows id
  let Q := W.submatrix rows id
  have hp : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  have hPf : P.map f*(P⁻¹).map f=1 := by
    rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ hu,Matrix.map_one]
  have hPfi : (P⁻¹).map f*P.map f=1 := by
    rw [← Matrix.map_mul,Matrix.nonsing_inv_mul _ hu,Matrix.map_one]
  have hs : P.map f*C=Q.map f := by
    ext i j
    exact congrFun (congrFun hC (rows i)) j
  have hsolve : (P⁻¹).map f*Q.map f=C := by
    rw [← hs,← mul_assoc,hPfi,one_mul]
  apply injective_matrix f hf
  rw [Matrix.map_mul,Matrix.map_mul,hsolve,hC]

theorem exists_span (f : R →+* F) (hf : Function.Injective f)
    (B : Matrix ι (Fin 3) R) (W : Matrix ι κ R) (rows : Fin 3 → ι)
    (hu : IsUnit (B.submatrix rows id).det)
    (U : Matrix ι (Fin 3) F) (V : Matrix (Fin 3) (Fin 3 ⊕ κ) F)
    (h : (fun i j => match j with
      | Sum.inl k => (B.map f) i k
      | Sum.inr k => (W.map f) i k)=U*V) :
    ∃ C : Matrix (Fin 3) κ R, B*C=W := by
  let D : Matrix ι (Fin 3 ⊕ κ) F := U*V
  have hB : D.submatrix id Sum.inl=B.map f := by
    ext i j
    exact (congrFun (congrFun h i) (Sum.inl j)).symm
  have hW : D.submatrix id Sum.inr=W.map f := by
    ext i j
    exact (congrFun (congrFun h i) (Sum.inr j)).symm
  have hdet : IsUnit (D.submatrix rows Sum.inl).det := by
    have he : D.submatrix rows Sum.inl=(B.submatrix rows id).map f := by
      ext i j
      exact congrFun (congrFun hB (rows i)) j
    rw [he,← RingHom.mapMatrix_apply,← RingHom.map_det]
    exact hu.map f
  obtain ⟨C,hC⟩ := TargetSpanRebase.factor_through_selected U V
    Sum.inl rows hdet
  have hCR : B.map f*C.submatrix id Sum.inr=W.map f := by
    rw [← hB,← hW]
    ext i j
    exact congrFun (congrFun hC i) (Sum.inr j)
  exact ⟨(B.submatrix rows id)⁻¹*W.submatrix rows id,
    span_descend f hf B W rows hu _ hCR⟩

end Brent.Paper2.Spectral.TargetSpanDescent
