import Brent.Paper2.Nonlinear.RulingNumeratorNaturality

/-! Exact characteristic-zero descent of the original pole-cleared
quadratic odd numerator. Its possible Q-squared factor is reconstructed
at zero, so the extension field contributes no new matrix coefficients. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddQuadraticFieldDescent
open PhysicalSource PhysicalReference ActualDonorCancellation
open ActualOddRulingDegree ActualAffineInverse SourceAffineBinding
open MarkedDescentNaturality MarkedDescentPencils CubicObstruction
noncomputable section
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]

@[simp] theorem Lfull_map (f : F →+* G) (b : GraphBase F) (x : F) :
    (Lfull b x).map f=Lfull (mapGraph f b) (f x) := by
  simp [Lfull,Matrix.map_mul]

@[simp] theorem Gfull_map (f : F →+* G) (b : GraphBase F) (x : F) :
    (Gfull b x).map f=Gfull (mapGraph f b) (f x) := by
  simp [Gfull,Matrix.map_mul]

@[simp] theorem Gslice_map (f : F →+* G) (b : GraphBase F) (x : F) (h : Fin 2) :
    (Gslice b x h).map f=Gslice (mapGraph f b) (f x) h := by
  simp [Gslice,Matrix.map_mul]

@[simp] theorem e_map (f : F →+* G) (b : GraphBase F) (p x : F) :
    f (e b p x)=e (mapGraph f b) (f p) (f x) := by
  simp [e]

/-- Naturality is proved from the original affine numerators and
Pfaffian adjugates, including both mixed quadratic terms. -/
@[simp] theorem K2_map (f : F →+* G) (b : GraphBase F) (p x : F) :
    (K2 b p x).map f=K2 (mapGraph f b) (f p) (f x) := by
  simp only [K2,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,smul_map,
    endpoint_rulingF_map,endpoint_padj_map,Gfull_map,
    endpoint_weightedZ_map,Gslice_map,e_map]

@[simp] theorem qscalar_map (f : F →+* G) (b : GraphBase F) (x : F) :
    f (qscalar b x)=qscalar (mapGraph f b) (f x) := by
  simp [qscalar,mapGraph]

def normalizedFactor (b : GraphBase F) (p : F) : M8 (K:=F) :=
  (b.A^2)⁻¹ • K2 b p 0

@[simp] theorem normalizedFactor_map (f : F →+* G) (b : GraphBase F) (p : F) :
    (normalizedFactor b p).map f=normalizedFactor (mapGraph f b) (f p) := by
  simp only [normalizedFactor,smul_map,map_inv₀,map_pow,K2_map,map_zero]
  rfl

/-- The original A-coordinate is a unit on the physical open chart.
Evaluation at zero uniquely fixes the whole factor matrix. -/
theorem factor_is_normalized (b : GraphBase F) (p : F) (hA : b.A≠0)
    (C : M8 (K:=F)) (h : ∀ x,K2 b p x=qscalar b x^2 • C) :
    C=normalizedFactor b p := by
  ext i j
  have h0 := congrArg (fun M : M8 (K:=F) => M i j) (h 0)
  simp only [qscalar,mul_zero,zero_add,zero_sub,neg_sq,
    Matrix.smul_apply,smul_eq_mul] at h0
  change C i j=(b.A^2)⁻¹*K2 b p 0 i j
  rw [h0,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hA),one_mul]

/-- A Q-squared factor proved in an injective characteristic-zero
extension descends to the unchanged source field. No generic root is
specialized inside its fraction field. -/
theorem factor_descend (f : F →+* G) (b : GraphBase F) (p : F) (hA : b.A≠0)
    (h : ∃ C : M8 (K:=G),∀ x,
      K2 (mapGraph f b) (f p) x=qscalar (mapGraph f b) x^2 • C) :
    ∃ C : M8 (K:=F),∀ x,K2 b p x=qscalar b x^2 • C := by
  obtain ⟨C,hC⟩ := h
  have hA' : (mapGraph f b).A≠0 := by
    intro hz
    apply hA
    exact f.injective (hz.trans (map_zero f).symm)
  have hnorm := factor_is_normalized (mapGraph f b) (f p) hA' C hC
  refine ⟨normalizedFactor b p,?_⟩
  intro x
  ext i j
  apply f.injective
  change (K2 b p x).map f i j=(qscalar b x^2 • normalizedFactor b p).map f i j
  rw [K2_map,smul_map,map_pow,qscalar_map,normalizedFactor_map]
  exact congrArg (fun M : M8 (K:=G) => M i j) ((hC (f x)).trans (by rw [hnorm]))

end
end Brent.Paper2.Nonlinear.Receiving.OddQuadraticFieldDescent
