import Brent.Paper2.Nonlinear.GraphOddDoubleRoots
import Brent.Paper2.Nonlinear.CubicObstructionFinal

/-! Descent of the complete quartic factorization from the actual
characteristic-zero graph field to the original generic source.
The constant matrix is recovered from the value at zero, where the
quadratic factor equals -A and A is a certified source unit. -/
namespace Brent.Paper2.Nonlinear.Receiving.QuadraticRulingDescent
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualAffineInverse SourceAffineBinding
open MarkedDescentNaturality MarkedDescentPencils CubicObstruction
open PhysicalReference (rulingRatio)
noncomputable section

section Naturality
variable {F G : Type*} [Field F] [CharZero F] [DecidableEq F]
  [Field G] [CharZero G] [DecidableEq G]
variable (f : F →+* G)

theorem Lfull_map (b : GraphBase F) (x : F) :
    (Lfull b x).map f=Lfull (mapGraph f b) (f x) := by
  simp only [Lfull,Matrix.map_mul,transpose_map,refR_map,Om_map,physical_map]

theorem Gfull_map (b : GraphBase F) (x : F) :
    (Gfull b x).map f=Gfull (mapGraph f b) (f x) := by
  simp only [Gfull,Matrix.map_mul,transpose_map,refR_map,Om_map,physical_map]

theorem Gslice_map (b : GraphBase F) (x : F) (h : Fin 2) :
    (Gslice b x h).map f=Gslice (mapGraph f b) (f x) h := by
  simp only [Gslice,Matrix.map_mul,Lfull_map,R_map,physical_map]

theorem K2_map (b : GraphBase F) (p x : F) :
    (K2 b p x).map f=K2 (mapGraph f b) (f p) (f x) := by
  simp only [K2,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,smul_map,
    endpoint_rulingF_map,endpoint_padj_map,Gfull_map,endpoint_weightedZ_map,
    Gslice_map,e,map_sub,map_mul,endpoint_rulingN_map,endpoint_rulingD_map]

theorem qscalar_map (b : GraphBase F) (x : F) :
    f (qscalar b x)=qscalar (mapGraph f b) (f x) := by
  simp only [qscalar,map_sub,map_add,map_mul,cg_map,physical_map]
  rfl

/-- A factorization over an extension descends by field injectivity.
Only the source unit A is used to recover its matrix coefficient. -/
theorem factor_descend (b : GraphBase F) (p : F) (hA : b.A≠0)
    (hf : ∃ C : M8 (K:=G),∀ x,
      K2 (mapGraph f b) (f p) x=qscalar (mapGraph f b) x^2 • C) :
    ∃ C : M8 (K:=F),∀ x,K2 b p x=qscalar b x^2 • C := by
  obtain ⟨C,hC⟩ := hf
  let C0 : M8 (K:=F) := (b.A^2)⁻¹ • K2 b p 0
  have hAf : f b.A≠0 := by
    intro hz
    exact hA (f.injective (hz.trans (map_zero f).symm))
  have h0 : K2 (mapGraph f b) (f p) 0=(f b.A)^2 • C := by
    simpa only [qscalar,zero_mul,mul_zero,zero_add,zero_sub,neg_sq,mapGraph] using hC 0
  have hC0 : C0.map f=C := by
    simp only [C0,smul_map,map_inv₀,map_pow,K2_map,map_zero,h0,smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hAf),one_smul]
  refine ⟨C0,?_⟩
  intro x
  have he : (K2 b p x).map f=(qscalar b x^2 • C0).map f := by
    rw [K2_map,smul_map,map_pow,qscalar_map,hC0]
    exact hC (f x)
  ext i j
  exact f.injective (congrArg (fun M => M i j) he)

end Naturality

local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq OddRankSource.K := Classical.decEq _

/-- The quartic factorization holds in the original independent
generic source field, before any receiving mark is substituted. -/
theorem actual_quadratic_factor :
    ∃ C : M8 (K:=OddRankSource.K),∀ x,
      K2 OddRankSource.base (rulingRatio OddRankSource.base) x=
        qscalar OddRankSource.base x^2 • C := by
  let f := RankGraph.baseFieldMap 0
  apply factor_descend f OddRankSource.base (rulingRatio OddRankSource.base)
    (OrderedCoverPhysicalUnits.graph_open 0).physical.A
  rw [ratio_map]
  exact GraphOddDoubleRoots.actual_quadratic_factor 0

/-- No square, derivative, or scalar quadratic premise remains. -/
theorem actual_quadratic_ruling_closure : OddClosure.QuadraticRulingClosure :=
  OddPivot.quadraticClosure_of_factor actual_quadratic_factor

end
end Brent.Paper2.Nonlinear.Receiving.QuadraticRulingDescent
