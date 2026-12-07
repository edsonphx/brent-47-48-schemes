import Brent.Paper2.Nonlinear.ModularRegularMatrixCore
import Brent.Paper2.Nonlinear.RulingParameters
import Brent.Paper2.Nonlinear.SpecializedMinorKernel
import Mathlib.RingTheory.Localization.FractionRing

/-! A regular value over a common coefficient ring with arbitrary residue
field, including the modular rank witnesses. This is the modular analogue
of RegularAt: the characteristic-zero image and the modular image are
both obtained from the same lift, never from a ring map out of the characteristic-zero field. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
noncomputable section
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
local instance : DecidableEq F := Classical.decEq F
local instance : DecidableEq E := Classical.decEq E

variable (C : Context R F E)

theorem matrix_inv {n : Nat}
    {A : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin n) (Fin n) E}
    (h : MatAt C A B) (hd : B.det≠0) :
    MatAt C (Receiving.inv A) (Receiving.inv B) := by
  classical
  obtain ⟨M,he,hm⟩ := matrix_lift C h
  have hu : IsUnit M.det := C.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]
    exact hd)
  let U := ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit
  have hv : (U : Matrix (Fin n) (Fin n) R)=M :=
    ((Matrix.isUnit_iff_isUnit_det _).mpr hu).unit_spec
  have hleft : (↑U⁻¹ : Matrix (Fin n) (Fin n) R)*M=1 := by
    rw [← hv,Units.inv_mul]
  have he' := congrArg (fun N : Matrix (Fin n) (Fin n) R => N.map C.emb) hleft
  have hm' := congrArg (fun N : Matrix (Fin n) (Fin n) R => N.map C.mark) hleft
  dsimp only at he' hm'
  rw [Matrix.map_mul,he,Matrix.map_one C.emb (map_zero _) (map_one _)] at he'
  rw [Matrix.map_mul,hm,Matrix.map_one C.mark (map_zero _) (map_one _)] at hm'
  exact matrix_of_lift C (↑U⁻¹) (Receiving.inv_of_left A _ he').symm
    (Receiving.inv_of_left B _ hm').symm

theorem cache {n m : Nat} {A : Matrix (Fin n) (Fin m) F}
    {B : Matrix (Fin n) (Fin m) E} (h : MatAt C A B) :
    MatAt C (Receiving.cache A) (Receiving.cache B) := by
  simpa only [Receiving.cache_eq] using h

theorem block {A : Matrix (Fin 8) (Fin 8) F}
    {B : Matrix (Fin 8) (Fin 8) E} (h : MatAt C A B) (g : Fin 2) :
    MatAt C (Receiving.block A g) (Receiving.block B g) :=
  fun i j => h _ _

/-- Full-rank transfer using regular entries of the actual operator. -/
theorem kernel_of_regular_minor {m n : Nat}
    {A : Matrix (Fin m) (Fin n) F}
    {B : Matrix (Fin m) (Fin n) E}
    (h : MatAt C A B) (rows : Fin n → Fin m)
    (hminor : (B.submatrix rows id).det≠0)
    (v : Fin n → F) (hv : A.mulVec v=0) : v=0 := by
  obtain ⟨M,he,hm⟩ := matrix_lift C h
  refine RankSpecialization.kernel_of_specialized_minor C.mark C.emb C.inj M rows ?_ v ?_
  · change ((M.map C.mark).submatrix rows id).det≠0
    rw [hm]
    exact hminor
  · rwa [he]

end
end Brent.Paper2.Nonlinear.ModularRegularAt
