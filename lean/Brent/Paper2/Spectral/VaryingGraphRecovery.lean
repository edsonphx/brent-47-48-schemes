import Brent.Paper2.Spectral.CanonicalMovingGraph
import Brent.Paper2.Spectral.VaryingTransferRecovery

/-! Off-shell recovery of the graph parameters. Both the moving frame
and its inverse are evaluated at the recovered quadric parameters.
A unit at the family mark is a unit on the entire ambient formal ring.
No equations of the spectral locus are assumed on that ambient ring. -/
namespace Brent.Paper2.Spectral.VaryingGraphRecovery
open scoped BigOperators
open MvPowerSeries GraphTransport
open BlockCoefficientMap (BM map)
open FormalGraphRecovery

variable {K σ τ : Type*} [Field K] [CharZero K]
  [Fintype σ] [Fintype τ]

abbrev S := MvPowerSeries σ K
abbrev A := MvPowerSeries τ K
abbrev MS := Matrix (Fin 8) (Fin 8) (S (σ:=σ) (K:=K))
abbrev MA := Matrix (Fin 8) (Fin 8) (A (τ:=τ) (K:=K))

/-- Recover the whole graph matrix in ambient coordinates, given
the explicit substitution of the target parameters. -/
theorem recover_off_shell
    (f : A (τ:=τ) (K:=K) →+* S (σ:=σ) (K:=K))
    (hf : constantCoeff.comp f=constantCoeff)
    (W : BM (Fin 8) (S (σ:=σ) (K:=K)))
    (V : BM (Fin 8) (A (τ:=τ) (K:=K)))
    (x : MS (σ:=σ) (K:=K)) (T : MA (τ:=τ) (K:=K))
    (hW : IsUnit W) (hV : IsUnit V) (hVW : map f V=W)
    (u : (MS (σ:=σ) (K:=K))ˣ) (hu : top W x=(u : MS))
    (hT : T.map f=transform W x u) :
    ∃ G : MA (τ:=τ) (K:=K), G.map f=x := by
  let v := hV.unit
  let w := hW.unit
  have hvw : Units.map (BlockCoefficientMap.hom f).toMonoidHom v=w := by
    apply Units.ext
    change map f (↑v : BM (Fin 8) (A (τ:=τ) (K:=K)))=↑w
    rw [hV.unit_spec,hW.unit_spec,hVW]
  have hi : map f (↑v⁻¹ : BM (Fin 8) (A (τ:=τ) (K:=K)))=
      (↑w⁻¹ : BM (Fin 8) (S (σ:=σ) (K:=K))) := by
    rw [map_unit_inverse,hvw]
  let B := top (↑v⁻¹ : BM (Fin 8) (A (τ:=τ) (K:=K))) T
  have hQ : (↑w⁻¹ : BM (Fin 8) (S (σ:=σ) (K:=K)))*W=1 := by
    simpa only [hW.unit_spec] using hW.unit.inv_mul
  have hB : B.map f=(↑u⁻¹ : MS) := by
    dsimp only [B]
    rw [BlockCoefficientMap.map_top,hi,hT]
    exact (inverse_chart W (↑w⁻¹ : BM (Fin 8) (S (σ:=σ) (K:=K))) x u hu hQ).1
  have hmark : B.map constantCoeff=(B.map f).map constantCoeff := by
    ext i j
    exact (DFunLike.congr_fun hf (B i j)).symm
  have hunit : IsUnit B := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det,hmark,hB]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (u⁻¹.isUnit.map (matrixHom (constantCoeff : S (σ:=σ) (K:=K) →+* K)))
  refine ⟨transform (↑v⁻¹ : BM (Fin 8) (A (τ:=τ) (K:=K))) T hunit.unit,?_⟩
  have hU : Units.map (matrixHom f).toMonoidHom hunit.unit=u⁻¹ := by
    apply Units.ext
    change ((↑hunit.unit : MA).map f)=↑u⁻¹
    rw [hunit.unit_spec,hB]
  rw [map_transform,hi,hT,hU]
  exact inverse_chart_recover W (↑w⁻¹ : BM (Fin 8) (S (σ:=σ) (K:=K))) x u hu hQ

end Brent.Paper2.Spectral.VaryingGraphRecovery
