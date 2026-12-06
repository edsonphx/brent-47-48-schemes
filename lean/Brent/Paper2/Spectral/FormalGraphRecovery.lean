import Brent.Paper2.Spectral.FormalQuadricMark
import Brent.Paper2.Spectral.GraphFamilyMembership

/-! Exact uniqueness of the lifted roots, and functoriality of the
inverse graph chart. These are needed for regular recovery off the
spectral zero locus: the five-row quadric solve is defined on the
whole ambient unit-minor open, not just on the graph family. -/
namespace Brent.Paper2.Spectral.FormalGraphRecovery
open scoped BigOperators
open MvPowerSeries GraphTransport
open BlockCoefficientMap (BM hom map)
variable {σ τ K I : Type*} [Field K] [CharZero K]
  [Fintype σ] [Fintype τ] [Fintype I] [DecidableEq I]

abbrev PS (σ K : Type*) := MvPowerSeries σ K
abbrev M (I R : Type*) := Matrix I I R

theorem root_unique (x y : PS σ K) (r : K)
    (hx : constantCoeff x=r) (hy : constantCoeff y=r)
    (hr : r≠0) (h : x*x=y*y) : x=y := by
  have hu : IsUnit (x+y) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [map_add,hx,hy,← two_mul]
    exact (mul_ne_zero (by norm_num) hr).isUnit
  have hz : (x-y)*(x+y)=0 := by
    calc
      _ = x*x-y*y := by ring
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨u,hu⟩ := hu
  have hh := congrArg (fun z : PS σ K => z*(↑u⁻¹ : PS σ K)) hz
  rw [← hu,mul_assoc,Units.mul_inv,mul_one,zero_mul] at hh
  exact sub_eq_zero.mp hh

theorem root_under_map (f : PS σ K →+* PS τ K)
    (hf : constantCoeff.comp f=constantCoeff)
    (x : PS σ K) (y : PS τ K) (r : K)
    (hx : constantCoeff x=r) (hy : constantCoeff y=r)
    (hr : r≠0) (h : f (x*x)=y*y) : f x=y := by
  apply root_unique (f x) y r _ hy hr
  · exact (DFunLike.congr_fun hf x).trans hx
  · simpa using h

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

def matrixHom (f : R →+* S) : M I R →+* M I S where
  toFun := fun A => A.map f
  map_zero' := by ext i j; simp
  map_one' := by ext i j; simp [Matrix.one_apply,apply_ite (f : R → S)]
  map_add' := by intro A B; ext i j; simp [Matrix.add_apply]
  map_mul' := by intro A B; ext i j; simp [Matrix.mul_apply,map_sum,_root_.map_mul]

theorem map_unit_inv (f : R →+* S) (u : (M I R)ˣ) :
    ((↑u⁻¹ : M I R).map f)=
      (↑(Units.map (matrixHom f).toMonoidHom u)⁻¹ : M I S) := rfl

theorem map_transform (f : R →+* S) (P : BM I R)
    (t : M I R) (u : (M I R)ˣ) :
    (transform P t u).map f=
      transform (map f P) (t.map f) (Units.map (matrixHom f).toMonoidHom u) := by
  rw [transform,Matrix.map_mul,BlockCoefficientMap.map_bottom,map_unit_inv]
  rfl

theorem map_unit_inverse (f : R →+* S) (w : (BM I R)ˣ) :
    map f (↑w⁻¹ : BM I R)=
      (↑(Units.map (hom f).toMonoidHom w)⁻¹ : BM I S) := rfl

theorem unit_inverse_eq {A : Type*} [Monoid A] (u v : Aˣ)
    (h : (u : A)=(v : A)) : (↑u⁻¹ : A)=(↑v⁻¹ : A) := by
  have hu : u=v := Units.ext h
  rw [hu]

/-- The inverse graph is regular on the unit open and is independent
of the chosen proofs of invertibility. -/
noncomputable def recoverGraph (W : BM I R) (T : M I R)
    (hW : IsUnit W)
    (hT : IsUnit (top (↑hW.unit⁻¹ : BM I R) T)) : M I R :=
  transform (↑hW.unit⁻¹ : BM I R) T hT.unit

theorem recoverGraph_eq (W : BM I R) (x T : M I R)
    (w : (BM I R)ˣ) (u : (M I R)ˣ)
    (hw : W=(w : BM I R)) (hu : top W x=(u : M I R))
    (ht : T=transform W x u) (hW : IsUnit W)
    (hT : IsUnit (top (↑hW.unit⁻¹ : BM I R) T)) :
    recoverGraph W T hW hT=x := by
  have hw' : (↑hW.unit⁻¹ : BM I R)=(↑w⁻¹ : BM I R) :=
    unit_inverse_eq _ _ (hW.unit_spec.trans hw)
  have hQ : (↑w⁻¹ : BM I R)*W=1 := by rw [hw,Units.inv_mul]
  have htop := (inverse_chart W (↑w⁻¹ : BM I R) x u hu hQ).1
  have hu' : hT.unit=u⁻¹ := by
    apply Units.ext
    rw [hT.unit_spec,hw',ht,htop]
  rw [recoverGraph,hw',hu',ht]
  exact inverse_chart_recover W (↑w⁻¹ : BM I R) x u hu hQ

/-- Recovery commutes with a coefficient homomorphism whenever the
ambient and family frames are related by that homomorphism. -/
theorem recoverGraph_map (f : R →+* S) (W : BM I R) (T : M I R)
    (hW : IsUnit W) (hT : IsUnit (top (↑hW.unit⁻¹ : BM I R) T))
    (hW' : IsUnit (map f W))
    (hT' : IsUnit (top (↑hW'.unit⁻¹ : BM I S) (T.map f))) :
    (recoverGraph W T hW hT).map f=
      recoverGraph (map f W) (T.map f) hW' hT' := by
  have hw : Units.map (hom f).toMonoidHom hW.unit=hW'.unit := by
    apply Units.ext
    change map f (↑hW.unit : BM I R)=_
    rw [hW.unit_spec,hW'.unit_spec]
  have ht : Units.map (matrixHom f).toMonoidHom hT.unit=hT'.unit := by
    apply Units.ext
    change ((↑hT.unit : M I R).map f)=_
    rw [hT.unit_spec,hT'.unit_spec,BlockCoefficientMap.map_top,map_unit_inverse,hw]
  rw [recoverGraph,recoverGraph,map_transform,map_unit_inverse,hw,ht]

end Ring
end Brent.Paper2.Spectral.FormalGraphRecovery
