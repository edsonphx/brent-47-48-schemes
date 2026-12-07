import Brent.Paper2.SymmetryClassification.Rank.Soundness
import Brent.Paper2.SymmetryClassification.ScalarKernel

/-! A certified 151-row kernel matrix contains 141 genuine numbered
orbit directions. This gives the orbit lower bound without another
elimination trace. The universal three scalar kernel vectors give the
opposite bound. Normalization is an invertible output-coordinate scaling. -/
namespace Brent.Paper2.SymmetryClassification.Rank
open Brent.Paper2.Orbit Brent.Paper2.BinaryScheme
open scoped BigOperators

theorem full_kernel_rank_rat (p : PInt) (dir : Fin 141 → Generator 48)
    (tail : Fin 10 → Array Int)
    (hk : ((kernelMatrix p dir tail).map (Int.castRingHom (ZMod 3))).rank = 151) :
    ((kernelMatrix p dir tail).map (Int.castRingHom Rat)).rank = 151 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height
      ((kernelMatrix p dir tail).map (Int.castRingHom Rat))
  · rw [← hk]
    exact rank_rat_ge_mod3 _

def orbitScale {K : Type*} [Field K] (c : K) (x : V48) : K :=
  match x.2.1 with | .u => 1 | .v => 1 | .w => c

theorem orbitScale_ne_zero {K : Type*} [Field K] (c : K) (hc : c ≠ 0)
    (x : V48) : orbitScale c x ≠ 0 := by
  rcases x with ⟨s,m,a⟩
  cases m <;> simp [orbitScale,hc]

noncomputable def orbitScaleLinear {K : Type*} [Field K] (c : K) :
    (V48 → K) →ₗ[K] V48 → K where
  toFun v x := orbitScale c x*v x
  map_add' v w := by funext x; simp [mul_add]
  map_smul' a v := by funext x; simp [mul_left_comm]

theorem normal_coefficient_binding {K : Type*} [Field K] (p : PInt)
    (c : K) (hc : c ≠ 0) (g : Generator 48) (x : V48) :
    (coefficient p g x : K) =
      orbitScale c x * coefficient (normalPoint K p c) g x := by
  rw [← coefficient_map (Int.castRingHom K)]
  obtain ⟨s,m,a,b⟩ := x
  cases m <;>
    simp [coefficient,normalPoint,orbitScale,Decomposition.map,
      Decomposition.vertexUnitCoefficient,scalarDirection,apply_ite] <;>
    split_ifs <;> field_simp [hc] <;> ring

def orbitIncl (i : Fin 141) : Fin 151 := ⟨i.val,by omega⟩

theorem orbitIncl_injective : Function.Injective orbitIncl := by
  intro i j h
  exact Fin.ext (congrArg Fin.val h)

theorem selected_orbit_independent {K : Type*} [Field K]
    (p : PInt) (c : K) (hc : c ≠ 0)
    (dir : Fin 141 → Generator 48) (tail : Fin 10 → Array Int)
    (hk : ((kernelMatrix p dir tail).map (Int.castRingHom K)).rank = 151) :
    LinearIndependent K (coefficient (normalPoint K p c) ∘ dir) := by
  let A := (kernelMatrix p dir tail).map (Int.castRingHom K)
  have hli : LinearIndependent K A.row := by
    apply linearIndependent_of_finrank_span_eq_card
    rw [← Matrix.rank_eq_finrank_span_row]
    simpa [A] using hk
  have hi : LinearIndependent K (A.row ∘ orbitIncl) :=
    hli.comp orbitIncl orbitIncl_injective
  have he : A.row ∘ orbitIncl =
      orbitScaleLinear c ∘ (coefficient (normalPoint K p c) ∘ dir) := by
    funext i x
    change (kernelRow p dir tail (orbitIncl i) x : K) =
      orbitScale c x * coefficient (normalPoint K p c) (dir i) x
    have h : (orbitIncl i).val < 141 := i.isLt
    rw [kernelRow,dif_pos h]
    exact normal_coefficient_binding p c hc (dir i) x
  rw [he] at hi
  exact hi.of_comp (orbitScaleLinear c)

theorem actual_orbit_rank {K : Type*} [Field K]
    (p : PInt) (c : K) (hc : c ≠ 0)
    (dir : Fin 141 → Generator 48) (tail : Fin 10 → Array Int)
    (hk : ((kernelMatrix p dir tail).map (Int.castRingHom K)).rank = 151) :
    Module.finrank K (Submodule.span K
      (Set.range (coefficient (normalPoint K p c)))) = 141 := by
  apply le_antisymm
  · rw [← orbitDifferential_range]
    exact orbit_rank_le_141 _
  · have hl : Submodule.span K (Set.range
        (coefficient (normalPoint K p c) ∘ dir)) ≤
        Submodule.span K (Set.range (coefficient (normalPoint K p c))) := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨dir i,rfl⟩
    have h := Submodule.finrank_mono hl
    rwa [finrank_span_eq_card (selected_orbit_independent p c hc dir tail hk),
      Fintype.card_fin] at h

theorem actual_orbit_kernel_dimension {K : Type*} [Field K]
    (p : PInt) (c : K) (hc : c ≠ 0)
    (dir : Fin 141 → Generator 48) (tail : Fin 10 → Array Int)
    (hk : ((kernelMatrix p dir tail).map (Int.castRingHom K)).rank = 151) :
    Module.finrank K (LinearMap.ker
      (orbitDifferential (normalPoint K p c))) = 3 := by
  have h := (orbitDifferential (normalPoint K p c)).finrank_range_add_finrank_ker
  rw [orbitDifferential_range,actual_orbit_rank p c hc dir tail hk,
    Module.finrank_fintype_fun_eq_card] at h
  change 141 + _ = 144 at h
  omega

/-- Exact scaled integer tensor identity implies the actual solution over
any field in which the tensor scale is a unit. -/
theorem normalPoint_solves (K : Type*) [Field K] (p : PInt) (c : Int)
    (hc : (c : K) ≠ 0)
    (hp : ∀ a b d, p.entry a b d = c * matrixMultiplicationEntry Int a b d) :
    (normalPoint K p (c : K)).Solves := by
  intro a b d
  have htarget : (matrixMultiplicationEntry Int a b d : K) =
      matrixMultiplicationEntry K a b d := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  have h := congrArg (fun z : Int => (z : K)) (hp a b d)
  simp only [Decomposition.entry,Int.cast_sum,Int.cast_mul,htarget] at h
  simp only [normalPoint,Decomposition.entry,div_eq_mul_inv,
    ← mul_assoc,← Finset.sum_mul]
  rw [h,mul_comm (c : K),mul_assoc,mul_inv_cancel₀ hc,mul_one]

end Brent.Paper2.SymmetryClassification.Rank
