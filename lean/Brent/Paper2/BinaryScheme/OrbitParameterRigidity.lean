import Brent.BinaryScheme.ParameterRigidity
import Brent.Paper2.BinaryScheme.SpecialFiberReduction

/-! Apply all-order parameter rigidity to the original marked integral
binary scheme, using the very same orbit germ and independent directions
as the binary local-dimension certificate. -/
namespace Brent.Paper2.BinaryScheme
open IsLocalRing Brent.Formal
open Brent.Paper2.Orbit Brent.Paper2.GermFamily
open scoped BigOperators

noncomputable section

section GermSeries
variable (k : Type) [Field k] (n : Nat)

private theorem denominator_unit (s : (MvPolynomial.idealOfVars (Fin n) k).primeCompl) :
    IsUnit (MvPolynomial.coeToMvPowerSeries.ringHom
      (s : MvPolynomial (Fin n) k)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  apply isUnit_iff_ne_zero.mpr
  intro h
  apply s.2
  exact (Brent.mem_idealOfVars_iff k n _).mpr h

def germSeries : Germ k n →+* MvPowerSeries (Fin n) k :=
  IsLocalization.lift (M := (MvPolynomial.idealOfVars (Fin n) k).primeCompl)
    (denominator_unit k n)

theorem germSeries_algebraMap (q : MvPolynomial (Fin n) k) :
    germSeries k n (algebraMap _ (Germ k n) q) = (q : MvPowerSeries (Fin n) k) :=
  IsLocalization.lift_eq _ _

theorem germSeries_residue :
    MvPowerSeries.constantCoeff.comp (germSeries k n) = residue k n := by
  apply IsLocalization.ringHom_ext (MvPolynomial.idealOfVars (Fin n) k).primeCompl
  apply RingHom.ext
  intro q
  simp only [RingHom.comp_apply,germSeries_algebraMap,residue_algebraMap] <;> rfl

theorem germSeries_residue_apply (a : Germ k n) :
    MvPowerSeries.constantCoeff (germSeries k n a) = residue k n a :=
  RingHom.congr_fun (germSeries_residue k n) a

theorem germSeries_param (i : Fin n) :
    germSeries k n (param k n i) = MvPowerSeries.X i := by
  rw [param,germSeries_algebraMap,MvPolynomial.coe_X]

theorem germ_residue_zero_iff (a : Germ k n) :
    residue k n a = 0 ↔ a ∈ maximalIdeal (Germ k n) := by
  constructor
  · intro h
    rw [mem_maximalIdeal]
    intro hu
    exact (hu.map (residue k n)).ne_zero h
  · exact residue_eq_zero_of_mem k n

theorem germSeries_map_maximal :
    (maximalIdeal (Germ k n)).map (germSeries k n) ≤ mX (Fin n) k := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change germSeries k n a ∈ mX (Fin n) k
  have hz : MvPowerSeries.constantCoeff (germSeries k n a) = 0 := by
    rw [germSeries_residue_apply]
    exact (germ_residue_zero_iff k n a).mpr ha
  simpa only [pow_one] using
    mem_pow_of_lowZero 1 _ (lowZero_one_of_constantCoeff hz)

theorem germSeries_maps_square {a : Germ k n}
    (ha : a ∈ (maximalIdeal (Germ k n))^2) :
    LowZero 2 (germSeries k n a) := by
  apply lowZero_of_mem_pow
  have h := Ideal.mem_map_of_mem (germSeries k n) ha
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono (germSeries_map_maximal k n) 2 h

end GermSeries

section FullJet
variable {k : Type} [Field k] {n r : Nat}
variable (b : Decomposition k Vertex (Fin r)) (hb : b.Solves)
variable (d : Decomposition (Germ k n) Vertex (Fin r)) (hd : d.Solves)
variable (hbase : ∀ x, residue k n (d.coordinates x) = b.coordinates x)

private theorem pull_coeff (c : k) :
    pull b hb d hd hbase (algebraMap k (PointLocalRing b hb) c) =
      algebraMap k (Germ k n) c := by
  have he : algebraMap k (PointLocalRing b hb) c =
      toPointLocalRing b hb (MvPolynomial.C c) := by
    rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
  rw [he,toPointLocalRing_apply,pull_algebraMap]
  simp [pullQuot,pullPoly]

/-- Choose actual local functions whose pullbacks have prescribed
coordinate first jets. No surjectivity of the local-ring map is assumed. -/
theorem exists_normalized_lifts
    (hli : LinearIndependent k (derivative d).row) :
    ∃ y : Fin n → PointLocalRing b hb, ∀ j,
      pull b hb d hd hbase (y j)-param k n j ∈
        (maximalIdeal (Germ k n))^2 := by
  classical
  have hrank : (derivative d).rank = n := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hli,Fintype.card_fin]
  have hsurj : Function.Surjective (derivative d).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  choose a ha using fun j : Fin n => hsurj (Pi.single j 1)
  let f := pull b hb d hd hbase
  let y : Fin n → PointLocalRing b hb := fun j =>
    ∑ l, algebraMap k (PointLocalRing b hb) (a j l) * coord b hb l
  refine ⟨y,?_⟩
  intro j
  let comb : Germ k n := ∑ l, algebraMap k (Germ k n) (a j l) * f (coord b hb l)
  have he : f (y j) = comb := by
    simp only [f,y,comb,map_sum,map_mul,pull_coeff b hb d hd hbase]
  have hdiff : param k n j - comb ∈ (maximalIdeal (Germ k n))^2 := by
    apply mem_sq_of_germJet
    · refine Ideal.sub_mem _ (param_mem k n j) ?_
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _
        (pull_mem b hb d hd hbase (coord_mem b hb l))
    · intro i
      have hai : ∑ l, derivative d i l * a j l = (Pi.single j (1 : k) : Fin n → k) i := by
        have h := congrFun (ha j) i
        simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct] at h
        exact h
      have hterm : ∀ l, (germJet k n i (algebraMap k (Germ k n) (a j l) *
          f (coord b hb l))).snd = derivative d i l * a j l := by
        intro l
        rw [map_mul,germJet_algebraMap_k,TrivSqZeroExt.algebraMap_eq_inl,
          DualNumber.snd_mul,TrivSqZeroExt.fst_inl,TrivSqZeroExt.snd_inl,zero_mul,add_zero,
          germJet_pull_coord,mul_comm]
        rfl
      rw [map_sub,TrivSqZeroExt.snd_sub,germJet_param,map_sum,TrivSqZeroExt.snd_sum]
      simp only [hterm]
      rw [hai]
      by_cases h : j=i
      · subst h
        simp
      · simp [h,Ne.symm h]
  change f (y j)-param k n j ∈ _
  rw [he,← neg_sub]
  exact Ideal.neg_mem _ hdiff

end FullJet

/-- The integral marked local ring has characteristic two, rather than
only satisfying 2 in its maximal-ideal square. The full orbital jet
detects the integral ring through every adic order. -/
theorem integral_two_eq_zero (p : BinaryPoint) : (2 : IntegralBinaryLocalRing p) = 0 := by
  classical
  let k := ZMod 2
  let b := binary p
  let A := IntegralBinaryLocalRing p
  obtain ⟨dir,hdir⟩ := Census.Minors.exists_independent_subfamily
    (coefficient b) (n := 139) (by rw [show b = binary p from rfl,orbit_rank])
  let d := family b dir
  have hd : d.Solves := family_solves b dir (binary_solves p)
  have hbase : ∀ x, residue k 139 (d.coordinates x) = b.coordinates x :=
    family_base b dir
  let g := pull b (binary_solves p) d hd hbase
  let r := localReduce p
  let f : A →+* MvPowerSeries (Fin 139) k := (germSeries k 139).comp (g.comp r)
  letI : IsLocalHom r := IsLocalHom.of_surjective r (localReduce_surjective p)
  letI : IsLocalHom g := inferInstance
  have hres (a : A) : MvPowerSeries.constantCoeff (f a) = 0 ↔ a ∈ maximalIdeal A := by
    change MvPowerSeries.constantCoeff (germSeries k 139 (g (r a))) = 0 ↔ _
    rw [germSeries_residue_apply,germ_residue_zero_iff]
    change a ∈ ((maximalIdeal (Germ k 139)).comap g).comap r ↔ _
    rw [maximalIdeal_comap,maximalIdeal_comap]
  have hli : LinearIndependent k (derivative d).row := by
    have he : (derivative d).row = coefficient b ∘ dir := by
      funext i x
      exact family_jet b dir i x
    rwa [he]
  obtain ⟨z,hz⟩ := exists_normalized_lifts b (binary_solves p) d hd hbase hli
  choose y hy using fun i => localReduce_surjective p (z i)
  have hjet : IdLinear (fun i => f (y i)) := by
    intro i
    have h := germSeries_maps_square k 139 (hz i)
    change LowZero 2 (germSeries k 139 (g (z i)-param k 139 i)) at h
    rw [map_sub,germSeries_param] at h
    change LowZero 2 (germSeries k 139 (g (r (y i)))-MvPowerSeries.X i)
    rw [show r (y i) = z i from hy i]
    exact h
  have hB : (maximalIdeal (BinaryLocalRing p)).spanFinrank ≤ 139 := by
    have h := pointMaximalIdeal_spanFinrank_le (binary p) (binary_solves p)
    rw [variable_count_47,binary_jacobian_rank] at h
    exact ENat.coe_le_coe.mp (by simpa using h)
  have hk : RingHom.ker r ≤ (maximalIdeal A)^2 := by
    rw [show RingHom.ker r = Ideal.span {(2 : A)} from localReduce_kernel p,
      Ideal.span_singleton_le_iff_mem]
    exact integral_two_mem_maximal_sq p
  have hA := Brent.BinaryScheme.maximalGenerators_le_of_small_kernel r
    (localReduce_surjective p) hk
  have hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card (Fin 139) := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace A,Fintype.card_fin]
    exact hA.trans hB
  have hf := Brent.BinaryScheme.ParameterRigidity.injective_of_full_jet f hres y hjet hdim
  apply hf
  rw [map_ofNat,map_zero]
  have h2 : (2 : k) = 0 := by decide
  simpa only [map_ofNat,map_zero] using congrArg
    (MvPowerSeries.C : k →+* MvPowerSeries (Fin 139) k) h2

end
end Brent.Paper2.BinaryScheme
