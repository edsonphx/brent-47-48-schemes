import Brent.Paper2.RestrictedTangents.External.MarkedLower
import Brent.Paper2.RestrictedTangents.External.Certificate
import Brent.Paper2.RestrictedTangents.Transverse.Rows
import Brent.Paper2.SymmetryClassification.ScalarKernel

/-! The finite-field attainment certificate for item 9. We use a sparse
dual functional instead of a second large rank replay. Its values on
all actual symmetry generators, the four certified core directions,
the LWH velocity and the original external witness are checked.
The lower bound is the existing certified quartet obstruction. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies Brent.PackedRank
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def modParameter (i : Fin 2) : F3 := if i = 0 then 1/4 else 2

def modFactorScale (i : Fin 2) : F3 := if i = 0 then 32 else 16

def modMark (i : Fin 2) : Dec F3 := point Lwh.family (modParameter i)

def modGauge (i : Fin 2) : Gauge := if i = 0 then QuarterBasis.gauge else TwoBasis.gauge

def modBasis (i : Fin 2) : Basis55 := if i = 0 then QuarterBasis.vector else TwoBasis.vector

def modCoreCoefficients (i : Fin 2) : Fin 4 → Fin 55 → F3 :=
  if i = 0 then QuarterCore.directions else TwoCore.directions

def modCoreVector (i : Fin 2) (j : Fin 4) : Ambient :=
  expand (modBasis i) (modCoreCoefficients i j)

def modOrbitVector (i : Fin 2) (g : Orbit.Generator 48) : Ambient :=
  fun x => Orbit.coefficient (modMark i) g ((variableNumber 48).symm x)

def modCurve (i : Fin 2) : Ambient :=
  fun x => (Transverse.curveVelocity (modParameter i)).coordinates ((variableNumber 48).symm x)

def modWitness (i : Fin 2) : Ambient :=
  fun x => (variation (modParameter i)).coordinates ((variableNumber 48).symm x)

def modOrbit (i : Fin 2) : Submodule F3 Ambient :=
  Submodule.span F3 (Set.range (modOrbitVector i))

def modCore (i : Fin 2) : Submodule F3 Ambient :=
  actualKernel (markPoint i) ⊓ stationarySpace externalTerms

def modKnown (i : Fin 2) : Submodule F3 Ambient :=
  (modOrbit i ⊔ modCore i) ⊔ Submodule.span F3 ({modCurve i} : Set Ambient)

theorem modFactorScale_ne (i : Fin 2) : modFactorScale i ≠ 0 := by
  fin_cases i <;> decide

theorem modDen_ne (i : Fin 2) : eval (modParameter i) Lwh.family.den ≠ 0 := by
  fin_cases i <;> decide +kernel

/-- The integer source points used by the modular rank certificate
are nonzero common factor scalings of the actual LWH points. The
coefficient checks are divided into 48-term blocks by entry. -/
theorem modMark_u (i : Fin 2) (a : Entry) :
    ∀ s : Terms, ((markPoint i).u s a : F3) =
      modFactorScale i * (modMark i).u s a := by
  rcases a with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem modMark_v (i : Fin 2) (a : Entry) :
    ∀ s : Terms, ((markPoint i).v s a : F3) =
      modFactorScale i * (modMark i).v s a := by
  rcases a with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem modMark_w (i : Fin 2) (a : Entry) :
    ∀ s : Terms, ((markPoint i).w s a : F3) =
      modFactorScale i * (modMark i).w s a := by
  rcases a with ⟨j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

def unnumberMod (v : Ambient) : Dec F3 where
  u s a := v (variableNumber 48 (s,.u,a))
  v s a := v (variableNumber 48 (s,.v,a))
  w s a := v (variableNumber 48 (s,.w,a))

theorem modContraction (i : Fin 2) (v : Ambient) (e : E) :
    contraction (markPoint i) v e =
      (modFactorScale i)^2 *
      (modMark i).jacobianEntry (unnumberMod v) e.1 e.2.1 e.2.2 := by
  unfold contraction Decomposition.jacobianEntry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [equationCoefficient,equationCoordinate,Int.cast_mul,modMark_u,modMark_v,
    modMark_w,unnumberMod]
  ring

theorem modKernel_actual (i : Fin 2) (v : Ambient) :
    v ∈ actualKernel (markPoint i) ↔
      ∀ a b c : Entry, (modMark i).jacobianEntry (unnumberMod v) a b c = 0 := by
  unfold actualKernel
  rw [LinearMap.mem_ker]
  constructor
  · intro h a b c
    have he := congrFun h (equationNumber (a,b,c))
    rw [contraction_actual,modContraction,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 (modFactorScale_ne i))
  · intro h
    funext e
    obtain ⟨abc,rfl⟩ := equationNumber.surjective e
    rw [contraction_actual,modContraction,h,mul_zero,Pi.zero_apply]

theorem modScalar_direction (s t : Terms) (m n : Fin 2) :
    Orbit.scalarDirection (R:=F3) (SymmetryClassification.termIndex s m) t n =
      if s=t ∧ m=n then 1 else 0 := by
  have h0 : ((SymmetryClassification.termIndex s m).val-48)/2 = s.val := by
    change (48+2*s.val+m.val-48)/2 = s.val
    omega
  have h1 : ((SymmetryClassification.termIndex s m).val-48)%2 = m.val := by
    change (48+2*s.val+m.val-48)%2 = m.val
    omega
  have hg : 48 ≤ (SymmetryClassification.termIndex s m).val := by
    change 48 ≤ 48+2*s.val+m.val
    omega
  simp only [Orbit.scalarDirection,hg,true_and,h0,h1,Fin.val_inj]

theorem modRawScaling_orbit (i : Fin 2) (z : ScalingIndex) :
    rawScaling (markPoint i) z =
      modFactorScale i • modOrbitVector i (SymmetryClassification.termIndex z.1 z.2) := by
  funext x
  rcases z with ⟨s,n⟩
  rcases hx : (variableNumber 48).symm x with ⟨t,m,a,b⟩
  have hlt : ¬ (SymmetryClassification.termIndex s n).val < 48 := by
    change ¬ 48+2*s.val+n.val < 48
    omega
  fin_cases n <;> cases m <;> by_cases h : t=s <;>
    simp [rawScaling,modOrbitVector,hx,Orbit.coefficient,hlt,modScalar_direction,h,
      modMark_u,modMark_v,modMark_w,mul_comm,eq_comm]

theorem modScaling_mem_orbit (i : Fin 2) (z : ScalingIndex) :
    scalingVector (markPoint i) (modGauge i) z ∈ modOrbit i := by
  have he : scalingVector (markPoint i) (modGauge i) z =
      (gaugeFactor (markPoint i) (modGauge i) z)⁻¹ • rawScaling (markPoint i) z := by
    funext x
    simp [scalingVector,div_eq_mul_inv,mul_comm]
  rw [he,modRawScaling_orbit]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨SymmetryClassification.termIndex z.1 z.2,rfl⟩

theorem modScalingCore_le_known (i : Fin 2) :
    knownScalingCore (markPoint i) (modGauge i) ≤ modKnown i := by
  apply le_trans _ le_sup_left
  apply sup_le_sup
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact modScaling_mem_orbit i z
  · exact le_refl _

theorem modSupport_lower (i : Fin 2) (v : Ambient)
    (hv : v ∈ actualKernel (markPoint i)) (hn : v ∉ modKnown i) :
    16 ≤ (numberedSupport v).card := by
  have hn' : v ∉ knownScalingCore (markPoint i) (modGauge i) :=
    fun h => hn (modScalingCore_le_known i h)
  fin_cases i
  · exact QuarterLower.lower_bound v hv hn'
  · exact TwoLower.lower_bound v hv hn'

-- The sparse covectors were obtained by solving only the selected
-- 147-column system over F3. The kernel checks below independently
-- verify their entire required action, so no solver is trusted.
def dualEntries (i : Fin 2) : List (Fin 2304 × F3) :=
  if i = 0 then [(2173,2), (2191,2), (2199,1), (2203,1), (2212,2), (2220,2), (2229,1), (2243,2), (2247,2), (2251,2), (2253,2), (2255,1), (2266,1), (2267,2), (2270,1), (2271,1), (2273,1), (2276,1), (2277,1), (2279,2), (2281,1), (2284,2), (2285,2), (2286,2), (2289,1), (2290,2), (2294,2), (2295,1), (2296,1), (2300,1), (2301,1), (2303,2)]
  else [(2173,2), (2191,2), (2199,1), (2203,1), (2212,2), (2220,2), (2231,2), (2243,1), (2247,1), (2251,1), (2253,2), (2255,2), (2266,1), (2267,2), (2270,1), (2271,1), (2273,1), (2276,1), (2277,1), (2281,1), (2283,1), (2284,2), (2285,2), (2286,1), (2289,2), (2290,1), (2291,1), (2294,1), (2295,1), (2296,2), (2297,1), (2298,1), (2299,1), (2301,1), (2302,2), (2303,2)]

def sparsePairing (l : List (Fin 2304 × F3)) (v : Ambient) : F3 :=
  (l.map fun z => z.2 * v z.1).sum

theorem sparsePairing_add (l : List (Fin 2304 × F3)) (v w : Ambient) :
    sparsePairing l (v+w) = sparsePairing l v + sparsePairing l w := by
  induction l with
  | nil => simp [sparsePairing]
  | cons z l ih =>
    simp only [sparsePairing,List.map_cons,List.sum_cons,Pi.add_apply] at ih ⊢
    rw [mul_add,ih]
    ring

theorem sparsePairing_smul (l : List (Fin 2304 × F3)) (a : F3) (v : Ambient) :
    sparsePairing l (a • v) = a * sparsePairing l v := by
  induction l with
  | nil => simp [sparsePairing]
  | cons z l ih =>
    simp only [sparsePairing,List.map_cons,List.sum_cons,Pi.smul_apply,smul_eq_mul] at ih ⊢
    rw [ih,mul_add]
    ring

def modDual (i : Fin 2) : Ambient →ₗ[F3] F3 where
  toFun := sparsePairing (dualEntries i)
  map_add' := sparsePairing_add (dualEntries i)
  map_smul' a v := by
    simpa only [RingHom.id_apply,smul_eq_mul] using sparsePairing_smul (dualEntries i) a v

def orbitPairCheck (i : Fin 2) (g : Orbit.Generator 48) : Bool :=
  decide (sparsePairing (dualEntries i) (modOrbitVector i g) = 0)

theorem orbitPairChecks (i : Fin 2) :
    ∀ g : Orbit.Generator 48, orbitPairCheck i g = true := by
  apply RankWitness.all_of_blocks8 _ 18 (by decide)
  intro b
  fin_cases i <;> fin_cases b <;> decide +kernel

theorem dual_orbit_zero (i : Fin 2) (g : Orbit.Generator 48) :
    modDual i (modOrbitVector i g) = 0 :=
  of_decide_eq_true (orbitPairChecks i g)

theorem dual_curve_zero (i : Fin 2) : modDual i (modCurve i) = 0 := by
  change sparsePairing (dualEntries i) (modCurve i) = 0
  fin_cases i <;> decide +kernel

theorem dual_core_zero (i : Fin 2) (j : Fin 4) :
    modDual i (modCoreVector i j) = 0 := by
  change sparsePairing (dualEntries i) (modCoreVector i j) = 0
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem dual_witness_one (i : Fin 2) : modDual i (modWitness i) = 1 := by
  change sparsePairing (dualEntries i) (modWitness i) = 1
  fin_cases i <;> decide +kernel

theorem modOrbit_le_dual_kernel (i : Fin 2) :
    modOrbit i ≤ LinearMap.ker (modDual i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact LinearMap.mem_ker.mpr (dual_orbit_zero i g)

theorem modCoreCoefficient_span (i : Fin 2) :
    Submodule.span F3 (Set.range (modCoreCoefficients i)) =
      LinearMap.ker (projection (modBasis i) externalTerms).mulVecLin := by
  have hli : LinearIndependent F3 (modCoreCoefficients i) := by
    fin_cases i
    · exact QuarterCore.independent
    · exact TwoCore.independent
  have hz : ∀ j x, coordinateTerm x ∈ externalTerms →
      modCoreVector i j x = 0 := by
    fin_cases i
    · exact QuarterCore.zero_external
    · exact TwoCore.zero_external
  have hr : 51 ≤ (projection (modBasis i) externalTerms).rank := by
    let F : Finset Terms := {0,4,5,9}
    have hF : F ∈ quartets 0 := by decide +kernel
    have hs := (quartet_shape 0 F hF).2.trans (line_external 0)
    have hl : 51 ≤ (projection (modBasis i) F).rank := by
      fin_cases i
      · exact QuarterCover.rank_of_mem 0 F hF
      · exact TwoCover.rank_of_mem 0 F hF
    have hle := Submodule.finrank_mono
      (projection_kernel_antitone (modBasis i) hs)
    have h1 := projection_rank_add_nullity (modBasis i) F
    have h2 := projection_rank_add_nullity (modBasis i) externalTerms
    omega
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (mem_projection_kernel (modBasis i) externalTerms _).mpr (hz j)
  · rw [finrank_span_eq_card hli,Fintype.card_fin]
    have h := projection_rank_add_nullity (modBasis i) externalTerms
    omega

noncomputable def expansionMap (B : Basis55) : (Fin 55 → F3) →ₗ[F3] Ambient :=
  (fun x j => value 3 (B j) x.val : Matrix (Fin 2304) (Fin 55) F3).mulVecLin

theorem expansionMap_apply (B : Basis55) (a : Fin 55 → F3) :
    expansionMap B a = expand B a := rfl

theorem dual_expand_zero (i : Fin 2) (a : Fin 55 → F3)
    (ha : a ∈ LinearMap.ker (projection (modBasis i) externalTerms).mulVecLin) :
    modDual i (expand (modBasis i) a) = 0 := by
  rw [← modCoreCoefficient_span] at ha
  let f := (modDual i).comp (expansionMap (modBasis i))
  have hle : Submodule.span F3 (Set.range (modCoreCoefficients i)) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change modDual i (expansionMap (modBasis i) (modCoreCoefficients i j)) = 0
    rw [expansionMap_apply]
    exact dual_core_zero i j
  have hh := LinearMap.mem_ker.mp (hle ha)
  change modDual i (expansionMap (modBasis i) a) = 0 at hh
  rwa [expansionMap_apply] at hh

theorem modCore_le_dual_kernel (i : Fin 2) :
    modCore i ≤ LinearMap.ker (modDual i) := by
  intro v hv
  have hJ : v ∈ actualKernel (markPoint i) := hv.1
  have hS : stationary externalTerms v := hv.2
  have hg : ∀ z, gaugeFactor (markPoint i) (modGauge i) z ≠ 0 := by
    fin_cases i
    · exact QuarterLower.nonzero_gauge
    · exact TwoLower.nonzero_gauge
  have hb : ∀ j z, basisVector (modBasis i) j (gaugeCoord (modGauge i) z) = 0 := by
    fin_cases i
    · exact QuarterLower.zero_gauge
    · exact TwoLower.zero_gauge
  have hspan : Submodule.span F3 (Set.range
      (fullVector (markPoint i) (modGauge i) (modBasis i))) =
        actualKernel (markPoint i) := by
    fin_cases i
    · exact QuarterLower.kernel_span
    · exact TwoLower.kernel_span
  let u := normalized (markPoint i) (modGauge i) v
  obtain ⟨a,ha⟩ := gauge_fixed_expand (markPoint i) (modGauge i) (modBasis i)
    hg hb hspan u (normalized_in_kernel _ _ _ hJ) (normalized_gauge _ _ hg v)
  have hstat : stationary externalTerms u := normalized_stationary _ _ v _ hS
  have hak : a ∈ LinearMap.ker (projection (modBasis i) externalTerms).mulVecLin := by
    apply (mem_projection_kernel (modBasis i) externalTerms a).mpr
    intro x hx
    rw [← ha]
    exact hstat x hx
  have hu : u ∈ LinearMap.ker (modDual i) := by
    apply LinearMap.mem_ker.mpr
    rw [ha]
    exact dual_expand_zero i a hak
  have hscale : scalePart (markPoint i) (modGauge i) v ∈ LinearMap.ker (modDual i) := by
    apply Submodule.sum_mem
    intro z _
    apply Submodule.smul_mem
    exact modOrbit_le_dual_kernel i (modScaling_mem_orbit i z)
  have h := Submodule.add_mem _ hu hscale
  have he : u + scalePart (markPoint i) (modGauge i) v = v := by
    dsimp [u,normalized]
    abel
  rwa [he] at h

theorem modKnown_le_dual_kernel (i : Fin 2) :
    modKnown i ≤ LinearMap.ker (modDual i) := by
  apply sup_le (sup_le (modOrbit_le_dual_kernel i) (modCore_le_dual_kernel i))
  apply Submodule.span_le.mpr
  intro v hv
  have he : v = modCurve i := hv
  subst v
  exact LinearMap.mem_ker.mpr (dual_curve_zero i)

theorem modWitness_outside (i : Fin 2) : modWitness i ∉ modKnown i := by
  intro h
  have hz := LinearMap.mem_ker.mp (modKnown_le_dual_kernel i h)
  rw [dual_witness_one] at hz
  exact one_ne_zero hz

theorem modWitness_tangent (i : Fin 2) :
    modWitness i ∈ actualKernel (markPoint i) := by
  apply (modKernel_actual i _).mpr
  have he : unnumberMod (modWitness i) = variation (modParameter i) := by
    apply point_eq <;> intro s a <;>
      simp [unnumberMod,modWitness,Decomposition.coordinates]
  rw [he]
  exact tangent_all _ (modDen_ne i)

theorem modSupport_binding (d : Dec F3) :
    numberedSupport (fun x => d.coordinates ((variableNumber 48).symm x)) =
      externalSupport d := by
  ext s
  simp only [numberedSupport,externalSupport,Finset.mem_filter,externalTerms,
    Finset.mem_sdiff,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hs,x,hx,hn⟩
    have he := (coordinateTerm_binding x).trans hx
    rcases hxy : (variableNumber 48).symm x with ⟨t,m,a⟩
    rw [hxy] at he hn
    change t = s at he
    subst t
    refine ⟨hs,a,?_⟩
    cases m with
    | u => exact Or.inl hn
    | v => exact Or.inr (Or.inl hn)
    | w => exact Or.inr (Or.inr hn)
  · rintro ⟨hs,a,ha⟩
    refine ⟨hs,?_⟩
    have aux (m : Mode) (hn : d.coordinates (s,m,a) ≠ 0) :
        ∃ x : Fin 2304, coordinateTerm x = s ∧
          d.coordinates ((variableNumber 48).symm x) ≠ 0 := by
      refine ⟨variableNumber 48 (s,m,a),?_,?_⟩
      · rw [← coordinateTerm_binding,Equiv.symm_apply_apply]
      · rwa [Equiv.symm_apply_apply]
    rcases ha with h | h | h
    · exact aux .u h
    · exact aux .v h
    · exact aux .w h

theorem modWitness_support (i : Fin 2) : (numberedSupport (modWitness i)).card = 16 := by
  rw [modWitness,modSupport_binding]
  fin_cases i <;> decide +kernel

/-- Both original finite-field marks have minimum external support 16,
among all tangent representatives outside the complete known space. -/
theorem modular_minimum_external_support (i : Fin 2) :
    (∀ v ∈ actualKernel (markPoint i), v ∉ modKnown i → 16 ≤ (numberedSupport v).card) ∧
      ∃ v ∈ actualKernel (markPoint i), v ∉ modKnown i ∧ (numberedSupport v).card = 16 :=
  ⟨modSupport_lower i,modWitness i,modWitness_tangent i,modWitness_outside i,
    modWitness_support i⟩

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.modKernel_actual
#print axioms Brent.Paper2.RestrictedTangents.External.modKnown_le_dual_kernel
#print axioms Brent.Paper2.RestrictedTangents.External.modular_minimum_external_support
