import Brent.Paper2.Nonlinear.CrossCommonPivotSwap

/-! One ordered generic axis is enough. Construct the opposite ordered
specialization using algebraic independence, not a substitution into an
arbitrary rational denominator. This is independent of the graph jet
elimination, which still has to prove the first axis. -/
namespace Brent.Paper2.Nonlinear.Agent47RootSwapTransport
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open Residual
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)
open Receiving
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Agent27RankSource (base firstRoot secondRoot)
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _

def swappedCoordinates : Fin 7 → Extension :=
  ![inclusion movingBase.A,inclusion movingBase.T,inclusion movingBase.s,
    inclusion movingBase.r,inclusion movingBase.z,inclusion movingBase.y,emm]

theorem swapped_den_nonzero : 1+inclusion ratio*emm≠0 := by
  intro hz
  have hp : inclusion p0≠0 := fun h => p0_nonzero
    (inclusion_injective (by simpa using h))
  have hr : inclusion ratio*inclusion p0=inclusion p1 := by
    rw [ratio,map_div₀,div_mul_cancel₀ _ hp]
  have hm : inclusion ratio*inclusion cg+
      inclusion movingBase.A*(inclusion ratio)^2-1≠0 := by
    intro h
    apply Agent33MarkedDescentRoots.mobius_nonzero
    apply inclusion_injective
    simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_zero] using h
  apply hm
  have hs := root_sum_actual
  have ht := root_product_actual
  linear_combination
    (inclusion ratio)*hs+
    (inclusion ratio)^2*ht+
    inclusion actualInput.u*inclusion ratio*hr-
    (1+inclusion ratio*ell)*hz

theorem swapped_companion :
    ell=Agent27RankSource.companion (inclusion movingBase.A)
      (inclusion cg) (inclusion ratio) emm := by
  have hp : inclusion p0≠0 := fun h => p0_nonzero
    (inclusion_injective (by simpa using h))
  have hd : 1+(inclusion p1/inclusion p0)*emm≠0 := by
    simpa only [ratio,map_div₀] using swapped_den_nonzero
  have hs : emm+ell= -inclusion cg-inclusion actualInput.u*inclusion p1 := by
    rw [add_comm,root_sum_actual]
  have ht : emm*ell=inclusion actualInput.u*inclusion p0-inclusion movingBase.A := by
    rw [mul_comm,root_product_actual]
  simpa only [ratio,map_div₀] using
    (Agent27RankSource.companion_unique (inclusion movingBase.A) (inclusion cg)
      (inclusion p0) (inclusion p1) emm ell (inclusion actualInput.u) hp hd hs ht)

abbrev Swapped := IntermediateField.adjoin Rat (Set.range swappedCoordinates)

def swappedCoord (i : Fin 7) : Swapped :=
  ⟨swappedCoordinates i,IntermediateField.subset_adjoin Rat _ ⟨i,rfl⟩⟩

def swappedBase : GraphBase Swapped :=
  ⟨swappedCoord 0,swappedCoord 1,swappedCoord 2,
    swappedCoord 3,swappedCoord 4,swappedCoord 5⟩

theorem swapped_base_binding :
    mapGraph Swapped.val.toRingHom swappedBase=extBase := rfl

def swappedCg : Swapped := PhysicalSource.cg swappedBase.physical
def swappedRatio : Swapped := PhysicalReference.rulingRatio swappedBase

theorem swapped_cg_binding : (swappedCg : Extension)=inclusion cg := by
  have h := cg_map Swapped.val.toRingHom swappedBase.physical
  rw [physical_map,swapped_base_binding] at h
  have h' := cg_map inclusion movingBase.physical
  rw [physical_map] at h'
  exact h.trans h'.symm

theorem swapped_ratio_binding : (swappedRatio : Extension)=inclusion ratio := by
  have h := ratio_map Swapped.val.toRingHom swappedBase
  rw [swapped_base_binding] at h
  have h' := ratio_map inclusion movingBase
  exact h.trans h'.symm

def recoveredEll : Swapped :=
  Agent27RankSource.companion swappedBase.A swappedCg swappedRatio (swappedCoord 6)

theorem recovered_ell_binding : (recoveredEll : Extension)=ell := by
  change Swapped.val.toRingHom recoveredEll=ell
  unfold recoveredEll
  rw [companion_map_exact]
  rw [show Swapped.val.toRingHom swappedBase.A=inclusion movingBase.A from rfl,
    show Swapped.val.toRingHom (swappedCoord 6)=emm from rfl,
    show Swapped.val.toRingHom swappedCg=inclusion cg from swapped_cg_binding,
    show Swapped.val.toRingHom swappedRatio=inclusion ratio from swapped_ratio_binding]
  exact swapped_companion.symm

theorem original_in_swapped (i : Fin 7) : actualCoordinates i∈Swapped := by
  have h (j : Fin 7) : swappedCoordinates j∈Swapped := (swappedCoord j).property
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact recovered_ell_binding ▸ recoveredEll.property

theorem swapped_independent : AlgebraicIndependent Rat swappedCoordinates :=
  independent_of_contains swappedCoordinates actualCoordinates
    ordered_independent original_in_swapped

def swappedSpecialize : GenericPolynomial →+* Extension :=
  MvPolynomial.eval₂Hom (Int.castRingHom Extension) swappedCoordinates

theorem swapped_specialize_factor :
    swappedSpecialize=(MvPolynomial.aeval swappedCoordinates).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom Rat)) := by
  ext <;> simp [swappedSpecialize]

theorem swapped_specialize_injective : Function.Injective swappedSpecialize := by
  rw [swapped_specialize_factor]
  exact (algebraicIndependent_iff_injective_aeval.mp swapped_independent).comp
    (MvPolynomial.map_injective _ (Int.cast_injective (R:=Rat)))

/-- Every nonzero polynomial denominator remains nonzero in the
opposite ordered realization. No specialization at a graph root is used. -/
theorem swapped_polynomial_den_nonzero {d : GenericPolynomial} (hd : d ≠ 0) :
    swappedSpecialize d ≠ 0 := by
  intro h
  apply hd
  apply swapped_specialize_injective
  simpa only [map_zero] using h

/-- The opposite ordered embedding exists on the entire generic field. -/
def swapMap : GenericField →+* Extension :=
  IsFractionRing.lift swapped_specialize_injective

theorem swapMap_poly (p : GenericPolynomial) :
    swapMap (algebraMap GenericPolynomial GenericField p)=swappedSpecialize p :=
  IsFractionRing.lift_algebraMap swapped_specialize_injective p

theorem swapMap_x (i : Fin 7) :
    swapMap (Agent27RankSource.x i)=swappedCoordinates i := by
  rw [Agent27RankSource.x,swapMap_poly]
  simp [swappedSpecialize]

theorem swapMap_base : mapGraph swapMap base=extBase := by
  unfold mapGraph Agent27RankSource.base extBase
  simp only [swapMap_x]
  rfl

theorem swapMap_first : swapMap firstRoot=emm := swapMap_x 6

theorem swapMap_second : swapMap secondRoot=ell := by
  unfold Agent27RankSource.secondRoot
  rw [companion_map_exact]
  have hc := cg_map swapMap base.physical
  rw [physical_map,swapMap_base] at hc
  have hc' := cg_map inclusion movingBase.physical
  rw [physical_map] at hc'
  rw [hc,← hc',ratio_map,swapMap_base,← ratio_map inclusion movingBase,
    swapMap_first]
  have hA : swapMap base.A=inclusion movingBase.A := swapMap_x 0
  rw [hA]
  exact swapped_companion.symm

theorem swapMap_input :
    mapInput swapMap ActualGenericCrossClosure.v=
      mapInput genericMap ActualGenericCrossClosure.v := by
  have hA : swapMap base.A=inclusion movingBase.A := swapMap_x 0
  have hA' : genericMap base.A=inclusion movingBase.A := genericMap_x 0
  unfold ActualGenericCrossClosure.v Agent34PhysicalUnits.orderedInput mapInput
  simp only [map_div₀,map_add,map_mul,map_zero,swapMap_first,swapMap_second,
    generic_first_binding,generic_second_binding,hA,hA',actual_ruling_map,
    swapMap_base,generic_base_binding]
  rw [mul_comm emm ell]

section Naturality
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (f : F →+* G)

theorem tripleCoeff_map (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) F)
    (i j : Fin 8) :
    CubicReduction.mapCoeff f (tripleCoeff A B C i j)=
      tripleCoeff (fun k => (A k).map f) (fun k => (B k).map f)
        (fun k => (C k).map f) i j := by
  simp only [tripleCoeff,CubicReduction.mapCoeff,map_add,
    ← entry_map f,Matrix.map_mul]

theorem difference_map (a b : CubicReduction.Coeff F) :
    CubicReduction.mapCoeff f (ActualCubic.difference a b)=
      ActualCubic.difference (CubicReduction.mapCoeff f a)
        (CubicReduction.mapCoeff f b) := by
  cases a; cases b
  simp [CubicReduction.mapCoeff,ActualCubic.difference]

theorem commCoeff_map (A B C : Fin 3 → Matrix (Fin 8) (Fin 8) F)
    (i j : Fin 8) :
    CubicReduction.mapCoeff f (commCoeff A B C i j)=
      commCoeff (fun k => (A k).map f) (fun k => (B k).map f)
        (fun k => (C k).map f) i j := by
  simp only [commCoeff,difference_map,tripleCoeff_map]

theorem crossCoeff_map (b : GraphBase F) (v : Input F) (l m : F)
    (h : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff f (crossCoeff (EtaArchive.actualSource b) v l m h i j)=
      crossCoeff (EtaArchive.actualSource (mapGraph f b)) (mapInput f v)
        (f l) (f m) h i j := by
  unfold crossCoeff
  rw [commCoeff_map]
  have hE : (fun k => (evenAffine b m true k).map f)=
      evenAffine (mapGraph f b) (f m) true :=
    funext (evenAffine_map f b m true)
  have hJ : (fun k => (inverseAffine b l false k).map f)=
      inverseAffine (mapGraph f b) (f l) false :=
    funext (inverseAffine_map f b l false)
  have hN : (fun k => (oddAffine (EtaArchive.actualSource b) v l m h k).map f)=
      oddAffine (EtaArchive.actualSource (mapGraph f b)) (mapInput f v)
        (f l) (f m) h := by
    funext k
    rw [oddAffine_map,source_map]
  change commCoeff (fun k => (evenAffine b m true k).map f)
    (fun k => (inverseAffine b l false k).map f)
    (fun k => (oddAffine (EtaArchive.actualSource b) v l m h k).map f) i j=_
  rw [hE,hJ,hN] <;> rfl

theorem reduce_map (n q : CubicReduction.Coeff F) :
    CubicReduction.mapCoeff f (CubicReduction.reduce n q)=
      CubicReduction.reduce (CubicReduction.mapCoeff f n)
        (CubicReduction.mapCoeff f q) := by
  unfold CubicReduction.reduce
  rw [CubicReduction.map_reduction]
  simp [CubicReduction.mapCoeff,map_div₀]

theorem leftReduced_map (b : GraphBase F) (v : Input F) (l m : F)
    (h : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff f (leftReduced b v l m h i j)=
      leftReduced (mapGraph f b) (mapInput f v) (f l) (f m) h i j := by
  unfold leftReduced
  rw [reduce_map,crossCoeff_map,chartCoeff_map]

theorem fiveVector_map (n : CubicReduction.Coeff F) (k : Fin 5) :
    f (fiveVector n k)=fiveVector (CubicReduction.mapCoeff f n) k := by
  fin_cases k <;> rfl

theorem leftMatrix_map (b : GraphBase F) (v : Input F) (l m : F)
    (h : Fin 2) (k : Fin 5) :
    (leftMatrix b v l m h k).map f=
      leftMatrix (mapGraph f b) (mapInput f v) (f l) (f m) h k := by
  ext i j
  change f (fiveVector (leftReduced b v l m h i j) k)=_
  rw [fiveVector_map,leftReduced_map] <;> rfl
end Naturality

/-- Transport actual generic left-axis vanishing to the reversed
root order using two injective fraction-field embeddings. -/
theorem swapped_axis_of_left
    (ha : ∀ h : Fin 2,leftMatrix base ActualGenericCrossClosure.v
      firstRoot secondRoot h 0=0) (h : Fin 2) :
    leftMatrix base ActualGenericCrossClosure.v secondRoot firstRoot h 0=0 := by
  have hz := congrArg (fun M : Matrix (Fin 8) (Fin 8) GenericField =>
    M.map swapMap) (ha h)
  rw [leftMatrix_map,swapMap_base,swapMap_first,swapMap_second,
    Matrix.map_zero,swapMap_input] at hz
  have he := leftMatrix_map genericMap base ActualGenericCrossClosure.v
    secondRoot firstRoot h 0
  rw [generic_base_binding,generic_second_binding,generic_first_binding,hz] at he
  ext i j
  apply genericMap.injective
  simpa only [map_zero,Matrix.zero_apply] using congrFun (congrFun he i) j

theorem axes_of_left
    (ha : ∀ h : Fin 2,leftMatrix base ActualGenericCrossClosure.v
      firstRoot secondRoot h 0=0) : ActualGenericCrossClosure.axes := by
  refine ⟨ha,?_⟩
  intro h
  rw [Receiving.CrossCommonPivotSwap.right_axis_is_swapped_left
    (Agent34PhysicalUnits.actual_openChart 0 0)
    Agent34PhysicalUnits.actual_ccd_nonzero h]
  exact swapped_axis_of_left ha h

/-- No independent right-axis proof is needed in the generic cross
elimination. The single remaining left-axis premise is explicit. -/
theorem crossZeros_of_left
    (ha : ∀ h : Fin 2,leftMatrix base ActualGenericCrossClosure.v
      firstRoot secondRoot h 0=0) : Agent33MarkedDescentChart.CrossZeros :=
  ActualGenericCrossClosure.crossZeros_of_axes (axes_of_left ha)

end
end Brent.Paper2.Nonlinear.Agent47RootSwapTransport
