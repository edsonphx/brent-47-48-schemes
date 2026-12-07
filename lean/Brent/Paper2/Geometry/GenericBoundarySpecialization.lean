import Brent.Paper2.Geometry.GenericBoundaryArc

/-! Every absolute output of the generic cubic component is regular
on the actual two-variable deformation of the rational zero section.
The field embedding identifies the kernels before the residue map
is taken. Thus the specialization does not compare unrelated formal
completions. -/
namespace Brent.Paper2.Geometry.GenericBoundarySpecialization
open scoped BigOperators
open Nonlinear Residual
open RelativeTransport RelativeFrame AbsoluteRawDescent AbsoluteGraphDescent
open GenericReceivingNaturality RelativeTargetBinding AbsoluteDivisorBinding
open AbsoluteParameterDominance (F genericBase)
open GenericBoundaryArc
open GenericCompatibleComponent (Component coefficient)
open RegularOver
open Receiving PhysicalSource
noncomputable section
local instance : DecidableEq F := Classical.decEq F
local instance : DecidableEq ArcField := Classical.decEq ArcField
local instance : Fact (Irreducible GenericCubicLocal.genericPolynomial) :=
  ⟨GenericCubicLocal.generic_irreducible⟩
local instance : CharZero Component :=
  CharZero.of_injective coefficient coefficient.injective

def s0 : Receiving.Source F := EtaArchive.actualSource genericBase
def v0 : Receiving.Input F := GenericZeroSection.zeroInput
def b1 : Receiving.GraphBase ArcField := mapBase constants genericBase
def s1 : Receiving.Source ArcField := mapSource constants s0
def v1 : Receiving.Input ArcField := ⟨emb uBar,emb aBar,emb bBar⟩

theorem const_matrix {n m : Nat} (M : Matrix (Fin n) (Fin m) F) :
    MatAt ctx (M.map constants) M := fun i j => constant_regular (M i j)

theorem source_binding : s1=EtaArchive.actualSource b1 :=
  actualSource_map constants genericBase

theorem componentSource_binding :
    mapSource componentArc (EtaArchive.actualSource GenericCompatibleComponent.graph)=s1 := by
  rw [actualSource_map,componentArc_base,source_binding]

theorem S_regular : MatAt ctx (Receiving.S s1 v1) (Receiving.S s0 v0) := by
  have hp0 : At ctx (ruling b1 (gauge b1) 0) (ruling genericBase (gauge genericBase) 0) := by
    rw [← gauge_map constants,← ruling_map constants]
    exact constant_regular _
  have hp1 : At ctx (ruling b1 (gauge b1) 1) (ruling genericBase (gauge genericBase) 1) := by
    rw [← gauge_map constants,← ruling_map constants]
    exact constant_regular _
  have hQ : MatAt ctx (Q b1) (Q genericBase) := by
    rw [← Q_map constants]
    exact const_matrix _
  have hX : MatAt ctx (Receiving.X b1) (Receiving.X genericBase) := by
    rw [← X_map constants]
    exact const_matrix _
  unfold Receiving.S
  exact cache ctx (matrix_add ctx hQ (matrix_smul ctx u_regular
    (matrix_sub ctx (matrix_smul ctx hp0 (matrix_one ctx))
      (matrix_smul ctx hp1 hX))))

theorem S0_ne : (Receiving.S s0 v0).det≠0 := by
  simpa [Receiving.S,s0,v0,GenericZeroSection.zeroInput,ZeroSection.input,cache_eq] using
    GenericZeroSection.Q_ne

theorem L_regular : MatAt ctx (Receiving.L s1 v1) (Receiving.L s0 v0) := by
  have hQ : MatAt ctx (Q b1) (Q genericBase) := by
    rw [← Q_map constants]
    exact const_matrix _
  exact cache ctx (matrix_mul ctx hQ (matrix_inv ctx S_regular S0_ne))

theorem mn_regular : At ctx (mn s1 v1) (mn s0 v0) := by
  have hp0 : At ctx (ruling b1 (gauge b1) 0) (ruling genericBase (gauge genericBase) 0) := by
    rw [← gauge_map constants,← ruling_map constants]
    exact constant_regular _
  have hp1 : At ctx (ruling b1 (gauge b1) 1) (ruling genericBase (gauge genericBase) 1) := by
    rw [← gauge_map constants,← ruling_map constants]
    exact constant_regular _
  have hc : At ctx (cg b1.physical) (cg genericBase.physical) := by
    rw [physical_natural,← cg_natural constants]
    exact constant_regular _
  have hA : At ctx b1.A genericBase.A := constant_regular _
  unfold mn
  exact add ctx (mul ctx a_regular (sub ctx (neg ctx hc) (mul ctx u_regular hp1)))
    (mul ctx b_regular (sub ctx (mul ctx u_regular hp0) hA))

theorem mixing_regular (i : Fin 3) (j : Fin 4) :
    At ctx (mixing b1 (gauge b1) s1.eta i j)
      (mixing genericBase (gauge genericBase) s0.eta i j) := by
  change At ctx (mixing (mapBase constants genericBase) (gauge (mapBase constants genericBase))
    (constants ∘ s0.eta) i j) _
  rw [← gauge_map constants,← mixing_map constants]
  exact constant_regular _

theorem oddMix_regular (j : Fin 4) : At ctx (oddMix s1 v1 j) (oddMix s0 v0 j) := by
  exact add ctx (add ctx (mul ctx a_regular (mixing_regular 0 j))
    (mul ctx mn_regular (mixing_regular 1 j))) (mul ctx b_regular (mixing_regular 2 j))

theorem qo_regular : At ctx (qo s1 v1) (qo s0 v0) :=
  add ctx (one ctx) (oddMix_regular 0)

theorem qo0_ne : qo s0 v0≠0 := by
  rw [show qo s0 v0=(gauge genericBase).lv⁻¹ from
    ZeroSection.qo_eq s0 GenericZeroSection.graphOpen GenericZeroSection.B01_ne]
  exact inv_ne_zero (ZeroSection.lv_ne genericBase GenericZeroSection.graphOpen)

theorem R_regular (h : Fin 4) : MatAt ctx (PhysicalSource.R b1.physical h)
    (PhysicalSource.R genericBase.physical h) := by
  rw [physical_natural,← receiver_natural constants]
  exact const_matrix _

theorem D_regular (h : Fin 4) : MatAt ctx (PhysicalSource.D b1.physical h)
    (PhysicalSource.D genericBase.physical h) := by
  rw [physical_natural,← donor_natural constants]
  exact const_matrix _

theorem receiving_regular (h : Fin 4) :
    MatAt ctx (receiving s1 v1 h) (receiving s0 v0 h) := by
  have hq := RegularOver.inv ctx qo_regular qo0_ne
  fin_cases h
  · apply cache ctx
    exact matrix_add ctx (R_regular 0) (matrix_mul ctx L_regular
      (matrix_add ctx (matrix_smul ctx a_regular (D_regular 0))
        (matrix_smul ctx mn_regular (D_regular 1))))
  · apply cache ctx
    exact matrix_add ctx (R_regular 1) (matrix_mul ctx L_regular
      (matrix_sub ctx (matrix_smul ctx b_regular (D_regular 0))
        (matrix_smul ctx a_regular (D_regular 1))))
  · apply cache ctx
    exact matrix_add ctx (R_regular 2) (matrix_smul ctx hq
      (matrix_mul ctx L_regular
        (matrix_add ctx (matrix_smul ctx (oddMix_regular 1) (D_regular 2))
          (matrix_smul ctx (oddMix_regular 2) (D_regular 3)))))
  · apply cache ctx
    exact matrix_add ctx (R_regular 3) (matrix_smul ctx hq
      (matrix_mul ctx L_regular
        (matrix_sub ctx (matrix_smul ctx (oddMix_regular 3) (D_regular 2))
          (matrix_smul ctx (oddMix_regular 1) (D_regular 3)))))

theorem shift_regular (h : Fin 4) :
    MatAt ctx (shiftInPhysical b1 (gauge b1) h)
      (shiftInPhysical genericBase (gauge genericBase) h) := by
  rw [← shifted_natural constants]
  exact const_matrix _

theorem aggregate_regular (g : Fin 2) (h : Fin 8) :
    MatAt ctx (Receiving.aggregate s1 v1 g h) (Receiving.aggregate s0 v0 g h) := by
  fin_cases g <;> by_cases hh : h.val<4 <;>
    simp only [Receiving.aggregate,Fin.isValue,show (1:Fin 2)≠0 by decide,
      if_true,if_false,hh]
  · exact matrix_zero ctx
  · exact receiving_regular _
  · exact D_regular _
  · exact matrix_sub ctx (shift_regular _) (receiving_regular _)

theorem full_regular (g : Fin 2) :
    MatAt ctx (full (Receiving.aggregate s1 v1 g))
      (full (Receiving.aggregate s0 v0 g)) := by
  intro i j
  exact aggregate_regular g i _ _

theorem undo_regular (g : Fin 2) :
    MatAt ctx (undoField b1 (full (Receiving.aggregate s1 v1 g)))
      (undoField genericBase (full (Receiving.aggregate s0 v0 g))) := by
  have hP : MatAt ctx (graphMatrix b1) (graphMatrix genericBase) := by
    rw [← graph_natural constants]
    exact const_matrix _
  have hI : MatAt ctx (Receiving.inv (lowerGraph b1))
      (Receiving.inv (lowerGraph genericBase)) := by
    rw [← lowerGraph_natural constants,← map_inv_mat constants]
    exact const_matrix _
  have hU : MatAt ctx (firstHalf (full (Receiving.aggregate s1 v1 g)))
      (firstHalf (full (Receiving.aggregate s0 v0 g))) :=
    fun i j => full_regular g (lo i) j
  have hL : MatAt ctx (secondHalf (full (Receiving.aggregate s1 v1 g)))
      (secondHalf (full (Receiving.aggregate s0 v0 g))) :=
    fun i j => full_regular g (hi i) j
  have hN := matrix_mul ctx hI hL
  have hTop := matrix_add ctx hU (matrix_mul ctx hP hN)
  intro i j
  unfold undoField stack
  split
  · exact hTop _ _
  · exact hN _ _

theorem raw_regular (g : Fin 2) :
    MatAt ctx (raw b1.A b1.T b1.s b1.r b1.c
      (undoField b1 (full (Receiving.aggregate s1 v1 g))))
      (raw genericBase.A genericBase.T genericBase.s genericBase.r genericBase.c
        (undoField genericBase (full (Receiving.aggregate s0 v0 g)))) := by
  have hF : MatAt ctx (OriginalFrames.frame0
      (OriginalFrames.graphModuli b1.A b1.T b1.s b1.r b1.c))
      (OriginalFrames.frame0 (OriginalFrames.graphModuli genericBase.A
        genericBase.T genericBase.s genericBase.r genericBase.c)) := by
    rw [← frame0_natural constants]
    exact const_matrix _
  have hG : MatAt ctx (rightFrame
      (OriginalFrames.graphModuli b1.A b1.T b1.s b1.r b1.c))
      (rightFrame (OriginalFrames.graphModuli genericBase.A
        genericBase.T genericBase.s genericBase.r genericBase.c)) := by
    rw [← rightFrame_natural constants]
    exact const_matrix _
  have hW (j : Fin 64) : At ctx (weight b1.A b1.T b1.s b1.r b1.c j)
      (weight genericBase.A genericBase.T genericBase.s genericBase.r genericBase.c j) := by
    rw [← weight_natural constants]
    exact constant_regular _
  have hD : MatAt ctx (Matrix.diagonal (weight b1.A b1.T b1.s b1.r b1.c))
      (Matrix.diagonal (weight genericBase.A genericBase.T genericBase.s genericBase.r genericBase.c)) := by
    intro i j
    by_cases h : i=j
    · subst j; simpa [Matrix.diagonal_apply] using hW i
    · simpa [Matrix.diagonal_apply,h] using zero ctx
  exact matrix_mul ctx (matrix_mul ctx hF (matrix_mul ctx (undo_regular g) hD)) hG

def zeroBases : Core.Base → F :=
  OriginalFrames.graphSectionBase genericBase.A genericBase.T genericBase.s genericBase.r genericBase.c

def zeroEntries : AbsoluteAggregates.AggregateIndex → F :=
  entries genericBase.A genericBase.T genericBase.s genericBase.r genericBase.c
    (fun g => undoField genericBase (full (Receiving.aggregate s0 v0 g)))

def zeroMap : AbsoluteAggregates.P →ₐ[Rat] F :=
  AbsoluteAggregates.evaluation zeroBases zeroEntries

theorem base_regular (i : Core.Base) :
    At ctx (componentArc (GenericCompatibleComponent.bases i)) (zeroBases i) := by
  have h := congrFun (base_natural componentArc GenericCompatibleComponent.graph) i
  change componentArc (GenericCompatibleComponent.bases i)=_ at h
  rw [componentArc_base] at h
  rw [h,← congrFun (base_natural constants genericBase) i]
  exact constant_regular _

theorem entry_regular (i : AbsoluteAggregates.AggregateIndex) :
    At ctx (componentArc (GenericCompatibleComponent.aggregates i)) (zeroEntries i) := by
  have h := congrFun (output_map componentArc GenericCompatibleComponent.graph
    GenericCompatibleComponent.input) i
  change componentArc (GenericCompatibleComponent.aggregates i)=_ at h
  rw [componentArc_base,componentArc_input,← source_binding] at h
  rw [h]
  exact raw_regular i.1 i.2.1 (pairCol (i.2.2.1,i.2.2.2))

def baseBar (i : Core.Base) : Series := RegularOver.lift ctx (base_regular i)
def entryBar (i : AbsoluteAggregates.AggregateIndex) : Series :=
  RegularOver.lift ctx (entry_regular i)

def seriesMap : AbsoluteAggregates.P →ₐ[Rat] Series :=
  AbsoluteAggregates.evaluation baseBar entryBar

def embAlg : Series →ₐ[Rat] ArcField :=
  { emb with commutes' := fun r => by simp [Rat.algebraMap_eq_cast] }
def rhoAlg : Series →ₐ[Rat] F :=
  { rho with commutes' := fun r => by simp [Rat.algebraMap_eq_cast] }
def arcAlg : Component →ₐ[Rat] ArcField :=
  { componentArc with commutes' := fun r => by simp [Rat.algebraMap_eq_cast] }

theorem generic_binding :
    embAlg.comp seriesMap=arcAlg.comp GenericCompatibleComponent.map := by
  rw [seriesMap,GenericCompatibleComponent.map,AbsoluteAggregates.evaluation_natural,
    AbsoluteAggregates.evaluation_natural]
  congr 1
  · funext i
    exact RegularOver.lift_emb ctx (base_regular i)
  · funext i
    exact RegularOver.lift_emb ctx (entry_regular i)

theorem zero_binding : rhoAlg.comp seriesMap=zeroMap := by
  rw [seriesMap,zeroMap,AbsoluteAggregates.evaluation_natural]
  congr 1
  · funext i
    exact RegularOver.lift_mark ctx (base_regular i)
  · funext i
    exact RegularOver.lift_mark ctx (entry_regular i)

/-- The actual compatible image contains the entire generic rational
zero section in its affine closure. This is a specialization of the
same irreducible cubic field, through a regular coefficient ring. -/
theorem B_le_zero : Bideal≤RingHom.ker zeroMap.toRingHom := by
  intro p hp
  rw [← GenericCompatibleComponent.actual_prime_kernel] at hp
  change GenericCompatibleComponent.map p=0 at hp
  have he := DFunLike.congr_fun generic_binding p
  change emb (seriesMap p)=componentArc (GenericCompatibleComponent.map p) at he
  rw [hp,map_zero] at he
  have hz : seriesMap p=0 := ctx.inj (by simpa using he)
  change zeroMap p=0
  rw [← zero_binding]
  change rho (seriesMap p)=0
  rw [hz,map_zero]

end
end Brent.Paper2.Geometry.GenericBoundarySpecialization
