import Brent.Paper2.Nonlinear.MovingReducedCoefficientTransport
import Brent.Paper2.Nonlinear.FixedPolynomialJetTransport
import Brent.Paper2.Nonlinear.CrossRulingGraphBridge

/-! Exact archive-axis binding on each actual graph component. The
characteristic-zero common polynomial identity is lifted before the
moving root is evaluated. Both axes retain the original reduction pivot. -/
namespace Brent.Paper2.Nonlinear.MovingArchiveAxisTransport
open Receiving Receiving.FirstJetPath Receiving.CrossBoundary
open Receiving.CrossComplement Receiving.CrossRulingJet
open Receiving.CubicBalance Receiving.ActualDonorCancellation
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open CrossRigidityFixedField MarkedDescentNaturality
open RegularOrderedRootJet (localJet)
open MovingRootPhysicalTransport MovingReferenceTransport
open MovingReducedCoefficientTransport ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

private theorem shifted_block_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin 8) (Fin 8) R) (x : R) (g : Fin 2) :
    (CrossPolynomialOperator.block A g+x • (1 : Matrix (Fin 4) (Fin 4) R)).map f=
      CrossPolynomialOperator.block (A.map f) g+f x • 1 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i=j <;>
    simp [CrossPolynomialOperator.block,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hij]

theorem fixed_gauge_regular :
    MatAt (ctx o) (fixedGauge base) (fixedGauge anchor) :=
  matrix_mul (ctx o)
    (matrix_inv (ctx o) (RankPhysical.receiver_regular o 1) (by decide))
    (matrix_inv (ctx o) (RankReference.om_regular o) (by decide))

theorem fixed_gauge_transport :
    transportMatrix (ctx o) (localJet o) (fixed_gauge_regular o)=
      dj (fixedGauge (physicalBase o)) 0 := by
  calc
    _ = ((fixedGauge fixedBase).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [CrossRigidity.fixedGauge_map,fixedBase_map])
    _ = _ := by
      rw [CrossRigidity.fixedGauge_map,fixedBase_graph]
      rfl

/-- Lift the complete fixed gauge of each original pure-axis matrix. -/
theorem gauged_axis_lift (h g s : Fin 2) :
    ∃ A : Matrix (Fin 4) (Fin 4) (Local o),
      A.map (emb o)=blockAt
        (PhysicalSource.Om base.physical*(genericAxis h s*fixedGauge base))
        g (CrossPolynomialOperator.other g) ∧
      A.map (localJet o)=gaugedAxis (physicalBase o)
        (graphRoot o) (graphOther o) h g s := by
  let C := ctx o
  let f := localJet o
  obtain ⟨M,hMe,hMj⟩ := axis_lift o h s
  obtain ⟨O,hOe,_⟩ := matrix_lift C (RankReference.om_regular o)
  obtain ⟨G,hGe,_⟩ := matrix_lift C (fixed_gauge_regular o)
  have hOj : O.map f=dj (PhysicalSource.Om (physicalBase o).physical) 0 := by
    rw [← transportMatrix_of_lift C f _ O hOe,omega_transport]
    rfl
  have hGj : G.map f=dj (fixedGauge (physicalBase o)) 0 := by
    rw [← transportMatrix_of_lift C f _ G hGe,fixed_gauge_transport]
  let A := CrossProjectorBinding.blockAt8 (O*(M*G)) g (CrossPolynomialOperator.other g)
  refine ⟨A,?_,?_⟩
  · change CrossProjectorBinding.blockAt8 ((O*(M*G)).map (emb o))
      g (CrossPolynomialOperator.other g)=_
    rw [Matrix.map_mul,Matrix.map_mul,hOe,hMe,hGe]
    rfl
  · change CrossProjectorBinding.blockAt8 ((O*(M*G)).map f)
      g (CrossPolynomialOperator.other g)=_
    rw [Matrix.map_mul,Matrix.map_mul,hOj,hMj,hGj]
    have hO : CrossProjectorBinding.Even8
        (dj (PhysicalSource.Om (physicalBase o).physical) 0) :=
      JetSpectral.dj_even _ _ (omega_even _) JetSpectral.even_zero_field
    have hG : CrossProjectorBinding.Even8 (dj (fixedGauge (physicalBase o)) 0) :=
      JetSpectral.dj_even _ _
        (gauge_even (physicalBase o) (GraphAxis.physical_graph_receiver o)
          (GraphAxis.physical_graph_omega o)) JetSpectral.even_zero_field
    rw [CrossProjectorBinding.blockAt8_left _ _ hO,
      CrossProjectorBinding.blockAt8_right _ _ hG]
    change dj (Receiving.block (PhysicalSource.Om (physicalBase o).physical) g) 0*
      (axisBlock (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h g s*
        dj (Receiving.block (fixedGauge (physicalBase o))
          (CrossPolynomialOperator.other g)) 0)=_
    exact (mul_assoc _ _ _).symm

/-- The whole ruling-times-determinant clearing factor is transported,
including its derivative. No zero is obtained from its residue. -/
theorem axis_factor_lift {x : K} {a : E} (hx : At (ctx o) x a)
    (z w : L o)
    (hxjet : transport (ctx o) (localJet o) hx=
      rootJet (PhysicalReference.rulingRatio (physicalBase o)) z w) (g : Fin 2) :
    ∃ r : Local o, emb o r=actualAxisFactor base x g ∧
      localJet o r=movingDen (PhysicalReference.rulingRatio (physicalBase o)) z w*
        movingShiftDet (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
          z w g := by
  let C := ctx o
  let f := localJet o
  let b := physicalBase o
  let p := PhysicalReference.rulingRatio b
  obtain ⟨X₀,hXe,_⟩ := matrix_lift C (RankReference.x_regular o)
  let x₀ := lift C hx
  let p₀ := lift C (RankReference.ratio_regular o)
  have hxe : emb o x₀=x := lift_emb C hx
  have hpe : emb o p₀=PhysicalReference.rulingRatio base :=
    lift_emb C (RankReference.ratio_regular o)
  have hxj : f x₀=rootJet p z w := hxjet
  have hpj : f p₀=constantJet p := by
    change transport (ctx o) (localJet o) (RankReference.ratio_regular o)=_
    rw [ratio_transport,← graph_ratio]
    rfl
  have hXj : X₀.map f=dj (X b) 0 := by
    rw [← transportMatrix_of_lift C f _ X₀ hXe,X_transport]
    rfl
  let Z := CrossPolynomialOperator.block X₀ g+x₀ •
    (1 : Matrix (Fin 4) (Fin 4) (Local o))
  have hZe : Z.map (emb o)=Receiving.block (shift (X base) x) g := by
    rw [shifted_block_map,hXe,hxe,shifted_block]
    rfl
  have hZj : Z.map f=dj (Receiving.block (shift (X b) z) g)
      (rootDot p z w • (1 : Matrix (Fin 4) (Fin 4) (L o))) := by
    rw [shifted_block_map,hXj,hxj,shifted_block]
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext <;> by_cases hij : i=j <;>
      simp [CrossPolynomialOperator.block,dj,rootJet,Matrix.add_apply,
        Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hij,
        TrivSqZeroExt.fst_mul,DualNumber.snd_mul]
  refine ⟨(1+p₀*x₀)*Z.det,?_,?_⟩
  · rw [map_mul,map_add,map_one,map_mul,hpe,hxe,
      RingHom.map_det,RingHom.mapMatrix_apply,hZe]
    rfl
  · rw [map_mul,map_add,map_one,map_mul,hpj,hxj,
      RingHom.map_det,RingHom.mapMatrix_apply,hZj,← movingShiftDet_matrix]
    rfl

private theorem common_evaluation_jet
    (b : GraphBase (L o)) (h g : Fin 2) (z w : L o) (i j : Fin 4) :
    (actualCommonPoly b h g (CrossPolynomialOperator.other g) i j).eval₂ constantHom
      (rootJet (PhysicalReference.rulingRatio b) z w)=physicalCommonJet b h g z w i j := by
  simp [actualCommonPoly,commonPoly,physicalCommonJet,commonJet,rootJet,
    constantHom,dj,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

private theorem common_axis_jet {x : K} {a : E} (hx : At (ctx o) x a)
    (z w : L o)
    (hxjet : transport (ctx o) (localJet o) hx=
      rootJet (PhysicalReference.rulingRatio (physicalBase o)) z w)
    (h g s : Fin 2)
    (hgeneric : (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom x)=actualAxisFactor base x g • blockAt
        (PhysicalSource.Om base.physical*(genericAxis h s*fixedGauge base))
        g (CrossPolynomialOperator.other g)) :
    physicalCommonJet (physicalBase o) h g z w=
      (movingDen (PhysicalReference.rulingRatio (physicalBase o)) z w*
        movingShiftDet (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
          z w g) • gaugedAxis (physicalBase o) (graphRoot o) (graphOther o) h g s := by
  let f := localJet o
  let x₀ := lift (ctx o) hx
  obtain ⟨A,hAe,hAj⟩ := gauged_axis_lift o h g s
  obtain ⟨r,hre,hrj⟩ := axis_factor_lift o hx z w hxjet g
  let T := r • A
  have hTe : T.map (emb o)=
      (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom x) := by
    rw [Matrix.map_smul,hre,hAe]
    exact hgeneric.symm
  have hTj : T.map f=
      (movingDen (PhysicalReference.rulingRatio (physicalBase o)) z w*
        movingShiftDet (physicalBase o) (PhysicalReference.rulingRatio (physicalBase o))
          z w g) • gaugedAxis (physicalBase o) (graphRoot o) (graphOther o) h g s := by
    rw [Matrix.map_smul,hrj,hAj]
  rw [← hTj]
  apply Matrix.ext
  intro i j
  have he : emb o (T i j)=
      (actualCommonPoly base h g (CrossPolynomialOperator.other g) i j).eval
        (emb o x₀) := by
    rw [show emb o x₀=x from lift_emb (ctx o) hx]
    exact congrArg (fun M => M i j) hTe
  have hj := RegularOrderedRootJet.localJet_common_polynomial o
    (T i j) x₀ h g (CrossPolynomialOperator.other g) i j he
  rw [show localJet o x₀=rootJet (PhysicalReference.rulingRatio (physicalBase o)) z w
    from hxjet,common_evaluation_jet] at hj
  exact hj.symm

/-- Both archive-axis identities hold for the actual physical source,
with the selected roots and the original common cubic pivot. -/
theorem actual_archive_axis_binding (h g : Fin 2) :
    ArchiveAxisBinding (physicalBase o) (graphRoot o) (graphOther o) h g := by
  let b := physicalBase o
  let p := PhysicalReference.rulingRatio b
  let l := graphRoot o
  let m := graphOther o
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hs := GraphAxis.physical_graph_sum o
  have hp := GraphAxis.physical_graph_prod o
  have hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      p*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  have hgeneric := actual_generic_commonPoly 0 0 h g (CrossPolynomialOperator.other g)
  have hleft := common_axis_jet o (first_regular o) l m (left_root_transport o)
    h g 0 (by simpa only [genericAxis,if_pos rfl] using hgeneric.1)
  have hright := common_axis_jet o (RankReference.second_regular o) m l
    (right_root_transport o) h g 1
    (by simpa only [genericAxis,show (1 : Fin 2)≠0 by decide,if_false] using hgeneric.2)
  have hL : movingDen p l m • archiveJet b h g l m=
      (movingDen p l m*movingShiftDet b p l m g) • gaugedAxis b l m h g 0 := by
    rw [← physical_common_mobius b h g l m op.distinct hs hp hea]
    exact hleft
  have hM : movingDen p m l • archiveJet b h g m l=
      (movingDen p m l*movingShiftDet b p m l g) • gaugedAxis b l m h g 1 := by
    rw [← physical_common_mobius b h g m l op.distinct.symm
      (by simpa only [add_comm] using hs) (by simpa only [mul_comm] using hp) hea]
    exact hright
  have hDl : IsUnit (movingDen p l m) := by
    apply BoundaryJet.dual_unit
    apply Ne.isUnit
    rw [movingDen_fst,graph_ratio]
    exact GraphRankJet.left_den_ne o
  have hDm : IsUnit (movingDen p m l) := by
    apply BoundaryJet.dual_unit
    apply Ne.isUnit
    rw [movingDen_fst,graph_ratio]
    exact GraphRankJet.right_den_ne o
  constructor
  · apply Matrix.ext
    intro i j
    apply hDl.mul_left_cancel
    simpa only [Matrix.smul_apply,smul_eq_mul,mul_assoc] using
      congrArg (fun M => M i j) hL
  · apply Matrix.ext
    intro i j
    apply hDm.mul_left_cancel
    simpa only [Matrix.smul_apply,smul_eq_mul,mul_assoc] using
      congrArg (fun M => M i j) hM

end
end Brent.Paper2.Nonlinear.MovingArchiveAxisTransport
