import Brent.Paper2.Nonlinear.MovingRootPhysicalTransport
import Brent.Paper2.Nonlinear.RegularDualNumberTransport
import Brent.Paper2.Nonlinear.GraphAxisOpen

/-! Naturality of the actual moving reference pencils under the regular
ordered-root specialization. The inverse and Gram velocities follow
from the original inverse equations; no derivative identity is assumed. -/
namespace Brent.Paper2.Nonlinear.MovingReferenceTransport
open Receiving Receiving.CrossBoundary Receiving.FirstJetPath
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open CrossRigidityFixedField MarkedDescentNaturality
open RegularOrderedRootJet (localJet)
open MovingRootPhysicalTransport ModularRegularAt
open PhysicalReference (refR refU refJ0 weightedZ)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

private theorem constant_matrix {m n : Nat} (M : Matrix (Fin m) (Fin n) (L o)) :
    M.map constantJet=dj M 0 := rfl

/-- The weighted physical matrix depends only on the six frozen source
coordinates, so its transported velocity is exactly zero. -/
theorem weighted_transport :
    transportMatrix (ctx o) (localJet o) (RankReference.weighted_regular o)=
      dj (weightedZ (physicalBase o)) 0 := by
  calc
    _=((weightedZ fixedBase).map (intoGraph o)).map constantJet :=
      fixed_matrix o _ _ (by rw [weightedZ_map,fixedBase_map])
    _=_ := by rw [weightedZ_map,fixedBase_graph]; rfl

/-- Every regular generic reference matrix is evaluated with the actual
root velocity, while both physical receiver coefficients remain fixed. -/
theorem reference_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩) :
    transportMatrix (ctx o) (localJet o) h.r=movingR (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  have he : refR base x=
      PhysicalSource.R base.physical 0+x • PhysicalSource.R base.physical 1 := by
    simp only [refR,cache_eq]
  rw [transportMatrix_congr C f h.r
    (matrix_add C (RankPhysical.receiver_regular o 0)
      (matrix_smul C hx (RankPhysical.receiver_regular o 1))) he]
  rw [transportMatrix_add,transportMatrix_smul,receiver_transport,
    receiver_transport,hxjet,constant_matrix,constant_matrix,dj_smul,dj_add]
  simp only [smul_zero,zero_add,add_zero]
  congr 1
  simp only [refR,cache_eq]

/-- The Gram pencil has the same transported pairing and root velocity. -/
theorem gram_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩) :
    transportMatrix (ctx o) (localJet o)
      (matrix_mul (ctx o) (matrix_transpose (ctx o) h.r)
        (RankReference.om_regular o))=movingLref (physicalBase o) z dz := by
  rw [transportMatrix_mul,transportMatrix_transpose,
    reference_transport o hx h z dz hxjet,omega_transport,constant_matrix,
    ← movingLref_binding]

/-- The generic inverse specializes to the full moving inverse. -/
theorem inverse_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (ha : (refR anchor a).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hz : (refR (physicalBase o) z).det≠0) :
    transportMatrix (ctx o) (localJet o) h.j0=movingJ0 (physicalBase o) z dz := by
  have hg : (refR base x).det≠0 :=
    regular_nonzero (ctx o) (matrix_det (ctx o) h.r) ha
  have hr := reference_transport o hx h z dz hxjet
  exact transportMatrix_inverse_jet (ctx o) (localJet o) h.r h.j0
    (inv_left _ hg) (refR (physicalBase o) z)
    (dz • PhysicalSource.R (physicalBase o).physical 1)
    (Receiving.inv (refR (physicalBase o) z)) (inv_right _ hz) hr

/-- The U reference is fixed by its original Gram pairing equation.
This proves its nilpotent coefficient along with its constant part. -/
theorem direction_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (ha : ((refR anchor a).transpose*PhysicalSource.Om anchor.physical).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hz : ((refR (physicalBase o) z).transpose*
      PhysicalSource.Om (physicalBase o).physical).det≠0) :
    transportMatrix (ctx o) (localJet o) h.u=movingU (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  let hg := matrix_mul C (matrix_transpose C h.r)
    (RankReference.om_regular o)
  have hu : ((refR base x).transpose*PhysicalSource.Om base.physical).det≠0 :=
    regular_nonzero C (matrix_det C hg) ha
  have he : ((refR base x).transpose*PhysicalSource.Om base.physical)*
      refU base x=weightedZ base := by
    simp only [refU,cache_eq]
    rw [← mul_assoc,inv_right _ hu,one_mul]
  have ht := transportMatrix_congr C f (matrix_mul C hg h.u)
    (RankReference.weighted_regular o) he
  rw [transportMatrix_mul,gram_transport o hx h z dz hxjet,weighted_transport] at ht
  have hp : movingLref (physicalBase o) z dz*
      transportMatrix C f h.u=movingLref (physicalBase o) z dz*
      movingU (physicalBase o) z dz :=
    ht.trans (movingU_pairing (physicalBase o) z dz hz).symm
  let Ginv := MovingRootInverseJets.inverseJet
    ((refR (physicalBase o) z).transpose*PhysicalSource.Om (physicalBase o).physical)
    ((dz • PhysicalSource.R (physicalBase o).physical 1).transpose*
      PhysicalSource.Om (physicalBase o).physical)
  have hinv : Ginv*movingLref (physicalBase o) z dz=1 := by
    change MovingRootInverseJets.inverseJet _ _*dj _ _=1
    rw [JetSpectral.inverseJet_left _ _ hz,JetSpectral.dj_one]
  have hc := congrArg (fun M : Jet8 (L o) => Ginv*M) hp
  simpa only [← mul_assoc,hinv,one_mul] using hc

/-- The quadratic reference scalar also transports with its full tangent.
It is reconstructed as the same polynomial in U, J0 and the fixed half. -/
theorem quadratic_scalar_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (haR : (refR anchor a).det≠0)
    (haL : ((refR anchor a).transpose*PhysicalSource.Om anchor.physical).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hzR : (refR (physicalBase o) z).det≠0)
    (hzL : ((refR (physicalBase o) z).transpose*
      PhysicalSource.Om (physicalBase o).physical).det≠0) :
    transport (ctx o) (localJet o) h.b=
      JetSpectral.movingB (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  obtain ⟨U,hU,_⟩ := matrix_lift C h.u
  obtain ⟨J,hJ,_⟩ := matrix_lift C h.j0
  let M := U*J
  have hMe : M.map (emb o)=PhysicalReference.refA base x := by
    rw [show M=U*J from rfl,Matrix.map_mul,hU,hJ]
    simp only [PhysicalReference.refA,cache_eq]
  have hMf : M.map f=movingA (physicalBase o) z dz := by
    rw [show M=U*J from rfl,Matrix.map_mul,
      ← transportMatrix_of_lift C f h.u U hU,
      ← transportMatrix_of_lift C f h.j0 J hJ,
      direction_transport o hx h haL z dz hxjet hzL,
      inverse_transport o hx h haR z dz hxjet hzR]
    rfl
  have hhalf : At C (1/2 : K) (1/2 : E) :=
    ModularRegularAt.div C (one C) (nat C 2) (by decide)
  let half := lift C hhalf
  have hhalfe : emb o half=(1/2 : K) := lift_emb C hhalf
  have hhalff : f half=constantJet (1/2 : L o) := by
    change RegularOrderedRootJet.value o hhalf=_
    rw [RegularOrderedRootJet.value_fixed o hhalf (1/2 : F6) (by simp)]
    simp only [map_div₀,map_one,map_ofNat]
  let B := JetSpectral.quadScalar half M
  have hBe : emb o B=PhysicalReference.refB base x := by
    rw [show B=JetSpectral.quadScalar half M from rfl,
      JetSpectral.quadScalar_map,hhalfe,hMe]
    have hs : JetSpectral.halfTrace (1/2 : K)
        (PhysicalReference.refA base x)=PhysicalReference.refS base x := by
      unfold JetSpectral.halfTrace PhysicalReference.refS
      ring
    simp only [JetSpectral.quadScalar,hs,PhysicalReference.refB]
  rw [transport_of_lift C f h.b B hBe]
  rw [show B=JetSpectral.quadScalar half M from rfl,
    JetSpectral.quadScalar_map,hhalff,hMf]
  rfl

/-- The selected first ordered root maps to its prescribed root jet. -/
theorem left_root_transport :
    transport (ctx o) (localJet o) (first_regular o)=
      rootJet (PhysicalReference.rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) := by
  rw [first_transport]
  change rootJet (GraphRankJet.p o) (graphRoot o) (graphOther o)=_
  rw [← Receiving.CrossComplement.graph_ratio o]

/-- The second ordered root follows the rational companion relation. -/
theorem right_root_transport :
    transport (ctx o) (localJet o) (RankReference.second_regular o)=
      rootJet (PhysicalReference.rulingRatio (physicalBase o))
        (graphOther o) (graphRoot o) := by
  rw [second_transport]
  change rootJet (GraphRankJet.p o) (graphOther o) (graphRoot o)=_
  rw [← Receiving.CrossComplement.graph_ratio o]

/-- Both actual inverse reference jets, with no supplied derivative
or inverse-naturalness hypothesis. -/
theorem actual_inverse_pair :
    transportMatrix (ctx o) (localJet o) (RankReference.left_regular o).j0=
      movingJ0 (physicalBase o) (graphRoot o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o)) ∧
    transportMatrix (ctx o) (localJet o) (RankReference.right_regular o).j0=
      movingJ0 (physicalBase o) (graphOther o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphOther o) (graphRoot o)) := by
  let op := Receiving.GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  constructor
  · exact inverse_transport o (first_regular o) (RankReference.left_regular o)
      (by fin_cases o <;> decide) _ _ (left_root_transport o) op.refL
  · exact inverse_transport o (RankReference.second_regular o)
      (RankReference.right_regular o) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.refR

/-- Both actual U jets have the original physical Gram velocities. -/
theorem actual_direction_pair :
    transportMatrix (ctx o) (localJet o) (RankReference.left_regular o).u=
      movingU (physicalBase o) (graphRoot o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphRoot o) (graphOther o)) ∧
    transportMatrix (ctx o) (localJet o) (RankReference.right_regular o).u=
      movingU (physicalBase o) (graphOther o)
        (rootDot (PhysicalReference.rulingRatio (physicalBase o))
          (graphOther o) (graphRoot o)) := by
  let op := Receiving.GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  constructor
  · exact direction_transport o (first_regular o) (RankReference.left_regular o)
      (by fin_cases o <;> decide) _ _ (left_root_transport o) op.gramL
  · exact direction_transport o (RankReference.second_regular o)
      (RankReference.right_regular o) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.gramR

end
end Brent.Paper2.Nonlinear.MovingReferenceTransport
