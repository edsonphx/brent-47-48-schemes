import Brent.Paper2.Nonlinear.MovingInversePencilTransport
import Brent.Paper2.Nonlinear.OddDerivativeReference

/-! The Pfaffian inverse coefficients and the moving rational inverse
have the same complete first jet. The original characteristic-zero
clearing identities are pulled back through the injective regular ring
before its map to dual numbers is applied. -/
namespace Brent.Paper2.Nonlinear.Receiving.PfaffianReferenceJetTransport
open PhysicalSource PhysicalReference FirstJetPath CrossBoundary
open ActualAffineInverse ActualOddRulingDegree OddJetClearing OddJetCoefficients
open SourceAffineBinding MovingReferenceTransport MovingRootPhysicalTransport
open ModularRegularAt
noncomputable section

section Algebra
variable {R S : Type*} [CommRing R] [CommRing S]

def gramPf (M : Matrix (Fin 8) (Fin 8) R) : R :=
  M 0 1*M 2 3-M 0 2*M 1 3+M 0 3*M 1 2

theorem gramPf_map (f : R →+* S) (M : Matrix (Fin 8) (Fin 8) R) :
    f (gramPf M)=gramPf (M.map f) := by
  simp only [gramPf,map_add,map_sub,map_mul,Matrix.map_apply]

end Algebra

section Physical
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem gramPf_source (b : GraphBase K) (x : K) :
    gramPf (Lfull b x*refR b x)=pg b x := rfl

theorem Ljet_moving (b : GraphBase K) (x dx : K) :
    Ljet b x dx=movingLref b x dx := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet]
  simp only [movingLref,Lfull,ActualDonorDivision.Lrow,
    Matrix.transpose_smul,Matrix.smul_mul]

theorem refJet_moving (b : GraphBase K) (p l m : K) :
    refJet b p l m=movingR b l (rootDot p l m) := by
  rw [refJet,MovingPfaffianAdjugate.r_jet]
  rfl

theorem Ujet_moving (b : GraphBase K) (p l m : K) :
    Ujet b p l m=movingU b l (rootDot p l m) := by
  simp only [Ujet,Linv,movingU,Lfull,ActualDonorDivision.Lrow,
    Matrix.transpose_smul,Matrix.smul_mul]
  rfl

theorem cubicJet_moving (b : GraphBase K) (p l m : K) :
    cubicJet b p l m=movingCubic b p l m := by
  unfold cubicJet
  rw [refJet_moving,refJet_moving,Ujet_moving,Ujet_moving]
  rfl

theorem graphReference_of_inverse (b : GraphBase K) (p l m : K)
    (h0 : J0jet b l (rootDot p l m)=movingJ0 b l (rootDot p l m))
    (h1 : J1jet b l (rootDot p l m)=movingJ1 b l (rootDot p l m)) :
    OddInterior.graphReference b p l m=JetSpectral.movingRef b l (rootDot p l m) := by
  unfold OddInterior.graphReference
  rw [refJet_moving,Ujet_moving,h0,h1]
  simp only [JetSpectral.movingRef,JetSpectral.movingB,JetSpectral.quadScalar,
    JetSpectral.halfTrace,movingA,movingS,constantJet,one_div]

theorem gramPf_jet (b : GraphBase K) (x dx : K) :
    gramPf (Ljet b x dx*movingR b x dx)=Pjet b x dx := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet,movingR,dj_mul]
  change gramPf (dj (Gfull b x) (gramVelocity b x dx))=Pjet b x dx
  apply TrivSqZeroExt.ext <;>
    simp [gramPf,Pjet,pg,pgVelocity,SourceAlternating.pf,
      SourceAlternating.entries,SourceAlternating.mixed,SkewProduct.pf,
      CubicBalance.block,dj,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,
      smul_eq_mul] <;> ring

theorem Gjet_binding (b : GraphBase K) (x dx : K) :
    Gjet b x dx=MovingPfaffianAdjugate.blockAdj (Ljet b x dx*movingR b x dx) := by
  rw [Gjet,MovingPfaffianAdjugate.padj_product_jet,MovingPfaffianAdjugate.r_jet]
  rfl

theorem Zjet_binding (b : GraphBase K) :
    Zjet b=MovingPfaffianAdjugate.blockAdj (dj (weightedZ b) 0) := by
  have h := MovingPfaffianAdjugate.blockAdj_map CrossRulingJet.constantHom (weightedZ b)
  rw [MovingPfaffianAdjugate.blockAdj_field] at h
  exact h

end Physical

open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Both Pfaffian coefficients transport through the actual regular
localization, retaining the derivative of the common Pfaffian divisor. -/
theorem inverse_coefficients {x : RankSource.K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (haR : (refR anchor a).det≠0)
    (haL : ((refR anchor a).transpose*Om anchor.physical).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hzR : (refR (physicalBase o) z).det≠0)
    (hzL : (Lfull (physicalBase o) z).det≠0) :
    J0jet (physicalBase o) z dz=movingJ0 (physicalBase o) z dz ∧
      J1jet (physicalBase o) z dz=movingJ1 (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  obtain ⟨R,hRe,_⟩ := matrix_lift C h.r
  obtain ⟨O,hOe,_⟩ := matrix_lift C (RankReference.om_regular o)
  obtain ⟨J,hJe,_⟩ := matrix_lift C h.j0
  obtain ⟨V,hVe,_⟩ := matrix_lift C h.j1
  obtain ⟨Z,hZe,_⟩ := matrix_lift C (RankReference.weighted_regular o)
  let LL := R.transpose*O
  let P := gramPf (LL*R)
  have hLe : LL.map (emb o)=Lfull base x := by
    simp only [LL,Matrix.map_mul,Matrix.transpose_map,hRe,hOe,Lfull]
  have hPe : emb o P=pg base x := by
    rw [show P=gramPf (LL*R) from rfl,gramPf_map,Matrix.map_mul,hLe,hRe]
    exact gramPf_source base x
  have hRj : R.map f=movingR (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.r R hRe]
    exact reference_transport o hx h z dz hxjet
  have hOj : O.map f=dj (Om (physicalBase o).physical) 0 := by
    rw [← transportMatrix_of_lift C f (RankReference.om_regular o) O hOe,
      omega_transport]
    rfl
  have hLj : LL.map f=Ljet (physicalBase o) z dz := by
    rw [show LL=R.transpose*O from rfl,Matrix.map_mul,Matrix.transpose_map,
      hRj,hOj,← movingLref_binding,← Ljet_moving]
  have hPj : f P=Pjet (physicalBase o) z dz := by
    rw [show P=gramPf (LL*R) from rfl,gramPf_map,Matrix.map_mul,hLj,hRj,
      gramPf_jet]
  have hJj : J.map f=movingJ0 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j0 J hJe]
    exact inverse_transport o hx h haR z dz hxjet hzR
  have hVj : V.map f=movingJ1 (physicalBase o) z dz := by
    rw [← transportMatrix_of_lift C f h.j1 V hVe]
    exact (inverse_slope_transport o hx h haR haL z dz hxjet hzR hzL).2
  have hZj : Z.map f=dj (weightedZ (physicalBase o)) 0 := by
    rw [← transportMatrix_of_lift C f (RankReference.weighted_regular o) Z hZe,
      weighted_transport]
  have hRg : (refR base x).det≠0 :=
    regular_nonzero C (matrix_det C h.r) haR
  have hLg : (Lfull base x).det≠0 :=
    regular_nonzero C (matrix_det C (matrix_mul C (matrix_transpose C h.r)
      (RankReference.om_regular o))) haL
  have h0 : P • J=MovingPfaffianAdjugate.blockAdj (LL*R)*LL := by
    apply Matrix.ext
    intro i j
    apply emb_inj o
    change ((P • J).map (emb o)) i j=
      ((MovingPfaffianAdjugate.blockAdj (LL*R)*LL).map (emb o)) i j
    rw [Matrix.map_smul,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,Matrix.map_mul,
      hPe,hJe,hLe,hRe,MovingPfaffianAdjugate.blockAdj_field]
    exact congrArg (fun M => M i j)
      (full_J0 base (OrderedCoverPhysicalUnits.physical_open o) x hRg)
  have h1 : P • V=MovingPfaffianAdjugate.blockAdj Z*LL := by
    apply Matrix.ext
    intro i j
    apply emb_inj o
    change ((P • V).map (emb o)) i j=
      ((MovingPfaffianAdjugate.blockAdj Z*LL).map (emb o)) i j
    rw [Matrix.map_smul,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,
      hPe,hVe,hLe,hZe,MovingPfaffianAdjugate.blockAdj_field]
    exact congrArg (fun M => M i j)
      (full_J1 base (OrderedCoverPhysicalUnits.physical_open o) x
        (OrderedCoverPhysicalUnits.donor_reference o)
        (ActualRulingRatio.cgDen_ne base (OrderedCoverPhysicalUnits.graph_open o))
        (OrderedCoverPhysicalUnits.r_nonzero o) hRg hLg)
  have h0j := congrArg (fun M => M.map f) h0
  rw [Matrix.map_smul,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,Matrix.map_mul,
    hPj,hJj,hLj,hRj,← Gjet_binding] at h0j
  have h1j := congrArg (fun M => M.map f) h1
  rw [Matrix.map_smul,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,
    hPj,hVj,hLj,hZj,← Zjet_binding] at h1j
  have hp : Pinv (physicalBase o) z dz*Pjet (physicalBase o) z dz=1 := by
    rw [mul_comm,P_cancel _ _ _ hzR hzL]
  constructor
  · rw [J0jet,← h0j,smul_smul,hp,one_smul]
  · rw [J1jet,← h1j,smul_smul,hp,one_smul]

theorem actual_left :
    J0jet (physicalBase o) (graphRoot o)
        (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o))=
      movingJ0 (physicalBase o) (graphRoot o)
        (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)) ∧
    J1jet (physicalBase o) (graphRoot o)
        (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o))=
      movingJ1 (physicalBase o) (graphRoot o)
        (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)) := by
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  exact inverse_coefficients o (first_regular o) (RankReference.left_regular o)
    (by fin_cases o <;> decide +kernel) (by fin_cases o <;> decide +kernel)
    _ _ (left_root_transport o) op.refL op.gramL

theorem actual_right :
    J0jet (physicalBase o) (graphOther o)
        (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o))=
      movingJ0 (physicalBase o) (graphOther o)
        (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o)) ∧
    J1jet (physicalBase o) (graphOther o)
        (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o))=
      movingJ1 (physicalBase o) (graphOther o)
        (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o)) := by
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  exact inverse_coefficients o (RankReference.second_regular o)
    (RankReference.right_regular o)
    (by fin_cases o <;> decide +kernel) (by fin_cases o <;> decide +kernel)
    _ _ (right_root_transport o) op.refR op.gramR

/-- The original packed odd inverse slots are exactly the moving
inverse pencil in each chart, including the nilpotent coefficient. -/
theorem actual_inverse_affine (ch : Fin 2) :
    inverseAffineJet (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) ch=
      if ch=0 then movingInverseAffine (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) false
      else movingInverseAffine (physicalBase o) (rulingRatio (physicalBase o))
        (graphOther o) (graphRoot o) true := by
  have hl := actual_left o
  have hr := actual_right o
  funext k
  fin_cases ch <;> fin_cases k <;>
    simp [inverseAffineJet,movingInverseAffine,MovingRulingRootJets.velocity,
      ActualDonorCancellation.rulingD,rootDot] at hl hr ⊢ <;>
    first | exact hl.1 | exact hl.2 | exact hr.1 | exact hr.2

theorem actual_graph_reference_left :
    OddInterior.graphReference (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)=
      JetSpectral.movingRef (physicalBase o) (graphRoot o)
        (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)) :=
  graphReference_of_inverse _ _ _ _ (actual_left o).1 (actual_left o).2

theorem actual_graph_reference_right :
    OddInterior.graphReference (physicalBase o) (rulingRatio (physicalBase o))
      (graphOther o) (graphRoot o)=
      JetSpectral.movingRef (physicalBase o) (graphOther o)
        (rootDot (rulingRatio (physicalBase o)) (graphOther o) (graphRoot o)) :=
  graphReference_of_inverse _ _ _ _ (actual_right o).1 (actual_right o).2

end
end Brent.Paper2.Nonlinear.Receiving.PfaffianReferenceJetTransport
