import Brent.Paper2.Nonlinear.MovingInversePencilTransport
import Brent.Paper2.Nonlinear.OddDerivativeReference

/-! Full transport of the archived Pfaffian inverse coefficients.
The denominator-cleared generic identities are lifted through the
original regular source ring, then evaluated at the complete moving
root jet. The Pfaffian velocity is retained until its explicit dual
inverse cancels it. -/
namespace Brent.Paper2.Nonlinear.ArchiveInverseJetTransport
open Receiving Receiving.FirstJetPath Receiving.CrossBoundary
open Receiving.ActualOddRulingDegree Receiving.OddJetClearing
open Receiving.ActualAffineInverse Receiving.SourceAffineBinding
open Receiving.OddJetCoefficients
open PhysicalReference (refR refJ0 refJ1 weightedZ)
open PhysicalSource
noncomputable section

section Polynomial
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The upper physical-block Pfaffian, written over an arbitrary
coefficient ring so it can be mapped before any division. -/
def gramPf (A : Matrix (Fin 8) (Fin 8) R) : R :=
  A 0 1*A 2 3-A 0 2*A 1 3+A 0 3*A 1 2

theorem gramPf_map (f : R →+* S) (A : Matrix (Fin 8) (Fin 8) R) :
    f (gramPf A)=gramPf (A.map f) := by
  simp only [gramPf,map_add,map_sub,map_mul,Matrix.map_apply]

end Polynomial

section Jets
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem gramPf_field (A : M8 (K:=K)) :
    gramPf A=SourceAlternating.pf (CubicBalance.block A 0) := rfl

theorem gramPf_dj (A dA : M8 (K:=K)) :
    gramPf (dj A dA)=
      (⟨SourceAlternating.pf (CubicBalance.block A 0),
        SourceAlternating.mixed (CubicBalance.block A 0)
          (CubicBalance.block dA 0)⟩ : DualNumber K) := by
  apply TrivSqZeroExt.ext <;>
    simp [gramPf,dj,SourceAlternating.pf,SourceAlternating.entries,
      SourceAlternating.mixed,CubicBalance.block,SkewProduct.pf,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul] <;> ring

theorem Ljet_binding (b : GraphBase K) (x dx : K) :
    Ljet b x dx=movingLref b x dx := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet]
  unfold movingLref Lfull
  congr 1
  simp only [ActualDonorDivision.Lrow,Matrix.transpose_smul,Matrix.smul_mul]

theorem gram_jet_binding (b : GraphBase K) (x dx : K) :
    Ljet b x dx*movingR b x dx=
      dj (Gfull b x) (gramVelocity b x dx) := by
  rw [Ljet,MovingPfaffianAdjugate.l_jet,movingR,dj_mul]
  rfl

theorem gram_adjugate_binding (b : GraphBase K) (x dx : K) :
    MovingPfaffianAdjugate.blockAdj (dj (Gfull b x) (gramVelocity b x dx))=Gjet b x dx := by
  rw [Gjet,MovingPfaffianAdjugate.gram_adjugate_jet,MovingPfaffianAdjugate.blockAdj_dj]
  rfl

theorem weighted_adjugate_binding (b : GraphBase K) :
    MovingPfaffianAdjugate.blockAdj (dj (weightedZ b) 0)=Zjet b := by
  change MovingPfaffianAdjugate.blockAdj ((weightedZ b).map RulingPolynomialJets.constHom)=_
  rw [← MovingPfaffianAdjugate.blockAdj_map,MovingPfaffianAdjugate.blockAdj_field]
  rfl

end Jets

section ActualTransport
open RankSource RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open RegularOrderedRootJet (localJet)
open MovingReferenceTransport MovingRootPhysicalTransport ModularRegularAt
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

private theorem matrix_eq_of_generic
    (A B : Matrix (Fin 8) (Fin 8) (Local o))
    (h : A.map (emb o)=B.map (emb o)) : A=B := by
  apply Matrix.ext
  intro i j
  exact (ctx o).inj (congrArg (fun M : Matrix (Fin 8) (Fin 8) K => M i j) h)

/-- Both archived inverse coefficients equal the full moving ones.
This transfers a characteristic-zero field identity through an
injective regular lift; no derivative is inferred from its residue. -/
theorem inverse_coefficients_transport {x : K} {a : E}
    (hx : At (ctx o) x a) (h : RankReference.RefAt o x a)
    (haR : (refR anchor a).det≠0)
    (haL : ((refR anchor a).transpose*Om anchor.physical).det≠0)
    (z dz : L o) (hxjet : transport (ctx o) (localJet o) hx=⟨z,dz⟩)
    (hzR : (refR (physicalBase o) z).det≠0)
    (hzL : ((refR (physicalBase o) z).transpose*Om (physicalBase o).physical).det≠0) :
    J0jet (physicalBase o) z dz=movingJ0 (physicalBase o) z dz ∧
    J1jet (physicalBase o) z dz=movingJ1 (physicalBase o) z dz := by
  let C := ctx o
  let f := localJet o
  let b := physicalBase o
  obtain ⟨R,hRe,_⟩ := matrix_lift C h.r
  obtain ⟨O,hOe,_⟩ := matrix_lift C (RankReference.om_regular o)
  obtain ⟨J,hJe,_⟩ := matrix_lift C h.j0
  obtain ⟨V,hVe,_⟩ := matrix_lift C h.j1
  obtain ⟨W,hWe,_⟩ := matrix_lift C (RankReference.weighted_regular o)
  let LL := R.transpose*O
  let G := LL*R
  let P := gramPf G
  have hLe : LL.map (emb o)=Lfull base x := by
    rw [show LL=R.transpose*O from rfl,Matrix.map_mul,Matrix.map_transpose,hRe,hOe]
    rfl
  have hGe : G.map (emb o)=Gfull base x := by
    rw [show G=LL*R from rfl,Matrix.map_mul,hLe,hRe]
    rfl
  have hPe : emb o P=pg base x := by
    rw [show P=gramPf G from rfl,gramPf_map,hGe]
    rfl
  have hRj : R.map f=movingR b z dz := by
    rw [← transportMatrix_of_lift C f h.r R hRe]
    exact reference_transport o hx h z dz hxjet
  have hOj : O.map f=dj (Om b.physical) 0 := by
    rw [← transportMatrix_of_lift C f (RankReference.om_regular o) O hOe,
      omega_transport]
    rfl
  have hLj : LL.map f=Ljet b z dz := by
    rw [show LL=R.transpose*O from rfl,Matrix.map_mul,Matrix.map_transpose,hRj,hOj,
      ← movingLref_binding,← Ljet_binding]
  have hGj : G.map f=dj (Gfull b z) (gramVelocity b z dz) := by
    rw [show G=LL*R from rfl,Matrix.map_mul,hLj,hRj,gram_jet_binding]
  have hPj : f P=Pjet b z dz := by
    rw [show P=gramPf G from rfl,gramPf_map,hGj,gramPf_dj]
    rfl
  have hJj : J.map f=movingJ0 b z dz := by
    rw [← transportMatrix_of_lift C f h.j0 J hJe]
    exact inverse_transport o hx h haR z dz hxjet hzR
  have hVj : V.map f=movingJ1 b z dz := by
    rw [← transportMatrix_of_lift C f h.j1 V hVe]
    exact (inverse_slope_transport o hx h haR haL z dz hxjet hzR hzL).2
  have hWj : W.map f=dj (weightedZ b) 0 := by
    rw [← transportMatrix_of_lift C f (RankReference.weighted_regular o) W hWe,
      weighted_transport]
  let op := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hgenR : (refR base x).det≠0 :=
    regular_nonzero C (matrix_det C h.r) haR
  have hgenL : (Lfull base x).det≠0 :=
    regular_nonzero C (matrix_det C
      (matrix_mul C (matrix_transpose C h.r) (RankReference.om_regular o))) haL
  have hc0 : P • J=MovingPfaffianAdjugate.blockAdj G*LL := by
    apply matrix_eq_of_generic o
    rw [Matrix.map_smul,hPe,hJe,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,hGe,hLe,
      MovingPfaffianAdjugate.blockAdj_field]
    exact full_J0 base op.graph.physical x hgenR
  have hc1 : P • V=MovingPfaffianAdjugate.blockAdj W*LL := by
    apply matrix_eq_of_generic o
    rw [Matrix.map_smul,hPe,hVe,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,hWe,hLe,
      MovingPfaffianAdjugate.blockAdj_field]
    exact full_J1 base op.graph.physical x
      (CubicBalance.donorRefUnit base op.graph.physical op.donor)
      (ActualRulingRatio.cgDen_ne base op.graph) op.r hgenR hgenL
  have hj0 := congrArg (fun M : Matrix (Fin 8) (Fin 8) (Local o) => M.map f) hc0
  have hj1 := congrArg (fun M : Matrix (Fin 8) (Fin 8) (Local o) => M.map f) hc1
  rw [Matrix.map_smul,hPj,hJj,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,hGj,hLj,
    gram_adjugate_binding] at hj0
  rw [Matrix.map_smul,hPj,hVj,Matrix.map_mul,MovingPfaffianAdjugate.blockAdj_map,hWj,hLj,
    weighted_adjugate_binding] at hj1
  have hp : Pinv b z dz*Pjet b z dz=1 := by
    rw [mul_comm]
    exact P_cancel b z dz hzR hzL
  constructor
  · rw [J0jet,← hj0,smul_smul,hp,one_smul]
  · rw [J1jet,← hj1,smul_smul,hp,one_smul]

/-- Both original root orders use the same unchanged physical
coefficients and the prescribed ruling velocity. -/
theorem actual_inverse_pairs :
    let b := physicalBase o
    let p := PhysicalReference.rulingRatio b
    let l := graphRoot o
    let m := graphOther o
    (J0jet b l (MovingRulingRootJets.velocity p l m)=movingJ0 b l (rootDot p l m) ∧
      J1jet b l (MovingRulingRootJets.velocity p l m)=movingJ1 b l (rootDot p l m)) ∧
    (J0jet b m (MovingRulingRootJets.velocity p m l)=movingJ0 b m (rootDot p m l) ∧
      J1jet b m (MovingRulingRootJets.velocity p m l)=movingJ1 b m (rootDot p m l)) := by
  dsimp only
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  constructor
  · exact inverse_coefficients_transport o (first_regular o) (RankReference.left_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (left_root_transport o) op.refL op.gramL
  · exact inverse_coefficients_transport o (RankReference.second_regular o)
      (RankReference.right_regular o)
      (by fin_cases o <;> decide) (by fin_cases o <;> decide)
      _ _ (right_root_transport o) op.refR op.gramR

/-- The archived odd polynomial and the moving cross polynomial
therefore use exactly the same full dual affine inverse. -/
theorem actual_inverse_affine (ch : Fin 2) :
    let b := physicalBase o
    let p := PhysicalReference.rulingRatio b
    let l := graphRoot o
    let m := graphOther o
    inverseAffineJet b p l m ch=
      if ch=0 then movingInverseAffine b p l m false
      else movingInverseAffine b p m l true := by
  dsimp only
  obtain ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ := actual_inverse_pairs o
  funext k
  fin_cases ch <;> fin_cases k <;>
    simp [inverseAffineJet,movingInverseAffine,h0,h1,h2,h3]

end ActualTransport
end
end Brent.Paper2.Nonlinear.ArchiveInverseJetTransport
