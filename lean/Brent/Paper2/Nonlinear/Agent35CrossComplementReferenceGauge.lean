import Brent.Paper2.Nonlinear.Agent35CrossComplementAxisBinding

/-! Fixed right gauge for the actual receiver, resolvent and both
affine inverse coefficients. These are identities over the
physical field for arbitrary regular root arguments. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource ActualMixedCubic ActualDonorCancellation
open ActualAffineInverse ActualCrossReduction ActualNumerators
open Agent26CrossBoundary
open PhysicalReference (refR refU refJ0 refJ1 refB)
open DonorCompatibility (commute_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem fixedGauge_unit (b : GraphBase K)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0) :
    (fixedGauge b).det≠0 := by
  rw [fixedGauge,Matrix.det_mul]
  exact mul_ne_zero (inv_det_ne _ hR) (inv_det_ne _ hO)

theorem refR_fixed_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (x : K) :
    refR b x*fixedGauge b=inv (Om b.physical)*(shift (X b) x).transpose := by
  rw [refR,cache_eq,Matrix.add_mul,Matrix.smul_mul,
    receiver_fixed_gauge b u hd hR hO 0,
    receiver_fixed_gauge b u hd hR hO 1,
    inv_right _ hd,Matrix.transpose_one,mul_one]
  simp only [shift,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_one,Matrix.mul_add,Matrix.mul_smul,mul_one,X,cache_eq]

theorem refU_fixed_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (x : K)
    (hL : (Lfull b x).det≠0) (hx : (shift (X b) x).det≠0) :
    refU b x*fixedGauge b=inv (shift (X b) x)*fixedK b := by
  have hQ : Commute (Q b) (shift (X b) x) := by
    unfold shift
    exact (show Commute (Q b) (X b) from Q_X_commute b).add_right
      (DonorCompatibility.commute_smul _ _ _ (DonorCompatibility.commute_one _))
  have hh := (commute_inverse _ _ hx hQ).eq
  rw [refU_binding b u hd x hL hx,fixedK,hh]
  noncomm_ring

theorem refJ0_fixed_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (x : K)
    (hx : (refR b x).det≠0) (hs : (shift (X b) x).det≠0) :
    inv (fixedGauge b)*refJ0 b x=
      (inv (shift (X b) x)).transpose*Om b.physical := by
  have ht : (shift (X b) x).transpose*(inv (shift (X b) x)).transpose=1 := by
    rw [← Matrix.transpose_mul,inv_left _ hs,Matrix.transpose_one]
  have he : (refR b x*fixedGauge b)*
      ((inv (shift (X b) x)).transpose*Om b.physical)=1 := by
    rw [refR_fixed_gauge b u hd hR hO x]
    calc
      _ = inv (Om b.physical)*
        ((shift (X b) x).transpose*(inv (shift (X b) x)).transpose)*
        Om b.physical := by noncomm_ring
      _ = _ := by rw [ht,mul_one,inv_left _ hO]
  have hi := inv_of_right _ _ he
  rw [inv_mul _ _ hx (fixedGauge_unit b hR hO)] at hi
  exact hi

theorem refJ1_fixed_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (hQ : (Q b).det≠0)
    (x : K) (hx : (refR b x).det≠0) (hL : (Lfull b x).det≠0)
    (hs : (shift (X b) x).det≠0) :
    inv (fixedGauge b)*refJ1 b x=
      refB b x • (inv (fixedK b)*shift (X b) x) := by
  rw [refJ1_as_Uinverse b u x hd hc hr hx hL hQ hs,Matrix.mul_smul]
  congr 1
  rw [← inv_mul _ _ (refU_unit b u hd hQ x hL hs)
    (fixedGauge_unit b hR hO),refU_fixed_gauge b u hd x hL hs,
    inv_mul _ _ (inv_det_ne _ hs) (fixedK_unit b hd hQ hR hO),
    inv_inv8 _ hs]

theorem oddDonorAxis_fixed_gauge {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) :
    oddDonorAxis b l m h*fixedGauge b=
      (m-l)⁻¹ • (fixedV b m h*inv (shift (X b) l)*fixedK b) := by
  rw [oddDonorAxis_binding o h,Matrix.smul_mul,mul_assoc,
    refU_fixed_gauge b o.graph.physical
      (CubicBalance.donorRefUnit b o.graph.physical o.donor) l o.gramL o.shiftL]
  congr 1
  noncomm_ring

theorem cross_fixed_right (H J N G : M8 (K:=K)) (hg : G.det≠0) :
    CommutatorIdentities.cross H J N*G=
      CommutatorIdentities.cross (H*G) (inv G*J) (N*G) := by
  unfold CommutatorIdentities.cross
  calc
    _ = H*(G*inv G)*J*N*G-N*(G*inv G)*J*H*G := by
      rw [inv_right _ hg,mul_one,mul_one]
      noncomm_ring
    _ = _ := by noncomm_ring

theorem mixRight_scalar (b : GraphBase K) (l m : K) (hne : l≠m) :
    mixRight (EtaArchive.actualSource b) l m 0=(Ec b-l*Ea b)/(m-l) := by
  rw [← mix_swap _ l m hne,mixLeft_scalar]
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

/-- Exact equation (4), with the remaining C195-E scalar relation
named explicitly. The existing reduction uses its original c²d
pivot; this theorem does not change that pivot. -/
theorem actual_axis_equation4 {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hB : refB b m≠0)
    (hC195E : (ActualCubic.chartCoeff b l m).cdd=
      refB b m*(ActualCubic.chartCoeff b l m).c) :
    leftMatrix b v l m h 0=
      CommutatorIdentities.cross (refR b m) (refJ1 b l)
        (R b.physical (oddIndex h))+
      CommutatorIdentities.cross (refR b m) (refJ0 b l) (oddDonorAxis b l m h)-
      (mixRight (EtaArchive.actualSource b) l m 0/refB b m) •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (R b.physical (oddIndex h)) := by
  rw [left_axis,cubic_axis_scalar o h href he,smul_smul,
    actual_subtraction_scalar o hq hB hC195E]
  unfold axisLinear
  rw [axisT_split o h href he]
  have hz := SourceReceiverBaseline.constant_cross b o.graph.physical
    o.donor hR hO l m o.refL (oddIndex h)
  unfold CommutatorIdentities.cross
  change _+(_*(mixLeft (EtaArchive.actualSource b) l m 0 •
    R b.physical (oddIndex h)+oddDonorAxis b l m h)-
    (mixLeft (EtaArchive.actualSource b) l m 0 •
    R b.physical (oddIndex h)+oddDonorAxis b l m h)*refJ0 b l*refR b m)-_ = _
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  change refR b m*inv (refR b l)*R b.physical (oddIndex h)=
    R b.physical (oddIndex h)*inv (refR b l)*refR b m at hz
  rw [show refR b m*refJ0 b l*R b.physical (oddIndex h)=
    R b.physical (oddIndex h)*refJ0 b l*refR b m from hz]
  abel

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
