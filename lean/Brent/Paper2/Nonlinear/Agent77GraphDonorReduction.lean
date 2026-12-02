import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen
import Brent.Paper2.Nonlinear.Agent39GraphZerosChart
import Brent.Paper2.Nonlinear.Agent37CubicIdentityClosure

/-! Graph-only donor normalization. At u=0 the cubic donor contribution
can be removed directly, without the eta division theorem or an eta
denominator. The remaining equation uses the actual boundary A row
and the physical graph shift, rather than the three-term cleared axis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent77GraphDonor
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open ActualNumerators ActualCrossReduction ActualCubic
open Agent26CrossBoundary Agent57GraphAxis
open PhysicalReference (refR refU refJ0 refJ1 refB)
open DonorCompatibility (commute_smul commute_one commute_inverse)
open FirstJetPhysical (q0)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphDonor (b : GraphBase K) (m : K) (h : Fin 2) : M8 :=
  m • Ba b h-Bc b h

theorem graph_U_factor (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hL : (ActualAffineInverse.Lfull b l).det≠0) :
    refU b l=shift (X b) m*D b.physical 1 := by
  rw [Agent36GraphClosure.graph_U b u hd l m hs hp hL]
  simp only [shift,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,donor_zero b hd]

theorem graph_resolvent (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hL : (ActualAffineInverse.Lfull b l).det≠0)
    (hS : (shift (X b) l).det≠0) :
    ActualOddInfinity.resolventNorm b l=shift (X b) m := by
  have he : ActualOddInfinity.resolventNorm b l*D b.physical 1=
      refU b l := PhysicalReference.resolvent_binding b u hd l hL hS
  rw [graph_U_factor b u hd l m hs hp hL] at he
  have hh := congrArg (fun M : M8 (K:=K) => M*inv (D b.physical 1)) he
  simpa only [mul_assoc,inv_right _ hd,mul_one] using hh

/-- The actual frozen odd donor factor has zero cubic contribution.
The normalizer is the *opposite* graph-root shift. -/
theorem graph_donor_cubic {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m) (h : Fin 2) :
    CommutatorIdentities.cross (refU b m) (refJ1 b l)
      (graphDonor b m h)=0 := by
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  let M := D b.physical 1
  let P := shift (X b) l
  let S := shift (X b) m
  let C := graphDonor b m h*inv M
  have hU : refU b m=P*M :=
    graph_U_factor b o.graph.physical hd m l
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) o.gramR
  have hJ : M*refJ1 b l=refB b l • inv S := by
    have hh := ActualOddInfinity.leading_inverse b o.graph.physical l hd
      (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL o.Qunit o.shiftL
    rw [graph_resolvent b o.graph.physical hd l m hs hp o.gramL o.shiftL] at hh
    exact hh
  have hCM : C*M=graphDonor b m h := by
    dsimp [C,M]
    rw [mul_assoc,inv_left _ hd,mul_one]
  have hXC : Commute (X b) C := by
    have hh : graphDonor b m h=
        fullMix b (m • DonorDivisionActualCoefficients.boundaryMatrix b 0-
          DonorDivisionActualCoefficients.boundaryMatrix b 2) h := by
      rw [fullMix_sub,fullMix_smul]
      rfl
    change Commute (X b) (graphDonor b m h*inv (D b.physical 1))
    rw [hh]
    exact Agent35CrossComplement.fullMix_norm_commute b o.graph.physical o.donor _ h
  have hCP : Commute C P :=
    hXC.symm.add_right (commute_smul C 1 l (commute_one C))
  have hCS : Commute C S :=
    hXC.symm.add_right (commute_smul C 1 m (commute_one C))
  have hXP : Commute (X b) P :=
    (Commute.refl (X b)).add_right (commute_smul _ 1 l (commute_one _))
  have hPS : Commute P S :=
    hXP.symm.add_right (commute_smul P 1 m (commute_one P))
  have hPI : Commute P (inv S) := commute_inverse _ _ o.shiftR hPS
  have hCI : Commute C (inv S) := commute_inverse _ _ o.shiftR hCS
  rw [hU,← hCM]
  unfold CommutatorIdentities.cross
  calc
    _ = P*(M*refJ1 b l)*C*M-C*(M*refJ1 b l)*P*M := by noncomm_ring
    _ = refB b l • (P*inv S*C*M-C*inv S*P*M) := by
      rw [hJ]
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    _ = 0 := by
      rw [CommutatorIdentities.donor_infinity P C (inv S) M hCP.symm hPI hCI,
        sub_self,smul_zero]

theorem cross_add_last (H J N W : M8 (K:=K)) :
    CommutatorIdentities.cross H J (N+W)=
      CommutatorIdentities.cross H J N+CommutatorIdentities.cross H J W := by
  simp only [CommutatorIdentities.cross,Matrix.mul_add,Matrix.add_mul]
  abel

theorem cross_graph_gap (b : GraphBase K) (l m : K)
    (hl : (refR b l).det≠0) (N : M8 (K:=K)) :
    CommutatorIdentities.cross (refR b m) (refJ0 b l) N=
      (m-l) • CommutatorIdentities.cross (R b.physical 1) (refJ0 b l) N := by
  have he : refR b m=refR b l+(m-l) • R b.physical 1 := by
    simp only [refR,cache_eq,sub_smul]
    abel
  rw [he]
  unfold CommutatorIdentities.cross
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  rw [PhysicalReference.reference_inverse b l hl,one_mul,
    mul_assoc N (refJ0 b l) (refR b l),
    PhysicalReference.reference_inverse_left b l hl,mul_one,smul_sub]
  abel

/-- Exact graph reduction of the linear coefficient. The normalized
receiver contribution of the scalar odd coefficient is zero, and the
root separation in the donor contribution cancels against refR(m)-refR(l). -/
theorem graph_linear {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : Fin 2) :
    axisLinear b ⟨0,a,d⟩ l m h=
      CommutatorIdentities.cross (refR b m) (refJ1 b l)
        (R b.physical (oddIndex h))+
      CommutatorIdentities.cross (R b.physical 1) (refJ0 b l)
        (graphDonor b m h) := by
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  have hz : CommutatorIdentities.cross (refR b m) (refJ0 b l)
      (R b.physical (oddIndex h))=0 := by
    unfold CommutatorIdentities.cross refJ0
    rw [SourceReceiverBaseline.constant_cross b o.graph.physical o.donor
      hR hO l m o.refL (oddIndex h),sub_self]
  rw [axisLinear,graph_axisT b a d l m hs hp o.Qunit h,
    cross_add_last,cross_smul_last,cross_smul_last,hz,smul_zero,zero_add]
  change _ + (m-l)⁻¹ • CommutatorIdentities.cross (refR b m) (refJ0 b l)
    (graphDonor b m h)=_
  rw [cross_graph_gap b l m o.refL,smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr o.distinct.symm),one_smul]

/-- Exact graph reduction of the cubic coefficient, with the
donor-only term eliminated by the actual graph donor algebra. -/
theorem graph_cubic {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m) (h : Fin 2) :
    axisCubic b ⟨0,a,d⟩ l m h=
      mixLeft (EtaArchive.actualSource b) l m 0 •
        CommutatorIdentities.cross (refU b m) (refJ1 b l)
          (R b.physical (oddIndex h)) := by
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  rw [axisCubic,graph_axisT b a d l m hs hp o.Qunit h,
    cross_add_last,cross_smul_last,cross_smul_last,mixLeft_scalar]
  change _+(m-l)⁻¹ • CommutatorIdentities.cross (refU b m) (refJ1 b l)
    (graphDonor b m h)=_
  rw [graph_donor_cubic o h,smul_zero,add_zero]

/-- The actual boundary C row is the reflected physical odd shift,
with its exact graph scalar. -/
theorem boundaryC_extra (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h : Fin 2) :
    Bc b h=(b.A*q0 b) • ActualDonorCompatibility.extra b (oddIndex h) := by
  unfold Bc
  rw [FirstJetPath.boundaryC b u,fullMix_smul]
  congr 1
  fin_cases h <;>
    simp [fullMix,FirstJetPath.even0,ActualDonorCompatibility.extra,
      oddIndex,neg_one_smul]

theorem graph_donor_reflected (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (l m : K) (hp : l*m= -b.A) (h : Fin 2) :
    graphDonor b m h=m • (Ba b h+(l*q0 b) •
      ActualDonorCompatibility.extra b (oddIndex h)) := by
  rw [graphDonor,boundaryC_extra b u,smul_add,smul_smul]
  have he : m*(l*q0 b)= -(b.A*q0 b) := by
    linear_combination q0 b*hp
  rw [he,neg_smul,sub_eq_add_neg]

/-- Remaining actual graph identity: two mixed crosses, with the
common scalar pivot removed. This is not a vanishing assertion.
It needs neither etaDen nor the donor-division identity. -/
theorem graph_axis_two_crosses {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hq : (chartCoeff b l m).ccd≠0) (h : Fin 2) :
    leftMatrix b ⟨0,a,d⟩ l m h 0=
      CommutatorIdentities.cross
        (refR b m-(mixRight (EtaArchive.actualSource b) l m 0/refB b m) • refU b m)
        (refJ1 b l) (R b.physical (oddIndex h))+
      m • CommutatorIdentities.cross (R b.physical 1) (refJ0 b l)
        (Ba b h+(l*q0 b) • ActualDonorCompatibility.extra b (oddIndex h)) := by
  have hp : l*m= -b.A := by simpa using o.prod
  rw [left_axis,graph_linear o hR hO h,graph_cubic o h,smul_smul,
    Agent37CubicIdentity.actual_subtraction_scalar_closed o hR hO hq,
    graph_donor_reflected b o.graph l m hp h,cross_smul_last]
  simp only [CommutatorIdentities.cross,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  abel

end
end Brent.Paper2.Nonlinear.Receiving.Agent77GraphDonor
