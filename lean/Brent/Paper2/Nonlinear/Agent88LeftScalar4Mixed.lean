import Brent.Paper2.Nonlinear.Agent76FinalClosureLeftFour
import Brent.Paper2.Nonlinear.Agent64OddPivotClosure
import Brent.Paper2.Nonlinear.Agent87LeftScalar3Donor

/-! Agent 52. The fourth zero-based coefficient is d². Its common
cubic subtraction is zero by the actual determinant identity.
Using the left d² cross equations, the original quadratic bracket
reduces to a mixed receiver/donor commutator. No modular zero or
odd-vanishing hypothesis is used. -/
namespace Brent.Paper2.Nonlinear.Agent88LeftScalar4
open Receiving PhysicalSource
open Receiving.ActualNumerators Receiving.ActualCrossReduction
open Receiving.ActualOddInfinity
open Receiving.DonorCompatibility (commute_smul commute_one commute_inverse commute_L normD)
open PhysicalReference (refR refU refJ0)
open Agent30OddRankSource (K base firstRoot secondRoot)
noncomputable section
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0

/-- A shared right factor and the two cross equations eliminate
the entire donor-donor bracket, even if that factor itself does
not commute with the donor matrices. -/
theorem mixed_bracket {S : Type*} [Ring S]
    (A B D F W U V : S)
    (hu : U=A+D*W) (hv : V=B+F*W)
    (hab : A*B=B*A) (hdf : D*F=F*D)
    (hwu : W*U=U*W) (hwv : W*V=V*W) :
    U*V-V*U=(D*B-B*D+A*F-F*A)*W := by
  have hwb : W*B=B*W+(F*W-W*F)*W := by
    calc
      W*B=W*V-W*F*W := by rw [hv]; noncomm_ring
      _=V*W-W*F*W := by rw [hwv]
      _=B*W+(F*W-W*F)*W := by rw [hv]; noncomm_ring
  calc
    U*V-V*U=U*B-B*U+U*F*W-F*(W*U) := by
      rw [hv]
      noncomm_ring
    _=U*B-B*U+(U*F-F*U)*W := by rw [hwu]; noncomm_ring
    _=(A*B-B*A)+(D*(W*B)-B*D*W)+(A*F-F*A)*W+
        (D*(W*F)-F*D*W)*W := by rw [hu]; noncomm_ring
    _=(D*B-B*D+A*F-F*A)*W := by
      rw [hab,hwb,←hdf]
      noncomm_ring

abbrev M := Matrix (Fin 8) (Fin 8) K
def src := EtaArchive.actualSource base
def input := Agent34PhysicalUnits.orderedInput 0 0
def mix := mixRight src firstRoot secondRoot
def J : M := refJ0 base firstRoot
def H : M := refU base secondRoot
def W : M := H*J
def T (h : Fin 2) : M := oddCoefficient src input mix h
def A (h : Fin 2) : M := mix 0 • (R base.physical (oddIndex h)*J)
def B (h : Fin 2) : M := donorMix src mix h
def shiftL : M := shift (Receiving.X base) firstRoot
def C (h : Fin 2) : M := B h*inv shiftL
def U (h : Fin 2) : M := T h*J
def raw : M := T 0*J*T 1-T 1*J*T 0

/-- The actual d² coefficient has no correction at ANY entry.
The left inverse slot in the d direction is zero. -/
theorem left_four_raw (i j : Fin 8) :
    Agent76FinalClosure.leftCoeff 4 i j=raw i j := by
  change (CubicReduction.reduce
    (Agent29FinalRemainder.unreduced base input firstRoot secondRoot 0 i j)
    (ActualCubic.chartCoeff base firstRoot secondRoot)).dd=_
  simp only [CubicReduction.reduce,CubicReduction.subtractMultiple,
    Agent64OddPivot.actual_chart_quadratics.2,mul_zero,sub_zero]
  simp [Agent29FinalRemainder.unreduced,Agent29FinalRemainder.inverseSlots,
    commCoeff,tripleCoeff,ActualCubic.difference,oddAffine,inverseAffine,
    src,input,mix,J,T,raw,Matrix.sub_apply]

/-- The actual left cross d² coefficient also has no correction. -/
theorem left_cross_four_raw (h : Fin 2) :
    leftMatrix base input firstRoot secondRoot h 4=H*J*T h-T h*J*H := by
  ext i j
  change (CubicReduction.reduce
    (crossCoeff src input firstRoot secondRoot h i j)
    (ActualCubic.chartCoeff base firstRoot secondRoot)).dd=_
  simp only [CubicReduction.reduce,CubicReduction.subtractMultiple,
    Agent64OddPivot.actual_chart_quadratics.2,mul_zero,sub_zero]
  simp [crossCoeff,commCoeff,tripleCoeff,ActualCubic.difference,
    evenAffine,oddAffine,inverseAffine,src,input,mix,J,H,T,Matrix.sub_apply]

theorem U_cross
    (hx : Agent33MarkedDescentChart.CrossZeros) (h : Fin 2) :
    W*U h=U h*W := by
  have hz : H*J*T h-T h*J*H=0 := by
    rw [←left_cross_four_raw]
    exact hx.1 h 4
  have he := sub_eq_zero.mp hz
  unfold W U
  calc
    _=(H*J*T h)*J := by noncomm_ring
    _=(T h*J*H)*J := by rw [he]
    _=_ := by noncomm_ring

theorem A_commutes : A 0*A 1=A 1*A 0 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have h := SourceReceiverBaseline.constant_odd base o.graph.physical o.donor
    (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0) firstRoot o.refL 2 3
  change R base.physical 2*J*R base.physical 3=
    R base.physical 3*J*R base.physical 2 at h
  change (mix 0 • (R base.physical 2*J))*(mix 0 • (R base.physical 3*J))=
    (mix 0 • (R base.physical 3*J))*(mix 0 • (R base.physical 2*J))
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,←mul_assoc,h]

theorem B_commutes_X (h : Fin 2) : Commute (B h) (Receiving.X base) := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have hd (i j : Fin 4) : Commute (normD src i) (normD src j) :=
    DonorAlgebra.physical_commutes base.physical o.graph.physical o.donor i j
  have hX : normD src 0=Receiving.X base := by
    simp [normD,src,Receiving.X,cache_eq]
  rw [←hX]
  exact (commute_mix src mix h _ (hd 0 2) (hd 0 3)).symm

theorem B_commutes : Commute (B 0) (B 1) := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have hd (i j : Fin 4) : Commute (normD src i) (normD src j) :=
    DonorAlgebra.physical_commutes base.physical o.graph.physical o.donor i j
  exact commute_mix src mix 1 _
    (commute_mix src mix 0 _ (hd 2 2) (hd 2 3)).symm
    (commute_mix src mix 0 _ (hd 3 2) (hd 3 3)).symm

theorem B_commutes_shift (h : Fin 2) : Commute (B h) shiftL := by
  unfold shiftL shift
  exact (B_commutes_X h).add_right
    (commute_smul _ _ _ (commute_one _))

theorem B_commutes_shift_inv (h : Fin 2) :
    Commute (B h) (inv shiftL) :=
  commute_inverse _ _ (Agent34PhysicalUnits.actual_openChart 0 0).shiftL
    (B_commutes_shift h)

theorem C_commutes : C 0*C 1=C 1*C 0 := by
  unfold C
  calc
    _=B 0*(inv shiftL*B 1)*inv shiftL := by noncomm_ring
    _=B 0*(B 1*inv shiftL)*inv shiftL := by rw [←(B_commutes_shift_inv 1).eq]
    _=(B 0*B 1)*(inv shiftL*inv shiftL) := by noncomm_ring
    _=(B 1*B 0)*(inv shiftL*inv shiftL) := by rw [B_commutes.eq]
    _=B 1*(B 0*inv shiftL)*inv shiftL := by noncomm_ring
    _=B 1*(inv shiftL*B 0)*inv shiftL := by rw [(B_commutes_shift_inv 0).eq]
    _=_ := by noncomm_ring

/-- Cancel the second-root donor resolvent in the actual odd
numerator using the established donor factorization. -/
theorem donor_ratio_binding (h : Fin 2) :
    C h*H=L src input*B h*D base.physical 1 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have hs := S_factor src input firstRoot secondRoot o.sum o.prod
  have hsu := S_unit src input firstRoot secondRoot hs o.shiftL o.shiftR
  have hLx : Commute (L src input) (Receiving.X base) :=
    (commute_L src input _ hsu (Commute.refl _)).symm
  have hLs : Commute (L src input) shiftL := by
    unfold shiftL shift
    exact hLx.add_right (commute_smul _ _ _ (commute_one _))
  have hLB : Commute (B h) (L src input) :=
    commute_L src input _ hsu (B_commutes_X h)
  have hH : H=(L src input*shiftL)*D base.physical 1 := by
    unfold H
    rw [←PhysicalReference.resolvent_binding base o.graph.physical
      (Agent34PhysicalUnits.donor_reference 0) secondRoot o.gramR o.shiftR]
    rw [←ActualDonorCancellation.multiplier_shift_right src input
      firstRoot secondRoot hs o.shiftL o.shiftR]
    rfl
  rw [hH]
  unfold C
  calc
    _=B h*(inv shiftL*(L src input*shiftL))*D base.physical 1 := by noncomm_ring
    _=B h*(inv shiftL*(shiftL*L src input))*D base.physical 1 := by rw [hLs.eq]
    _=B h*L src input*D base.physical 1 := by
      rw [←mul_assoc (inv shiftL),inv_left _ o.shiftL,one_mul]
    _=_ := by rw [hLB.eq]

theorem actual_split (h : Fin 2) : U h=A h+C h*W := by
  have hs := Receiving.Agent87LeftScalar3.odd_split src input mix h
  have hd := Receiving.Agent87LeftScalar3.donorPart_normalized src input mix h
    (Agent34PhysicalUnits.donor_reference 0)
  unfold U T A W
  rw [hs,hd,←donor_ratio_binding h]
  simp only [Receiving.Agent87LeftScalar3.receiverPart,Matrix.add_mul,
    Matrix.smul_mul,mul_assoc]

/-- Exact remaining mixed expression in the physical field.
The pure receiver-receiver term and the pure donor-donor term
have both been eliminated. Only independent cross compatibility
is used. This is not an assertion that the mixed term is zero. -/
def mixed : M := (C 0*A 1-A 1*C 0+A 0*C 1-C 1*A 0)*H

theorem raw_eq_mixed (hx : Agent33MarkedDescentChart.CrossZeros) :
    raw=mixed := by
  have he := mixed_bracket (A 0) (A 1) (C 0) (C 1) W (U 0) (U 1)
    (actual_split 0) (actual_split 1) A_commutes C_commutes
    (U_cross hx 0) (U_cross hx 1)
  have hn : raw*J=U 0*U 1-U 1*U 0 := by
    unfold raw U
    noncomm_ring
  have hj : J*refR base firstRoot=1 :=
    PhysicalReference.reference_inverse_left base firstRoot
      (Agent34PhysicalUnits.actual_openChart 0 0).refL
  calc
    raw=(raw*J)*refR base firstRoot := by rw [mul_assoc,hj,mul_one]
    _=mixed := by
      rw [hn,he]
      unfold mixed W
      rw [mul_assoc _ (H*J),mul_assoc H J,hj,mul_one]

theorem actual_left_scalar4_mixed (hx : Agent33MarkedDescentChart.CrossZeros) :
    Agent76FinalClosure.leftCoeff 4 7 7=mixed 7 7 := by
  rw [left_four_raw,raw_eq_mixed hx]

end
end Brent.Paper2.Nonlinear.Agent88LeftScalar4
