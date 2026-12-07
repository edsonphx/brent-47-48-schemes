import Brent.Paper2.Nonlinear.BoundaryClosureRing

/-! Physical binding of the finite boundary argument to the canonical
quadratic algebra. Donor 2 is the actual invertible off-block
intertwiner; the already certified donor mixture and left reference
are units in the entire algebra. -/
namespace Brent.Paper2.Nonlinear.BoundaryClosureIdentities
open scoped BigOperators
open Receiving PhysicalSource
open Receiving.ActualNumerators Receiving.ActualOddInfinity
open Receiving.ActualCrossQuotient Receiving.ActualCrossReduction
open OddRankSource (K base firstRoot secondRoot)
open OddRankActual (aLeft aRight)
open OddRankBoundary (GenericBoundary genericQuadratic)
open OddRankCentralizer (secondGeneric genericMinor genericMinor_unit)
open OddRankDonorUnits (genericDonor genericDonor_unit actualA actualB)
open OddClosure (boundaryOf boundaryX actualInput)
open PhysicalReference (refR refU refJ0 refJ1)
open CrossProjectorBinding (Even8 blockAt8)
open CrossPolynomialOperator (block)
noncomputable section
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0

abbrev A := GenericBoundary
abbrev M := Mat A 8

def s := EtaArchive.actualSource base
def f : K →+* A := boundaryOf
def c : A := boundaryX
def d : A := secondGeneric
def Dn (i : Fin 4) : M := (DonorCompatibility.normD s i).map f
def Dref : M := (PhysicalSource.D base.physical 1).map f
def Lref : M := (Receiving.L s actualInput).map f
def mix (i : Fin 4) : A :=
  c*f (mixLeft s firstRoot secondRoot i)+d*f (mixRight s firstRoot secondRoot i)
def donor (h : Fin 2) : M :=
  if h=0 then mix 1 • Dn 2+mix 2 • Dn 3
  else mix 3 • Dn 2-mix 1 • Dn 3

def N (h : Fin 2) : M :=
  liftAffine f (oddAffine s actualInput firstRoot secondRoot h) c d
def J (ch : Fin 2) : M :=
  liftAffine f (Receiving.FinalRemainder.inverseSlots base firstRoot secondRoot ch) c d
def Hm : M := (refR base secondRoot).map f+d • (refU base secondRoot).map f
def E : M := Hm*J 0

theorem map_unit {n : Nat} (B : Matrix (Fin n) (Fin n) K)
    (h : B.det≠0) : IsUnit (B.map f) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr h).map f

theorem map_comm (B C : Matrix (Fin 8) (Fin 8) K) (h : Commute B C) :
    Commute (B.map f) (C.map f) := by
  show B.map f*C.map f=C.map f*B.map f
  rw [← Matrix.map_mul,← Matrix.map_mul,h.eq]

theorem commute_smul_ring (B C : M) (x : A) (h : Commute B C) :
    Commute B (x • C) := by
  show B*(x • C)=(x • C)*B
  rw [Matrix.mul_smul,Matrix.smul_mul,h.eq]

theorem Dn_commutes (i j : Fin 4) : Commute (Dn i) (Dn j) := by
  apply map_comm
  exact DonorAlgebra.physical_commutes base.physical
    (OrderedCoverPhysicalUnits.physical_open 0)
    (OrderedCoverPhysicalUnits.donor_delta_nonzero 0) i j

theorem Lref_commutes (i : Fin 4) : Commute (Lref) (Dn i) := by
  apply Commute.symm
  apply map_comm
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hs := Receiving.S_unit s actualInput firstRoot secondRoot
    (Receiving.S_factor s actualInput firstRoot secondRoot o.sum o.prod)
    o.shiftL o.shiftR
  apply DonorCompatibility.commute_L s actualInput _ hs
  have hx : DonorCompatibility.normD s 0=X base := by
    simp [s,DonorCompatibility.normD,X,cache_eq]
  rw [← hx]
  exact DonorAlgebra.physical_commutes base.physical o.graph.physical o.donor i 0

theorem commute_donor (B : M) (h2 : Commute B (Dn 2))
    (h3 : Commute B (Dn 3)) (h : Fin 2) : Commute B (donor h) := by
  fin_cases h
  · simpa [donor] using
      (commute_smul_ring B _ (mix 1) h2).add_right
        (commute_smul_ring B _ (mix 2) h3)
  · simpa [donor] using
      (commute_smul_ring B _ (mix 3) h2).sub_right
        (commute_smul_ring B _ (mix 1) h3)

theorem donor_scalar : 1+mix 0=0 := by
  have h := OddBoundary.actual_boundary_scalar_zero
  change 1+f aLeft*c+f aRight*d=0 at h
  change 1+(c*f aLeft+d*f aRight)=0
  linear_combination h

theorem donor_ref_unit : IsUnit Dref :=
  map_unit _ (OrderedCoverPhysicalUnits.donor_reference 0)

theorem Lref_unit : IsUnit Lref := by
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hS := Receiving.S_unit s actualInput firstRoot secondRoot
    (Receiving.S_factor s actualInput firstRoot secondRoot o.sum o.prod)
    o.shiftL o.shiftR
  have hI := congrArg Matrix.det (inv_right (S s actualInput) hS)
  rw [Matrix.det_mul,Matrix.det_one] at hI
  have hInv : (inv (S s actualInput)).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hI
    exact zero_ne_one hI
  apply map_unit
  rw [Receiving.L,cache_eq,Matrix.det_mul]
  exact mul_ne_zero o.Qunit hInv

theorem mix_line (i : Fin 4) :
    mix i=f (Receiving.FinalBoundaryTransfer.line0 aRight*
      mixRight s firstRoot secondRoot i)+
      c*f (mixLeft s firstRoot secondRoot i+
        Receiving.FinalBoundaryTransfer.line1 aLeft aRight*
          mixRight s firstRoot secondRoot i) := by
  have h := OddBoundary.actual_boundary_second
  change d=f (Receiving.FinalBoundaryTransfer.line0 aRight)+
    f (Receiving.FinalBoundaryTransfer.line1 aLeft aRight)*c at h
  unfold mix
  rw [h]
  simp only [map_add,map_mul]
  ring

/-- The archived boundary donor unit is exactly the second physical
donor mixture, rather than an unrelated invertible matrix. -/
theorem donor1_binding : donor 1=genericDonor := by
  simp only [donor,show (1 : Fin 2)≠0 by decide,if_false,mix_line]
  change _=actualA.map f+c • actualB.map f
  unfold actualA actualB Dn s
  simp only [Matrix.map_sub,Matrix.map_smul,add_smul,sub_smul,smul_add,
    smul_sub,smul_smul]
  module

theorem donor1_unit : IsUnit (donor 1) := by
  rw [donor1_binding]
  exact genericDonor_unit

theorem map_donor_ref (i : Fin 4) :
    Dn i*Dref=(PhysicalSource.D base.physical i).map f := by
  rw [Dn,Dref,← Matrix.map_mul,DonorCompatibility.normD,mul_assoc,
    inv_left _ (OrderedCoverPhysicalUnits.donor_reference 0),mul_one] <;> rfl

/-- Exact donor-only binding in the quotient. No division by the
vanishing scalar is made. The affine constant is retained until
the proved scalar boundary equation has been applied. -/
theorem numerator_binding (h : Fin 2) : N h=Lref*donor h*Dref := by
  have hsplit : N h=(1+mix 0) •
      (PhysicalSource.R base.physical (oddIndex h)).map f+
      Lref*donor h*Dref := by
    fin_cases h <;>
      simp only [N,liftAffine,oddAffine,oddCoefficient,oddIndex,Fin.isValue,
        Matrix.cons_val_zero,Matrix.cons_val_succ,
        show (1 : Fin 2)≠0 by decide,if_true,if_false,
        donor,Lref,mix,Matrix.map_add,Matrix.map_sub,Matrix.map_mul,
        Matrix.map_smul,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,
        Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,mul_assoc,
        map_donor_ref,add_smul,sub_smul,smul_add,smul_sub,smul_smul,one_smul] <;>
      module
  rw [hsplit,donor_scalar,zero_smul,zero_add]

theorem numerator1_unit : IsUnit (N 1) := by
  rw [numerator_binding]
  exact (Lref_unit.mul donor1_unit).mul donor_ref_unit

theorem J0_binding : J 0=OddRankBoundaryUnits.genericLeftJ := by
  simp [J,Receiving.FinalRemainder.inverseSlots,inverseAffine,liftAffine,
    OddRankBoundaryUnits.genericLeftJ,f,c,boundaryOf,boundaryX]

theorem J0_unit : IsUnit (J 0) := by
  rw [J0_binding]
  exact OddRankBoundaryUnits.genericLeftJ_unit

theorem numerator_odd (h : Fin 2) : parity*N h= -(N h*parity) := by
  apply odd_parity
  intro i j hij
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  have hz (k : Fin 3) : oddAffine s actualInput firstRoot secondRoot h k i j=0 :=
    (Receiving.PhysicalParityTransport.odd_support _).mp
      (Receiving.FinalRemainder.odd_slots o h k) i j hij
  simp [N,liftAffine,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,hz]

theorem X_even : Even8 ((X base).map f) := by
  intro i j hij
  simp [Matrix.map_apply,CubicBalance.even_X base
    (OrderedCoverPhysicalUnits.donor_reference 0) i j hij]

theorem E_even : Even8 E := by
  let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
  apply CrossProjectorBinding.even8_mul
  · exact even_lift_add f _ _ d
      (SourceAffineBinding.reference_even base secondRoot)
      (Receiving.PhysicalParityTransport.refU_even base o.graph.physical secondRoot
        (OrderedCoverPhysicalUnits.donor_reference 0) o.gramR)
  · rw [J0_binding]
    exact even_lift_add f _ _ c
      (CubicBalance.even_inv (SourceAffineBinding.reference_even base firstRoot) o.refL)
      (Receiving.PhysicalParityTransport.refJ1_even base o.graph.physical firstRoot
        (OrderedCoverPhysicalUnits.donor_reference 0) o.refL o.gramL)

theorem E_block_binding (g : Fin 2) :
    BoundaryCentralizerRank.minor (block ((X base).map f) g) (block E g)=
      genericMinor g := by
  have he : Even8 Hm := by
    let o := OrderedCoverPhysicalUnits.actual_openChart 0 0
    exact even_lift_add f _ _ d
      (SourceAffineBinding.reference_even base secondRoot)
      (Receiving.PhysicalParityTransport.refU_even base o.graph.physical secondRoot
        (OrderedCoverPhysicalUnits.donor_reference 0) o.gramR)
  have hp := CrossProjectorBinding.blockAt8_left Hm (J 0) he g g
  change block E g=block Hm g*block (J 0) g at hp
  rw [hp,J0_binding] <;> rfl

theorem E_minor_unit (g : Fin 2) :
    IsUnit (BoundaryCentralizerRank.minor (block ((X base).map f) g) (block E g)) := by
  rw [E_block_binding]
  exact genericMinor_unit g

theorem intertwiner_unit : IsUnit (blockAt8 (Dn 2) 0 1) := by
  change IsUnit ((CubicBalance.blockAt (CubicBalance.intertwiner base) 0 1).map f)
  exact map_unit _ (OrderedCoverPhysicalUnits.intertwiner_nonzero 0)

/-- Only the left reduced cross family for each odd numerator is
needed at this boundary; the right family is not an input. -/
def LeftCrossZeros : Prop :=
  ∀ h k, leftMatrix base actualInput firstRoot secondRoot h k=0

theorem left_cross (hx : LeftCrossZeros) (h : Fin 2) :
    Commute E (N h*J 0) := by
  have hL := left_lift f (OrderedCoverPhysicalUnits.actual_openChart 0 0)
    OrderedCoverPhysicalUnits.actual_ccd_nonzero (OrderedCoverPhysicalUnits.receiver_reference 0)
    (OrderedCoverPhysicalUnits.omega_nonzero 0) h c d
    OddClosure.boundary_cubic_zero
  have hz : CommutatorIdentities.cross Hm (J 0) (N h)=0 := by
    have hE : liftAffine f (evenAffine base secondRoot true) c d=Hm := by
      simp [liftAffine,evenAffine,Hm]
    have hJ : liftAffine f (inverseAffine base firstRoot false) c d=J 0 := by
      simp [J,Receiving.FinalRemainder.inverseSlots]
    rw [← hE,← hJ,N,hL]
    simp [liftFive,hx]
  have hh := CommutatorIdentities.cross_normalized Hm (J 0) (N h)
  rw [hz,zero_mul] at hh
  exact sub_eq_zero.mp hh.symm

theorem commute_of_ratio_relation (B C D0 D1 : M)
    (h1 : IsUnit D1) (h : B*D1=D0)
    (hc0 : Commute C D0) (hc1 : Commute C D1) : Commute C B := by
  show C*B=B*C
  apply cancel_right_unit _ _ D1 h1
  calc
    _ = C*(B*D1) := by noncomm_ring
    _ = D0*C := by rw [h,hc0.eq]
    _ = B*(D1*C) := by rw [← h]; noncomm_ring
    _ = (B*C)*D1 := by rw [← hc1.eq]; noncomm_ring

/-- The actual odd numerators are proportional on the whole finite
boundary, conditional only on the independent generic cross closure.
The scalar is an element of the canonical quadratic algebra. -/
theorem actual_numerators_proportional_of_left
    (hx : LeftCrossZeros) :
    ∃ a : A, N 0=a • N 1 := by
  obtain ⟨u,hu⟩ := donor1_unit
  let B : M := donor 0*(↑u⁻¹ : M)
  have hB : B*donor 1=donor 0 := by
    dsimp only [B]
    rw [← hu,mul_assoc,Units.inv_mul,mul_one]
  have hD (i : Fin 4) : Commute (Dn i) B :=
    commute_of_ratio_relation B _ _ _ donor1_unit hB
      (commute_donor _ (Dn_commutes i 2) (Dn_commutes i 3) 0)
      (commute_donor _ (Dn_commutes i 2) (Dn_commutes i 3) 1)
  have hL : Commute Lref B :=
    commute_of_ratio_relation B _ _ _ donor1_unit hB
      (commute_donor _ (Lref_commutes 2) (Lref_commutes 3) 0)
      (commute_donor _ (Lref_commutes 2) (Lref_commutes 3) 1)
  have hrel : B*N 1=N 0 := by
    rw [numerator_binding 1,numerator_binding 0]
    calc
      _ = (B*Lref)*donor 1*Dref := by noncomm_ring
      _ = Lref*(B*donor 1)*Dref := by rw [← hL.eq]; noncomm_ring
      _ = _ := by rw [hB]
  have hX : Dn 0=(X base).map f := by
    simp [Dn,s,DonorCompatibility.normD,X,cache_eq]
  have htwo : (2 : A)*f (1/2 : K)=1 := by
    have h : (2 : K)*(1/2)=1 := by norm_num
    simpa only [map_mul,map_ofNat,map_one] using congrArg f h
  refine ⟨block B 0 0 0,?_⟩
  exact proportional_of_boundary_ratio (N 0) (N 1) B ((X base).map f)
    (Dn 2) E (J 0) numerator1_unit J0_unit hrel
    (numerator_odd 0) (numerator_odd 1) (f (1/2)) htwo
    (hX ▸ hD 0) (hD 2).symm X_even E_even intertwiner_unit
    (left_cross hx 0) (left_cross hx 1) E_minor_unit

/-- Both actual boundary commutators, in the precise representation
used by the 64-row generic odd rank proof. Only CrossZeros remains
as an external mathematical premise. -/
theorem boundaryClosure_of_left_cross (hx : LeftCrossZeros) :
    OddClosure.BoundaryClosure := by
  obtain ⟨a,ha⟩ := actual_numerators_proportional_of_left hx
  intro ch
  change CommutatorIdentities.odd (N 0) (N 1) (J ch)=0
  exact odd_of_proportional _ _ _ a ha

theorem actual_numerators_proportional
    (hx : MarkedDescentChart.CrossZeros) :
    ∃ a : A, N 0=a • N 1 :=
  actual_numerators_proportional_of_left hx.1

theorem boundaryClosure_of_cross (hx : MarkedDescentChart.CrossZeros) :
    OddClosure.BoundaryClosure :=
  boundaryClosure_of_left_cross hx.1

/-- The full odd closure needs only the physical boundary argument and
its two ruling identities. The alternative rank certificate is not used. -/
theorem oddZeros_of_cross_and_rulings
    (hx : MarkedDescentChart.CrossZeros)
    (h3 : OddClosure.CubicRulingClosure) (h2 : OddClosure.QuadraticRulingClosure) :
    MarkedDescentChart.OddZeros :=
  OddClosure.oddZeros_of_physical_closure hx (boundaryClosure_of_cross hx) h3 h2

/-- The finite-boundary donor coefficient determinant is the only
scalar obstruction in the direct two-donor factorization. The
formula does not use cross closure, matrix inverses, or a field
structure on the quadratic algebra. -/
theorem actual_odd_donor_wedge (J' : M) :
    CommutatorIdentities.odd (N 0) (N 1) J' =
      (-(mix 1^2+mix 2*mix 3)) •
        CommutatorIdentities.odd (Lref*Dn 2*Dref) (Lref*Dn 3*Dref) J' := by
  have h0 : donor 0=mix 1 • Dn 2+mix 2 • Dn 3 := by simp [donor]
  have h1 : donor 1=mix 3 • Dn 2+(-mix 1) • Dn 3 := by
    simp [donor,sub_eq_add_neg,neg_smul]
  rw [numerator_binding 0,numerator_binding 1,h0,h1,odd_donor_wedge]
  congr 1 <;> ring

theorem boundaryClosure_of_donor_wedge (hw : mix 1^2+mix 2*mix 3=0) :
    OddClosure.BoundaryClosure := by
  intro ch
  change CommutatorIdentities.odd (N 0) (N 1) (J ch)=0
  rw [actual_odd_donor_wedge,hw,neg_zero,zero_smul]

/-- Constant and linear coefficients of the actual mixing weights
after eliminating the second finite-boundary coordinate. -/
def mixLineConst (i : Fin 4) : K :=
  Receiving.FinalBoundaryTransfer.line0 aRight*
    mixRight s firstRoot secondRoot i

def mixLineSlope (i : Fin 4) : K :=
  mixLeft s firstRoot secondRoot i+
    Receiving.FinalBoundaryTransfer.line1 aLeft aRight*
      mixRight s firstRoot secondRoot i

def donorWedgeTop : K :=
  mixLineSlope 1^2+mixLineSlope 2*mixLineSlope 3

def donorWedgeConst : K :=
  mixLineConst 1^2+mixLineConst 2*mixLineConst 3-
    OddRankActual.boundaryT*donorWedgeTop

def donorWedgeLinear : K :=
  2*mixLineConst 1*mixLineSlope 1+
    mixLineConst 2*mixLineSlope 3+mixLineSlope 2*mixLineConst 3-
    OddRankActual.boundaryS*donorWedgeTop

/-- Exact reduction of the scalar obstruction to its two coefficients
over the original characteristic-zero source field. This is a
polynomial calculation, not a lift of modular vanishing. -/
theorem donor_wedge_remainder :
    mix 1^2+mix 2*mix 3=f donorWedgeConst+c*f donorWedgeLinear := by
  have h (i : Fin 4) : mix i=f (mixLineConst i)+c*f (mixLineSlope i) :=
    mix_line i
  have hz : c^2+f OddRankActual.boundaryS*c+
      f OddRankActual.boundaryT=0 :=
    OddBoundary.actual_boundary_root_relation
  rw [h 1,h 2,h 3]
  simp only [donorWedgeConst,donorWedgeLinear,donorWedgeTop,
    map_add,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination (f (mixLineSlope 1)^2+
    f (mixLineSlope 2)*f (mixLineSlope 3))*hz

/-- Two explicit source-field scalars suffice for all 64 generic
finite-boundary equations, independently of the cross rows. -/
theorem boundaryClosure_of_donor_coefficients
    (h0 : donorWedgeConst=0) (h1 : donorWedgeLinear=0) :
    OddClosure.BoundaryClosure := by
  apply boundaryClosure_of_donor_wedge
  rw [donor_wedge_remainder,h0,h1,map_zero,mul_zero,add_zero]

end
end Brent.Paper2.Nonlinear.BoundaryClosureIdentities
