import Brent.Paper2.Nonlinear.Agent60CrossRulingGraphBridge
import Brent.Paper2.Nonlinear.Agent59JetSpectralSwap

/-! Physical scalar normalization in C195-G, over the moving
dual-number chart. The cleared identity is a genuine polynomial in
the root, with coefficients in the frozen characteristic-zero source.
No assertion about the vanishing of a cross coefficient is needed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent80CommonJet
open PhysicalSource CubicBalance SourceAffineBinding
open FirstJetPath Agent26CrossBoundary Agent35CrossComplement
open Agent59JetSpectral (polyR polyL polyZ polyD polyA polyR_eval polyL_eval
  polyZ_eval polyR_jet polyL_jet polyZ_jet rootEval rootEval_C
  clearedA clearedA_map clearedA_binding quadScalar quadScalar_map
  quadScalar_scale det_mul_inv_of_right movingB movingB_fst dj_one)
open Agent60CrossRulingJet (polyShift4 polyShift4_eval movingShiftDet
  movingShiftDet_matrix movingDen movingDen_fst)
open PhysicalReference (refR refU refJ0 refA refS refB weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The Pfaffian normalization identity with every root-dependent
denominator cleared. The extra determinant factor handles singular
evaluations; hence polynomial extensionality is applicable over K. -/
theorem rho_polynomial (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (g : Fin 2) :
    polyD b*((polyShift4 b g).det*
      quadScalar (MvPolynomial.C (1/2 : K)) (polyA b)-
      MvPolynomial.C (physicalRho b g)*(polyD b)^2)=0 := by
  apply MvPolynomial.funext
  intro a
  let e : MvPolynomial (Fin 1) K →+* K := MvPolynomial.eval a
  let L := ActualAffineInverse.Lfull b (a 0)
  let R0 := refR b (a 0)
  let d := L.det*R0.det
  have hD : e (polyD b)=d := by
    unfold polyD d
    rw [map_mul,RingHom.map_det,RingHom.map_det,polyL_eval,polyR_eval]
  have hA : (polyA b).map e=clearedA L (weightedZ b) R0 := by
    rw [polyA,clearedA_map,polyL_eval,polyZ_eval,polyR_eval]
  have hF : e ((polyShift4 b g).det)=blockF b (a 0) g := by
    rw [RingHom.map_det,polyShift4_eval]
    rfl
  change e (polyD b*((polyShift4 b g).det*
      quadScalar (MvPolynomial.C (1/2 : K)) (polyA b)-
      MvPolynomial.C (physicalRho b g)*(polyD b)^2))=e 0
  rw [map_mul,map_sub,map_mul,map_mul,map_pow,map_zero,hD,hF,
    quadScalar_map,hA]
  have eh (z : K) : e (MvPolynomial.C z)=z := by simp [e]
  rw [eh,eh]
  by_cases hL : L.det=0
  · simp [d,hL]
  by_cases h0 : R0.det=0
  · simp [d,h0]
  rw [clearedA_binding L (weightedZ b) R0 (inv L) (inv R0)
    (inv_right _ hL) (inv_right _ h0),quadScalar_scale]
  have hnorm : inv L*weightedZ b*inv R0=refA b (a 0) := by
    simp [L,R0,ActualAffineInverse.Lfull,refA,refU,refJ0,cache_eq]
  rw [hnorm]
  have hs : Agent59JetSpectral.halfTrace (1/2 : K) (refA b (a 0))=
      refS b (a 0) := by
    unfold Agent59JetSpectral.halfTrace refS
    ring
  have hb : quadScalar (1/2 : K) (refA b (a 0))=refB b (a 0) := by
    unfold quadScalar refB
    rw [hs]
  rw [hb]
  have h := rho_refB b u (a 0) hd hc hr hR hO h0 hL g
  change d*(blockF b (a 0) g*(d^2*refB b (a 0))-
    physicalRho b g*d^2)=0
  rw [show blockF b (a 0) g*(d^2*refB b (a 0))=
    d^2*(blockF b (a 0) g*refB b (a 0)) by ring,h]
  ring

/-- Exact moving rho normalization. In particular the first
derivative of refB is not suppressed. The determinant inverse is
constructed from the actual two reference inverses in the dual ring. -/
theorem moving_rho (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (p x y : K) (g : Fin 2)
    (hx : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    movingShiftDet b p x y g*movingB b x (rootDot p x y)=
      constantJet (physicalRho b g) := by
  let dx := rootDot p x y
  let e := rootEval x dx
  let L := movingLref b x dx
  let R0 := movingR b x dx
  let Li := Worker17.inverseJet ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b x dx
  let d := L.det*R0.det
  let di := Li.det*Ri.det
  have hli : L*Li=1 := by
    change dj _ _*Worker17.inverseJet _ _=1
    rw [Worker17.inverseJet_right _ _ hL,dj_one]
  have hri : R0*Ri=1 := by
    rw [show R0*Ri=dj 1 0 from movingJ0_inverse b x dx hx,dj_one]
  have hunit : di*d=1 := by
    have h1 := det_mul_inv_of_right L Li hli
    have h2 := det_mul_inv_of_right R0 Ri hri
    calc
      _ = (L.det*Li.det)*(R0.det*Ri.det) := by dsimp [di,d]; ring
      _ = 1 := by rw [h1,h2,one_mul]
  have h := congrArg e (rho_polynomial b u hd hc hr hR hO g)
  have hD : e (polyD b)=d := by
    unfold polyD d
    rw [map_mul,RingHom.map_det,RingHom.map_det,polyL_jet,polyR_jet]
  have hA : (polyA b).map e=clearedA L (dj (weightedZ b) 0) R0 := by
    rw [polyA,clearedA_map,polyL_jet,polyZ_jet,polyR_jet]
  have hF : e ((polyShift4 b g).det)=movingShiftDet b p x y g := by
    rw [RingHom.map_det]
    rfl
  rw [map_mul,map_sub,map_mul,map_mul,map_pow,map_zero,hD,hF,
    quadScalar_map,hA,rootEval_C,rootEval_C,
    clearedA_binding _ _ _ Li Ri hli hri,quadScalar_scale] at h
  change d*(movingShiftDet b p x y g*
    (d^2*movingB b x dx)-constantJet (physicalRho b g)*d^2)=0 at h
  have h' : d^3*(movingShiftDet b p x y g*movingB b x dx-
      constantJet (physicalRho b g))=0 := by
    linear_combination h
  apply sub_eq_zero.mp
  calc
    _ = (di*d)^3*(movingShiftDet b p x y g*movingB b x dx-
        constantJet (physicalRho b g)) := by rw [hunit,one_pow,one_mul]
    _ = di^3*(d^3*(movingShiftDet b p x y g*movingB b x dx-
        constantJet (physicalRho b g))) := by ring
    _ = 0 := by rw [h',mul_zero]

theorem shiftDet_constant (b : GraphBase K) (p x y : K) (g : Fin 2) :
    (movingShiftDet b p x y g).fst=blockF b x g := by
  change jetFst (movingShiftDet b p x y g)=_
  rw [movingShiftDet_matrix,RingHom.map_det,jetFst_dj]
  rfl

theorem moving_axis_factor_constant_ne {b : GraphBase K} {v : Input K}
    {l m : K} (op : OpenChart b v l m) (g : Fin 2) :
    (movingDen (rulingRatio b) l m*
      movingShiftDet b (rulingRatio b) l m g).fst≠0 := by
  rw [TrivSqZeroExt.fst_mul,movingDen_fst,shiftDet_constant]
  exact actualAxisFactor_unit op g

/-- Determinant balance for the shifted donor blocks is polynomial
in the root, so it persists before the tangent projection. -/
theorem shiftDet_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (p x y : K) :
    movingShiftDet b p x y 0=movingShiftDet b p x y 1 := by
  have h : (polyShift4 b 0).det=(polyShift4 b 1).det := by
    apply MvPolynomial.funext
    intro a
    let e : MvPolynomial (Fin 1) K →+* K := MvPolynomial.eval a
    change e (polyShift4 b 0).det=e (polyShift4 b 1).det
    rw [RingHom.map_det,RingHom.map_det,polyShift4_eval,polyShift4_eval]
    exact blockF_common b u hd hR hO (a 0)
  unfold movingShiftDet
  rw [← RingHom.map_det,← RingHom.map_det,h]

/-- The actual right scalar slot multiplied by the full separation,
including its tangent. The eta slot is identically zero here. -/
theorem right_scalar_slot (b : GraphBase K) (p l m : K) (hne : l≠m) :
    (rootJet p m l-rootJet p l m)*mixRightJet b p l m 0=
      constantJet (ActualDonorCancellation.Ec b)-
        rootJet p l m*constantJet (ActualDonorCancellation.Ea b) := by
  have h0 : mixConst b 0 0=ActualDonorCancellation.Ea b := by
    rw [Agent28OddJetSlotBinding.mix0]
    rfl
  have h1 : mixConst b 1 0=0 := by
    rw [Agent28OddJetSlotBinding.mix1]
    rfl
  have h2 : mixConst b 2 0=ActualDonorCancellation.Ec b := by
    rw [Agent28OddJetSlotBinding.mix2_eq]
    rfl
  unfold mixRightJet
  rw [h0,h1,h2,← mul_assoc,separationJet_cancel p l m hne,one_mul]
  simp [constantJet,sub_eq_add_neg,add_comm]

/-- The actual subtraction normalization from the field proof,
now with both Gram/reference velocities and the moving root
separation. This does not assume the cubic coefficient relation:
that relation is needed to identify the pivot multiplier itself. -/
theorem moving_archive_subtraction {b : GraphBase K} {v : Input K}
    {l m : K} (op : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (g : Fin 2) :
    let p := rulingRatio b
    let BL := movingB b l (rootDot p l m)
    let BM := movingB b m (rootDot p m l)
    let iM := scalarJetInv BM.fst BM.snd
    movingShiftDet b p l m g*((mixRightJet b p l m 0*iM)*BL)*
        (rootJet p m l-rootJet p l m)=
      (constantJet (ActualDonorCancellation.Ec b)-
        rootJet p l m*constantJet (ActualDonorCancellation.Ea b))*
        movingShiftDet b p m l g := by
  dsimp only
  let p := rulingRatio b
  let BL := movingB b l (rootDot p l m)
  let BM := movingB b m (rootDot p m l)
  let iM := scalarJetInv BM.fst BM.snd
  let FL := movingShiftDet b p l m g
  let FM := movingShiftDet b p m l g
  let s := rootJet p m l-rootJet p l m
  let a := mixRightJet b p l m 0
  have hd := donorRefUnit b op.graph.physical op.donor
  have hc := ActualRulingRatio.cgDen_ne b op.graph
  have hBL : FL*BL=constantJet (physicalRho b g) :=
    moving_rho b op.graph.physical hd hc op.r hR hO p l m g op.refL op.gramL
  have hBM : FM*BM=constantJet (physicalRho b g) :=
    moving_rho b op.graph.physical hd hc op.r hR hO p m l g op.refR op.gramR
  have hB : BM.fst≠0 := by
    change jetFst (movingB b m (rootDot p m l))≠0
    rw [movingB_fst]
    exact actual_refB_unit b op.graph.physical hd hc op.r op.Qunit
      hR hO m op.refR op.gramR
  have hi : BM*iM=1 := by
    dsimp only [iM]
    cases h : BM
    exact scalarJetInv_mul _ _ hB
  have hs : s*a=constantJet (ActualDonorCancellation.Ec b)-
      rootJet p l m*constantJet (ActualDonorCancellation.Ea b) :=
    right_scalar_slot b p l m op.distinct
  change FL*((a*iM)*BL)*s=_
  calc
    _ = (FL*BL)*iM*(s*a) := by ring
    _ = (FM*BM)*iM*(s*a) := by rw [hBL,hBM]
    _ = FM*(BM*iM)*(s*a) := by ring
    _ = _ := by rw [hi,mul_one,hs,mul_comm]

end
end Brent.Paper2.Nonlinear.Receiving.Agent80CommonJet
