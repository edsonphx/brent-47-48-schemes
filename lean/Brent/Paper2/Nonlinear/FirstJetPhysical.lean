import Brent.Paper2.Nonlinear.FirstJetTraceNormalization
import Brent.Paper2.Nonlinear.FirstJetTraceFactors
import Brent.Paper2.Nonlinear.FirstJetCertificate0
import Brent.Paper2.Nonlinear.FirstJetCertificate1
import Brent.Paper2.Nonlinear.FirstJetCertificate2
import Brent.Paper2.Nonlinear.FirstJetCertificate3
import Brent.Paper2.Nonlinear.ActualRulingRatio

/-! Bind the four checked coefficient sums to the original physical
odd-diagonal first jet. This is the scalar identity checked in
odd-jet/jet_fast.cpp, after undoing the common archived column gauge.
The trace selector and the correction are the actual source
expressions, not independently supplied polynomial inputs. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetPhysical

open PhysicalSource SourceAlternating SourceAffineBinding
open DonorDivisionWords DonorDivisionPolynomial
open DonorDivisionActualCoefficients DonorDivisionBoundary
open GraphReflection FirstJetResolvent FirstJetSlots FirstJetCoefficient
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rowCol (p : Base K) (i : Fin 4) : K :=
  DonorPolynomial.rowScale p i*DonorPolynomial.colScale p i

def commonFactor (p : Base K) (i : Fin 4) : K :=
  rowCol p i/donDen p*(4*p.s*p.r*(p.z+1))

def wFactor (p : Base K) : K :=
  cgDen p/(48*(p.z+1)*scale0 p*ratioD p)

def deltaM (p : Base K) (h i : Fin 4) : K :=
  donor p h i i-donor (flip p) h i i

/-- The lower physical Wstar has the additional minus sign because
the archived square root changes sign under donor reversal. -/
def deltaW (p : Base K) (t : K) (h i : Fin 4) : K :=
  Wstar p t h i i+Wstar (flip p) t h i i

theorem physical_M (p : Base K) (u : UnitOpen p) (h i : Fin 4) :
    deltaM p h i=commonFactor p i*m p h i := by
  have a:=DonorPolynomial.reduced_binding p u h i i
  have b:=DonorPolynomial.reduced_binding (flip p) u.flip h i i
  rw [DonorPolynomial.rowScale_flip,DonorPolynomial.colScale_flip,
    DonorPolynomial.denominator_flip] at b
  have hd := DonorPolynomial.denominator_ne p u
  unfold deltaM commonFactor rowCol donDen
  rw [mul_assoc,← Msum_factor]
  unfold Msum
  field_simp [hd]
  linear_combination -a-b

theorem scale_flip (p : Base K) : scale (flip p)= -scale p := by
  simp [scale,flip]
  ring

theorem scale0_nonzero (p : Base K) (u : UnitOpen p) : scale0 p≠0 := by
  simp [scale0,u.A,u.T,u.z,u.z2,u.w,u.wz,u.G]

theorem Wclear_binding (p : Base K) (t : K)
    (ht : ratioD p*t=ratioN p) (h : Fin 4) :
    ratioD p • Wnumer p t h=Wclear p h := by
  unfold Wnumer Wdirection Wclear
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_smul]
  rw [show ratioD p*(t*p.A*p.w)=ratioN p*p.A*p.w by
    rw [← ht]; ring]

theorem Wstar_entry (p : Base K) (t : K) (h i : Fin 4) :
    Wstar p t h i i=
      (cgDen p/(donDen p*scale p))*rowCol p i*Wnumer p t h i i := by
  simp [Wstar,don,col,rowCol,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem physical_W (p : Base K) (u : UnitOpen p) (t : K)
    (ht : ratioD p*t=ratioN p) (hr : p.r≠0) (htd : ratioD p≠0)
    (h i : Fin 4) :
    deltaW p t h i=commonFactor p i*wFactor p*Wtotal p h i := by
  have hd:=donDen_ne p u
  have hs:=scale_ne p u hr
  have hsc:=scale0_nonzero p u
  have a:=congrFun (congrFun (Wclear_binding p t ht h) i) i
  have b:=congrFun (congrFun
    (Wclear_binding (flip p) t (by simpa only [ratioD_flip,ratioN_flip] using ht) h) i) i
  simp only [Matrix.smul_apply,smul_eq_mul,ratioD_flip] at a b
  have hz:=Wsum_slots p h i
  change 12*(Wclear p h i i+Wclear (flip p) h i i)=
    p.s*p.r^2*Wtotal p h i at hz
  unfold deltaW
  rw [Wstar_entry,Wstar_entry,donDen_flip,scale_flip]
  simp only [neg_mul_neg]
  have hf : rowCol (flip p) i=rowCol p i := rfl
  have hc : cgDen (flip p)=cgDen p := rfl
  rw [hf,hc]
  have hw : Wnumer p t h i i+Wnumer (flip p) t h i i=
      p.s*p.r^2*Wtotal p h i/(12*ratioD p) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) htd)).mpr
    linear_combination 12*a+12*b+hz
  calc
    _ = (cgDen p/(donDen p*scale p))*rowCol p i*
        (Wnumer p t h i i+Wnumer (flip p) t h i i) := by ring
    _ = _ := by
      rw [hw]
      unfold commonFactor wFactor
      rw [scale_factor]
      field_simp [hd,hr,hsc,htd,u.z1]
      ring

theorem entry_ratio (p : Base K) (u : UnitOpen p) (h i : Fin 4)
    (he : graphEntry p 1 i≠0) :
    E p h i/E p 1 i=graphEntry p h i/graphEntry p 1 i := by
  have a:=graphEntry_physical p u h i
  have b:=graphEntry_physical p u 1 i
  have hd:=donDen_ne p u
  have hr:=DonorPolynomial.rowScale_ne p u i
  have hc:=DonorPolynomial.colScale_ne p u i
  have hs:=srUnit_ne p u
  have he' : E p 1 i≠0 := by
    intro hzero
    rw [hzero,mul_zero] at b
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hc) hs) he) b.symm
  apply (div_eq_div_iff he' he).mpr
  apply mul_left_cancel₀ hd
  linear_combination graphEntry p 1 i*a-graphEntry p h i*b

theorem E1_nonzero (p : Base K) (u : UnitOpen p) (i : Fin 4)
    (he : graphEntry p 1 i≠0) : E p 1 i≠0 := by
  have a:=graphEntry_physical p u 1 i
  intro hz
  rw [hz,mul_zero] at a
  exact (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (DonorPolynomial.rowScale_ne p u i)
      (DonorPolynomial.colScale_ne p u i)) (srUnit_ne p u)) he) a.symm

theorem graphEntry1_nonzero (p : Base K) (i : Fin 4)
    (ht : traceCommon p≠0) : graphEntry p 1 i≠0 := by
  intro hz
  have h:=trace_weight_binding p i
  rw [hz,mul_zero] at h
  exact ht h.symm

theorem common_over_E (p : Base K) (u : UnitOpen p) (i : Fin 4)
    (hc : traceCommon p≠0) :
    commonFactor p i/E p 1 i=
      (4*p.s*p.r*(p.z+1)/(srUnit p*traceCommon p))*traceWeight p i := by
  have he:=graphEntry1_nonzero p i hc
  have he' := E1_nonzero p u i he
  have h:=graphEntry_physical p u 1 i
  have hw:=trace_weight_binding p i
  have hd:=donDen_ne p u
  have hr:=DonorPolynomial.rowScale_ne p u i
  have hh:=DonorPolynomial.colScale_ne p u i
  have hs:=srUnit_ne p u
  have hb : E p 1 i=
      DonorPolynomial.rowScale p i*DonorPolynomial.colScale p i*
        srUnit p*graphEntry p 1 i/donDen p :=
    (eq_div_iff hd).mpr (by simpa only [mul_comm (E p 1 i)] using h)
  have ht : traceWeight p i≠0 := by
    intro hz
    rw [hz,zero_mul] at hw
    exact hc hw.symm
  unfold commonFactor rowCol
  rw [hb,← hw]
  field_simp [hd,hr,hh,hs,he,ht]
  ring

/-- The actual trace functional in C195. E1 is the graph diagonal
reference, identical in the two parity blocks. -/
def physicalTraceM (b : GraphBase K) : K :=
  ∑ i : Fin 4,((gauge b).V 1 0*deltaM b.physical 0 i+
    (gauge b).V 1 1*deltaM b.physical 1 i)/E b.physical 1 i

def physicalTraceW (b : GraphBase K) (t : K) : K :=
  ∑ i : Fin 4,((gauge b).V 1 0*deltaW b.physical t 0 i+
    (gauge b).V 1 1*deltaW b.physical t 1 i)/E b.physical 1 i

def physicalTraceB (b : GraphBase K) : K :=
  ∑ i : Fin 4,((gauge b).V 1 1*deltaM b.physical 1 i)/E b.physical 1 i

def traceFactor (p : Base K) : K :=
  4*p.s*p.r*(p.z+1)/(srUnit p*traceCommon p*F p)

def TWtotal (p : Base K) : K :=
  ∑ j : Fin 4,slot p j*traceW p j

theorem TWtotal_reorder (p : Base K) :
    TWtotal p=∑ i : Fin 4,traceWeight p i*
      (VN p 1 0*Wtotal p 0 i+VN p 1 1*Wtotal p 1 i) := by
  simp [TWtotal,traceW,Wtotal,Fin.sum_univ_succ] <;> ring

theorem traceM_binding (b : GraphBase K) (u : GraphOpen b)
    (hc : traceCommon b.physical≠0) :
    physicalTraceM b=traceFactor b.physical*traceM b.physical := by
  let p:=b.physical
  rw [physicalTraceM,gaugeV_binding b u]
  unfold traceM
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physical_M p u.physical,physical_M p u.physical]
  have he:=E1_nonzero p u.physical i (graphEntry1_nonzero p i hc)
  simp only [Matrix.smul_apply,smul_eq_mul]
  calc
    _ = ((F p)⁻¹)*(commonFactor p i/E p 1 i)*
      (VN p 1 0*m p 0 i+VN p 1 1*m p 1 i) := by
        ring
    _ = _ := by
      rw [common_over_E p u.physical i hc]
      unfold traceFactor
      ring

theorem traceB_binding (b : GraphBase K) (u : GraphOpen b)
    (hc : traceCommon b.physical≠0) :
    physicalTraceB b=traceFactor b.physical*traceB b.physical := by
  let p:=b.physical
  rw [physicalTraceB,gaugeV_binding b u]
  unfold traceB
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physical_M p u.physical]
  simp only [Matrix.smul_apply,smul_eq_mul]
  calc
    _ = (F p)⁻¹*(commonFactor p i/E p 1 i)*(VN p 1 1*m p 1 i) := by ring
    _ = _ := by rw [common_over_E p u.physical i hc]; unfold traceFactor; ring

theorem traceW_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hr : b.physical.r≠0) (htd : ratioD b.physical≠0)
    (hc : traceCommon b.physical≠0) :
    physicalTraceW b t=traceFactor b.physical*wFactor b.physical*TWtotal b.physical := by
  let p:=b.physical
  rw [physicalTraceW,gaugeV_binding b u,TWtotal_reorder,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [physical_W p u.physical t ht hr htd,
    physical_W p u.physical t ht hr htd]
  simp only [Matrix.smul_apply,smul_eq_mul]
  calc
    _ = (F p)⁻¹*(commonFactor p i/E p 1 i)*wFactor p*
      (VN p 1 0*Wtotal p 0 i+VN p 1 1*Wtotal p 1 i) := by ring
    _ = _ := by rw [common_over_E p u.physical i hc]; unfold traceFactor; ring

def ell (b : GraphBase K) (t : K) : K :=
  (physicalTraceW b t+
    EtaDivisionData.etaDen b.physical/b.A*physicalTraceB b)/physicalTraceM b

theorem ellDen_nonzero (p : Base K) (u : UnitOpen p)
    (htd : ratioD p≠0) (hm : traceM p≠0) : ellDen p≠0 := by
  simp [ellDen,u.A,u.z1,scale0_nonzero p u,htd,hm]

theorem traceFactor_nonzero {b : GraphBase K} (p : Base K) (u : GraphOpen b)
    (hp : p=b.physical) (hs : p.s≠0) (hr : p.r≠0)
    (hc : traceCommon p≠0) : traceFactor p≠0 := by
  subst p
  simp [traceFactor,hs,hr,u.physical.z1,srUnit_ne _ u.physical,hc,u.refl]

theorem Ltotal_binding (p : Base K) :
    Ltotal p=p.A*cgDen p*TWtotal p+
      48*(p.z+1)*scale0 p*ratioD p*EtaDivisionData.etaDen p*traceB p := by
  rw [D_slots]
  simp [Ltotal,ellNum,TWtotal,Fin.sum_univ_succ]
  ring

theorem ell_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0) :
    ell b t=Ltotal b.physical/ellDen b.physical := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero b u
  let p:=b.physical
  have hf:=traceFactor_nonzero p u rfl hs hr hc
  have hsc:=scale0_nonzero p u.physical
  rw [ell,traceM_binding b u hc,traceB_binding b u hc,
    traceW_binding b u t ht hr htd hc,Ltotal_binding]
  unfold wFactor ellDen
  change _=_
  field_simp [hf,hsc,htd,hm,u.physical.A,u.physical.z1]
  ring

/-- The physical trace selector has the reduced eta normalization. -/
theorem ell_normalized (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0) :
    ell b t=F b.physical*FirstJetTraceEta.etaLinearForm b.physical/
      (2*b.A^2*(b.z+1)*(lvN b.physical+F b.physical*(b.z+1))) := by
  rw [ell_binding b u t ht hs hr htd hc]
  exact FirstJetTraceNormalization.coefficient_quotient b u

/-- The original odd scalar at the graph diagonal a=0, b=1/A. -/
def q0 (b : GraphBase K) : K := -(gauge b).lv⁻¹

theorem q0_binding (b : GraphBase K) (u : GraphOpen b) :
    q0 b= -(F b.physical*(b.z+1)/lvN b.physical) := by
  rw [q0,gauge_lv b u]
  simp [inv_div]

/-- This is C195's Y = D V_o J eta/(A q0). The matrix eta is
exactly EtaArchive.correction through eta_binding. -/
def Y (b : GraphBase K) : M2 (K:=K) :=
  (EtaDivisionData.etaDen b.physical/(b.A*q0 b)) •
    ((gauge b).Vo*(gauge b).J*etaMatrix b)

theorem Y_binding (b : GraphBase K) (u : GraphOpen b)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    Y b=(-(1/(b.A^2*(b.z+1)^2*lvN b.physical))) •
      (adj (NN b.physical)*Jgraph b.physical*etaNumer b.physical) := by
  rw [Y,gaugeVo_binding b u,eta_binding b u he,q0_binding b u]
  have hJ : (gauge b).J=Jgraph b.physical := rfl
  rw [hJ]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  unfold eScale
  field_simp [he,u.physical.A,u.physical.z1,u.refl,u.oddScalar]
  ring

def kPhysical (b : GraphBase K) (i : Fin 4) (h : Fin 2) : K :=
  E b.physical 3 i/E b.physical 1 i*(gauge b).Vo 0 h-
    E b.physical 2 i/E b.physical 1 i*(gauge b).Vo 1 h

def yPhysical (b : GraphBase K) (t : K) (i : Fin 4) (h : Fin 2) : K :=
  E b.physical 3 i/E b.physical 1 i*Y b 0 h-
    E b.physical 2 i/E b.physical 1 i*Y b 1 h-
    ell b t/q0 b*kPhysical b i h

theorem k_binding (b : GraphBase K) (u : GraphOpen b) (i : Fin 4)
    (h : Fin 2) (he : graphEntry b.physical 1 i≠0) :
    kPhysical b i h=kWeight b.physical i h/(graphEntry b.physical 1 i*lvN b.physical) := by
  unfold kPhysical
  rw [entry_ratio _ u.physical _ _ he,entry_ratio _ u.physical _ _ he,
    gaugeVo_binding b u]
  simp [kWeight,Matrix.smul_apply,smul_eq_mul]
  field_simp [he,u.oddScalar]
  ring

theorem Ytotal_binding (p : Base K) (i : Fin 4) (h : Fin 2) :
    Ytotal p i h=6*(
      graphEntry p 3 i*(adj (NN p)*Jgraph p*etaNumer p) 0 h-
      graphEntry p 2 i*(adj (NN p)*Jgraph p*etaNumer p) 1 h) := by
  have hE:=eta_slots p
  have he : ∑ j : Fin 4,slot p j •
      (adj (NN p)*Jgraph p*etaSlot p j)=
      (6 : K) • (adj (NN p)*Jgraph p*etaNumer p) := by
    calc
      _ = (adj (NN p)*Jgraph p)*(∑ j : Fin 4,slot p j • etaSlot p j) := by
        simp [Matrix.mul_sum,Matrix.mul_smul]
      _ = _ := by rw [← hE,Matrix.mul_smul]
  have a:=congrFun (congrFun he 0) h
  have d:=congrFun (congrFun he 1) h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at a d
  simp [Ytotal,etaWeight,Fin.sum_univ_succ] at a d ⊢
  linear_combination graphEntry p 3 i*a-graphEntry p 2 i*d

theorem y_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (i : Fin 4) (h : Fin 2) (he : graphEntry b.physical 1 i≠0)
    (hd : EtaDivisionData.etaDen b.physical≠0) :
    yPhysical b t i h=
      (ell b t*lvN b.physical/(F b.physical*(b.z+1))*kWeight b.physical i h-
        Ytotal b.physical i h/(6*b.A^2*(b.z+1)^2))/
        (graphEntry b.physical 1 i*lvN b.physical) := by
  unfold yPhysical
  rw [entry_ratio _ u.physical _ _ he,entry_ratio _ u.physical _ _ he,
    Y_binding b u hd,q0_binding b u,k_binding b u i h he,Ytotal_binding]
  simp only [Matrix.smul_apply,smul_eq_mul]
  field_simp [he,u.physical.A,u.physical.z1,u.refl,u.oddScalar]
  ring

def physicalResidual (b : GraphBase K) (t : K) (i : Fin 4) : K :=
  ∑ h : Fin 2,kPhysical b i h*deltaW b.physical t (oddIndex h) i+
    yPhysical b t i h*deltaM b.physical (oddIndex h) i

theorem total_zero (p : Base K) (i : Fin 4) : total p i=0 := by
  fin_cases i
  · exact total_0 p
  · exact total_1 p
  · exact total_2 p
  · exact total_3 p

/-- All four original first-jet identities on the actual graph open.
Only the displayed scalar denominator units and the ruling ratio
equation occur. There is no receiving commutation assumption. -/
theorem physical_first_jet (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (hd : EtaDivisionData.etaDen b.physical≠0)
    (i : Fin 4) :
    physicalResidual b t i=0 := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero b u
  let p:=b.physical
  have he:=graphEntry1_nonzero p i hc
  have hsc:=scale0_nonzero p u.physical
  have hF:=u.refl
  have hL:=u.oddScalar
  have hA:=u.physical.A
  have hz:=u.physical.z1
  have hE:=ellDen_nonzero p u.physical htd hm
  have heq:=total_zero p i
  have hell:=ell_binding b u t ht hs hr htd hc
  let B : K := ∑ h : Fin 2,
    kWeight p i h*wFactor p*Wtotal p (oddIndex h) i+
    (Ltotal p/ellDen p*lvN p/(F p*(p.z+1))*kWeight p i h-
      Ytotal p i h/(6*p.A^2*(p.z+1)^2))*m p (oddIndex h) i
  let C : K := 48*p.A^2*(p.z+1)^2*F p*scale0 p*ratioD p*traceM p
  have hC : C≠0 := by
    dsimp [C]
    simp [hA,hz,hF,hsc,htd,hm]
  have hcB : C*B=total p i := by
    dsimp only [C,B]
    unfold total sumM wFactor ellDen
    simp only [Fin.sum_univ_two]
    field_simp [hsc,htd,hm,hF,hA,hz]
    ring
  have hB : B=0 := (mul_eq_zero.mp (hcB.trans heq)).resolve_left hC
  calc
    physicalResidual b t i=commonFactor p i/(graphEntry p 1 i*lvN p)*B := by
      unfold physicalResidual
      simp_rw [k_binding b u i _ he,y_binding b u t i _ he hd,
        physical_W p u.physical t ht hr htd,physical_M p u.physical]
      rw [hell]
      dsimp only [B]
      simp only [Fin.sum_univ_two]
      field_simp [he,hL]
      ring
    _ = 0 := by rw [hB,mul_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetPhysical
