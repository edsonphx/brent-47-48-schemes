import Brent.Paper2.Nonlinear.FinalInterior
import Brent.Paper2.Nonlinear.OddJetCoefficients

/-! The physical seven-coefficient remainder in each parity block,
in the exact column order shared with the first-jet certificate.
The reduction in both charts uses the same c²d pivot. Off-block
coefficients are proved zero from the actual physical parity. -/
namespace Brent.Paper2.Nonlinear.Receiving.FinalRemainder
open scoped BigOperators
open PhysicalSource CubicBalance ActualNumerators ActualCrossReduction
open ActualCrossQuotient PhysicalParityTransport
open PhysicalReference (refR refJ0 refJ1)
open OddJetCoefficients (physIndex column)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def inverseSlots (b : GraphBase K) (l m : K) (ch : Fin 2) : Fin 3 → M8 (K:=K) :=
  if ch=0 then inverseAffine b l false else inverseAffine b m true

def unreduced (b : GraphBase K) (v : Input K) (l m : K) (ch : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  commCoeff (oddAffine (EtaArchive.actualSource b) v l m 0)
    (inverseSlots b l m ch) (oddAffine (EtaArchive.actualSource b) v l m 1) i j

def reduced (b : GraphBase K) (v : Input K) (l m : K) (ch : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  CubicReduction.reduce (unreduced b v l m ch i j) (ActualCubic.chartCoeff b l m)

def coefficient (b : GraphBase K) (v : Input K) (l m : K) (ch : Fin 2)
    (k : Fin 7) : M8 (K:=K) :=
  fun i j => CubicReduction.vector (reduced b v l m ch i j) ch.val k

theorem left_pure {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (i j : Fin 8) : (reduced b v l m 0 i j).ddd=0 := by
  have hq := (cubic_coeffs o).2.1
  have hn := RightChartNumeratorTransport.leftOdd_ddd (EtaArchive.actualSource b) v l m i j
  change (unreduced b v l m 0 i j).ddd=0 at hn
  simp [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,hn,hq]

theorem right_pure {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (i j : Fin 8) : (reduced b v l m 1 i j).ccc=0 := by
  have hq := (cubic_coeffs o).1
  have hn := RightChartNumeratorTransport.rightOdd_ccc (EtaArchive.actualSource b) v l m i j
  change (unreduced b v l m 1 i j).ccc=0 at hn
  simp [reduced,CubicReduction.reduce,CubicReduction.subtractMultiple,hn,hq]

theorem odd_slots {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) (k : Fin 3) :
    odd (oddAffine (EtaArchive.actualSource b) v l m h k) := by
  let s := EtaArchive.actualSource b
  have hd := donorRefUnit b o.graph.physical o.donor
  have hS := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  fin_cases k
  · exact receiver_odd b.physical (oddIndex h) (by fin_cases h <;> decide)
  · exact oddCoefficient_odd s v _ h hd hS
  · exact oddCoefficient_odd s v _ h hd hS

theorem even_slots {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (ch : Fin 2) (k : Fin 3) :
    even (inverseSlots b l m ch k) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hz : even (0 : M8 (K:=K)) := by intro i j hij; rfl
  have h0 : even (refJ0 b l) := even_inv (SourceAffineBinding.reference_even b l) o.refL
  have h1 : even (refJ1 b l) := refJ1_even b o.graph.physical l hd o.refL o.gramL
  have h2 : even (refJ0 b m) := even_inv (SourceAffineBinding.reference_even b m) o.refR
  have h3 : even (refJ1 b m) := refJ1_even b o.graph.physical m hd o.refR o.gramR
  fin_cases ch <;> fin_cases k <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact hz

theorem triple_off (A B C : Fin 3 → M8 (K:=K))
    (hA : ∀ k, odd (A k)) (hB : ∀ k, even (B k)) (hC : ∀ k, odd (C k))
    (i j : Fin 8) (hij : i.val/4≠j.val/4) :
    tripleCoeff A B C i j=⟨0,0,0,0,0,0,0,0,0⟩ := by
  have hz (a b c : Fin 3) : (A a*B b*C c) i j=0 :=
    (odd_odd (odd_even (hA a) (hB b)) (hC c)) i j hij
  simp [tripleCoeff,hz]

theorem coefficient_even {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (ch : Fin 2) (k : Fin 7) :
    even (coefficient b v l m ch k) := by
  intro i j hij
  let A := oddAffine (EtaArchive.actualSource b) v l m 0
  let C := oddAffine (EtaArchive.actualSource b) v l m 1
  let B := inverseSlots b l m ch
  have h1 := triple_off A B C (odd_slots o 0) (even_slots o ch) (odd_slots o 1) i j hij
  have h2 := triple_off C B A (odd_slots o 1) (even_slots o ch) (odd_slots o 0) i j hij
  have hz : unreduced b v l m ch i j=⟨0,0,0,0,0,0,0,0,0⟩ := by
    change ActualCubic.difference (tripleCoeff A B C i j) (tripleCoeff C B A i j)=_
    rw [h1,h2]
    simp [ActualCubic.difference]
  unfold coefficient reduced
  rw [hz]
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.reduce,
    CubicReduction.subtractMultiple]

def packed (b : GraphBase K) (v : Input K) (l m : K) : Fin 448 → K :=
  fun t => coefficient b v l m (Fin.ofNat 2 (t.val/112)) (Fin.ofNat 7 (t.val/16))
    (physIndex (Fin.ofNat 2 (t.val/224)) (Fin.ofNat 4 (t.val/4)))
    (physIndex (Fin.ofNat 2 (t.val/224)) (Fin.ofNat 4 t.val))

theorem packed_column (b : GraphBase K) (v : Input K) (l m : K)
    (g ch : Fin 2) (k : Fin 7) (i j : Fin 4) :
    packed b v l m (column g ch k i j)=
      coefficient b v l m ch k (physIndex g i) (physIndex g j) := by
  have hg := g.isLt
  have hc := ch.isLt
  have hk := k.isLt
  have hi := i.isLt
  have hj := j.isLt
  have h0 : Fin.ofNat 2 ((column g ch k i j).val/224)=g := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/224)%2=g.val
    omega
  have h1 : Fin.ofNat 2 ((column g ch k i j).val/112)=ch := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/112)%2=ch.val
    omega
  have h2 : Fin.ofNat 7 ((column g ch k i j).val/16)=k := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/16)%7=k.val
    omega
  have h3 : Fin.ofNat 4 ((column g ch k i j).val/4)=i := by
    apply Fin.ext
    change ((224*g.val+112*ch.val+16*k.val+4*i.val+j.val)/4)%4=i.val
    omega
  have h4 : Fin.ofNat 4 (column g ch k i j).val=j := by
    apply Fin.ext
    change (224*g.val+112*ch.val+16*k.val+4*i.val+j.val)%4=j.val
    omega
  simp only [packed,h0,h1,h2,h3,h4]

/-- No diagonal grade is lost in passing from the 448 unknowns
back to the full eight-dimensional coefficient matrices. -/
theorem packed_zero {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : packed b v l m=0)
    (ch : Fin 2) (k : Fin 7) : coefficient b v l m ch k=0 := by
  ext i j
  by_cases he : i.val/4=j.val/4
  · let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    let a : Fin 4 := Fin.ofNat 4 i.val
    let d : Fin 4 := Fin.ofNat 4 j.val
    have hi := i.isLt
    have hj := j.isLt
    have hia : physIndex g a=i := by
      apply Fin.ext
      change 4*((i.val/4)%2)+i.val%4=i.val
      omega
    have hjd : physIndex g d=j := by
      apply Fin.ext
      change 4*((i.val/4)%2)+j.val%4=j.val
      omega
    have hh := congrFun h (column g ch k a d)
    rw [packed_column,hia,hjd] at hh
    exact hh
  · exact coefficient_even o ch k i j he

section Lift
variable {A : Type*} [CommRing A]

def liftSeven (f : K →+* A) (b : GraphBase K) (v : Input K) (l m : K)
    (ch : Fin 2) (c d : A) : ActualCrossQuotient.Mat8 A :=
  ∑ k : Fin 7, OddJetCoefficient.mon c d ch.val k •
    (coefficient b v l m ch k).map f

theorem mapped_basis (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (ch : Fin 2) (i j : Fin 8) (c d : A) :
    CubicReduction.eval (CubicReduction.mapCoeff f (reduced b v l m ch i j)) c d=
      ∑ k : Fin 7, OddJetCoefficient.mon c d ch.val k*f (coefficient b v l m ch k i j) := by
  have hp : (reduced b v l m ch i j).ccd=0 :=
    CubicReduction.leading_zero _ _ hq
  fin_cases ch
  · have ho := left_pure o i j
    simp [CubicReduction.eval,CubicReduction.mapCoeff,CubicReduction.vector,
      coefficient,OddJetCoefficient.mon,Fin.sum_univ_succ,hp,ho] <;> ring
  · have ho := right_pure o i j
    simp [CubicReduction.eval,CubicReduction.mapCoeff,CubicReduction.vector,
      coefficient,OddJetCoefficient.mon,Fin.sum_univ_succ,hp,ho] <;> ring

/-- Exact odd remainder evaluation in any coefficient ring where the
mapped receiving cubic vanishes. No division is performed there. -/
theorem physical_lift (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (ch : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (ActualCubic.chartCoeff b l m)) c d=0) :
    CommutatorIdentities.odd
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d)
      (liftAffine f (inverseSlots b l m ch) c d)=liftSeven f b v l m ch c d := by
  let U := oddAffine (EtaArchive.actualSource b) v l m 0
  let V := oddAffine (EtaArchive.actualSource b) v l m 1
  let J := inverseSlots b l m ch
  have h0 : U 0*J 0*V 0=V 0*J 0*U 0 := by
    fin_cases ch
    · exact SourceReceiverBaseline.constant_odd b o.graph.physical o.donor hR hO l o.refL 2 3
    · exact SourceReceiverBaseline.constant_odd b o.graph.physical o.donor hR hO m o.refR 2 3
  ext i j
  change CommutatorIdentities.cross (liftAffine f U c d)
    (liftAffine f J c d) (liftAffine f V c d) i j=_
  rw [lift_comm _ _ _ _ c d h0 i j]
  change CubicReduction.eval (CubicReduction.mapCoeff f (unreduced b v l m ch i j)) c d=_
  rw [mapped_reduce f _ _ c d hz]
  change CubicReduction.eval (CubicReduction.mapCoeff f (reduced b v l m ch i j)) c d=_
  rw [mapped_basis f o hq ch i j c d]
  simp [liftSeven,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem physical_zero_of_packed (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hq : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h : packed b v l m=0) (ch : Fin 2) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (ActualCubic.chartCoeff b l m)) c d=0) :
    CommutatorIdentities.odd
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 0) c d)
      (liftAffine f (oddAffine (EtaArchive.actualSource b) v l m 1) c d)
      (liftAffine f (inverseSlots b l m ch) c d)=0 := by
  rw [physical_lift f o hq hR hO ch c d hz]
  simp [liftSeven,packed_zero o h]

end Lift
end Brent.Paper2.Nonlinear.Receiving.FinalRemainder
