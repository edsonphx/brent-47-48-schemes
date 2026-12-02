import Brent.Paper2.Nonlinear.Agent76FinalClosureLeftFour
import Brent.Paper2.Nonlinear.Agent64OddPivotClosure
import Brent.Paper2.Nonlinear.ActualOddInfinity

/-! Agent 51. Remove the donor-only part of the actual mixed cubic
pivot before attacking the mixed quadratic scalar. Unlike the
infinity theorem, this cancellation holds at EVERY linear mixing
direction: the receiving scalar need not vanish. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent87LeftScalar3
open PhysicalSource ActualNumerators ActualOddInfinity ActualCrossReduction
open PhysicalReference (refJ0 refJ1 refB)
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def donorPart (s : Source F) (v : Input F) (p : Fin 4 → F)
    (h : Fin 2) : M8 :=
  L s v*(if h=0 then p 1 • D s.base.physical 2+p 2 • D s.base.physical 3
    else p 3 • D s.base.physical 2-p 1 • D s.base.physical 3)

def receiverPart (s : Source F) (h : Fin 2) : M8 :=
  R s.base.physical (oddIndex h)

def bracket (J A B : M8 (K:=F)) : M8 :=
  A*J*B-B*J*A

def polar (J : M8 (K:=F)) (A B : Fin 2 → M8 (K:=F)) : M8 :=
  bracket J (A 0) (B 1)+bracket J (B 0) (A 1)

theorem odd_split (s : Source F) (v : Input F) (p : Fin 4 → F) (h : Fin 2) :
    oddCoefficient s v p h=p 0 • receiverPart s h+donorPart s v p h := rfl

theorem donorPart_normalized (s : Source F) (v : Input F)
    (p : Fin 4 → F) (h : Fin 2) (hd : (D s.base.physical 1).det≠0) :
    donorPart s v p h=(L s v*donorMix s p h)*D s.base.physical 1 := by
  rw [mul_assoc, donorMix_binding s p h hd]
  rfl

theorem donorPart_combined (s : Source F) (v : Input F) (l m c d : F)
    (h : Fin 2) :
    donorPart s v (combined s l m c d) h =
      c • donorPart s v (mixLeft s l m) h+
      d • donorPart s v (mixRight s l m) h := by
  fin_cases h <;>
    simp only [donorPart,combined,Fin.isValue,show (1 : Fin 2)≠0 by decide,
      if_true,if_false,add_smul,smul_add,smul_sub,smul_smul,
      Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul] <;> module

/-- The unrestricted donor-only commutator through J1 vanishes.
This is stronger than the homogeneous infinity specialization. -/
theorem donor_bracket_zero {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) (c d : F) :
    bracket (refJ1 b l)
      (donorPart (EtaArchive.actualSource b) v
        (combined (EtaArchive.actualSource b) l m c d) 0)
      (donorPart (EtaArchive.actualSource b) v
        (combined (EtaArchive.actualSource b) l m c d) 1)=0 := by
  let s := EtaArchive.actualSource b
  let P := combined s l m c d
  let B := leadingNorm s v l m c d
  let E := inv (resolventNorm b l)
  let M := D b.physical 1
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hS := S_factor s v l m o.sum o.prod
  have hSu := S_unit s v l m hS o.shiftL o.shiftR
  have hB := normalized_commutes s v o.graph.physical o.donor hSu l m c d
  have hE (i : Fin 2) : Commute (B i) E :=
    DonorCompatibility.commute_inverse _ _
      (resolventNorm_unit b l o.Qunit o.shiftL)
      (resolventNorm_commutes b l _ o.shiftL (hB.2 i))
  have hj : M*refJ1 b l=refB b l • E :=
    leading_inverse b o.graph.physical l hd
      (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL o.Qunit o.shiftL
  have hprod (i j : Fin 2) :
      donorPart s v P i*refJ1 b l*donorPart s v P j=
        refB b l • (B i*E*B j*M) := by
    rw [donorPart_normalized s v P i hd,donorPart_normalized s v P j hd]
    change (B i*M)*refJ1 b l*(B j*M)=_
    rw [mul_assoc (B i) M,hj,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    noncomm_ring
  change bracket (refJ1 b l) (donorPart s v P 0) (donorPart s v P 1)=0
  unfold bracket
  rw [hprod 0 1,hprod 1 0,
    CommutatorIdentities.donor_infinity _ _ _ _ hB.1 (hE 0) (hE 1),sub_self]

/-- Polarization at (1,0), (0,1), (1,1) is an exact field identity,
not an interpolation of source-variable samples. -/
theorem donor_mixed_zero {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) :
    polar (refJ1 b l)
      (donorPart (EtaArchive.actualSource b) v
        (mixLeft (EtaArchive.actualSource b) l m))
      (donorPart (EtaArchive.actualSource b) v
        (mixRight (EtaArchive.actualSource b) l m))=0 := by
  let s := EtaArchive.actualSource b
  let A := donorPart s v (mixLeft s l m)
  let B := donorPart s v (mixRight s l m)
  let J := refJ1 b l
  have ha : bracket J (A 0) (A 1)=0 := by
    simpa only [donorPart_combined,one_smul,zero_smul,add_zero,s,A,J]
      using donor_bracket_zero o 1 0
  have hb : bracket J (B 0) (B 1)=0 := by
    simpa only [donorPart_combined,one_smul,zero_smul,zero_add,s,B,J]
      using donor_bracket_zero o 0 1
  have hab : bracket J (A 0+B 0) (A 1+B 1)=0 := by
    simpa only [donorPart_combined,one_smul,s,A,B,J]
      using donor_bracket_zero o 1 1
  change polar J A B=0
  calc
    _ = bracket J (A 0+B 0) (A 1+B 1) -
        bracket J (A 0) (A 1) - bracket J (B 0) (B 1) := by
          unfold polar bracket
          noncomm_ring
    _ = 0 := by rw [hab,ha,hb,sub_zero,sub_zero]

/-- The mixed cubic coefficient c²d uses the left inverse slot J1
and both first-degree odd slots. The pure donor part is zero. -/
theorem pivot_without_donor_pair {b : GraphBase F} {v : Input F} {l m : F}
    (o : OpenChart b v l m) :
    let s := EtaArchive.actualSource b
    let J := refJ1 b l
    let a := mixLeft s l m 0
    let d := mixRight s l m 0
    let Rv := receiverPart s
    let U := donorPart s v (mixLeft s l m)
    let V := donorPart s v (mixRight s l m)
    Agent44OddClosure.rawPivot b v l m 0 =
      (a*d) • polar J Rv Rv + a • polar J Rv V + d • polar J U Rv := by
  dsimp only
  let s := EtaArchive.actualSource b
  let J := refJ1 b l
  let a := mixLeft s l m 0
  let d := mixRight s l m 0
  let Rv := receiverPart s
  let U := donorPart s v (mixLeft s l m)
  let V := donorPart s v (mixRight s l m)
  have hp : Agent44OddClosure.rawPivot b v l m 0 =
      polar J (oddCoefficient s v (mixLeft s l m))
        (oddCoefficient s v (mixRight s l m)) := by
    ext i j
    simp [Agent44OddClosure.rawPivot, Agent29FinalRemainder.unreduced,
      Agent29FinalRemainder.inverseSlots,commCoeff,tripleCoeff,
      ActualCubic.difference,oddAffine,inverseAffine,polar,bracket,
      J,s,Matrix.add_apply,Matrix.sub_apply] <;> ring
  have hU : oddCoefficient s v (mixLeft s l m)=fun h => a • Rv h+U h :=
    funext (fun h => odd_split s v (mixLeft s l m) h)
  have hV : oddCoefficient s v (mixRight s l m)=fun h => d • Rv h+V h :=
    funext (fun h => odd_split s v (mixRight s l m) h)
  have hz : polar J U V=0 := donor_mixed_zero o
  rw [hp,hU,hV]
  change polar J (fun h => a • Rv h+U h) (fun h => d • Rv h+V h)=
    (a*d) • polar J Rv Rv+a • polar J Rv V+d • polar J U Rv
  calc
    _ = (a*d) • polar J Rv Rv+a • polar J Rv V+d • polar J U Rv+
        polar J U V := by
      simp only [polar,bracket,Matrix.add_mul,Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub,smul_smul]
      module
    _ = _ := by rw [hz,add_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent87LeftScalar3
