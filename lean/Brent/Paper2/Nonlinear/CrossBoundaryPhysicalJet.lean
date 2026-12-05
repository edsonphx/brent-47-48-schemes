import Brent.Paper2.Nonlinear.CrossBoundaryRows
import Brent.Paper2.Nonlinear.MovingRootInverseJets

/-! Moving-root reference and mixing jets, before taking any
coefficient derivative. The constant graph base is frozen and the
normalized ruling coordinate is differentiated. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossBoundary
open PhysicalSource ActualNumerators ActualDonorCancellation
open FirstJetPath
open PhysicalReference (refR refU refA refS refJ0 refJ1 weightedZ rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

abbrev Jet8 (K : Type*) := Matrix (Fin 8) (Fin 8) (DualNumber K)

def jetFst : DualNumber K →+* K where
  toFun z := z.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem jetFst_apply (z : DualNumber K) : jetFst z=z.fst := rfl

@[simp] theorem jetFst_dj {a b : Nat} (X Y : Matrix (Fin a) (Fin b) K) :
    (dj X Y).map jetFst=X := rfl

@[simp] theorem jetFst_constant (x : K) : jetFst (constantJet x)=x := rfl

def movingR (b : GraphBase K) (x dx : K) : Jet8 K :=
  dj (refR b x) (dx • R b.physical 1)

def movingLref (b : GraphBase K) (x dx : K) : Jet8 K :=
  dj ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)

def movingU (b : GraphBase K) (x dx : K) : Jet8 K :=
  MovingRootInverseJets.inverseJet ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)*dj (weightedZ b) 0

def movingJ0 (b : GraphBase K) (x dx : K) : Jet8 K :=
  MovingRootInverseJets.inverseJet (refR b x) (dx • R b.physical 1)

def movingA (b : GraphBase K) (x dx : K) : Jet8 K :=
  movingU b x dx*movingJ0 b x dx

def movingS (b : GraphBase K) (x dx : K) : DualNumber K :=
  constantJet (1/2)*(∑ i : Fin 4,
    movingA b x dx (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))

def movingJ1 (b : GraphBase K) (x dx : K) : Jet8 K :=
  movingJ0 b x dx*(movingS b x dx • (1 : Jet8 K)-movingA b x dx)

@[simp] theorem movingR_fst (b : GraphBase K) (x dx : K) :
    (movingR b x dx).map jetFst=refR b x := rfl

@[simp] theorem movingU_fst (b : GraphBase K) (x dx : K) :
    (movingU b x dx).map jetFst=refU b x := by
  simp [movingU,MovingRootInverseJets.inverseJet,Matrix.map_mul,refU,cache_eq]

@[simp] theorem movingJ0_fst (b : GraphBase K) (x dx : K) :
    (movingJ0 b x dx).map jetFst=refJ0 b x := rfl

@[simp] theorem movingA_fst (b : GraphBase K) (x dx : K) :
    (movingA b x dx).map jetFst=refA b x := by
  simp [movingA,Matrix.map_mul,refA,cache_eq]

@[simp] theorem movingS_fst (b : GraphBase K) (x dx : K) :
    jetFst (movingS b x dx)=refS b x := by
  unfold movingS refS
  rw [map_mul,map_sum,jetFst_constant]
  have he (i : Fin 4) :
      jetFst (movingA b x dx (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))=
        refA b x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val) := by
    exact congrFun (congrFun (movingA_fst b x dx) _) _
  simp only [he]
  ring

@[simp] theorem movingJ1_fst (b : GraphBase K) (x dx : K) :
    (movingJ1 b x dx).map jetFst=refJ1 b x := by
  simp [movingJ1,Matrix.map_mul,Matrix.map_sub,Matrix.map_smul,
    refJ1,cache_eq]

/-- The moving U reference is an exact dual solution of the original
pairing equation. Its derivative is not suppressed. -/
theorem movingU_pairing (b : GraphBase K) (x dx : K)
    (hu : ((refR b x).transpose*Om b.physical).det≠0) :
    movingLref b x dx*movingU b x dx=dj (weightedZ b) 0 := by
  unfold movingLref movingU
  rw [← mul_assoc,MovingRootInverseJets.inverseJet_right _ _ hu,dj_mul]
  simp

theorem movingJ0_inverse (b : GraphBase K) (x dx : K)
    (hx : (refR b x).det≠0) :
    movingR b x dx*movingJ0 b x dx=dj 1 0 :=
  MovingRootInverseJets.inverseJet_right _ _ hx

theorem movingLref_binding (b : GraphBase K) (x dx : K) :
    movingLref b x dx=(movingR b x dx).transpose*dj (Om b.physical) 0 := by
  have ht : (movingR b x dx).transpose=
      dj (refR b x).transpose (dx • R b.physical 1).transpose := by
    ext i j; rfl
  rw [ht,dj_mul]
  simp [movingLref]

def separationJetInv (p l m : K) : DualNumber K :=
  scalarJetInv (m-l) (rootDot p m l-rootDot p l m)

theorem separationJet_cancel (p l m : K) (hne : l≠m) :
    (rootJet p m l-rootJet p l m)*separationJetInv p l m=1 :=
  scalarJetInv_mul _ _ (sub_ne_zero.mpr hne.symm)

def mixConst (b : GraphBase K) (i : Fin 3) (j : Fin 4) : K :=
  mixing b (gauge b) (EtaArchive.actualSource b).eta i j

def mixLeftJet (b : GraphBase K) (p l m : K) (j : Fin 4) : DualNumber K :=
  separationJetInv p l m*
    (rootJet p m l*constantJet (mixConst b 0 j)+
      rootJet p m l^2*constantJet (mixConst b 1 j)-constantJet (mixConst b 2 j))

def mixRightJet (b : GraphBase K) (p l m : K) (j : Fin 4) : DualNumber K :=
  separationJetInv p l m*
    (-(rootJet p l m*constantJet (mixConst b 0 j))-
      rootJet p l m^2*constantJet (mixConst b 1 j)+constantJet (mixConst b 2 j))

@[simp] theorem mixLeftJet_fst (b : GraphBase K) (p l m : K) (j : Fin 4) :
    jetFst (mixLeftJet b p l m j)=mixLeft (EtaArchive.actualSource b) l m j := by
  simp [mixLeftJet,mixLeft,mixConst,jetFst_apply,separationJetInv,
    scalarJetInv,rootJet,constantJet,TrivSqZeroExt.fst_mul,pow_two,div_eq_mul_inv]
  ring

@[simp] theorem mixRightJet_fst (b : GraphBase K) (p l m : K) (j : Fin 4) :
    jetFst (mixRightJet b p l m j)=mixRight (EtaArchive.actualSource b) l m j := by
  simp [mixRightJet,mixRight,mixConst,jetFst_apply,separationJetInv,
    scalarJetInv,rootJet,constantJet,TrivSqZeroExt.fst_mul,pow_two,div_eq_mul_inv]
  ring

/-- Exact two-root mixing identity at first order on the physical
trace-selector path. Root velocity and denominator velocity are
both retained. This is a dual-number version of the original
mixing_root_binding, not a constant-root lift. -/
theorem diagonal_mixing_jet (b : GraphBase K) (p l m : K) (beta : DualNumber K)
    (hne : l≠m) (hp : l*m= -b.A) (j : Fin 4) :
    (beta*rootJet p l m)*mixLeftJet b p l m j+
      (beta*rootJet p m l)*mixRightJet b p l m j=
      beta*((⟨-b.A,1⟩ : DualNumber K)*constantJet (mixConst b 1 j)+
        constantJet (mixConst b 2 j)) := by
  let L := rootJet p l m
  let M := rootJet p m l
  let z := separationJetInv p l m
  let a := constantJet (mixConst b 0 j)
  let c := constantJet (mixConst b 1 j)
  let d := constantJet (mixConst b 2 j)
  have hz : (M-L)*z=1 := separationJet_cancel p l m hne
  have hprod : L*M=(⟨-b.A,1⟩ : DualNumber K) := rootJet_prod p b.A l m hne hp
  change beta*L*(z*(M*a+M^2*c-d))+
    beta*M*(z*(-(L*a)-L^2*c+d))=_
  calc
    _ = ((M-L)*z)*(beta*(L*M*c+d)) := by ring
    _ = _ := by rw [hz,one_mul,hprod]; rfl

/-- Original physical odd numerator coefficient, evaluated on the
moving roots using the actual S multiplier and all four slots. -/
def oddSlotJet (b : GraphBase K) (p : K)
    (a : Fin 4 → DualNumber K) (h : Fin 2) : Jet8 K :=
  a 0 • dj (R b.physical (oddIndex h)) 0+
    epsL b p*(if h=0 then
      a 1 • dj (D b.physical 2) 0+a 2 • dj (D b.physical 3) 0
      else a 3 • dj (D b.physical 2) 0-a 1 • dj (D b.physical 3) 0)

def movingOddAffine (b : GraphBase K) (p l m : K) (h : Fin 2) :
    Fin 3 → Jet8 K :=
  ![dj (R b.physical (oddIndex h)) 0,
    oddSlotJet b p (mixLeftJet b p l m) h,
    oddSlotJet b p (mixRightJet b p l m) h]

theorem epsL_fst (b : GraphBase K) (p : K) :
    (epsL b p).map jetFst=(1 : M8 (K:=K)) := rfl

theorem oddSlotJet_fst (b : GraphBase K) (p : K) (a : Fin 4 → DualNumber K)
    (v : Input K) (h : Fin 2) (hL : L (EtaArchive.actualSource b) v=1) :
    (oddSlotJet b p a h).map jetFst=
      oddCoefficient (EtaArchive.actualSource b) v (fun j => jetFst (a j)) h := by
  fin_cases h <;>
    simp [oddSlotJet,oddCoefficient,Matrix.map_add,Matrix.map_sub,
      Matrix.map_smul,Matrix.map_mul,epsL_fst,hL]

/-- Projection at u=0 binds the actual affine numerator coefficient,
not an independently selected jet. -/
theorem movingOddAffine_fst (b : GraphBase K) (p l m : K) (h : Fin 2)
    (a d : K) (hQ : (Q b).det≠0) (i : Fin 3) :
    (movingOddAffine b p l m h i).map jetFst=
      oddAffine (EtaArchive.actualSource b) ⟨0,a,d⟩ l m h i := by
  have hL := boundary_L (EtaArchive.actualSource b) a d hQ
  fin_cases i <;>
    simp [movingOddAffine,oddAffine,oddSlotJet_fst,hL]

end
end Brent.Paper2.Nonlinear.Receiving.CrossBoundary
