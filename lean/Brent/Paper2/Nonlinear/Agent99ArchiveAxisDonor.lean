import Brent.Paper2.Nonlinear.Agent60CrossRulingGraphBridge
import Brent.Paper2.Nonlinear.Agent59JetSpectralInverse

/-! Exact transport of the physical donor mixing factor to a square-zero
root. The polynomial identity is proved over the original characteristic-zero
field before evaluation. In particular the eta term and the derivative of
the separation are both retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
open PhysicalSource ActualDonorCancellation ActualDonorDivision ActualNumerators
open Agent26CrossBoundary FirstJetPath
open Agent60CrossRulingJet (constantHom)
open Agent59JetSpectral (rootEval rootEval_C)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

section Polynomial
variable {T U : Type*} [CommRing T] [CommRing U]

def mixNum (f : K →+* T) (b : GraphBase K) (y : T) (j : Fin 4) : T :=
  y*f (mixConst b 0 j)+y^2*f (mixConst b 1 j)-f (mixConst b 2 j)

def donorMix (f : K →+* T) (b : GraphBase K) (y : T) (h : Fin 2) :
    Matrix (Fin 8) (Fin 8) T :=
  if h=0 then mixNum f b y 1 • (D b.physical 2).map f+
    mixNum f b y 2 • (D b.physical 3).map f
  else mixNum f b y 3 • (D b.physical 2).map f-
    mixNum f b y 1 • (D b.physical 3).map f

def donorShift (f : K →+* T) (b : GraphBase K) (y : T) :
    Matrix (Fin 8) (Fin 8) T :=
  (X b).map f+y • 1

def donorQuotient (f : K →+* T) (b : GraphBase K) (y : T) (h : Fin 2) :
    Matrix (Fin 8) (Fin 8) T :=
  (V b 0 h).map f+y • (E b h).map f

theorem donorMix_map (f : K →+* T) (e : T →+* U)
    (b : GraphBase K) (y : T) (h : Fin 2) :
    (donorMix f b y h).map e=donorMix (e.comp f) b (e y) h := by
  fin_cases h <;> ext i j <;>
    simp [donorMix,mixNum,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]

theorem donorShift_map (f : K →+* T) (e : T →+* U)
    (b : GraphBase K) (y : T) :
    (donorShift f b y).map e=donorShift (e.comp f) b (e y) := by
  ext i j
  simp [donorShift,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,apply_ite]

theorem donorQuotient_map (f : K →+* T) (e : T →+* U)
    (b : GraphBase K) (y : T) (h : Fin 2) :
    (donorQuotient f b y h).map e=donorQuotient (e.comp f) b (e y) h := by
  ext i j
  simp [donorQuotient,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
end Polynomial

/-- Extract the actual polynomial numerator from the archived mixing
formula by choosing a root separation of exactly one. No root equation
is required for this coefficient identity. -/
theorem donorMix_field (b : GraphBase K) (y : K) (h : Fin 2) :
    donorMix (RingHom.id K) b y h =
      y • Ba b h-Bc b h+qscalar b y • E b h := by
  have hs : y-(y-1)=1 := by ring
  have hj (j : Fin 4) :
      mixLeft (EtaArchive.actualSource b) (y-1) y j =
        mixNum (RingHom.id K) b y j := by
    simp [mixLeft,mixNum,mixConst,hs]
  have he := congrArg (fun M => fullMix b M h) (left_matrix b (y-1) y)
  rw [tf_fullMix,fullMix_smul,fullMix_add,fullMix_sub,fullMix_smul,fullMix_smul] at he
  simp only [hs,inv_one,one_smul] at he
  change (if h=0 then _ else _) =
    y • Ba b h-Bc b h+qscalar b y • E b h at he
  rw [hj 1,hj 2,hj 3] at he
  calc
    _ = (if h=0 then mixNum (RingHom.id K) b y 1 • D b.physical 2+
        mixNum (RingHom.id K) b y 2 • D b.physical 3
      else mixNum (RingHom.id K) b y 3 • D b.physical 2-
        mixNum (RingHom.id K) b y 1 • D b.physical 3) := by
      fin_cases h <;> ext i j <;>
        simp [donorMix,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
    _ = _ := he

theorem donorShift_field (b : GraphBase K) (y : K) :
    donorShift (RingHom.id K) b y=shift (X b) y := by
  ext i j
  simp [donorShift,shift,Matrix.map_apply]

theorem donorQuotient_field (b : GraphBase K) (y : K) (h : Fin 2) :
    donorQuotient (RingHom.id K) b y h=V b y h := by
  have hm (A : M8 (K:=K)) : A.map (RingHom.id K)=A := by
    ext i j
    rfl
  rw [donorQuotient,hm,hm]
  simp only [V,zero_smul,zero_add]
  abel

/-- The archived donor division implies a universal polynomial identity
in the companion root. All coefficient evaluations here are in K,
not a finite field and not the dual-number ring. -/
theorem donorMix_polynomial (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (h : Fin 2) :
    donorMix (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K) b
      (MvPolynomial.X 0) h =
    donorShift (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K) b
      (MvPolynomial.X 0) *
    donorQuotient (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K) b
      (MvPolynomial.X 0) h := by
  ext i j
  apply MvPolynomial.funext
  intro a
  let e : MvPolynomial (Fin 1) K →+* K := MvPolynomial.eval a
  have hc : e.comp (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K) =
      RingHom.id K := by
    ext z
    simp [e]
  have hx : e (MvPolynomial.X 0)=a 0 := by simp [e]
  change ((donorMix MvPolynomial.C b (MvPolynomial.X 0) h).map e) i j =
    (((donorShift MvPolynomial.C b (MvPolynomial.X 0))*
      (donorQuotient MvPolynomial.C b (MvPolynomial.X 0) h)).map e) i j
  rw [donorMix_map,Matrix.map_mul,donorShift_map,donorQuotient_map,hc,hx,
    donorMix_field,donorShift_field,donorQuotient_field,
    donor_factor b u hd href hr he]

/-- The physical donor cancellation now holds on the actual moving
dual root, with the full eta and root-velocity terms. -/
theorem moving_donor_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p l m : K) (h : Fin 2) :
    donorMix constantHom b (rootJet p m l) h =
      donorShift constantHom b (rootJet p m l) *
      donorQuotient constantHom b (rootJet p m l) h := by
  let e := rootEval m (rootDot p m l)
  have hc : e.comp (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K) =
      (constantHom : K →+* DualNumber K) := by
    ext z
    exact rootEval_C _ _ _
  have hx : e (MvPolynomial.X 0)=rootJet p m l := by
    simp [e,rootEval,rootJet]
  have H := congrArg (fun A : Matrix (Fin 8) (Fin 8) (MvPolynomial (Fin 1) K) =>
    A.map e) (donorMix_polynomial b u hd href hr he h)
  rw [donorMix_map,Matrix.map_mul,donorShift_map,donorQuotient_map,hc,hx] at H
  exact H

theorem separation_mixLeft (b : GraphBase K) (p l m : K) (hne : l≠m)
    (j : Fin 4) :
    (rootJet p m l-rootJet p l m)*mixLeftJet b p l m j =
      mixNum constantHom b (rootJet p m l) j := by
  unfold mixLeftJet mixNum
  rw [← mul_assoc,separationJet_cancel p l m hne,one_mul] <;> rfl

/-- Actual left odd coefficient after clearing ONLY the root separation.
This is a source-level binding of the precise moving coefficient used
by movingRaw, rather than a separately chosen affine numerator. -/
theorem moving_slot_separated (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (href : (Lrow b 1).det≠0)
    (hr : b.physical.r≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (p l m : K) (hne : l≠m) (h : Fin 2) :
    (rootJet p m l-rootJet p l m) •
      oddSlotJet b p (mixLeftJet b p l m) h =
      mixNum constantHom b (rootJet p m l) 0 •
        dj (R b.physical (oddIndex h)) 0+
      epsL b p*(donorShift constantHom b (rootJet p m l)*
        donorQuotient constantHom b (rootJet p m l) h) := by
  have hm (A : M8 (K:=K)) : A.map constantHom=dj A 0 := by
    ext i j
    rfl
  rw [← moving_donor_factor b u hd href hr he p l m h]
  rw [oddSlotJet,smul_add,smul_smul,separation_mixLeft b p l m hne,
    ← Matrix.mul_smul]
  fin_cases h <;> simp [donorMix,hm,smul_add,smul_sub,smul_smul,
    separation_mixLeft b p l m hne]

end
end Brent.Paper2.Nonlinear.Receiving.Agent99ArchiveAxis
