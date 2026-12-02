import Brent.Paper2.Nonlinear.CrossDerivativeBaseline
import Brent.Paper2.Nonlinear.SpectralDescent
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Funext

/-! Moving-root affine inverse: clear the two reference determinants
before polynomial extension. The extra determinant factor covers all
singular field evaluations, so infinite-field extensionality is legal.
Evaluation at a dual root uses only inverses of the constant terms. -/
namespace Brent.Paper2.Nonlinear.Receiving.JetSpectral
open PhysicalSource FirstJetPath CrossBoundary
open PhysicalReference (refR refU refA refS refB refJ0 refJ1 weightedZ)
open scoped BigOperators
noncomputable section

section Algebra
variable {T U : Type*} [CommRing T] [CommRing U]
abbrev M (T : Type*) := Matrix (Fin 8) (Fin 8) T

def halfTrace (half : T) (A : M T) : T :=
  half * ∑ i : Fin 4, A (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val)

def quadScalar (half : T) (A : M T) : T :=
  (halfTrace half A • A-A*A) 0 0

def quadDefect (half : T) (A : M T) : M T :=
  A*A-halfTrace half A • A+quadScalar half A • (1 : M T)

theorem halfTrace_map (f : T →+* U) (half : T) (A : M T) :
    f (halfTrace half A)=halfTrace (f half) (A.map f) := by
  simp [halfTrace,Matrix.map_apply]

theorem quadScalar_map (f : T →+* U) (half : T) (A : M T) :
    f (quadScalar half A)=quadScalar (f half) (A.map f) := by
  change ((halfTrace half A • A-A*A).map f) 0 0 =
    (halfTrace (f half) (A.map f) • A.map f-A.map f*A.map f) 0 0
  rw [Matrix.map_sub,Matrix.map_smul,Matrix.map_mul,halfTrace_map]

theorem quadDefect_map (f : T →+* U) (half : T) (A : M T) :
    (quadDefect half A).map f=quadDefect (f half) (A.map f) := by
  simp [quadDefect,Matrix.map_mul,Matrix.map_sub,Matrix.map_add,
    Matrix.map_smul,Matrix.map_one,halfTrace_map,quadScalar_map]

theorem halfTrace_scale (half d : T) (A : M T) :
    halfTrace half (d • A)=d*halfTrace half A := by
  simp [halfTrace,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum]
  ring

theorem quadScalar_scale (half d : T) (A : M T) :
    quadScalar half (d • A)=d^2*quadScalar half A := by
  unfold quadScalar
  rw [halfTrace_scale]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

theorem quadDefect_scale (half d : T) (A : M T) :
    quadDefect half (d • A)=d^2 • quadDefect half A := by
  unfold quadDefect
  rw [halfTrace_scale,quadScalar_scale]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub]
  rw [pow_two]
  module

theorem adj_of_right_inverse (A B : M T) (h : A*B=1) :
    A.adjugate=A.det • B := by
  calc
    _ = A.adjugate*(A*B) := by rw [h,mul_one]
    _ = (A.adjugate*A)*B := by rw [mul_assoc]
    _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]

def clearedA (L Z R : M T) : M T := L.adjugate*Z*R.adjugate

theorem clearedA_map (f : T →+* U) (L Z R : M T) :
    (clearedA L Z R).map f=clearedA (L.map f) (Z.map f) (R.map f) := by
  have ha (A : M T) : A.adjugate.map f=(A.map f).adjugate :=
    f.map_adjugate A
  simp [clearedA,Matrix.map_mul,ha]

theorem clearedA_binding (L Z R Li Ri : M T)
    (hl : L*Li=1) (hr : R*Ri=1) :
    clearedA L Z R=(L.det*R.det) • (Li*Z*Ri) := by
  rw [clearedA,adj_of_right_inverse L Li hl,adj_of_right_inverse R Ri hr]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem det_mul_inv_of_right (A B : M T) (h : A*B=1) :
    A.det*B.det=1 := by
  rw [← Matrix.det_mul,h,Matrix.det_one]

end Algebra

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
abbrev P (K : Type*) := MvPolynomial (Fin 1) K

def polyR (b : GraphBase K) : M (P K) :=
  (R b.physical 0).map MvPolynomial.C+
    MvPolynomial.X 0 • (R b.physical 1).map MvPolynomial.C

def polyL (b : GraphBase K) : M (P K) :=
  (polyR b).transpose*(Om b.physical).map MvPolynomial.C

def polyZ (b : GraphBase K) : M (P K) :=
  (weightedZ b).map MvPolynomial.C

def polyD (b : GraphBase K) : P K :=
  (polyL b).det*(polyR b).det

def polyA (b : GraphBase K) : M (P K) :=
  clearedA (polyL b) (polyZ b) (polyR b)

theorem polyR_eval (b : GraphBase K) (a : Fin 1 → K) :
    (polyR b).map (MvPolynomial.eval a) = refR b (a 0) := by
  ext i j
  simp [polyR,refR,cache_eq,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul]

theorem polyL_eval (b : GraphBase K) (a : Fin 1 → K) :
    (polyL b).map (MvPolynomial.eval a)=ActualAffineInverse.Lfull b (a 0) := by
  unfold polyL ActualAffineInverse.Lfull
  rw [Matrix.map_mul]
  change ((polyR b).map (MvPolynomial.eval a)).transpose *
    ((Om b.physical).map MvPolynomial.C).map (MvPolynomial.eval a)=_
  rw [polyR_eval]
  congr 1
  ext i j
  simp [Matrix.map_apply]

theorem polyZ_eval (b : GraphBase K) (a : Fin 1 → K) :
    (polyZ b).map (MvPolynomial.eval a)=weightedZ b := by
  ext i j
  simp [polyZ,Matrix.map_apply]

theorem field_defect (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (ActualAffineInverse.Lfull b x).det≠0) :
    quadDefect (1/2 : K) (refA b x)=0 := by
  have hs : halfTrace (1/2 : K) (refA b x)=refS b x := by
    unfold halfTrace refS
    ring
  have hb : quadScalar (1/2 : K) (refA b x)=refB b x := by
    unfold quadScalar refB
    rw [hs]
  rw [quadDefect,hs,hb,ActualAffineInverse.actual_quadratic b u x hd hc hr hR hL]
  abel

theorem cleared_polynomial_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) :
    polyD b • quadDefect (MvPolynomial.C (1/2 : K)) (polyA b)=0 := by
  ext i j
  apply MvPolynomial.funext
  intro a
  let e : P K →+* K := MvPolynomial.eval a
  let L := ActualAffineInverse.Lfull b (a 0)
  let R0 := refR b (a 0)
  have hD : e (polyD b)=L.det*R0.det := by
    unfold polyD
    rw [map_mul,RingHom.map_det,RingHom.map_det,polyL_eval,polyR_eval]
  have hA : (polyA b).map e=clearedA L (weightedZ b) R0 := by
    rw [polyA,clearedA_map,polyL_eval,polyZ_eval,polyR_eval]
  change e ((polyD b • quadDefect (MvPolynomial.C (1/2 : K)) (polyA b)) i j)=e 0
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,map_zero,hD]
  change _ * ((quadDefect (MvPolynomial.C (1/2 : K)) (polyA b)).map e) i j=0
  rw [quadDefect_map,hA]
  have eh : e (MvPolynomial.C (1/2 : K))=(1/2 : K) := by simp [e]
  rw [eh]
  by_cases hL : L.det=0
  · simp [hL]
  by_cases hR : R0.det=0
  · simp [hR]
  rw [clearedA_binding L (weightedZ b) R0 (inv L) (inv R0)
    (inv_right _ hL) (inv_right _ hR),quadDefect_scale]
  have hnorm : inv L*weightedZ b*inv R0=refA b (a 0) := by
    simp [L,R0,ActualAffineInverse.Lfull,refA,refU,refJ0,cache_eq]
  rw [hnorm,field_defect b u (a 0) hd hc hr hR hL]
  simp

/-- Evaluation of the cleared physical identity at a moving root.
No field structure is required on the target ring. -/
theorem cleared_at (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0) {T : Type*} [CommRing T] (f : P K →+* T)
    (Li Ri : M T) (hl : (polyL b).map f*Li=1)
    (hR : (polyR b).map f*Ri=1) :
    quadDefect (f (MvPolynomial.C (1/2 : K)))
      (Li*(polyZ b).map f*Ri)=0 := by
  let d := ((polyL b).map f).det*((polyR b).map f).det
  let di := Li.det*Ri.det
  have hunit : di*d=1 := by
    have h1 := det_mul_inv_of_right _ _ hl
    have h2 := det_mul_inv_of_right _ _ hR
    calc
      _ = (((polyL b).map f).det*Li.det)*(((polyR b).map f).det*Ri.det) := by
        dsimp [d,di]; ring
      _ = _ := by rw [h1,h2,one_mul]
  have h := congrArg (fun A : M (P K) => A.map f)
    (cleared_polynomial_zero b u hd hc hr)
  simp only [Matrix.map_smul,quadDefect_map,Matrix.map_zero] at h
  have hD : f (polyD b)=d := by
    unfold polyD d
    rw [map_mul,RingHom.map_det,RingHom.map_det]
  rw [hD,polyA,clearedA_map,clearedA_binding _ _ _ Li Ri hl hR,
    quadDefect_scale,smul_smul] at h
  have hh := congrArg (fun A : M T => di^3 • A) h
  rw [smul_smul,show di^3*(d*d^2)=1 by
    calc
      _ = (di*d)^3 := by ring
      _ = 1 := by rw [hunit,one_pow],one_smul,smul_zero] at hh
  exact hh

def rootEval (x dx : K) : P K →+* DualNumber K :=
  MvPolynomial.eval₂Hom RulingPolynomialJets.constHom (fun _ => ⟨x,dx⟩)

theorem rootEval_C (x dx a : K) :
    rootEval x dx (MvPolynomial.C a)=constantJet a := by
  simp [rootEval,RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,constantJet]

theorem polyR_jet (b : GraphBase K) (x dx : K) :
    (polyR b).map (rootEval x dx)=movingR b x dx := by
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [polyR,rootEval,RulingPolynomialJets.constHom,RulingPolynomialJets.jetHom_C,movingR,
      refR,cache_eq,dj,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,DualNumber.snd_mul,TrivSqZeroExt.fst_mul]

theorem polyL_jet (b : GraphBase K) (x dx : K) :
    (polyL b).map (rootEval x dx)=movingLref b x dx := by
  rw [polyL,Matrix.map_mul]
  change ((polyR b).map (rootEval x dx)).transpose *
    ((Om b.physical).map MvPolynomial.C).map (rootEval x dx)=_
  rw [polyR_jet,movingLref_binding]
  congr 1
  ext i j
  simp [Matrix.map_apply,rootEval_C,dj,constantJet]

theorem polyZ_jet (b : GraphBase K) (x dx : K) :
    (polyZ b).map (rootEval x dx)=dj (weightedZ b) 0 := by
  ext i j
  simp [polyZ,Matrix.map_apply,rootEval_C,dj,constantJet]

theorem moving_quadratic (b : GraphBase K) (u : UnitOpen b.physical)
    (x dx : K) (hd : (D b.physical 1).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (hR : (refR b x).det≠0)
    (hL : ((refR b x).transpose*Om b.physical).det≠0) :
    movingA b x dx*movingA b x dx =
      movingS b x dx • movingA b x dx-
      quadScalar (constantJet (1/2 : K)) (movingA b x dx) • (1 : Jet8 K) := by
  let Li := MovingRootInverseJets.inverseJet ((refR b x).transpose*Om b.physical)
    ((dx • R b.physical 1).transpose*Om b.physical)
  let Ri := movingJ0 b x dx
  have hl : (polyL b).map (rootEval x dx)*Li=1 := by
    rw [polyL_jet]
    simpa [movingLref,Li,dj,Matrix.one_apply] using
      MovingRootInverseJets.inverseJet_right _ _ hL
  have hri : (polyR b).map (rootEval x dx)*Ri=1 := by
    rw [polyR_jet]
    simpa [Ri,dj,Matrix.one_apply] using movingJ0_inverse b x dx hR
  have h := cleared_at b u hd hc hr (rootEval x dx) Li Ri hl hri
  rw [rootEval_C,polyZ_jet] at h
  change quadDefect (constantJet (1/2 : K)) (movingA b x dx)=0 at h
  unfold quadDefect at h
  change movingA b x dx*movingA b x dx-
    movingS b x dx • movingA b x dx+
    quadScalar (constantJet (1/2 : K)) (movingA b x dx) • (1 : Jet8 K)=0 at h
  calc
    _ = (movingA b x dx*movingA b x dx-movingS b x dx • movingA b x dx+
        quadScalar (constantJet (1/2 : K)) (movingA b x dx) • (1 : Jet8 K))+
      (movingS b x dx • movingA b x dx-
        quadScalar (constantJet (1/2 : K)) (movingA b x dx) • (1 : Jet8 K)) := by abel
    _ = _ := by rw [h,zero_add]

end
end Brent.Paper2.Nonlinear.Receiving.JetSpectral
