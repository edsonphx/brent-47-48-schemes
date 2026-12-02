import Brent.Paper2.Nonlinear.ActualPureCubic
import Brent.Paper2.Nonlinear.GraphMixingObstruction

/-! A root-free reduction of the mixed determinant cubic. The
homogeneous donor direction is -Ec L (D1-p D0). Its inverse splits
into a fixed graph inverse and a scalar multiple of D1^-1 Q^-1.
The latter has zero paired trace by the already established pure
cubic polarizations at two distinct roots. Thus only a fixed-source
determinant derivative remains, independent of the ruling parameter.
No modular evaluation is used in this reduction. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualMixedCubic
open PhysicalSource CubicBalance ActualCubic ActualPureCubic CubicHomogeneousPolarization
open ActualDonorCancellation ActualNumerators
open PhysicalReference (refR refU rulingRatio)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def traceDiff (M : M8 (K:=K)) : K :=
  Matrix.trace (block M 0)-Matrix.trace (block M 1)

theorem traceDiff_add (A B : M8 (K:=K)) :
    traceDiff (A+B)=traceDiff A+traceDiff B := by
  simp only [traceDiff,block_add,Matrix.trace_add]
  ring

theorem traceDiff_smul (a : K) (A : M8 (K:=K)) :
    traceDiff (a • A)=a*traceDiff A := by
  simp only [traceDiff,block_smul,Matrix.trace_smul,smul_eq_mul]
  ring

theorem inv_det_ne {n : Nat} (M : Matrix (Fin n) (Fin n) K)
    (hM : M.det≠0) : (inv M).det≠0 := by
  have h := congrArg Matrix.det (inv_right M hM)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

theorem inv_mul (A B : M8 (K:=K)) (ha : A.det≠0) (hb : B.det≠0) :
    inv (A*B)=inv B*inv A := by
  apply inv_of_right
  calc
    _ = A*(B*inv B)*inv A := by noncomm_ring
    _ = _ := by rw [inv_right _ hb,mul_one,inv_right _ ha]

theorem inv_inv8 (A : M8 (K:=K)) (ha : A.det≠0) :
    inv (inv A)=A := inv_of_right _ _ (inv_left _ ha)

theorem inv_smul8 (a : K) (A : M8 (K:=K)) (ha : a≠0) (hA : A.det≠0) :
    inv (a • A)=a⁻¹ • inv A := by
  apply inv_of_right
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ ha,
    one_smul,inv_right _ hA]

theorem homogeneous_one (A : M4 (K:=K)) :
    homogeneous A (1 : M4)=Matrix.trace A := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.one_apply,Matrix.trace,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem homogeneous_trace (A B : M4 (K:=K)) (hB : B.det≠0) :
    homogeneous A B=B.det*Matrix.trace (inv B*A) := by
  have h := homogeneous_left_mul B (inv B*A) (1 : M4 (K:=K))
  rw [← mul_assoc,inv_right _ hB,one_mul,mul_one,homogeneous_one] at h
  exact h

theorem block_det_ne (B : M8 (K:=K)) (he : even B)
    (hu : B.det≠0) (g : Fin 2) : (block B g).det≠0 := by
  have h := congrArg Matrix.det (ActualAffineInverse.block_right_inv B he hu g)
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,zero_mul] at h
  exact zero_ne_one h

theorem block_inv (B : M8 (K:=K)) (he : even B)
    (hu : B.det≠0) (g : Fin 2) :
    inv (block B g)=block (inv B) g :=
  inv_of_right _ _ (ActualAffineInverse.block_right_inv B he hu g)

theorem paired_homogeneous (A B : M8 (K:=K)) (he : even B)
    (hu : B.det≠0) (hb : balanced B) :
    homogeneous (block A 0) (block B 0)-homogeneous (block A 1) (block B 1)=
      (block B 0).det*traceDiff (inv B*A) := by
  rw [homogeneous_trace _ _ (block_det_ne B he hu 0),
    homogeneous_trace _ _ (block_det_ne B he hu 1),
    block_inv B he hu 0,block_inv B he hu 1]
  unfold balanced at hb
  rw [← hb,← block_mul _ _ (even_inv he hu),
    ← block_mul _ _ (even_inv he hu)]
  unfold traceDiff
  ring

theorem trace_of_paired_homogeneous (A B : M8 (K:=K)) (he : even B)
    (hu : B.det≠0) (hb : balanced B)
    (h : homogeneous (block A 0) (block B 0)=homogeneous (block A 1) (block B 1)) :
    traceDiff (inv B*A)=0 := by
  have hh := paired_homogeneous A B he hu hb
  rw [h,sub_self] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (block_det_ne B he hu 0)

theorem refU_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (x : K)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hx : (shift (X b) x).det≠0) :
    refU b x=Q b*inv (shift (X b) x)*D b.physical 1 :=
  (PhysicalReference.resolvent_binding b u hd x hL hx).symm

theorem refU_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) (x : K)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hx : (shift (X b) x).det≠0) : (refU b x).det≠0 := by
  rw [refU_binding b u hd x hL hx,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hQ (inv_det_ne _ hx)) hd

theorem refU_inv (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0) (x : K)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hx : (shift (X b) x).det≠0) :
    inv (refU b x)=inv (D b.physical 1)*shift (X b) x*inv (Q b) := by
  rw [refU_binding b u hd x hL hx]
  apply inv_of_right
  calc
    _ = Q b*inv (shift (X b) x)*(D b.physical 1*inv (D b.physical 1))*
        shift (X b) x*inv (Q b) := by noncomm_ring
    _ = _ := by
      rw [inv_right _ hd,mul_one,mul_assoc (Q b) (inv (shift (X b) x)),
        inv_left _ hx,mul_one,inv_right _ hQ]

theorem shift_even (b : GraphBase K) (hd : (D b.physical 1).det≠0) (x : K) :
    even (shift (X b) x) :=
  even_add (even_X b hd) (even_smul _ even_one)

theorem refU_even (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (x : K)
    (hL : (ActualAffineInverse.Lfull b x).det≠0)
    (hx : (shift (X b) x).det≠0) : even (refU b x) := by
  rw [refU_binding b u hd x hL hx]
  exact even_mul (even_mul (even_Q b hd) (even_inv (shift_even b hd x) hx))
    (donor_even _ _ (by decide))

/-- Two pure polarizations at distinct roots kill the common
Q-inverse trace, by an actual linear coefficient extraction. -/
theorem Q_inverse_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0) (hr : b.r≠0)
    (l m : K) (hne : l≠m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hlR : (refR b l).det≠0) (hmR : (refR b m).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0)
    (hbl : balanced (refU b l)) (hbm : balanced (refU b m)) :
    traceDiff (inv (D b.physical 1)*inv (Q b)*R b.physical 1)=0 := by
  let A := traceDiff (inv (D b.physical 1)*X b*inv (Q b)*R b.physical 1)
  let B := traceDiff (inv (D b.physical 1)*inv (Q b)*R b.physical 1)
  have h (x : K) (hx : (shift (X b) x).det≠0)
      (hxR : (refR b x).det≠0) (hxL : (ActualAffineInverse.Lfull b x).det≠0)
      (hb : balanced (refU b x)) : A+x*B=0 := by
    have ht := trace_of_paired_homogeneous (R b.physical 1) (refU b x)
      (refU_even b u hd x hxL hx) (refU_unit b u hd hQ x hxL hx) hb
      (pure_polarization b u hd hc hr x hxR hxL)
    rw [refU_inv b u hd hQ x hxL hx,shift] at ht
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,traceDiff_add,traceDiff_smul] at ht
    exact ht
  have hh : (l-m)*B=0 := by
    linear_combination h l hl hlR hlL hbl-h m hm hmR hmL hbm
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)

def direction (b : GraphBase K) (p : K) : M8 (K:=K) :=
  1-p • X b

def fixedPencil (b : GraphBase K) (p : K) : M8 (K:=K) :=
  D b.physical 1-p • D b.physical 0

theorem fixedPencil_binding (b : GraphBase K) (p : K)
    (hd : (D b.physical 1).det≠0) :
    fixedPencil b p=direction b p*D b.physical 1 := by
  rw [fixedPencil,direction,Matrix.sub_mul,Matrix.one_mul,
    Matrix.smul_mul,donor_zero _ hd]

theorem mix_moments (b : GraphBase K) (l m : K) (hne : l≠m) :
    let a := mixLeft (EtaArchive.actualSource b) l m 0
    let d := mixRight (EtaArchive.actualSource b) l m 0
    a+d=Ea b ∧ l*a+m*d=Ec b := by
  dsimp only
  rw [← mix_swap _ l m hne,mixLeft_scalar,mixLeft_scalar]
  constructor <;> field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

theorem S_direction (b : GraphBase K) (v : Input K)
    (h0 : ruling b (gauge b) 0≠0) :
    S (EtaArchive.actualSource b) v=Q b+
      (v.u*ruling b (gauge b) 0) • direction b (rulingRatio b) := by
  have hp : ruling b (gauge b) 0*rulingRatio b=ruling b (gauge b) 1 := by
    unfold rulingRatio
    field_simp [h0]
  change cache (Q b+v.u • (ruling b (gauge b) 0 • (1 : M8 (K:=K))-
    ruling b (gauge b) 1 • X b))=_
  simp only [cache_eq,direction,smul_sub,smul_smul]
  rw [show (v.u*ruling b (gauge b) 0)*rulingRatio b=
    v.u*ruling b (gauge b) 1 by rw [mul_assoc,hp]]
  module

/-- The highest-degree determinant direction has no remaining
dependence on either root except in the common multiplier L. -/
theorem actual_mixed_direction (b : GraphBase K) (v : Input K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (l m p : K) (hne : l≠m) (hp : Ea b+p*Ec b=0)
    (hS : S (EtaArchive.actualSource b) v=shift (X b) l*shift (X b) m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hlL : (ActualAffineInverse.Lfull b l).det≠0)
    (hmL : (ActualAffineInverse.Lfull b m).det≠0) :
    mixRight (EtaArchive.actualSource b) l m 0 • (-refU b l)+
      (-mixLeft (EtaArchive.actualSource b) l m 0) • refU b m=
      (-Ec b) • (L (EtaArchive.actualSource b) v*fixedPencil b p) := by
  let a := mixLeft (EtaArchive.actualSource b) l m 0
  let d := mixRight (EtaArchive.actualSource b) l m 0
  obtain ⟨hs,ht⟩ := mix_moments b l m hne
  change a+d=Ea b at hs
  change l*a+m*d=Ec b at ht
  have h1 : -a-d=p*Ec b := by linear_combination -hs-hp
  have h2 : -a*l-d*m= -Ec b := by linear_combination -ht
  change d • (-refU b l)+(-a) • refU b m=_
  rw [← PhysicalReference.resolvent_binding b u hd l hlL hl,
    ← PhysicalReference.resolvent_binding b u hd m hmL hm,
    top_pencil _ v l m d (-a) hS hl hm hd,h1,h2]
  simp only [fixedPencil,Matrix.mul_sub,Matrix.mul_smul,smul_sub,smul_smul]
  module

/-- Exact inverse of the mixed direction. The normalized ruling
parameter only adds the inverse Q term, whose trace has already
been killed by the two pure polarizations. -/
theorem mixed_inverse (b : GraphBase K) (v : Input K)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h0 : ruling b (gauge b) 0≠0) (hE : Ec b≠0)
    (hW : (fixedPencil b (rulingRatio b)).det≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0) :
    let p := rulingRatio b
    let W := fixedPencil b p
    let T := (-Ec b) • (L (EtaArchive.actualSource b) v*W)
    T.det≠0 ∧ inv T=(-Ec b)⁻¹ •
      (inv W+(v.u*ruling b (gauge b) 0) • (inv (D b.physical 1)*inv (Q b))) := by
  dsimp only
  let W := fixedPencil b (rulingRatio b)
  let S₀ := S (EtaArchive.actualSource b) v
  let L₀ := L (EtaArchive.actualSource b) v
  have hL : L₀.det≠0 := by
    change (L (EtaArchive.actualSource b) v).det≠0
    rw [L,cache_eq,Matrix.det_mul]
    exact mul_ne_zero hQ (inv_det_ne _ hS)
  constructor
  · rw [Matrix.det_smul,Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hE)) (mul_ne_zero hL hW)
  · rw [inv_smul8 _ _ (neg_ne_zero.mpr hE) (by
      rw [Matrix.det_mul]; exact mul_ne_zero hL hW)]
    rw [inv_mul _ _ hL hW]
    have hLi : inv L₀=S₀*inv (Q b) := by
      change inv (L (EtaArchive.actualSource b) v)=_
      rw [L,cache_eq,inv_mul _ _ hQ (inv_det_ne _ hS),inv_inv8 _ hS]
    rw [hLi]
    have hWD : inv W*direction b (rulingRatio b)=inv (D b.physical 1) := by
      have h := inv_left W hW
      change inv W*fixedPencil b (rulingRatio b)=1 at h
      rw [fixedPencil_binding b _ hd,← mul_assoc] at h
      exact (inv_of_left _ _ h).symm
    have hS' : S₀=Q b+(v.u*ruling b (gauge b) 0) •
        direction b (rulingRatio b) := S_direction b v h0
    rw [hS',Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
      mul_assoc (inv W) (Q b),inv_right _ hQ,mul_one,hWD]

theorem fixed_trace_to_mixed (b : GraphBase K) (v : Input K)
    (u : UnitOpen b.physical) (hd : (D b.physical 1).det≠0)
    (hQ : (Q b).det≠0) (h0 : ruling b (gauge b) 0≠0)
    (hE : Ec b≠0) (hW : (fixedPencil b (rulingRatio b)).det≠0)
    (hS : (S (EtaArchive.actualSource b) v).det≠0)
    (hf : traceDiff (inv (fixedPencil b (rulingRatio b))*R b.physical 1)=0)
    (hq : traceDiff (inv (D b.physical 1)*inv (Q b)*R b.physical 1)=0)
    (hb : balanced ((-Ec b) •
      (L (EtaArchive.actualSource b) v*fixedPencil b (rulingRatio b)))) :
    let T := (-Ec b) • (L (EtaArchive.actualSource b) v*fixedPencil b (rulingRatio b))
    homogeneous (block (R b.physical 1) 0) (block T 0)=
      homogeneous (block (R b.physical 1) 1) (block T 1) := by
  dsimp only
  let T := (-Ec b) • (L (EtaArchive.actualSource b) v*fixedPencil b (rulingRatio b))
  obtain ⟨hT,hi⟩ := mixed_inverse b v hd hQ h0 hE hW hS
  have he : even T := by
    apply even_smul
    apply even_mul
    · rw [L,cache_eq]
      exact even_mul (even_Q b hd) (even_inv (even_S _ _ hd) hS)
    · exact even_sub (donor_even _ _ (by decide))
        (even_smul _ (donor_even _ _ (by decide)))
  have ht : traceDiff (inv T*R b.physical 1)=0 := by
    change traceDiff (inv ((-Ec b) •
      (L (EtaArchive.actualSource b) v*fixedPencil b (rulingRatio b)))*R b.physical 1)=0
    rw [hi,Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,
      traceDiff_smul,traceDiff_add,traceDiff_smul,hf,hq,mul_zero,add_zero,mul_zero]
  apply sub_eq_zero.mp
  rw [paired_homogeneous _ T he hT hb,ht,mul_zero]

end Brent.Paper2.Nonlinear.Receiving.ActualMixedCubic
