import Brent.Paper2.Nonlinear.SingularReferenceCubic
import Brent.Paper2.Nonlinear.ActualNumerators

/-! The original physical resolvent is either invertible or zero on its
source open with one regular reference. First, singularity forces the
weighted alternating form to vanish; this part needs no reference inverse.
All scalar cancellations use existing source exclusions. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularPhysicalResolvent
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding ActualAffineInverse
open SingularReferenceCubic ActualNumerators
open PhysicalReference (weightedZ refU refA refS refJ1)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original six-entry source form has a factored nonzero Pfaffian. -/
theorem tiny_pf_value (b : Base K) :
    pf (tiny b)=4*b.A*b.T*b.r*(b.s+b.r)*(b.s*b.r+1) := by
  simp [pf,entries,tiny,SkewProduct.pf,SkewProduct.skew,k]
  ring

theorem tiny_pf_nonzero (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    pf (tiny b)≠0 := by
  rw [tiny_pf_value]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) u.A) u.T) hr) u.sr) u.sr1

/-- A scalar multiple of the original nondegenerate source form can have
zero Pfaffian only by being zero. The scalar itself is not assumed a unit. -/
theorem weighted_block_zero (b : Base K) (u : UnitOpen b) (hr : b.r≠0)
    (a : K) (hp : pf (a • (col b*zNumer b*col b))=0) :
    a • (col b*zNumer b*col b)=0 := by
  rw [z_factor b hr] at hp ⊢
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul] at hp ⊢
  rw [pf_smul,pf_col] at hp
  have hu : (∏ i : Fin 4,DonorPolynomial.colScale b i)*pf (tiny b)≠0 :=
    mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun i _ => DonorPolynomial.colScale_ne b u i))
      (tiny_pf_nonzero b u hr)
  have hs : a*zScale b=0 := by
    by_contra hn
    exact (mul_ne_zero (pow_ne_zero 2 hn) hu) hp
  rw [hs,zero_smul]

/-- Singularity of Q kills both original weighted parity blocks. -/
theorem weighted_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) : weightedZ b=0 := by
  obtain ⟨h0,h1⟩ := Z_blocks b u hd hc
  apply even_eq_of_blocks _ _ (Z_even b u hd) (by intro i j hij; rfl)
  intro g
  rw [block_zero]
  fin_cases g
  · rw [h0]
    have hp := weighted_pf_zero b u hd hc hr hQ 0
    rw [h0] at hp
    exact weighted_block_zero b.physical u hr _ hp
  · rw [h1]
    have hp := weighted_pf_zero b u hd hc hr hQ 1
    rw [h1] at hp
    exact weighted_block_zero (flip b.physical) u.flip (neg_ne_zero.mpr hr) _ hp

/-- This direction vanishes even at singular members of the reference pencil. -/
theorem reference_direction_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (x : K) : refU b x=0 := by
  simp only [refU,cache_eq,weighted_zero b u hd hc hr hQ,mul_zero]

theorem inverse_direction_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (x : K) : refJ1 b x=0 := by
  simp [refJ1,refS,refA,reference_direction_zero b u hd hc hr hQ,cache_eq]

/-- No scalar source coefficient or reference determinant is divided out
in the singular cross case: all original cubic cross terms are zero. -/
theorem cross_cubic_zero (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hQ : (Q s.base).det=0) (l m : K) (h : Fin 2) (i j : Fin 8) :
    (crossCoeff s v l m h i j).ccc=0 ∧
    (crossCoeff s v l m h i j).ccd=0 ∧
    (crossCoeff s v l m h i j).cdd=0 ∧
    (crossCoeff s v l m h i j).ddd=0 := by
  have hU := reference_direction_zero s.base u hd hc hr hQ m
  have hJ := inverse_direction_zero s.base u hd hc hr hQ l
  simp [crossCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    evenAffine,inverseAffine,hU,hJ]

/-- One original Gram unit recovers Q from its weighted source form.
The required donor unit is independent of any intertwiner hypothesis. -/
theorem resolvent_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hQ : (Q b).det=0) (x : K)
    (hx : (Lfull b x).det≠0) : Q b=0 := by
  let H := (R b.physical 1).transpose*Om b.physical
  have hf : Lfull b x=H*shift (X b) x :=
    PhysicalReference.reference_linear b u hd x
  have hH : H.det≠0 := by
    intro hz
    apply hx
    rw [hf,Matrix.det_mul,hz,zero_mul]
  have hz : H*Q b*D b.physical 1=0 := by
    simpa only [weightedZ,cache_eq,H] using weighted_zero b u hd hc hr hQ
  have he : inv H*(H*Q b*D b.physical 1)*inv (D b.physical 1)=Q b := by
    calc
      _=(inv H*H)*Q b*(D b.physical 1*inv (D b.physical 1)) := by
        noncomm_ring
      _=Q b := by rw [inv_left _ hH,inv_right _ hd,one_mul,mul_one]
  have h := congrArg (fun M : M8 (K:=K) => inv H*M*inv (D b.physical 1)) hz
  simpa only [he,mul_zero,zero_mul] using h

theorem multiplier_zero (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hQ : (Q s.base).det=0) (x : K) (hx : (Lfull s.base x).det≠0) :
    L s v=0 := by
  simp only [L,cache_eq,resolvent_zero s.base u hd hc hr hQ x hx,zero_mul]

/-- The original receiving map is constant on this singular locus for
every input and every eta; no input denominator is cancelled. -/
theorem receiving_source (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hQ : (Q s.base).det=0) (x : K) (hx : (Lfull s.base x).det≠0)
    (h : Fin 4) : receiving s v h=R s.base.physical h := by
  simp [receiving,cache_eq,multiplier_zero s v u hd hc hr hQ x hx]

end Brent.Paper2.Nonlinear.Receiving.SingularPhysicalResolvent
