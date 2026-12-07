import Brent.Paper2.Nonlinear.ActualCrossSpectralRows
import Brent.Paper2.Nonlinear.ActualMixedCubic

/-! Three of the four coefficients of the first homogeneous
spectral trace vanish on the whole reference open, before imposing
the ruling equation. The remaining coefficient is exactly the
two-root cofactor trace. In particular the cd coefficient does
not require the archived C190 determinant theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualSpectralTrace
open PhysicalSource CubicBalance ActualNumerators ActualMixedCubic
open ActualPureCubic ActualAffineInverse SourceAffineBinding SourceAlternating
open PhysicalReference (refR refU refJ0 refJ1 weightedZ)
open CubicHomogeneousPolarization (homogeneous)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem traceDiff_cycle (A B : M8 (K:=K)) (ha : even A) (hb : even B) :
    traceDiff (A*B)=traceDiff (B*A) := by
  unfold traceDiff
  rw [block_mul _ _ ha,block_mul _ _ ha,block_mul _ _ hb,block_mul _ _ hb,
    Matrix.trace_mul_comm (block A 0) (block B 0),
    Matrix.trace_mul_comm (block A 1) (block B 1)]

theorem traceDiff_transpose (A : M8 (K:=K)) :
    traceDiff A.transpose=traceDiff A := by
  simp only [traceDiff,block_transpose,Matrix.trace_transpose]

theorem traceDiff_one : traceDiff (1 : M8 (K:=K))=0 := by
  simp only [traceDiff,block_one,sub_self]

theorem reference_shift (b : GraphBase K) (x y : K) :
    refR b y=refR b x+(y-x) • R b.physical 1 := by
  simp only [refR,cache_eq,sub_smul]
  abel

theorem receiver_homogeneous (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    homogeneous (block (R b.physical 1) 0) (block (refR b x) 0)=
      homogeneous (block (R b.physical 1) 1) (block (refR b x) 1) := by
  have hb (t : K) : balanced (R b.physical 1+t • refR b x) := by
    have h : R b.physical 1+t • refR b x=
        t • R b.physical 0+(1+t*x) • R b.physical 1 := by
      simp only [refR,cache_eq,smul_add,smul_smul,add_smul,one_smul]
      abel
    rw [h]
    exact balanced_receiver_pencil b.physical u t (1+t*x)
  have he (t : K) :
      (block (R b.physical 1) 0+t • block (refR b x) 0).det=
        (block (R b.physical 1) 1+t • block (refR b x) 1).det := by
    simpa only [balanced,block_add,block_smul] using hb t
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  rw [homogeneous_extract,homogeneous_extract]
  simp only [show block (R b.physical 1) 0+block (refR b x) 0=
    block (R b.physical 1) 0+(1 : K) • block (refR b x) 0 by simp,
    show block (R b.physical 1) 1+block (refR b x) 1=
    block (R b.physical 1) 1+(1 : K) • block (refR b x) 1 by simp]
  rw [he 2,he (-2),he 1,he (-1)]

/-- Constant normalized receiver trace, for independent x,y. -/
theorem receiver_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (hx : (refR b x).det≠0) :
    traceDiff (refR b y*refJ0 b x)=0 := by
  have h := trace_of_paired_homogeneous (R b.physical 1) (refR b x)
    (reference_even b x) hx (reference_balanced b u x) (receiver_homogeneous b u x)
  have h1 : traceDiff (R b.physical 1*inv (refR b x))=0 := by
    rw [traceDiff_cycle _ _ (receiver_even _ _ (by decide))
      (even_inv (reference_even b x) hx)]
    exact h
  rw [reference_shift b x y,refJ0,Matrix.add_mul,Matrix.smul_mul,
    inv_right _ hx,traceDiff_add,traceDiff_smul,traceDiff_one,h1,mul_zero,add_zero]

/-- Pairing changes the reference ratio by transposition and
reverses the order. This is a full matrix identity. -/
theorem L_ratio (b : GraphBase K) (x y : K)
    (hy : (refR b y).det≠0)
    (hLy : (Lfull b y).det≠0) :
    Lfull b x*inv (Lfull b y)=(inv (refR b y)*refR b x).transpose := by
  have h : (inv (refR b y)*refR b x).transpose*Lfull b y=Lfull b x := by
    unfold Lfull
    rw [Matrix.transpose_mul]
    have ht : (inv (refR b y)).transpose*(refR b y).transpose=1 := by
      rw [← Matrix.transpose_mul,inv_right _ hy,Matrix.transpose_one]
    calc
      _ = (refR b x).transpose*
          ((inv (refR b y)).transpose*(refR b y).transpose)*Om b.physical := by
        noncomm_ring
      _ = _ := by rw [ht,mul_one]
  calc
    _ = ((inv (refR b y)*refR b x).transpose*Lfull b y)*inv (Lfull b y) := by rw [h]
    _ = _ := by rw [mul_assoc,inv_right _ hLy,mul_one]

theorem L_ratio_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (hy : (refR b y).det≠0) (hLy : (Lfull b y).det≠0) :
    traceDiff (Lfull b x*inv (Lfull b y))=0 := by
  rw [L_ratio b x y hy hLy,traceDiff_transpose,
    traceDiff_cycle _ _ (even_inv (reference_even b y) hy) (reference_even b x)]
  exact receiver_trace b u y x hy

/-- Pfaffian derivative pairing, valid also for a nonalternating W. -/
theorem adj_trace (Z W : M4 (K:=K)) :
    Matrix.trace (PfaffianAdjugate.adj (entries Z)*W)=
      mixed (W-W.transpose) Z := by
  simp [Matrix.trace,Matrix.mul_apply,PfaffianAdjugate.adj,
    PfaffianAdjugate.star,SkewProduct.skew,entries,mixed,
    Matrix.sub_apply,Matrix.transpose_apply,Fin.sum_univ_succ] <;> ring

theorem mixed_receiver (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x y : K) :
    let W := Lfull b x*refR b y
    mixed (block W 0-(block W 0).transpose) (block (weightedZ b) 0)=
      mixed (block W 1-(block W 1).transpose) (block (weightedZ b) 1) := by
  dsimp only
  have hw : Lfull b x*refR b y=Gfull b x+(y-x) • (Lfull b x*R b.physical 1) := by
    rw [reference_shift b x y,Matrix.mul_add,Matrix.mul_smul]
    rfl
  rw [hw]
  have hsk (g : Fin 2) : (block (Gfull b x) g).transpose= -block (Gfull b x) g := by
    rw [← block_transpose,G_skew]
    rfl
  have he (g : Fin 2) :
      block (Gfull b x+(y-x) • (Lfull b x*R b.physical 1)) g-
        (block (Gfull b x+(y-x) • (Lfull b x*R b.physical 1)) g).transpose=
      (2 : K) • block (Gfull b x) g+
        (y-x) • (block (Lfull b x*R b.physical 1) g-
          (block (Lfull b x*R b.physical 1) g).transpose) := by
    rw [block_add,block_smul,Matrix.transpose_add,Matrix.transpose_smul,hsk g]
    rw [two_smul,smul_sub]
    abel
  rw [he 0,he 1]
  have add (A B Z : M4 (K:=K)) : mixed (A+B) Z=mixed A Z+mixed B Z := by
    simp [mixed,Matrix.add_apply] <;> ring
  simp only [add,mixed_scale_left,mixed_common b u hd hc hr x,
    mixed_receiver_cross b u hd hc hr x]

/-- The c coefficient of the spectral trace vanishes by the
common polarized Gram Pfaffian, without the ruling equation. -/
theorem receiver_J1_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x y : K)
    (hx : (refR b x).det≠0) (hLx : (Lfull b x).det≠0) :
    traceDiff (refR b y*refJ1 b x)=0 := by
  have hp := pfG_ne b x hx hLx 0
  have ht (g : Fin 2) :
      pf (block (Gfull b x) g)*Matrix.trace (block (refR b y*refJ1 b x) g)=
      mixed (block (Lfull b x*refR b y) g-(block (Lfull b x*refR b y) g).transpose)
        (block (weightedZ b) g) := by
    rw [block_mul _ _ (reference_even b y),
      Matrix.trace_mul_comm (block (refR b y) g) (block (refJ1 b x) g),
      ← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul,
      pfAdj_J1 b u x hd hc hr hx hLx g,mul_assoc,
      ← block_mul _ _ (L_even b x),adj_trace]
  apply mul_left_cancel₀ hp
  rw [mul_zero,traceDiff,mul_sub]
  have e0 := ht 0
  have e1 := ht 1
  rw [← pfG_common b u x] at e1
  rw [e0,e1,mixed_receiver b u hd hc hr x y,sub_self]

/-- The cd coefficient is just the trace of the original receiver
ratio times the common Pfaffian of Z. No inverse of Z is needed. -/
theorem mixed_J1_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x y : K)
    (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hLx : (Lfull b x).det≠0) (hLy : (Lfull b y).det≠0) :
    traceDiff (refU b y*refJ1 b x)=0 := by
  have heU := PhysicalParityTransport.refU_even b u y hd hLy
  have heLi := even_inv (L_even b y) hLy
  have ht (g : Fin 2) :
      pf (block (Gfull b x) g)*Matrix.trace (block (refU b y*refJ1 b x) g)=
      pf (block (weightedZ b) g)*Matrix.trace (block (Lfull b x*inv (Lfull b y)) g) := by
    rw [block_mul _ _ heU,Matrix.trace_mul_comm (block (refU b y) g) (block (refJ1 b x) g),
      ← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul,
      pfAdj_J1 b u x hd hc hr hx hLx g]
    have hu : block (refU b y) g=block (inv (Lfull b y)) g*block (weightedZ b) g := by
      rw [refU,cache_eq,cache_eq]
      exact block_mul _ _ heLi g
    let Z := block (weightedZ b) g
    let P := PfaffianAdjugate.adj (entries Z)
    let L := block (Lfull b x) g
    let I := block (inv (Lfull b y)) g
    have hz : Z*P=pf Z • (1 : M4 (K:=K)) := by
      have h := PfaffianAdjugate.left (entries Z)
      rw [← skew_of_transpose Z (Z_block_skew b u hd hc hr g)] at h
      exact h
    rw [hu,block_mul _ _ (L_even b x)]
    change Matrix.trace ((P*L)*(I*Z))=pf Z*Matrix.trace (L*I)
    calc
      _ = Matrix.trace ((P*(L*I))*Z) := by congr 1; noncomm_ring
      _ = Matrix.trace (Z*(P*(L*I))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Z*P)*(L*I)) := by rw [mul_assoc]
      _ = _ := by rw [hz,Matrix.smul_mul,one_mul,Matrix.trace_smul] <;> rfl
  have e0 := ht 0
  have e1 := ht 1
  rw [← pfG_common b u x,← pfZ_common b u hd hc hr] at e1
  apply mul_left_cancel₀ (pfG_ne b x hx hLx 0)
  rw [mul_zero,traceDiff,mul_sub,e0,e1,← mul_sub]
  change pf (block (weightedZ b) 0)*traceDiff (Lfull b x*inv (Lfull b y))=0
  rw [L_ratio_trace b u x y hy hLy,mul_zero]

/-- Exact reduction of the entire first spectral trace to the
single remaining cofactor trace. This is stronger than a
specialization at c=d=0, and charges no ruling relation. -/
theorem spectral_trace_reduction (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x y c d : K)
    (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hLx : (Lfull b x).det≠0) (hLy : (Lfull b y).det≠0) :
    traceDiff ((refR b y+d • refU b y)*(refJ0 b x+c • refJ1 b x))=
      d*traceDiff (refU b y*refJ0 b x) := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    traceDiff_add,traceDiff_smul]
  rw [receiver_trace b u x y hx,receiver_J1_trace b u hd hc hr x y hx hLx,
    mixed_J1_trace b u hd hc hr x y hx hy hLx hLy]
  ring

end Brent.Paper2.Nonlinear.Receiving.ActualSpectralTrace
