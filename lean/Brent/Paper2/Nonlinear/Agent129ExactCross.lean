import Brent.Paper2.Nonlinear.Agent103TwoCrossGraphSymmetry

/-! Exact characteristic-zero clearing of the remaining C195-G graph
symmetry numerator. The raw odd donor reference and all four inverse
slots of the complementary-minor expression are removed simultaneously.
The result is a polynomial in the frozen matrix entries, the original
boundary numerators and their scalar weights. The construction uses no
graph roots, eta correction, or modular zero test. This is a numerator
binding, not a claim that the resulting polynomial is identically zero.
-/
namespace Brent.Paper2.Nonlinear.Receiving.Agent129ExactCross
open PhysicalSource CubicBalance ActualDonorCancellation ActualCrossReduction
open ActualMixedCubic (block_det_ne)
open Agent35CrossComplement Agent78GraphRemainder Agent103TwoCrossGraph
open SpectralCofactorSource (adj4 adj4_inverse adjCoeff)
open DonorDivisionActualCoefficients DonorDivisionPolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- All four alternating inverse slots share this denominator. -/
def gaugeDen (d : AxisData K) : K :=
  d.Z.det*d.O.det*d.Zr.det*d.Or.det

def firstNum (d : AxisData K) (A B Ar Br : M4 (K:=K)) : M4 :=
  d.rho • ((d.Zr.det*d.Or.det) •
    (B*adj4 d.Z*A*adj4 d.O*d.Y) -
    (d.Z.det*d.O.det) • (d.Y*adj4 d.Zr*Ar*adj4 d.Or*Br))

theorem firstNum_exact (d : AxisData K)
    (hz : d.Z.det≠0) (ho : d.O.det≠0)
    (hzr : d.Zr.det≠0) (hor : d.Or.det≠0)
    (hzi : d.Zi=inv d.Z) (hoi : d.Oi=inv d.O)
    (hzri : d.Zir=inv d.Zr) (hori : d.Oir=inv d.Or)
    (A B Ar Br : M4 (K:=K)) :
    firstNum d A B Ar Br=gaugeDen d • first d A B Ar Br := by
  unfold firstNum first gaugeDen
  rw [adj4_inverse _ hz,adj4_inverse _ ho,
    adj4_inverse _ hzr,adj4_inverse _ hor,hzi,hoi,hzri,hori]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul]
  module

def adjDiffNum (d : AxisData K) (B Br : M4 (K:=K)) : M4 :=
  (d.Z.det*d.Zr.det*d.Or.det) • (d.O*B*adj4 d.O*d.Y) -
  (d.Z.det*d.O.det*d.Or.det) • (d.Y*adj4 d.Zr*Br*d.Zr)

theorem adjDiffNum_exact (d : AxisData K)
    (ho : d.O.det≠0) (hzr : d.Zr.det≠0)
    (hoi : d.Oi=inv d.O) (hzri : d.Zir=inv d.Zr)
    (B Br : M4 (K:=K)) :
    adjDiffNum d B Br=gaugeDen d • adjDiff d B Br := by
  unfold adjDiffNum adjDiff gaugeDen
  rw [adj4_inverse _ ho,adj4_inverse _ hzr,hoi,hzri]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul]
  module

def cNum (d : AxisData K) (i : Fin 4) : M4 :=
  adjDiffNum d (adjCoeff d.A 1 i) (adjCoeff d.Ar 1 i)

def graphAdj0Num (d : AxisData K) (s A : K) : M4 :=
  cNum d 0-s • cNum d 1+(s^2+A) • cNum d 2

def graphAdj1Num (d : AxisData K) (s : K) : M4 :=
  -cNum d 1+s • cNum d 2

theorem graphAdjNums_exact (d : AxisData K)
    (ho : d.O.det≠0) (hzr : d.Zr.det≠0)
    (hoi : d.Oi=inv d.O) (hzri : d.Zir=inv d.Zr) (s A : K) :
    graphAdj0Num d s A=gaugeDen d • graphAdj0 d s A ∧
    graphAdj1Num d s=gaugeDen d • graphAdj1 d s := by
  unfold graphAdj0Num graphAdj1Num cNum graphAdj0 graphAdj1 c0 c1 c2
  simp only [adjDiffNum_exact d ho hzr hoi hzri,smul_add,smul_sub,
    smul_smul,smul_neg]
  constructor <;> module

/-- The physical odd donor mix before the right reference inversion. -/
def rawMixNum (b : GraphBase K) (M : M2 (K:=K))
    (h g k : Fin 2) : M4 :=
  DonorDivisionDescent.rawMix (paritySource b g) M h*
    adj4 (block (D b.physical 1) k)

def donorDen (b : GraphBase K) (k : Fin 2) : K :=
  (block (D b.physical 1) k).det

theorem rawMixNum_exact (b : GraphBase K) (M : M2 (K:=K))
    (h g k : Fin 2) (hd : donorDen b k≠0) :
    rawMixNum b M h g k=donorDen b k • rawNormalized b M h g k := by
  unfold rawMixNum rawNormalized donorDen at *
  rw [adj4_inverse _ hd,Matrix.mul_smul]

def rawANum (b : GraphBase K) (h g k : Fin 2) : M4 :=
  rawMixNum b (aScale b.physical • DonorDivisionBoundary.oddAN b.physical) h g k

def rawCNum (b : GraphBase K) (h g k : Fin 2) : M4 :=
  rawMixNum b (aScale b.physical • cNumer b.physical) h g k

def v0Cleared (b : GraphBase K) (h g k : Fin 2) : M4 :=
  block (X b) g*(-rawCNum b h g k)+cg b.physical • rawCNum b h g k-
    b.A • rawANum b h g k

def v1Cleared (b : GraphBase K) (h g k : Fin 2) : M4 :=
  block (X b) g*rawANum b h g k+rawCNum b h g k

theorem vCleared_exact (b : GraphBase K) (h g k : Fin 2)
    (hd : donorDen b k≠0) :
    v0Cleared b h g k=donorDen b k • v0Num b h g k ∧
    v1Cleared b h g k=donorDen b k • v1Num b h g k := by
  unfold v0Cleared v1Cleared rawANum rawCNum v0Num v1Num rawA rawC
  simp only [rawMixNum_exact b _ h g k hd,Matrix.mul_smul,smul_neg,
    smul_add,smul_sub,smul_smul,Matrix.mul_neg]
  constructor <;> module

theorem pair0_scale (d : AxisData K) (a : K) (V : M4 (K:=K)) :
    pair0 d (a • V)=a • pair0 d V := by
  simp only [pair0,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem pair1_scale (d : AxisData K) (a : K) (V : M4 (K:=K)) :
    pair1 d (a • V)=a • pair1 d V := by
  simp only [pair1,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

/-- No inverse of Omega, K0, Q, or the raw odd donor reference
occurs in the complementary-minor slots of this numerator.
The frozen normalized X, K0, Y entries themselves remain rational
functions of the original six source coordinates. -/
def clearedSymmetry (b : GraphBase K) (h g k : Fin 2) : M4 :=
  let d := boundaryData b h g k
  let s := cg b.physical
  let Qg := block (Q b) g
  (donorDen b k*Qg.det) •
    (firstNum d 1 d.A.transpose 1 d.Ar.transpose-
      firstNum d d.A 1 d.Ar 1+
      d.ec • graphAdj1Num d s-
      d.ea • graphAdj0Num d s b.A+(s*d.ea) • graphAdj1Num d s)+
  gaugeDen d • (pair1 d (adj4 Qg*v0Cleared b h g k)-
    pair0 d (adj4 Qg*v1Cleared b h g k))

/-- Exact equality in the original physical field, before any
graph-root evaluation. All inverse-slot units are supplied by the
existing actual chart, not by additional compatibility assumptions. -/
theorem clearedSymmetry_exact {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h g k : Fin 2) :
    clearedSymmetry b h g k=
      (donorDen b k*gaugeDen (boundaryData b h g k)) •
        symmetryNumerator b h g k := by
  let d := boundaryData b h g k
  have hd := donorRefUnit b o.graph.physical o.donor
  have hD : donorDen b k≠0 :=
    block_det_ne _ (donor_even _ _ (by decide)) hd k
  have hu := fixedK_unit b hd o.Qunit hR hO
  have hev := fixedK_even b hd hR hO
  have hz : d.Z.det≠0 := block_det_ne _ hev hu g
  have ho : d.O.det≠0 := block_det_ne _ (SourceAffineBinding.omega_even _) hO g
  have hzr : d.Zr.det≠0 := block_det_ne _ hev hu k
  have hor : d.Or.det≠0 := block_det_ne _ (SourceAffineBinding.omega_even _) hO k
  obtain ⟨hv0,hv1⟩ := vCleared_exact b h g k hD
  obtain ⟨ha0,ha1⟩ := graphAdjNums_exact d ho hzr rfl rfl (cg b.physical) b.A
  have hf (A B Ar Br : M4 (K:=K)) :=
    firstNum_exact d hz ho hzr hor rfl rfl rfl rfl A B Ar Br
  unfold clearedSymmetry symmetryNumerator
  dsimp only
  change (donorDen b k*(block (Q b) g).det) •
    (firstNum d 1 d.A.transpose 1 d.Ar.transpose-
      firstNum d d.A 1 d.Ar 1+
      d.ec • graphAdj1Num d (cg b.physical)-
      d.ea • graphAdj0Num d (cg b.physical) b.A+
      (cg b.physical*d.ea) • graphAdj1Num d (cg b.physical))+
    gaugeDen d • (pair1 d (adj4 (block (Q b) g)*v0Cleared b h g k)-
      pair0 d (adj4 (block (Q b) g)*v1Cleared b h g k))=_
  rw [hf,hf,ha0,ha1,hv0,hv1,Matrix.mul_smul,Matrix.mul_smul,
    pair1_scale,pair0_scale]
  simp only [smul_add,smul_sub,smul_smul]
  module

/-- The polynomial target has exactly the same vanishing locus on
the original regular chart. The clearing factor is a proved unit,
including on both physical parity blocks. -/
theorem clearedSymmetry_zero_iff {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h g k : Fin 2) :
    clearedSymmetry b h g k=0 ↔ symmetryNumerator b h g k=0 := by
  let d := boundaryData b h g k
  have hd := donorRefUnit b o.graph.physical o.donor
  have hD : donorDen b k≠0 :=
    block_det_ne _ (donor_even _ _ (by decide)) hd k
  have hu := fixedK_unit b hd o.Qunit hR hO
  have hev := fixedK_even b hd hR hO
  have hz : d.Z.det≠0 := block_det_ne _ hev hu g
  have ho : d.O.det≠0 := block_det_ne _ (SourceAffineBinding.omega_even _) hO g
  have hzr : d.Zr.det≠0 := block_det_ne _ hev hu k
  have hor : d.Or.det≠0 := block_det_ne _ (SourceAffineBinding.omega_even _) hO k
  have hw : gaugeDen d≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hz ho) hzr) hor
  rw [clearedSymmetry_exact o hR hO h g k]
  constructor
  · intro he
    ext i j
    have hh := congrArg (fun M : M4 (K:=K) => M i j) he
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hD hw)
  · intro he
    rw [he,smul_zero]

/-- A single raw four-dimensional donor denominator suffices for
the frozen X and its quadratic Q, without any eight-by-eight inverse. -/
def xNum (b : GraphBase K) (g : Fin 2) : M4 :=
  block (D b.physical 0) g*adj4 (block (D b.physical 1) g)

theorem xNum_exact (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (g : Fin 2) :
    xNum b g=donorDen b g • block (X b) g := by
  have he := donor_even b.physical 1 (by decide)
  have hg := block_det_ne _ he hd g
  unfold xNum donorDen
  rw [adj4_inverse _ hg,Matrix.mul_smul,X,cache_eq,
    block_mul _ _ (donor_even _ 0 (by decide)),← ActualMixedCubic.block_inv _ he hd]

def qNum (b : GraphBase K) (g : Fin 2) : M4 :=
  xNum b g*xNum b g-
    (donorDen b g*cg b.physical) • xNum b g-
    (donorDen b g^2*b.A) • (1 : M4 (K:=K))

theorem qNum_exact (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (g : Fin 2) :
    qNum b g=donorDen b g^2 • block (Q b) g := by
  unfold qNum
  rw [xNum_exact b hd g,Q,cache_eq,block_sub,block_sub,
    block_mul _ _ (even_X b hd),block_smul,block_smul,block_one]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul]
  module

/-- Clear the frozen gauge using only the original receiver, donor,
and alternating blocks. The quadratic denominator of X is included. -/
def fixedKDen (b : GraphBase K) (g : Fin 2) : K :=
  donorDen b g^2*(block (R b.physical 1) g).det*
    (block (Om b.physical) g).det

def fixedKNum (b : GraphBase K) (g : Fin 2) : M4 :=
  qNum b g*block (D b.physical 1) g*
    adj4 (block (R b.physical 1) g)*adj4 (block (Om b.physical) g)

theorem fixedKNum_exact (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (hr : (R b.physical 1).det≠0)
    (ho : (Om b.physical).det≠0) (g : Fin 2) :
    fixedKNum b g=fixedKDen b g • block (fixedK b) g := by
  have heR := receiver_even b.physical 1 (by decide)
  have heO := SourceAffineBinding.omega_even b.physical
  have heQ := even_Q b hd
  have heD := donor_even b.physical 1 (by decide)
  unfold fixedKNum fixedKDen fixedK fixedGauge
  rw [qNum_exact b hd g,adj4_inverse _ (block_det_ne _ heR hr g),
    adj4_inverse _ (block_det_ne _ heO ho g),
    block_mul _ _ (even_mul heQ heD),block_mul _ _ heQ,
    block_mul _ _ (even_inv heR hr),
    ← ActualMixedCubic.block_inv _ heR hr,
    ← ActualMixedCubic.block_inv _ heO ho]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_assoc]
  module

private theorem offBlock_transpose (M : M8 (K:=K)) (g k : Fin 2) :
    blockAt M.transpose g k=(blockAt M k g).transpose := rfl

private theorem offBlock_right_even (A B : M8 (K:=K)) (he : even B)
    (g k : Fin 2) : blockAt (A*B) g k=blockAt A g k*block B k := by
  rw [blockAt_mul]
  fin_cases k
  · rw [off_zero B he 1 0 (by decide),mul_zero,add_zero]
    rfl
  · rw [off_zero B he 0 1 (by decide),mul_zero,zero_add]
    rfl

/-- The frozen odd donor Y has the source block orientation k,g
before transposition; its denominator is therefore indexed by g. -/
def fixedYNum (b : GraphBase K) (h g k : Fin 2) : M4 :=
  (blockAt (D b.physical (ActualNumerators.oddIndex h)) k g*
    adj4 (block (D b.physical 1) g)).transpose

theorem fixedYNum_exact (b : GraphBase K)
    (hd : (D b.physical 1).det≠0) (h g k : Fin 2) :
    fixedYNum b h g k=donorDen b g • blockAt (fixedY b h) g k := by
  have he := donor_even b.physical 1 (by decide)
  unfold fixedYNum fixedY donorDen
  rw [adj4_inverse _ (block_det_ne _ he hd g),Matrix.mul_smul,
    Matrix.transpose_smul,offBlock_transpose,
    offBlock_right_even _ _ (even_inv he hd),
    ← ActualMixedCubic.block_inv _ he hd]

end
end Brent.Paper2.Nonlinear.Receiving.Agent129ExactCross
