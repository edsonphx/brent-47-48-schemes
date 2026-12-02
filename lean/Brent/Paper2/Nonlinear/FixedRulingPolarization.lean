import Brent.Paper2.Nonlinear.ActualMixedCubic

/-! Fixed-source complementary polarization. The determinant
derivative has only one receiver row. Subtract the donor row part,
whose paired derivative vanishes by the common donor determinant.
The remaining four diagonal cofactors are exact polynomials.
The graph ratio is the original boundary ratio, not a fitted root.

The independent integer-polynomial check separates the residual
after the common (s+r)(sr+1) factor into nine (s,r)-coefficients.
Each is divisible by the primitive graph ratio relation. The Lean
script below checks the unreduced identity, with denominators
cleared, by ring normalization; it does not import a zero receipt. -/
namespace Brent.Paper2.Nonlinear.Receiving.FixedRulingPolarization
open PhysicalSource ActualCubic CubicHomogeneousPolarization ActualPureCubic ActualMixedCubic
open CubicBalance ActualDonorCancellation
open RulingDeterminant
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rawPencil (b : Base K) : M4 (K:=K) :=
  ratioDen b • DonorPolynomial.P b 1-ratioNum b • DonorPolynomial.P b 0

def rawW (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (SourceEvenDet.recvWeight b)*rawPencil b

def rawR (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (DonorPolynomial.rowWeight b)*SourceEvenDet.recvP b 0

def rawD (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (SourceEvenDet.recvWeight b)*DonorPolynomial.P b 0

def delta (b : Base K) (i : Fin 4) : K :=
  SourceEvenDet.recvWeight b i*DonorPolynomial.graphPoly b 0 i-
    DonorPolynomial.rowWeight b i*SourceEvenDet.recvGraph b 0 i

def cof (b : Base K) (i : Fin 4) : K :=
  SmallDet.det3 ((rawW b).submatrix i.succAbove i.succAbove)

theorem rawR_split (b : Base K) :
    rawR b=rawD b+Matrix.diagonal (delta b) := by
  ext i j
  by_cases h : i=j <;>
    simp [rawR,rawD,delta,DonorPolynomial.P,SourceEvenDet.recvP,
      Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.add_apply,h] <;> ring

theorem homogeneous_add_left (A B C : M4 (K:=K)) :
    homogeneous (A+B) C=homogeneous A C+homogeneous B C := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem homogeneous_scale_right (a : K) (A B : M4 (K:=K)) :
    homogeneous A (a • B)=a^3*homogeneous A B := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem homogeneous_right_mul (A B C : M4 (K:=K)) :
    homogeneous (A*C) (B*C)=C.det*homogeneous A B := by
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  rw [homogeneous_extract]
  simp only [← Matrix.smul_mul,← Matrix.add_mul,Matrix.det_mul]
  rw [show (12 : K)*(C.det*homogeneous A B)=
    C.det*(12*homogeneous A B) by ring,homogeneous_extract]
  ring

theorem homogeneous_diag (a : Fin 4 → K) (B : M4 (K:=K)) :
    homogeneous (Matrix.diagonal a) B=
      ∑ i : Fin 4,a i*SmallDet.det3 (B.submatrix i.succAbove i.succAbove) := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.diagonal_apply,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem ratioNum_flip (b : Base K) : ratioNum (flip b)=ratioNum b := by rfl
theorem ratioDen_flip (b : Base K) : ratioDen (flip b)=ratioDen b := by rfl

theorem raw_donor_det (b : Base K) (t : K) :
    (DonorPolynomial.P b 0+t • rawPencil b).det=
      (DonorPolynomial.P (flip b) 0+t • rawPencil (flip b)).det := by
  have h (p : Base K) :
      DonorPolynomial.P p 0+t • rawPencil p=
        (1-t*ratioNum p) • DonorPolynomial.P p 0+
          (t*ratioDen p) • DonorPolynomial.P p 1 := by
    simp only [rawPencil,smul_sub,smul_smul,sub_smul,one_smul]
    abel
  rw [h b,h (flip b),ratioNum_flip,ratioDen_flip]
  exact SourceEvenDet.donor_poly b _ _

theorem raw_donor_polarization (b : Base K) :
    homogeneous (DonorPolynomial.P b 0) (rawPencil b)=
      homogeneous (DonorPolynomial.P (flip b) 0) (rawPencil (flip b)) := by
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  rw [homogeneous_extract,homogeneous_extract]
  simp only [show (DonorPolynomial.P b 0+rawPencil b)=
    DonorPolynomial.P b 0+(1 : K) • rawPencil b by simp,
    show (DonorPolynomial.P (flip b) 0+rawPencil (flip b))=
    DonorPolynomial.P (flip b) 0+(1 : K) • rawPencil (flip b) by simp]
  rw [raw_donor_det b 2,raw_donor_det b (-2),raw_donor_det b 1,raw_donor_det b (-1)]

theorem rawD_polarization (b : Base K) :
    homogeneous (rawD b) (rawW b)=homogeneous (rawD (flip b)) (rawW (flip b)) := by
  unfold rawD rawW
  rw [homogeneous_left_mul,homogeneous_left_mul,raw_donor_polarization] <;> rfl

/-- Exact six-variable polynomial certificate for the static
graph cofactor. No invertibility or specialized rank is assumed.
The cofactor identity is separated from all moving coordinates. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem diagonal_certificate (b : Base K) :
    (∑ i : Fin 4,delta b i*cof b i)=
      ∑ i : Fin 4,delta (flip b) i*cof (flip b) i := by
  simp [delta,cof,rawW,rawPencil,ratioNum,ratioDen,
    DonorDivisionBoundary.ellN,DonorDivisionBoundary.alphaN,
    DonorDivisionBoundary.betaN,DonorDivisionBoundary.aN,
    DonorDivisionBoundary.bN,DonorDivisionBoundary.xN,
    GraphReflection.lvN,GraphReflection.F,GraphReflection.hn,
    GraphReflection.dn,GraphReflection.BN,tr,det,
    DonorPolynomial.P,DonorPolynomial.rowWeight,
    DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
    DonorPolynomial.graphPoly,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
    SmallDet.det3,flip,k,G,G0,f,W,PhysicalSource.L,
    Matrix.diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem raw_polarization (b : Base K) :
    homogeneous (rawR b) (rawW b)=
      homogeneous (rawR (flip b)) (rawW (flip b)) := by
  rw [rawR_split,rawR_split,homogeneous_add_left,homogeneous_add_left,
    rawD_polarization,homogeneous_diag,homogeneous_diag]
  change _+(∑ i : Fin 4,delta b i*cof b i)=
    _+(∑ i : Fin 4,delta (flip b) i*cof (flip b) i)
  rw [diagonal_certificate]

def rowGauge (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (fun i => DonorPolynomial.rowScale b i/SourceEvenDet.recvWeight b i)

def colGauge (b : Base K) : M4 (K:=K) :=
  Matrix.diagonal (DonorPolynomial.colScale b)

theorem recvWeight_ne (b : Base K) (u : UnitOpen b) (i : Fin 4) :
    SourceEvenDet.recvWeight b i≠0 := by
  fin_cases i <;> simp [SourceEvenDet.recvWeight,u.z,u.G,u.w,u.wz]

theorem row_weight_relation (b : Base K) (i : Fin 4) :
    SourceEvenDet.recvRow b i*SourceEvenDet.recvWeight b i=
      (b.z*b.A*b.T*(b.A+1)*k b)*
        (DonorPolynomial.rowScale b i*DonorPolynomial.rowWeight b i) := by
  fin_cases i <;>
    simp [SourceEvenDet.recvRow,SourceEvenDet.recvWeight,
      DonorPolynomial.rowScale,DonorPolynomial.rowWeight] <;> ring

theorem physical_R_binding (b : Base K) (u : UnitOpen b) :
    receiver b 1=
      (-b.A⁻¹*(DonorPolynomial.denominator b)⁻¹) •
        (rowGauge b*rawR b*colGauge b) := by
  rw [SourceAffineBinding.rec1 b u]
  ext i j
  let f := b.z*b.A*b.T*(b.A+1)*k b
  have hf : f≠0 := by simp [f,u.z,u.A,u.T,u.A1,u.k]
  have hw := recvWeight_ne b u i
  have hd := DonorPolynomial.denominator_ne b u
  have hrow : SourceEvenDet.recvRow b i=
      f*(DonorPolynomial.rowScale b i/SourceEvenDet.recvWeight b i*
        DonorPolynomial.rowWeight b i) := by
    apply mul_right_cancel₀ hw
    calc
      _ = f*(DonorPolynomial.rowScale b i*DonorPolynomial.rowWeight b i) :=
        row_weight_relation b i
      _ = _ := by field_simp [hw] <;> ring
  have hden : SourceAffineBinding.recDen b=
      b.A*DonorPolynomial.denominator b*f := by
    unfold SourceAffineBinding.recDen SourceEvenDet.recvDen f
    ring
  simp only [rowGauge,rawR,colGauge,SourceAffineBinding.rec,
    SourceAffineBinding.col,SourceAlternating.p1,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  rw [hrow,hden]
  field_simp [u.A,hd,hf,hw] <;> ring

theorem physical_W_binding (b : Base K) (u : UnitOpen b) :
    ratioDen b • donor b 1-ratioNum b • donor b 0=
      (DonorPolynomial.denominator b)⁻¹ • (rowGauge b*rawW b*colGauge b) := by
  rw [SourceEvenDet.donor_factor b u 1,SourceEvenDet.donor_factor b u 0]
  ext i j
  simp [rowGauge,rawW,rawPencil,colGauge,Matrix.diagonal_mul,
    Matrix.mul_diagonal,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [recvWeight_ne b u i,DonorPolynomial.denominator_ne b u]
  <;> ring

/-- The same row and column gauges are used in both physical blocks.
Their common source denominator changes sign, which disappears
because the polarization has total degree four. -/
theorem cleared_physical_polarization (b : Base K) (u : UnitOpen b) :
    homogeneous (receiver b 1) (ratioDen b • donor b 1-ratioNum b • donor b 0)=
      homogeneous (receiver (flip b) 1)
        (ratioDen b • donor (flip b) 1-ratioNum b • donor (flip b) 0) := by
  have hh := physical_W_binding (flip b) u.flip
  rw [ratioDen_flip,ratioNum_flip] at hh
  rw [physical_R_binding b u,physical_W_binding b u,
    physical_R_binding (flip b) u.flip,hh]
  simp only [homogeneous_constant_scale,homogeneous_scale_right,
    homogeneous_right_mul,homogeneous_left_mul,DonorPolynomial.denominator_flip,
    inv_neg]
  have hr : rowGauge (flip b)=rowGauge b := rfl
  have hc : colGauge (flip b)=colGauge b := rfl
  rw [hr,hc,raw_polarization]
  change _=_
  ring

theorem ec_clear (b : GraphBase K) (u : GraphReflection.GraphOpen b) :
    (DonorDivisionBoundary.xN b.physical*GraphReflection.lvN b.physical)*Ec b=
      -ratioDen b.physical := by
  rw [GraphMixingObstruction.ec_factor b u,GraphReflection.gauge_lv b u]
  unfold ratioDen
  field_simp [u.oddScalar,u.refl,u.physical.z1] <;> ring

theorem ratio_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p : K) (hp : Ea b+p*Ec b=0) :
    p*ratioDen b.physical=ratioNum b.physical := by
  have ha : Ea b=DonorDivisionBoundary.ellN b.physical/
      (DonorDivisionBoundary.xN b.physical*GraphReflection.lvN b.physical) := by
    unfold Ea
    rw [DonorDivisionBoundary.boundary_a b u] <;> rfl
  have ha' : (DonorDivisionBoundary.xN b.physical*GraphReflection.lvN b.physical)*Ea b=
      ratioNum b.physical := by
    rw [ha]
    unfold ratioNum
    field_simp [DonorDivisionBoundary.xN_ne b u,u.oddScalar]
  linear_combination
    -(DonorDivisionBoundary.xN b.physical*GraphReflection.lvN b.physical)*hp+
      ha'+p*(ec_clear b u)

theorem ratio_den_unit (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hE : Ec b≠0) : ratioDen b.physical≠0 := by
  intro hz
  have h := ec_clear b u
  rw [hz,neg_zero] at h
  exact (mul_ne_zero (mul_ne_zero (DonorDivisionBoundary.xN_ne b u) u.oddScalar) hE) h

theorem actual_fixed_polarization (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p : K) (hp : Ea b+p*Ec b=0) (hE : Ec b≠0) :
    homogeneous (block (R b.physical 1) 0) (block (fixedPencil b p) 0)=
      homogeneous (block (R b.physical 1) 1) (block (fixedPencil b p) 1) := by
  have h := cleared_physical_polarization b.physical u.physical
  have ht := ratio_binding b u p hp
  let d := ratioDen b.physical
  have he (v : Base K) :
      ratioDen b.physical • donor v 1-ratioNum b.physical • donor v 0=
        d • (donor v 1-p • donor v 0) := by
    rw [← ht,smul_sub,smul_smul]
    change _=_
    rw [mul_comm p d]
  rw [he,he,homogeneous_scale_right,homogeneous_scale_right] at h
  have hh := mul_left_cancel₀ (pow_ne_zero 3 (ratio_den_unit b u hE)) h
  simpa only [fixedPencil,block_sub,block_smul,
    (block_receiver b.physical 1 (by decide)).1,
    (block_receiver b.physical 1 (by decide)).2,
    (block_donor b.physical 0 (by decide)).1,
    (block_donor b.physical 0 (by decide)).2,
    (block_donor b.physical 1 (by decide)).1,
    (block_donor b.physical 1 (by decide)).2] using hh

theorem actual_fixed_trace (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (p : K) (hp : Ea b+p*Ec b=0) (hE : Ec b≠0)
    (hW : (fixedPencil b p).det≠0) :
    traceDiff (inv (fixedPencil b p)*R b.physical 1)=0 := by
  apply trace_of_paired_homogeneous _ _
    (even_sub (donor_even _ _ (by decide)) (even_smul _ (donor_even _ _ (by decide))))
    hW
  · simpa only [fixedPencil,sub_eq_add_neg,neg_smul,one_smul,add_comm] using
      balanced_donor_pencil b.physical u.physical (-p) 1
  · exact actual_fixed_polarization b u p hp hE

end Brent.Paper2.Nonlinear.Receiving.FixedRulingPolarization
