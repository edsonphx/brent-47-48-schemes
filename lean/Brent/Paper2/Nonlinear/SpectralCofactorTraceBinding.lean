import Brent.Paper2.Nonlinear.SpectralCofactorSource

/-! Interpret the polynomial cofactor as the normalized spectral
trace only after the physical reference units have been introduced.
The two graph-only coefficient proportionalities are the exact
remaining algebraic certificate. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorTraceBinding
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualPureCubic ActualMixedCubic ActualSpectralTrace
open SpectralCofactorSource SpectralCofactorBilinear
open PhysicalReference (refR refU refJ0 weightedZ rulingRatio)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem omega_pf_relation (b : GraphBase K) (x : K) (g : Fin 2) :
    pf (block (Gfull b x) g)=
      (block (refR b x) g).det*pf (block (Om b.physical) g) := by
  have h : block (Gfull b x) g=
      (block (refR b x) g).transpose*block (Om b.physical) g*
        block (refR b x) g := by
    unfold Gfull
    rw [block_mul _ _ (even_mul (even_transpose (reference_even b x)) (omega_even _)),
      block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  rw [h]
  have he := pf_congruence (block (refR b x) g) (entries (block (Om b.physical) g))
  rw [← skew_of_transpose _ (omega_block_skew b g)] at he
  exact he

theorem omega_pf_common (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (hR : (refR b x).det≠0) :
    pf (block (Om b.physical) 0)=pf (block (Om b.physical) 1) := by
  have h := pfG_common b u x
  rw [omega_pf_relation b x 0,omega_pf_relation b x 1,
    show (block (refR b x) 0).det=(block (refR b x) 1).det
      from reference_balanced b u x] at h
  exact mul_left_cancel₀ (block_det_ne _ (reference_even b x) hR 1) h

theorem omega_pf_unit (b : GraphBase K) (hO : (Om b.physical).det≠0)
    (g : Fin 2) : pf (block (Om b.physical) g)≠0 := by
  have hd := block_det_ne _ (omega_even _) hO g
  have h := SkewProduct.pfaffian_square (entries (block (Om b.physical) g))
  rw [← skew_of_transpose _ (omega_block_skew b g),SmallDet.det4_eq] at h
  intro hz
  apply hd
  rw [h,hz,mul_zero]

theorem padj_inverse (O : M4 (K:=K)) (hs : O.transpose= -O)
    (hO : O.det≠0) : padj O=pf O • inv O := by
  have h := PfaffianAdjugate.left (entries O)
  rw [← skew_of_transpose O hs] at h
  change O*padj O=pf O • (1 : M4) at h
  have hh := congrArg (fun X : M4 (K:=K) => inv O*X) h
  rw [← mul_assoc,inv_left _ hO,one_mul,Matrix.mul_smul,mul_one] at hh
  exact hh

theorem inverse_L (b : GraphBase K) (x : K)
    (hR : (refR b x).det≠0) (hO : (Om b.physical).det≠0) :
    inv (Lfull b x)=inv (Om b.physical)*(inv (refR b x)).transpose := by
  apply inv_of_right
  have ht : (refR b x).transpose*(inv (refR b x)).transpose=1 := by
    rw [← Matrix.transpose_mul,inv_left _ hR,Matrix.transpose_one]
  unfold Lfull
  calc
    _ = (refR b x).transpose*(Om b.physical*inv (Om b.physical))*
        (inv (refR b x)).transpose := by noncomm_ring
    _ = _ := by rw [inv_right _ hO,mul_one,ht]

/-- The cofactor numerator agrees with the physical trace in each
block, including the two determinant denominators and the common
Omega Pfaffian. -/
theorem block_trace_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hO : (Om b.physical).det≠0)
    (hd : (D b.physical 1).det≠0) (hLy : (Lfull b y).det≠0)
    (g : Fin 2) :
    cofactorForm (block (Om b.physical) g) (block (weightedZ b) g)
      (adj4 (block (refR b x) g)) (adj4 (block (refR b y) g))=
      ((block (refR b x) g).det*(block (refR b y) g).det*
        pf (block (Om b.physical) g))*
        Matrix.trace (block (refU b y*refJ0 b x) g) := by
  have ex := block_det_ne _ (reference_even b x) hx g
  have ey := block_det_ne _ (reference_even b y) hy g
  have eo := block_det_ne _ (omega_even _) hO g
  have hU : block (refU b y) g=
      (inv (block (Om b.physical) g)*
        (inv (block (refR b y) g)).transpose)*block (weightedZ b) g := by
    rw [refU,cache_eq,cache_eq]
    change block (inv (Lfull b y)*weightedZ b) g=_
    rw [block_mul _ _ (even_inv (L_even b y) hLy),inverse_L b y hy hO,
      block_mul _ _ (even_inv (omega_even _) hO),block_transpose,
      ← block_inv _ (omega_even _) hO g,← block_inv _ (reference_even b y) hy g]
  have hJ : block (refJ0 b x) g=inv (block (refR b x) g) :=
    (block_inv _ (reference_even b x) hx g).symm
  rw [cofactorForm,adj4_inverse _ ex,adj4_inverse _ ey,
    padj_inverse _ (omega_block_skew b g) eo,Matrix.transpose_smul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [block_mul _ _ (PhysicalParityTransport.refU_even b u y hd hLy),hU,hJ,
    Matrix.trace_mul_comm
      ((inv (block (Om b.physical) g)*(inv (block (refR b y) g)).transpose)*
        block (weightedZ b) g) (inv (block (refR b x) g))]
  have hh : inv (block (refR b x) g)*inv (block (Om b.physical) g)*
      (inv (block (refR b y) g)).transpose*block (weightedZ b) g=
      inv (block (refR b x) g)*((inv (block (Om b.physical) g)*
      (inv (block (refR b y) g)).transpose)*block (weightedZ b) g) := by
    noncomm_ring
  rw [hh]
  ring

theorem trace_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hO : (Om b.physical).det≠0)
    (hd : (D b.physical 1).det≠0) (hLy : (Lfull b y).det≠0) :
    evaluate (physicalCoeff b) x y=
      ((block (refR b x) 0).det*(block (refR b y) 0).det*
        pf (block (Om b.physical) 0))*traceDiff (refU b y*refJ0 b x) := by
  rw [evaluate_binding,block_trace_binding b u x y hx hy hO hd hLy 0,
    block_trace_binding b u x y hx hy hO hd hLy 1]
  rw [← (show (block (refR b x) 0).det=(block (refR b x) 1).det
        from reference_balanced b u x),
      ← (show (block (refR b y) 0).det=(block (refR b y) 1).det
        from reference_balanced b u y),
      ← omega_pf_common b u x hx,traceDiff]
  ring

theorem ruling_trace (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hO : (Om b.physical).det≠0)
    (x y p : K) (hx : (refR b x).det≠0) (hy : (refR b y).det≠0)
    (hLy : (Lfull b y).det≠0)
    (h0 : physicalCoeff b 0 2=(cg b.physical+p*b.A)*physicalCoeff b 0 3)
    (h1 : physicalCoeff b 1 3=p*physicalCoeff b 0 3)
    (hm : x+y+cg b.physical+p*(x*y+b.A)=0) :
    traceDiff (refU b y*refJ0 b x)=0 := by
  have h := vanishes_on_ruling (physicalCoeff b)
    (physical_symmetry b u hd hc hr)
    (diagonal_zero _ (physical_diagonal b u hd hc hr))
    b.A (cg b.physical) p x y h0 h1 hm
  rw [trace_binding b u x y hx hy hO hd hLy] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero (block_det_ne _ (reference_even b x) hx 0)
      (block_det_ne _ (reference_even b y) hy 0)) (omega_pf_unit b hO 0))

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorTraceBinding
