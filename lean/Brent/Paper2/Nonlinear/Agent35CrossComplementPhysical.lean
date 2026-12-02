import Brent.Paper2.Nonlinear.Agent35CrossComplementPolynomial
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryClearing
import Brent.Paper2.Nonlinear.NormalizedPairing

/-! Actual fixed-source gauge of C195-G. All definitions are in the
physical graph source; there is no choice of a fitted polynomial.
The four-dimensional determinant is kept separate from the pivot,
the root separation and the Gram Pfaffian. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualMixedCubic ActualAffineInverse ActualDonorCancellation
open ActualCrossReduction
open PhysicalReference (refR refU refJ0 refJ1 refB weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def fixedGauge (b : GraphBase K) : M8 :=
  inv (R b.physical 1)*inv (Om b.physical)

def fixedK (b : GraphBase K) : M8 :=
  Q b*D b.physical 1*fixedGauge b

def fixedY (b : GraphBase K) (h : Fin 2) : M8 :=
  (D b.physical (ActualNumerators.oddIndex h)*inv (D b.physical 1)).transpose

def fixedV (b : GraphBase K) (y : K) (h : Fin 2) : M8 :=
  V b y h*inv (D b.physical 1)

def blockF (b : GraphBase K) (x : K) (g : Fin 2) : K :=
  (block (shift (X b) x) g).det

theorem gauge_even (b : GraphBase K)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0) :
    even (fixedGauge b) :=
  even_mul (even_inv (receiver_even _ _ (by decide)) hR)
    (even_inv (omega_even _) hO)

theorem fixedK_even (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0) :
    even (fixedK b) :=
  even_mul (even_mul (even_Q b hd) (donor_even _ _ (by decide)))
    (gauge_even b hR hO)

theorem fixedK_unit (b : GraphBase K) (hd : (D b.physical 1).det≠0)
    (hQ : (Q b).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) : (fixedK b).det≠0 := by
  unfold fixedK fixedGauge
  simp only [Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hQ hd)
    (mul_ne_zero (inv_det_ne _ hR) (inv_det_ne _ hO))

theorem receiver_fixed_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h : Fin 4) :
    R b.physical h*fixedGauge b=
      inv (Om b.physical)*(D b.physical h*inv (D b.physical 1)).transpose := by
  unfold fixedGauge
  rw [← mul_assoc, NormalizedPairing.all_normalized b.physical u
    _ _ _ (inv_right _ hd) (inv_right _ hR) (inv_left _ hO) h]
  calc
    _ = inv (Om b.physical)*(D b.physical h*inv (D b.physical 1)).transpose*
        (Om b.physical*inv (Om b.physical)) := by noncomm_ring
    _ = _ := by rw [inv_right _ hO,mul_one]

theorem gauge_congruence (b : GraphBase K)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0) :
    fixedK b= -(fixedGauge b).transpose*weightedZ b*fixedGauge b := by
  have h1 : R b.physical 1*fixedGauge b=inv (Om b.physical) := by
    rw [fixedGauge,← mul_assoc,inv_right _ hR,one_mul]
  have h2 := congrArg Matrix.transpose (inv_right (Om b.physical) hO)
  rw [Matrix.transpose_mul,PhysicalReference.omega_skew,Matrix.transpose_one,
    Matrix.mul_neg] at h2
  have h3 : (inv (Om b.physical)).transpose*Om b.physical=-(1 : M8 (K:=K)) := by
    exact neg_eq_iff_eq_neg.mp h2
  have h4 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul] at h4
  unfold fixedK weightedZ
  rw [cache_eq]
  calc
    _ = -(1 : M8 (K:=K))*(-(Q b*D b.physical 1*fixedGauge b)) := by
      simp
    _ = -((inv (Om b.physical)).transpose*Om b.physical)*
        (Q b*D b.physical 1*fixedGauge b) := by rw [h3]; simp
    _ = _ := by rw [← h4]; noncomm_ring

theorem fixedK_block_skew (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (g : Fin 2) :
    (block (fixedK b) g).transpose= -block (fixedK b) g := by
  have hg := gauge_even b hR hO
  have hz := Z_even b u hd
  have hn : block (fixedK b) g=
      -(block (fixedGauge b) g).transpose*block (weightedZ b) g*
        block (fixedGauge b) g := by
    rw [gauge_congruence b hR hO]
    rw [show -(fixedGauge b).transpose=(-1 : K) • (fixedGauge b).transpose by simp,
      block_mul _ _ (even_mul (even_smul _ (even_transpose hg)) hz),
      block_mul _ _ (even_smul _ (even_transpose hg)),block_smul,
      block_transpose]
    simp
  rw [hn,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_neg,
    Matrix.transpose_transpose,Z_block_skew b u hd hc hr g]
  noncomm_ring

/-- Exactly the reference block determinant divided by det R1.
The equality is polynomial in x, even away from the graph roots. -/
theorem blockF_receiver (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (x : K) (g : Fin 2) :
    (block (refR b x) g).det=(block (R b.physical 1) g).det*blockF b x g := by
  have h := congrArg (fun A : M8 (K:=K) => (block A g).det)
    (PhysicalReference.reference_linear b u hd x)
  rw [block_mul _ _ (even_transpose (reference_even b x)),
    block_mul _ _ (even_mul (even_transpose (receiver_even _ _ (by decide))) (omega_even _)),
    block_mul _ _ (even_transpose (receiver_even _ _ (by decide))),
    ] at h
  simp only [block_transpose,Matrix.det_mul,Matrix.det_transpose] at h
  apply mul_right_cancel₀ (block_det_ne _ (omega_even _) hO g)
  unfold blockF
  linear_combination h

theorem shifted_block (b : GraphBase K) (x : K) (g : Fin 2) :
    block (shift (X b) x) g=block (X b) g+x • (1 : M4 (K:=K)) := by
  rw [shift,block_add,block_smul,block_one]

theorem fixedV_affine (b : GraphBase K) (y : K) (h : Fin 2) :
    fixedV b y h=fixedV b 0 h+y • (E b h*inv (D b.physical 1)) := by
  simp only [fixedV,V,zero_smul,zero_add,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul]
  abel

/-- One polynomial per off-diagonal block, with both even blocks
taken from the same fixed physical source. The orientation g,k is
the orientation of blockAt and not an independent root choice. -/
def actualAxisData (b : GraphBase K) (h g k : Fin 2) : AxisData K where
  A := block (X b) g
  Ar := block (X b) k
  O := block (Om b.physical) g
  Z := block (fixedK b) g
  Oi := inv (block (Om b.physical) g)
  Zi := inv (block (fixedK b) g)
  Or := block (Om b.physical) k
  Zr := block (fixedK b) k
  Oir := inv (block (Om b.physical) k)
  Zir := inv (block (fixedK b) k)
  Y := blockAt (fixedY b h) g k
  V0 := blockAt (fixedV b 0 h) g k
  V1 := blockAt (E b h*inv (D b.physical 1)) g k
  rho := pf (block (fixedK b) g)*pf (block (Om b.physical) g)
  ea := Ea b
  ec := Ec b

def actualCommonPoly (b : GraphBase K) (h g k : Fin 2) :
    Matrix (Fin 4) (Fin 4) (Polynomial K) :=
  commonPoly (actualAxisData b h g k) (rulingRatio b)
    (-(cg b.physical+b.A*rulingRatio b))

theorem actualCommonPoly_degree (b : GraphBase K) (h g k : Fin 2)
    (i j : Fin 4) : (actualCommonPoly b h g k i j).natDegree≤2 :=
  commonPoly_degree _ _ _ _ _

/-- The physical source satisfies the hypotheses of the exact
complementary-minor polynomial identity in both root orders.
This binds equation (5), not yet its equality to the reduced
cross coefficient of equation (4). -/
theorem actualCommonPoly_archive {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h g k : Fin 2) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      rulingD (rulingRatio b) l • archiveExpression (actualAxisData b h g k) l m := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hu := fixedK_unit b hd o.Qunit hR hO
  have he := fixedK_even b hd hR hO
  unfold actualCommonPoly
  apply commonPoly_archive
  · have hh := (actual_ruling_roots b v l m o.p0 o.sum o.prod).1
    unfold rulingD rulingN at hh
    linear_combination hh
  · exact actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  · change (block (X b) g+l • (1 : M4 (K:=K))).det≠0
    rw [← shifted_block]
    exact block_det_ne _ (shift_even b hd l) o.shiftL g
  · change (block (X b) k+l • (1 : M4 (K:=K))).det≠0
    rw [← shifted_block]
    exact block_det_ne _ (shift_even b hd l) o.shiftL k
  · change (block (Om b.physical) g).transpose = -block (Om b.physical) g
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  · exact fixedK_block_skew b o.graph.physical hd hc o.r hR hO k
  · exact inv_right _ (block_det_ne _ (omega_even _) hO g)
  · exact inv_left _ (block_det_ne _ he hu k)

theorem actualCommonPoly_both {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h g k : Fin 2) :
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      rulingD (rulingRatio b) l • archiveExpression (actualAxisData b h g k) l m ∧
    (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=
      rulingD (rulingRatio b) m • archiveExpression (actualAxisData b h g k) m l :=
  ⟨actualCommonPoly_archive o hR hO h g k,
    actualCommonPoly_archive o.swapped hR hO h g k⟩

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
