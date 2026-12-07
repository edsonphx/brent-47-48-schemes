import Brent.Paper2.Nonlinear.DonorCofactorData
import Brent.Paper2.Nonlinear.ReducedEvenPencilFactorization

/-! A common right source frame for all four original donor matrices.
The remaining coefficient matrices are bilinear in the source coordinates.
Every identity is polynomial, including where the source frame is singular. -/
namespace Brent.Paper2.Nonlinear.DonorSourceFrame
open PhysicalSource DonorPolynomial
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000

def sourceScale (b : Base K) : K := 2*b.A*b.T
def sourceFactor (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)
def parity (h : Fin 4) : K := if h.val<2 then 1 else -1

def left (b : Base K) : M4 (K := K) :=
  EvenPencilFrame.leftFrame (evenPencilFrame b)
def right (b : Base K) : M4 (K := K) :=
  EvenPencilFrame.rightFrame (evenPencilFrame b)
def cofactor (b : Base K) : M4 (K := K) :=
  EvenPencilFrame.rightCofactor (evenPencilFrame b)

def directions (b : Base K) (h : Fin 4) : Fin 4 → K :=
  if h=0 then evenPencilDirections b 1 0
  else if h=1 then evenPencilDirections b 0 1
  else if h=2 then ![1,0,b.A+b.T,b.A*(b.T-1)]
  else ![0,1,1-b.T,b.A+b.T]

def shift (b : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := b.A; let T := b.T; let z := b.z; let w := b.w
  if h=0 then
    ![-A*w*(A-T)*(z+1)*f b,
      -A*w*(T+1)*(z+1),
      A*z*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*(w+z)*(z+1)*W b,
      (A-T)*(w+z)*(z+1),
      -z*(A-T)*(T+1)*(w+z)*(z+1)*(z+2),
      -z*(z+1)*L b]
  else if h=2 then
    ![-A*w*(A+T)*f b,A*w*(T-1),
      -A*z*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*(z+2)]
  else
    ![-(T-1)*(w+z)*W b,(A+T)*(w+z),
      -z*(A+T)*(T-1)*(w+z)*(z+2),
      -z*(L b+4*A*T*w*(z+2))]

def reduced (b : Base K) (h : Fin 4) : M4 (K := K) :=
  sourceScale b •
    (Matrix.diagonal (rowWeight b)*left b*Matrix.diagonal (directions b h))-
  (parity h : K) • (Matrix.diagonal (shift b h)*cofactor (next b h))

theorem parity_square (h : Fin 4) : (parity h : K)*(parity h : K)=1 := by
  by_cases hh : h.val<2 <;> simp [parity,hh]

theorem sourceScale_next (b : Base K) (h : Fin 4) :
    sourceScale (next b h)=sourceScale b := by
  unfold next
  split <;> rfl

theorem sourceFactor_next (b : Base K) (h : Fin 4) :
    sourceFactor (next b h)=parity h*sourceFactor b := by
  by_cases hh : h.val<2 <;>
    simp [next,parity,hh,sourceFactor,PhysicalSource.flip] <;> ring

/-- The original odd column signs turn the T-flipped frame into
the original source-flipped right frame. No scalar is inverted. -/
theorem right_flipT (b : Base K) :
    right (flipT b)*Matrix.diagonal (![-1,-1,1,-1] : Fin 4 → K)=
      Matrix.diagonal (![1,1,1,-1] : Fin 4 → K)*right (flip b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [right,EvenPencilFrame.rightFrame,evenPencilFrame,PhysicalSource.flip,flipT,k,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply] <;> ring

/-- The reverse product of the explicit frame cofactor quotient. -/
theorem cofactor_right (b : Base K) :
    cofactor b*right b=(sourceScale b*sourceFactor b) • (1 : M4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cofactor,right,EvenPencilFrame.rightFrame,EvenPencilFrame.rightCofactor,
      evenPencilFrame,sourceScale,sourceFactor,k,Matrix.mul_apply,
      Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four] <;> ring

theorem right_det (b : Base K) :
    (right b).det=(sourceScale b)^2*(sourceFactor b)^2 := by
  rw [right,EvenPencilFrame.rightFrame_det,evenPencilFrame_energy]
  simp only [sourceScale,sourceFactor]
  ring

theorem right_det_next (b : Base K) (h : Fin 4) :
    (right (next b h)).det=(sourceScale b)^2*(sourceFactor b)^2 := by
  rw [right_det,sourceScale_next,sourceFactor_next,mul_pow]
  have hs : (parity h : K)^2=1 := by
    simpa only [pow_two] using (parity_square (K := K) h)
  rw [hs,one_mul]

set_option maxHeartbeats 2000000 in
theorem smallH_factor (b : Base K) (h : Fin 4) :
    smallH b h=left b*Matrix.diagonal (directions b h)*right (next b h) := by
  fin_cases h
  · simpa [smallH,next,directions,left,right] using reduced_even_two_sided b 1 0
  · simpa [smallH,next,directions,left,right] using reduced_even_two_sided b 0 1
  · ext i j
    -- Expand the outer multiplication only, then collapse the diagonal
    -- product before expanding any concrete four-dimensional entries.
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [smallH,smallH0,smallH1,next,directions,left,right,
        EvenPencilFrame.leftFrame,EvenPencilFrame.rightFrame,evenPencilFrame,
        PhysicalSource.flip,flipT,k,Matrix.mul_apply,Matrix.mul_diagonal,
        Matrix.vecMul,dotProduct,Matrix.of_apply,Fin.sum_univ_four] <;> ring
  · ext i j
    -- Expand the outer multiplication only, then collapse the diagonal
    -- product before expanding any concrete four-dimensional entries.
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [smallH,smallH0,smallH1,next,directions,left,right,
        EvenPencilFrame.leftFrame,EvenPencilFrame.rightFrame,evenPencilFrame,
        PhysicalSource.flip,flipT,k,Matrix.mul_apply,Matrix.mul_diagonal,
        Matrix.vecMul,dotProduct,Matrix.of_apply,Fin.sum_univ_four] <;> ring

theorem graphPoly_factor (b : Base K) (h : Fin 4) :
    graphPoly b h=sourceFactor b • shift b h := by
  ext i
  fin_cases h <;> fin_cases i <;>
    simp [graphPoly,sourceFactor,shift,smul_eq_mul] <;> ring

theorem coefficient_matrix (b : Base K) (h : Fin 4) :
    P b h=Matrix.diagonal (rowWeight b)*smallH b h-
      sourceFactor b • Matrix.diagonal (shift b h) := by
  ext i j
  have hg := congrFun (graphPoly_factor b h) i
  simp only [Pi.smul_apply,smul_eq_mul] at hg
  by_cases hij : i=j
  · subst j
    simp [P,Matrix.diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hg]
  · simp [P,Matrix.diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hij]

/-- All four original donor matrices share the right frame at their
original parity destination; the source scale is retained explicitly. -/
theorem coefficient_factor (b : Base K) (h : Fin 4) :
    sourceScale b • P b h=reduced b h*right (next b h) := by
  have hc : cofactor (next b h)*right (next b h)=
      (sourceScale b*parity h*sourceFactor b) • (1 : M4) := by
    simpa only [sourceScale_next,sourceFactor_next,mul_assoc] using
      cofactor_right (next b h)
  have hs : (parity h : K)*(sourceScale b*parity h*sourceFactor b)=
      sourceScale b*sourceFactor b := by
    calc
      _ = ((parity h : K)*parity h)*(sourceScale b*sourceFactor b) := by ring
      _ = _ := by rw [parity_square,one_mul]
  symm
  calc
    _ = sourceScale b •
        (Matrix.diagonal (rowWeight b)*
          (left b*Matrix.diagonal (directions b h)*right (next b h)))-
      (parity h : K) • (Matrix.diagonal (shift b h)*
        (cofactor (next b h)*right (next b h))) := by
      simp only [reduced,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc]
    _ = sourceScale b • (Matrix.diagonal (rowWeight b)*smallH b h)-
      (parity h : K) • (Matrix.diagonal (shift b h)*
        ((sourceScale b*parity h*sourceFactor b) • (1 : M4))) := by
      rw [← smallH_factor,hc]
    _ = sourceScale b •
        (Matrix.diagonal (rowWeight b)*smallH b h-
          sourceFactor b • Matrix.diagonal (shift b h)) := by
      simp only [Matrix.mul_smul,Matrix.mul_one,smul_sub,← mul_smul,hs]
    _ = sourceScale b • P b h := by rw [← coefficient_matrix]

end Brent.Paper2.Nonlinear.DonorSourceFrame
