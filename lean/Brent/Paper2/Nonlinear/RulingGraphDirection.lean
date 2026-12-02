import Brent.Paper2.Nonlinear.RulingGraphAlgebra
import Brent.Paper2.Nonlinear.RulingGraphCoefficientData
import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.SourceGraphScalars
import Brent.Paper2.Nonlinear.GraphFrameDeterminants

/-! Exact common factors for the original two graph ruling coordinates.
Every physical definition is retained verbatim; the proof first keeps the
entries of the two-by-two graph matrix as independent scalars. -/
namespace Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
open PhysicalSource SourceAlternating
open GraphReflection DonorDivisionBoundary RulingGraphNumerator
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphSquare (p : Base K) : K :=
  (PhysicalSource.L p)^2+
    p.A*(p.A-p.T)^2*(p.T+1)^2*p.w^2*(p.z+2)^2

def prototype0 (p : Base K) : K := p.A*cgDen p*graphSquare p
def prototype1 (p : Base K) : K :=
  -PhysicalSource.L p*((p.w+p.z)*graphSquare p+4*p.A*p.T*p.w*G p)

/-- Graph ratio from the two actual scalar boundary coefficients. -/
def ratioNum (p : Base K) : K := ellN p
def ratioDen (p : Base K) : K := p.A*xN p*(lvN p+F p*(p.z+1))

def v0 (p : Base K) : K :=
  cgDen p*(ratioDen p*b0 p+p.A*ratioNum p*b1 p)
def v1 (p : Base K) : K :=
  cgDen p*(ratioDen p*b1 p+ratioNum p*b0 p)-
    cgNum p*ratioNum p*b1 p


theorem cgDen_entry (p : Base K) : cgDen p = -xN p := by
  simp [cgDen,xN,BN] <;> ring

theorem cgNum_entries (p : Base K) : cgNum p = BN p 1 1-BN p 0 0 := by
  simp [cgNum,BN,PhysicalSource.L] <;> ring

theorem determinant_entries (p : Base K) :
    dn p=BN p 0 0*BN p 1 1-p.A*(xN p)^2 := by
  have hupper : BN p 0 1=p.A*xN p := by
    simp [BN,xN] <;> ring
  change BN p 0 0*BN p 1 1-BN p 0 1*xN p=_
  rw [hupper]
  ring

theorem ratioNum_entries (p : Base K) :
    ratioNum p =
      -p.z*(BN p 0 0*(4*dn p*(p.z+1)^2-(hn p)^2*(p.z+2)^2)+
        4*dn p*hn p*(p.z+1)) := by
  simpa only [ratioNum,ellN,alphaN,betaN,aN,bN,F,hn,tr,pow_two] using
    (RulingGraphAlgebra.ratio_numerator (BN p 0 0) (BN p 1 1) (dn p) p.z)

theorem ratioDen_entries (p : Base K) :
    ratioDen p=p.A*xN p*p.z*
      (4*dn p*(p.z+1)^2-(hn p)^2*(p.z+2)^2) := by
  simpa only [ratioDen,lvN,F,pow_two,mul_assoc] using
    congrArg (fun t : K => p.A*xN p*t)
      (RulingGraphAlgebra.ratio_denominator (hn p) (dn p) p.z)

theorem b0_entries (p : Base K) :
    b0 p=p.A*xN p*(4*dn p*(p.z+1)^2-(hn p)^2*p.z^2) := by
  have hupper : BN p 0 1=p.A*xN p := by
    simp [BN,xN] <;> ring
  simp [RulingGraphNumerator.b0,tgNumer,jNumer,aNumer,bNumer,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,Fin.sum_univ_two,hupper,pow_two] <;> ring

theorem b1_entries (p : Base K) :
    b1 p=4*dn p*hn p*(p.z+1)-
      BN p 0 0*(4*dn p*(p.z+1)^2-(hn p)^2*p.z^2) := by
  simp [RulingGraphNumerator.b1,tgNumer,jNumer,aNumer,bNumer,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul,Fin.sum_univ_two,pow_two] <;> ring

theorem graphSquare_entries (p : Base K) :
    (p.w+p.z)^2*graphSquare p=(BN p 0 0)^2+p.A*(xN p)^2 := by
  simp [graphSquare,BN,xN] <;> ring

theorem prototype0_entries (p : Base K) :
    (p.w+p.z)^2*prototype0 p =
      -p.A*xN p*((BN p 0 0)^2+p.A*(xN p)^2) := by
  calc
    _ = -p.A*xN p*((p.w+p.z)^2*graphSquare p) := by
      rw [prototype0,cgDen_entry]
      ring
    _ = _ := by rw [graphSquare_entries]

theorem prototype1_entries (p : Base K) :
    (p.w+p.z)^2*prototype1 p =
      BN p 0 0*((BN p 0 0)^2-BN p 0 0*BN p 1 1+2*p.A*(xN p)^2) := by
  have h00 : BN p 0 0= -PhysicalSource.L p*(p.w+p.z) := rfl
  calc
    _ = BN p 0 0*((p.w+p.z)^2*graphSquare p-dn p) := by
      rw [prototype1,h00,SourceTangentAtZero.dn_physical]
      ring
    _ = BN p 0 0*((BN p 0 0)^2+p.A*(xN p)^2-
        (BN p 0 0*BN p 1 1-p.A*(xN p)^2)) := by
      rw [graphSquare_entries,determinant_entries]
    _ = _ := by ring

/-- The original graph coordinates share this exact factor without
requiring any graph denominator, determinant, or source parameter to be a unit. -/
theorem direction_factorization (p : Base K) :
    v0 p=p.z*(F p)^2*(p.w+p.z)^2*prototype0 p ∧
      v1 p=p.z*(F p)^2*(p.w+p.z)^2*prototype1 p := by
  have h := RulingGraphAlgebra.direction_factorization
    p.A (BN p 0 0) (BN p 1 1) (xN p) p.z
  dsimp only at h
  rw [← determinant_entries p] at h
  have ht : BN p 0 0+BN p 1 1=hn p := rfl
  rw [ht] at h
  have hf : 4*dn p*(p.z+1)^2-(hn p)^2*p.z*(p.z+2)=F p := by
    simp only [F,pow_two]
  rw [hf] at h
  rw [← ratioNum_entries p,← ratioDen_entries p,← b0_entries p,
    ← b1_entries p,← cgDen_entry p,← cgNum_entries p,
    ← prototype0_entries p,← prototype1_entries p] at h
  simpa only [v0,v1,mul_assoc] using h

theorem v0_factor (p : Base K) :
    v0 p=p.z*(F p)^2*(p.w+p.z)^2*prototype0 p :=
  (direction_factorization p).1

theorem v1_factor (p : Base K) :
    v1 p=p.z*(F p)^2*(p.w+p.z)^2*prototype1 p :=
  (direction_factorization p).2

/-- Only the four graph variables occur in this identity. -/
theorem graph_proportionality (p : Base K) :
    prototype0 p*v1 p=prototype1 p*v0 p := by
  rw [v0_factor,v1_factor]
  ring

end Brent.Paper2.Nonlinear.Receiving.RulingDeterminant
