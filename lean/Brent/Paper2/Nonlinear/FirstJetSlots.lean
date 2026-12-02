import Brent.Paper2.Nonlinear.FirstJetResolvent
import Brent.Paper2.PolyCertificate

/-! Original C195/odd-jet integer coefficient partition, expressed in
the existing reduced donor gauge. The four slots are r, s, sr², s²r,
in precisely the order used by the original Y files. We use the
actual polynomial words, not independently imported W or L data.

The integer extraction matrix is only a way to define the four
graph-only coefficient functions. The support theorem below is a
polynomial identity in the six independent coordinates; consequently
the extraction is not a numerical interpolation assumption. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetSlots

open PhysicalSource SourceAlternating SourceAffineBinding
open DonorDivisionWords DonorDivisionPolynomial
open DonorDivisionActualCoefficients GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def atDonor (p : Base K) (s r : K) : Base K := {p with s := s, r := r}

def slot (p : Base K) (j : Fin 4) : K :=
  ![p.r,p.s,p.s*p.r^2,p.s^2*p.r] j

def graphEntry (p : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := p.A; let T := p.T; let z := p.z; let w := p.w
  if h=0 then
    ![-A*w*(A-T)*(z+1)*f p,
      -A*w*(T+1)*(z+1),
      A*z*(z+1)*((T+1)^2*w*(z+2)-4*T),
      A*w*z*(A-T)*(T+1)*(z+1)*(z+2)]
  else if h=1 then
    ![(T+1)*(w+z)*(z+1)*W p,
      (A-T)*(w+z)*(z+1),
      -z*(A-T)*(T+1)*(w+z)*(z+1)*(z+2),
      -z*(z+1)*PhysicalSource.L p]
  else if h=2 then
    ![-A*w*(A+T)*f p,A*w*(T-1),
      -A*z*((T-1)^2*w*(z+2)-4*T*(z+1)^2),
      -A*w*z*(A+T)*(T-1)*(z+2)]
  else
    ![-(T-1)*(w+z)*W p,(A+T)*(w+z),
      -z*(A+T)*(T-1)*(w+z)*(z+2),
      -z*(PhysicalSource.L p+4*A*T*w*(z+2))]

theorem graphEntry_binding (p : Base K) (h i : Fin 4) :
    DonorPolynomial.graphPoly p h i=srUnit p*graphEntry p h i := by
  fin_cases h <;> fin_cases i <;>
    simp [DonorPolynomial.graphPoly,srUnit,graphEntry] <;> ring

theorem graphEntry_physical (p : Base K) (u : UnitOpen p) (h i : Fin 4) :
    donDen p*E p h i=
      DonorPolynomial.rowScale p i*DonorPolynomial.colScale p i*
        srUnit p*graphEntry p h i := by
  fin_cases h <;> fin_cases i <;>
    simp [donDen,DonorPolynomial.denominator,DonorPolynomial.graphDen,
      DonorPolynomial.rowScale,DonorPolynomial.colScale,graphEntry,
      sourceDen,srUnit,E,Eraw,columnSign,k] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.sr,u.sr1,u.G,u.wz,u.z2,u.w,u.z1] <;>
    ring

def m (p : Base K) (h : Fin 4) : Fin 4 → K :=
  let A := p.A; let T := p.T; let z := p.z; let w := p.w
  let v := (A+1)*k p*(w+z)*(z+2)
  let u := w*(A+1)*k p*(z+2)
  if h=0 then ![-(A-T)*G p,-A*(T+1),-v,0]
  else if h=1 then ![-(T+1)*G p,A-T,0,-u]
  else if h=2 then ![(A+T)*G p,-A*(T-1),-v,0]
  else ![-(T-1)*G p,-(A+T),0,u]

def Msum (p : Base K) (h i : Fin 4) : K :=
  DonorPolynomial.P p h i i+DonorPolynomial.P (flip p) h i i

/-- Exact common diagonal difference. The graph terms cancel under the
donor flip, including the corrected final odd diagonal entry. -/
theorem Msum_factor (p : Base K) (h i : Fin 4) :
    Msum p h i=4*p.s*p.r*(p.z+1)*m p h i := by
  fin_cases h <;> fin_cases i <;>
    simp [Msum,m,DonorPolynomial.P,DonorPolynomial.smallH,
      DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.rowWeight,DonorPolynomial.graphPoly,flip,flipT,k,G,G0,f,W,
      PhysicalSource.L] <;> ring

def Lword (p : Base K) (d : Fin 2) : M4 (K:=K) :=
  if d=0 then L0Red p else L1Red p

def zword (p : Base K) (d : Fin 2) (h : Fin 4) : M4 (K:=K) :=
  JRed p*Lword p d*DonorPolynomial.P p h

def Zsum (p : Base K) (d : Fin 2) (h i : Fin 4) : K :=
  zword p d h i i+zword (flip p) d h i i

/-- Integer projection of the four coefficient slots. No field division
or unknown inverse is needed. The four evaluations defining the
coefficient polynomials have fixed donor coordinates, but all four
graph coordinates remain independent. -/
def Zsamples (p : Base K) (d : Fin 2) (h i : Fin 4) : Fin 4 → K :=
  ![Zsum (atDonor p 1 1) d h i,
    Zsum (atDonor p 1 (-1)) d h i,
    Zsum (atDonor p 2 1) d h i,
    Zsum (atDonor p 1 2) d h i]

def projection : Matrix (Fin 4) (Fin 4) Int :=
  !![12,-4,-2,0;12,4,0,-1;-6,2,0,1;-6,-2,2,0]

def zslot (p : Base K) (d : Fin 2) (h i j : Fin 4) : K :=
  ∑ l : Fin 4, (projection j l : K)*Zsamples p d h i l

/-- The projection is exactly twelve times the inverse of the integer
evaluation matrix of s r² times the original four donor monomials.
This closed check is independent of the receiving coefficients. -/
theorem projection_exact :
    projection * (!![1,1,1,1;-1,1,1,-1;2,4,4,8;8,4,16,8] :
      Matrix (Fin 4) (Fin 4) Int)=12 • 1 := by
  decide

/-- Exact support of each of the 32 reduced parity-even words.
In particular every forbidden donor coefficient vanishes. This is
checked symbolically from the three actual polynomial matrices, not
deduced from the four extraction evaluations. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Zsum_slots (p : Base K) (d : Fin 2) (h i : Fin 4) :
    12*Zsum p d h i=p.s*p.r^2*∑ j : Fin 4,slot p j*zslot p d h i j := by
  fin_cases d <;> fin_cases h <;> fin_cases i <;>
    simp [Zsum,zword,Lword,zslot,Zsamples,projection,slot,atDonor,
      JRed,L0Red,L1Red,DonorPolynomial.P,DonorPolynomial.rowWeight,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,flip,flipT,G,G0,k,f,W,PhysicalSource.L,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.smul_apply,smul_eq_mul] <;>
    ring

def dslot (p : Base K) (j : Fin 4) : K :=
  ![(p.T+1)*RulingDeterminant.j5 p*RulingDeterminant.qq p,
    (p.A-p.T)*RulingDeterminant.j12 p*RulingDeterminant.pqMinus p,
    (p.A-p.T)*RulingDeterminant.j13 p*RulingDeterminant.pqPlus p,
    (p.T+1)*RulingDeterminant.j6 p*RulingDeterminant.pp p] j

theorem D_slots (p : Base K) :
    EtaDivisionData.etaDen p=∑ j : Fin 4,slot p j*dslot p j := by
  rw [FirstJetResolvent.archive_D]
  simp [RulingDeterminant.sourceSquareRoot,slot,dslot,Fin.sum_univ_succ]
  ring

def etaProjection : Matrix (Fin 4) (Fin 4) Int :=
  !![6,-2,-2,0;6,2,0,-2;-3,1,0,2;-3,-1,2,0]

def etaSamples (p : Base K) : Fin 4 → M2 (K:=K) :=
  ![etaNumer (atDonor p 1 1),etaNumer (atDonor p 1 (-1)),
    etaNumer (atDonor p 2 1),etaNumer (atDonor p 1 2)]

def etaSlot (p : Base K) (j : Fin 4) : M2 (K:=K) :=
  ∑ l : Fin 4, (etaProjection j l : K) • etaSamples p l

theorem eta_projection_exact :
    etaProjection * (!![1,1,1,1;-1,1,1,-1;1,2,2,4;2,1,4,2] :
      Matrix (Fin 4) (Fin 4) Int)=6 • 1 := by
  decide

/-- The same four donor slots, now for the actual archived eta numerator.
The graph polynomial entries f10/f16/f17/f18 remain opaque: they depend
only on A,T,z,w and so have exactly identical values in the four
coefficient evaluations. -/
theorem eta_slots (p : Base K) :
    (6 : K) • etaNumer p=∑ j : Fin 4, slot p j • etaSlot p j := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [etaNumer,etaSlot,etaSamples,etaProjection,slot,atDonor,
      EtaDivisionData.f10P,EtaDivisionData.f16P,EtaDivisionData.f17P,
      EtaDivisionData.f18P,Matrix.sum_apply,Matrix.smul_apply,
      Fin.sum_univ_succ,smul_eq_mul,G,G0,PhysicalSource.L] <;>
    ring

def ratioN (p : Base K) : K := RulingDeterminant.ratioNum p
def ratioD (p : Base K) : K := RulingDeterminant.ratioDen p
def scale0 (p : Base K) : K :=
  4*p.A^2*p.T*p.z*(p.z+2)*p.w*(p.w+p.z)*G p

theorem scale_factor (p : Base K) : scale p=p.r*scale0 p := by
  unfold scale scale0
  ring

def wslot (p : Base K) (h i j : Fin 4) : K :=
  ratioD p*(p.w+p.z)*zslot p 1 h i j-
    ratioN p*p.A*p.w*zslot p 0 h i j

def Wclear (p : Base K) (h : Fin 4) : M4 (K:=K) :=
  JRed p*((ratioD p*(p.w+p.z)) • L1Red p-
    (ratioN p*p.A*p.w) • L0Red p)*DonorPolynomial.P p h

def Wsum (p : Base K) (h i : Fin 4) : K :=
  Wclear p h i i+Wclear (flip p) h i i

theorem ratioN_flip (p : Base K) : ratioN (flip p)=ratioN p := rfl
theorem ratioD_flip (p : Base K) : ratioD (flip p)=ratioD p := rfl

theorem Wsum_linear (p : Base K) (h i : Fin 4) :
    Wsum p h i=ratioD p*(p.w+p.z)*Zsum p 1 h i-
      ratioN p*p.A*p.w*Zsum p 0 h i := by
  simp [Wsum,Wclear,Zsum,zword,Lword,ratioN_flip,ratioD_flip,flip,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem Wsum_slots (p : Base K) (h i : Fin 4) :
    12*Wsum p h i=p.s*p.r^2*∑ j : Fin 4,slot p j*wslot p h i j := by
  rw [Wsum_linear]
  have h0:=Zsum_slots p 0 h i
  have h1:=Zsum_slots p 1 h i
  simp only [Fin.sum_univ_succ] at h0 h1
  simp [wslot,Fin.sum_univ_succ]
  linear_combination (ratioD p*(p.w+p.z))*h1-
    (ratioN p*p.A*p.w)*h0

end Brent.Paper2.Nonlinear.Receiving.FirstJetSlots
