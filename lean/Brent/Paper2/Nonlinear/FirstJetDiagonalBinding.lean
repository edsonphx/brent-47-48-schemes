import Brent.Paper2.Nonlinear.FirstJetDiagonalRemainder
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderBinding
import Brent.Paper2.Nonlinear.FirstJetEtaWeight

/-! Exact binding of the compact odd remainder to the original diagonal
coefficient total. Source and graph factors are multiplied through;
the vanishing trace boundary is retained explicitly. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionPolynomial DonorResolventSourcePolynomial DonorResolventSourceDegree
open FirstJetSlots FirstJetCoefficient FirstJetCrossPolynomial FirstJetCrossQuotient
open FirstJetTraceEta FirstJetCrossRemainder
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def etaDiagonal (p : Base K) (i : Fin 4) : K :=
  graphEntry p 3 i*(oddEta p 0 i i-oddEta (flip p) 0 i i)-
    graphEntry p 2 i*(oddEta p 1 i i-oddEta (flip p) 1 i i)

theorem etaDiagonal_factor (p : Base K) (i : Fin 4) :
    etaDiagonal p i=
      (p.A^2*DonorDivisionBoundary.xN p*dn p*lvN p*p.z)*remainder p i := by
  have hA : (flip p).A=p.A := rfl
  have hz : (flip p).z=p.z := rfl
  have hx : DonorDivisionBoundary.xN (flip p)=DonorDivisionBoundary.xN p := rfl
  have hd : dn (flip p)=dn p := rfl
  have hl : lvN (flip p)=lvN p := rfl
  simp only [etaDiagonal,oddEta_factor,Matrix.smul_apply,smul_eq_mul,
    hA,hz,hx,hd,hl,remainder]
  ring

theorem reducedW_diagonal (p : Base K) (h i : Fin 4) :
    12*p.r*(reducedW p h i i-reducedW (flip p) h i i)=
      p.s*p.r^2*Wtotal p h i := by
  have hw (q : Base K) (k : Fin 4) : Wclear q k=q.r • reducedW q k :=
    DonorResolventSourcePolynomial.weighted_word_factor q _ _ _
  have hh := Wsum_slots p h i
  rw [Wsum,hw p h,hw (flip p) h] at hh
  simp only [Matrix.smul_apply,smul_eq_mul] at hh
  change 12*(p.r*reducedW p h i i+(-p.r)*reducedW (flip p) h i i)=
    p.s*p.r^2*Wtotal p h i at hh
  linear_combination hh

theorem total_eta_binding (p : Base K) (i : Fin 4) :
    p.s*p.r^2*(p.z+1)*total p i=
      6*p.r*F p*traceM p*etaDiagonal p i := by
  have hw0 := reducedW_diagonal p 2 i
  have hw1 := reducedW_diagonal p 3 i
  have hm0 := Msum_factor p 2 i
  have hm1 := Msum_factor p 3 i
  change DonorPolynomial.P p 2 i i+DonorPolynomial.P (flip p) 2 i i=
    4*p.s*p.r*(p.z+1)*m p 2 i at hm0
  change DonorPolynomial.P p 3 i i+DonorPolynomial.P (flip p) 3 i i=
    4*p.s*p.r*(p.z+1)*m p 3 i at hm1
  have hY (h : Fin 2) : Ytotal p i h=
      6*(graphEntry p 3 i*etaPart p 0 h-graphEntry p 2 i*etaPart p 1 h) := by
    simpa only [etaPart] using FirstJetPhysical.Ytotal_binding p i h
  have hA : (flip p).A=p.A := rfl
  have hz : (flip p).z=p.z := rfl
  have hN : NN (flip p)=NN p := rfl
  have hS : scale0 (flip p)=scale0 p := rfl
  have hx : DonorDivisionBoundary.xN (flip p)=DonorDivisionBoundary.xN p := rfl
  have hl : lvN (flip p)=lvN p := rfl
  have hc : cgDen (flip p)=cgDen p := rfl
  have hJ : Jgraph (flip p)=Jgraph p := rfl
  have he : etaPart (flip p)= -etaPart p := by
    simp only [etaPart,hN,hJ,SourceEtaParity.etaNumer_flip,Matrix.mul_neg]
  simp [total,sumM,Fin.sum_univ_two,hY,Ltotal_factor,etaDiagonal,oddEta,mix,
    etaLinear_flip,hA,hz,hN,hS,hx,hl,hc,ratioD_flip,he,kWeight,oddIndex,
    Matrix.neg_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  linear_combination
    -(p.A^2*(p.z+1)^2*F p*cgDen p*traceM p*
      (graphEntry p 3 i*adj (NN p) 0 0-graphEntry p 2 i*adj (NN p) 1 0))*hw0-
    (p.A^2*(p.z+1)^2*F p*cgDen p*traceM p*
      (graphEntry p 3 i*adj (NN p) 0 1-graphEntry p 2 i*adj (NN p) 1 1))*hw1+
    (6*p.r*F p*traceM p*scale0 p*
      (2*ratioD p*(graphEntry p 3 i*etaPart p 0 0-graphEntry p 2 i*etaPart p 1 0)-
       p.A*lvN p*DonorDivisionBoundary.xN p*etaLinearForm p*
         (graphEntry p 3 i*adj (NN p) 0 0-graphEntry p 2 i*adj (NN p) 1 0)))*hm0+
    (6*p.r*F p*traceM p*scale0 p*
      (2*ratioD p*(graphEntry p 3 i*etaPart p 0 1-graphEntry p 2 i*etaPart p 1 1)-
       p.A*lvN p*DonorDivisionBoundary.xN p*etaLinearForm p*
         (graphEntry p 3 i*adj (NN p) 0 1-graphEntry p 2 i*adj (NN p) 1 1)))*hm1

/-- This identity has no nonvanishing premise, including for the source. -/
theorem total_binding (p : Base K) (i : Fin 4) :
    p.s*p.r^2*(p.z+1)*total p i=
      (6*p.r*F p*traceM p*p.A^2*DonorDivisionBoundary.xN p*dn p*lvN p*p.z)*
        remainder p i := by
  rw [total_eta_binding,etaDiagonal_factor]
  ring

theorem total_zero_of_remainder (p : Base K) (i : Fin 4)
    (hs : p.s≠0) (hr : p.r≠0) (hz : p.z+1≠0) (he : remainder p i=0) :
    total p i=0 := by
  have h := total_binding p i
  rw [he,mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (mul_ne_zero hs (pow_ne_zero 2 hr)) hz)

/-- The original coefficient functions contain only graph coordinates. -/
theorem coefficient_sourceAt (p : Base K) (s r : K) (i j : Fin 4) :
    coefficient (sourceAt p s r) i j=coefficient p i j := rfl

theorem total_source_coefficients (p : Base K) (s r : K) (i : Fin 4) :
    total (sourceAt p s r) i=
      r*coefficient p i 0+s*coefficient p i 1+
        s*r^2*coefficient p i 2+s^2*r*coefficient p i 3 := by
  rw [total_coefficient]
  simp_rw [coefficient_sourceAt]
  simp [slot,sourceAt,Fin.sum_univ_four]

/-- Both original trace polynomials vanish on the omitted graph boundary. -/
theorem trace_zero_of_z_add_one_eq_zero (p : Base K) (hz : p.z+1=0) :
    traceM p=0 ∧ Ltotal p=0 := by
  have hm : traceM p=0 := by
    rw [FirstJetTraceFactors.traceM_factor]
    simp only [hz,mul_zero,zero_mul]
  refine ⟨hm,?_⟩
  rw [Ltotal_factor,hm]
  ring

theorem coefficient_zero_of_z_add_one_eq_zero (p : Base K) (i j : Fin 4)
    (hz : p.z+1=0) : coefficient p i j=0 := by
  have hm := (trace_zero_of_z_add_one_eq_zero p hz).1
  have hn : ellNum p j=0 := by
    rw [ellNum_factor,hm]
    ring
  simp [coefficient,hm,hn]

/-- The same four original source slots are recovered by the integer
projection already used for eta. Only the fixed integer six is cancelled. -/
theorem coefficient_zero_of_samples (p : Base K) (i j : Fin 4)
    (h0 : total (sourceAt p 1 1) i=0)
    (h1 : total (sourceAt p 1 (-1)) i=0)
    (h2 : total (sourceAt p 2 1) i=0)
    (h3 : total (sourceAt p 1 2) i=0) : coefficient p i j=0 := by
  rw [total_source_coefficients] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have hj : (6 : K)*coefficient p i j=0 := by
    fin_cases j
    · linear_combination 6*h0-2*h1-2*h2
    · linear_combination 6*h0+2*h1-2*h3
    · linear_combination -3*h0+h1+2*h3
    · linear_combination -3*h0-h1+2*h2
  exact (mul_eq_zero.mp hj).resolve_left (by norm_num)

end Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
