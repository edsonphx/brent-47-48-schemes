import Brent.Paper2.Nonlinear.CrossBoundaryClearing
import Brent.Paper2.Nonlinear.CrossPolynomialPhysicalData
import Brent.Paper2.Nonlinear.CrossBoundaryRootJet

/-! C195-G degree descent and the 160-column boundary interface.
The two graph roots are distinct from generic moving roots.
The outstanding input is the actual pole-cleared quadratic and its
graph and jet bindings; neither row equality is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossBoundary
open PhysicalSource ActualCrossReduction ActualNumerators
open ActualDonorCancellation
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphPoly (b : GraphBase K) : Polynomial K :=
  Polynomial.X^2+Polynomial.C (cg b.physical)*Polynomial.X-Polynomial.C b.A

theorem graphPoly_eval (b : GraphBase K) (x : K) :
    (graphPoly b).eval x=qscalar b x := by
  simp [graphPoly,qscalar,pow_two]

/-- Distinct zeros of the actual graph quadratic determine both
Vieta invariants. The root sum and product need not be independent
physical hypotheses of the degree-to-jet reduction. -/
theorem graph_vieta_of_zeros (b : GraphBase K) (l m : K)
    (hne : l≠m) (hl : qscalar b l=0) (hm : qscalar b m=0) :
    l+m= -cg b.physical ∧ l*m= -b.A := by
  change l*l+cg b.physical*l-b.A=0 at hl
  change m*m+cg b.physical*m-b.A=0 at hm
  have h : (l-m)*(l+m+cg b.physical)=0 := by
    linear_combination hl-hm
  have hs : l+m+cg b.physical=0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by linear_combination hs, by linear_combination l*hs-hl⟩

/-- Divisibility for each entry of the common numerator, once the
complementary-minor degree bound and the two graph zeros are proved. -/
theorem graph_factor (b : GraphBase K) (f : Polynomial K) (a d : K)
    (hne : a≠d) (ha : qscalar b a=0) (hd : qscalar b d=0)
    (hdeg : f.natDegree≤2) (hfa : f.eval a=0) (hfd : f.eval d=0) :
    ∃ k : K, f=graphPoly b*Polynomial.C k := by
  obtain ⟨k,hk⟩ := RulingDegree.quadratic f a d hne hdeg hfa hfd
  refine ⟨k,?_⟩
  -- The polynomial on the right is definitionally graphPoly.
  -- Use a single closing rewrite rather than a second tactic after rw.
  simpa only [graphPoly,RulingDegree.graph_quadratic a d (cg b.physical) b.A hne ha hd] using hk

/-- The derivative of the same polynomial along either graph-root jet
is -P(root) times the SAME constant. This uses the normalized
ruling parameter, with no differentiation at a generic root. -/
theorem graph_factor_derivative (b : GraphBase K) (f : Polynomial K)
    (k p l m : K) (hf : f=graphPoly b*Polynomial.C k)
    (hne : l≠m) (hs : l+m= -cg b.physical) :
    rootDot p l m*f.derivative.eval l= -(1+p*l)*k := by
  have he : f.derivative.eval l=(2*l+cg b.physical)*k := by
    rw [hf,Polynomial.derivative_mul]
    simp [graphPoly,Polynomial.derivative_pow,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_sub] <;> ring
  rw [he]
  have h := rootDot_equation p (cg b.physical) l m hne hs
  calc
    _ = ((2*l+cg b.physical)*rootDot p l m)*k := by ring
    _ = _ := by rw [show (2*l+cg b.physical)*rootDot p l m= -(1+p*l) by
      linear_combination h]

/-- The exact scalar interface for the sixteen ruling rows. The
jet-binding premises must come from the *same* degree-two numerator.
EL and EM are weighted coefficient derivatives, not generic residuals. -/
theorem ruling_from_common_quadratic (b : GraphBase K) (f : Polynomial K)
    (l m p EL EM : K) (hne : l≠m)
    (hs : l+m= -cg b.physical)
    (hl : qscalar b l=0) (hm : qscalar b m=0)
    (hdeg : f.natDegree≤2) (h0 : f.eval l=0) (h1 : f.eval m=0)
    (hpl : 1+p*l≠0) (hpm : 1+p*m≠0)
    (hL : rootDot p l m*f.derivative.eval l=(1+p*l)*EL)
    (hM : rootDot p m l*f.derivative.eval m=(1+p*m)*EM) :
    EL=EM := by
  obtain ⟨k,hk⟩ := graph_factor b f l m hne hl hm hdeg h0 h1
  have hleft := graph_factor_derivative b f k p l m hk hne hs
  have hright := graph_factor_derivative b f k p m l hk hne.symm
    (by simpa [add_comm] using hs)
  rw [hL] at hleft
  rw [hM] at hright
  have hleft' : EL= -k := by
    apply mul_left_cancel₀ hpl
    calc
      _ = -(1+p*l)*k := hleft
      _ = _ := by ring
  have hright' : EM= -k := by
    apply mul_left_cancel₀ hpm
    calc
      _ = -(1+p*m)*k := hright
      _ = _ := by ring
  exact hleft'.trans hright'.symm

/-- Same exact weighted derivative equality using only the two
distinct graph roots, with their Vieta sum derived rather than assumed. -/
theorem ruling_from_common_quadratic_of_roots (b : GraphBase K) (f : Polynomial K)
    (l m p EL EM : K) (hne : l≠m)
    (hl : qscalar b l=0) (hm : qscalar b m=0)
    (hdeg : f.natDegree≤2) (h0 : f.eval l=0) (h1 : f.eval m=0)
    (hpl : 1+p*l≠0) (hpm : 1+p*m≠0)
    (hL : rootDot p l m*f.derivative.eval l=(1+p*l)*EL)
    (hM : rootDot p m l*f.derivative.eval m=(1+p*m)*EM) :
    EL=EM :=
  ruling_from_common_quadratic b f l m p EL EM hne
    (graph_vieta_of_zeros b l m hne hl hm).1
    hl hm hdeg h0 h1 hpl hpm hL hM

/-- Row packing is exactly [left five monomials, right five
monomials], each with sixteen row-major entries. -/
def column (s : Fin 2) (k : Fin 5) (i : Fin 16) : Fin 160 :=
  ⟨80*s.val+16*k.val+i.val,by
    have hs := s.isLt
    have hk := k.isLt
    have hi := i.isLt
    omega⟩

def columnsEquiv : (Fin 2 × Fin 5 × Fin 16) ≃ Fin 160 where
  toFun x := column x.1 x.2.1 x.2.2
  invFun j := (⟨j.val/80,by have hj := j.isLt; omega⟩,
    ⟨j.val/16%5,by omega⟩,⟨j.val%16,by omega⟩)
  left_inv x := by
    rcases x with ⟨s,k,i⟩
    apply Prod.ext
    · apply Fin.ext
      change (80*s.val+16*k.val+i.val)/80=s.val
      have hs := s.isLt
      have hk := k.isLt
      have hi := i.isLt
      omega
    · apply Prod.ext <;> apply Fin.ext
      · change (80*s.val+16*k.val+i.val)/16%5=k.val
        have hk := k.isLt
        have hi := i.isLt
        omega
      · change (80*s.val+16*k.val+i.val)%16=i.val
        have hi := i.isLt
        omega
  right_inv j := by
    apply Fin.ext
    change 80*(j.val/80)+16*(j.val/16%5)+j.val%16=j.val
    omega

def packBoundary (a : Fin 2 → Fin 5 → Fin 16 → K) : Fin 160 → K :=
  fun j => let x := columnsEquiv.symm j; a x.1 x.2.1 x.2.2

@[simp] theorem pack_column (a : Fin 2 → Fin 5 → Fin 16 → K)
    (s : Fin 2) (k : Fin 5) (i : Fin 16) :
    packBoundary a (column s k i)=a s k i := by
  change (let x := columnsEquiv.symm (columnsEquiv (s,k,i));
    a x.1 x.2.1 x.2.2)=_
  rw [Equiv.symm_apply_apply]

theorem column_ch (s : Fin 2) (k : Fin 5) (i : Fin 16) :
    (column s k i).val/80=s.val := by
  have hs := s.isLt
  have hk := k.isLt
  have hi := i.isLt
  change (80*s.val+16*k.val+i.val)/80=s.val
  omega

theorem column_mon (s : Fin 2) (k : Fin 5) (i : Fin 16) :
    Fin.ofNat 5 ((column s k i).val/16)=k := by
  apply Fin.ext
  change ((80*s.val+16*k.val+i.val)/16)%5=k.val
  have hk := k.isLt
  have hi := i.isLt
  omega

theorem column_entry (s : Fin 2) (k : Fin 5) (i : Fin 16) :
    (column s k i).val%16=i.val := by
  have hi := i.isLt
  change (80*s.val+16*k.val+i.val)%16=i.val
  omega

/-- Exact sum reindexing for all operator rows. -/
theorem pack_sum (f : Fin 160 → K) :
    (∑ j,f j)=∑ s : Fin 2,∑ k : Fin 5,∑ i : Fin 16,f (column s k i) := by
  calc
    _ = ∑ x : Fin 2 × Fin 5 × Fin 16,f (column x.1 x.2.1 x.2.2) :=
      (Fintype.sum_equiv columnsEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]

theorem ruling_row_action (d : CrossCoefficient.Data K)
    (a : Fin 2 → Fin 5 → Fin 16 → K) (i : Fin 16) :
    (∑ j,CrossCoefficient.rulingRow d i j*packBoundary a j)=
      d.leftDet*a 0 0 i-d.rightDet*a 1 1 i := by
  let j0 := column 0 0 i
  let j1 := column 1 1 i
  have h0 : j0.val=i.val := by simp [j0,column]
  have h1 : j1.val=96+i.val := by rfl
  have hn : j0≠j1 := by
    intro h
    have he := congrArg Fin.val h
    rw [h0,h1] at he
    omega
  have hrow (j : Fin 160) : CrossCoefficient.rulingRow d i j =
      (if j=j0 then d.leftDet else 0)+(if j=j1 then -d.rightDet else 0) := by
    by_cases h : j=j0
    · subst j
      simp [CrossCoefficient.rulingRow,h0,hn]
    · by_cases h' : j=j1
      · subst j
        have hi : j1.val≠i.val := by omega
        simp [CrossCoefficient.rulingRow,hi,h1,hn.symm]
      · have hv0 : j.val≠i.val := fun e => h (Fin.ext (e.trans h0.symm))
        have hv1 : j.val≠96+i.val := fun e => h' (Fin.ext (e.trans h1.symm))
        simp [CrossCoefficient.rulingRow,h,h',hv0,hv1]
  simp_rw [hrow,add_mul,Finset.sum_add_distrib]
  simp [j0,j1,ite_mul,sub_eq_add_neg]

/-- Exact diagonal action, with the channel and monomial indices
matching CrossCoefficient.diagonalRow (not a transposed flattening). -/
theorem diagonal_row_action (d : CrossCoefficient.Data K)
    (a : Fin 2 → Fin 5 → Fin 16 → K) (s : Fin 2) (i : Fin 16) :
    (∑ j,CrossCoefficient.diagonalRow d
      (⟨16*s.val+i.val,by have hs := s.isLt; have hi := i.isLt; omega⟩ : Fin 32)
      j*packBoundary a j)=
      ∑ k : Fin 5,CrossCoefficient.mon d.diagonalC d.diagonalD k*a s k i := by
  rw [pack_sum]
  have hs : (16*s.val+i.val)/16=s.val := by have hi := i.isLt; omega
  have hi : (16*s.val+i.val)%16=i.val := by have hi := i.isLt; omega
  simp only [CrossCoefficient.diagonalRow,hs,hi,column_ch,column_entry,column_mon,
    pack_column]
  have hinner (t : Fin 2) (k : Fin 5) :
      (∑ j : Fin 16,(if s.val=t.val ∧ i.val=j.val then
        CrossCoefficient.mon d.diagonalC d.diagonalD k else 0)*a t k j)=
      if s=t then CrossCoefficient.mon d.diagonalC d.diagonalD k*a t k i else 0 := by
    by_cases ht : s=t
    · subst t
      simp only [true_and,← Fin.ext_iff,ite_mul,zero_mul,if_true]
      simp
    · have hvt : s.val≠t.val := fun e => ht (Fin.ext e)
      simp [ht,hvt]
  simp_rw [hinner]
  have hout (t : Fin 2) :
      (∑ k : Fin 5,if s=t then
        CrossCoefficient.mon d.diagonalC d.diagonalD k*a t k i else 0)=
      if s=t then ∑ k : Fin 5,
        CrossCoefficient.mon d.diagonalC d.diagonalD k*a t k i else 0 := by
    by_cases h : s=t <;> simp [h]
  simp_rw [hout]
  simp

/-- Actual determinant weights and actual graph-diagonal coordinates.
development contributor can instantiate these rows with first-jet coefficients only
after the moving-root transport is proved. -/
def physicalBoundaryData (b : GraphBase K) (l m : K) (g : Fin 2) :
    CrossCoefficient.Data K :=
  CrossPolynomialOperator.coefficientData
    (CrossPolynomialOperator.physicalData b l m) g 0 0

theorem physical_diagonal_coordinates (b : GraphBase K) (l m : K) (g : Fin 2) :
    (physicalBoundaryData b l m g).diagonalC=l/b.physical.A ∧
    (physicalBoundaryData b l m g).diagonalD=m/b.physical.A := by
  exact ⟨rfl,rfl⟩

end
end Brent.Paper2.Nonlinear.Receiving.CrossBoundary
