import Brent.Paper2.Nonlinear.Agent64OddPivotClosure

/-! Agent 50: exact fixed-source obstruction for quadratic ruling.
The earlier sufficient condition K2 = Q² C imposes double graph-root
vanishing. The actual two-chart comparison only needs invariance of
K2(x)/D(x)² under the companion involution. For degree at most four
its antisymmetric numerator has just two fixed-source coefficients.
No specialization, derivative, or modular vanishing is used here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent86UltimateClosure
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualCrossReduction ActualAffineInverse CubicBalance
open PhysicalReference (rulingRatio)
open Agent42OddDivisibility (source_f_binding blocks_agree)
noncomputable section

section Scalar
variable {F : Type*} [Field F]

def eval4 (f : Polynomial F) (x : F) : F :=
  f.coeff 0+x*f.coeff 1+x^2*f.coeff 2+x^3*f.coeff 3+x^4*f.coeff 4

theorem eval4_eq (f : Polynomial F) (h : f.natDegree≤4) (x : F) :
    f.eval x=eval4 f x := by
  let g : Polynomial F :=
    Polynomial.C (f.coeff 0)+Polynomial.C (f.coeff 1)*Polynomial.X+
    Polynomial.C (f.coeff 2)*Polynomial.X^2+
    Polynomial.C (f.coeff 3)*Polynomial.X^3+
    Polynomial.C (f.coeff 4)*Polynomial.X^4
  have hg : f=g := by
    ext k
    by_cases hk : k<5
    · interval_cases k <;>
        simp [g,Polynomial.coeff_add,Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
    · have hz : f.coeff k=0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz]
      have h0 : k≠0 := by omega
      have h1 : k≠1 := by omega
      have h2 : k≠2 := by omega
      have h3 : k≠3 := by omega
      have h4 : k≠4 := by omega
      simp [g,Polynomial.coeff_add,Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow,h0,h1,h2,h3,h4,
        Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4]
  calc
    f.eval x = g.eval x := congrArg (fun q : Polynomial F => q.eval x) hg
    _ = eval4 f x := by simp [g,eval4]; ring

def obstruction0 (f : Polynomial F) (p n : F) : F :=
  (-2*p-p^2*n)*f.coeff 0+f.coeff 1+n*f.coeff 2+
    n^2*f.coeff 3+n^3*f.coeff 4

def obstruction1 (f : Polynomial F) (p n : F) : F :=
  p^3*f.coeff 0-p^2*f.coeff 1+p*f.coeff 2-f.coeff 3-
    (p*n^2+2*n)*f.coeff 4

/-- Full antisymmetric numerator, including the quartic term.
The relation n=l+m+p*l*m is exactly the companion-root equation. -/
theorem weighted_difference (f : Polynomial F) (hf : f.natDegree≤4)
    (p n l m : F) (hn : l+m+p*l*m=n) :
    (1+p*m)^2*f.eval l-(1+p*l)^2*f.eval m=
      (l-m)*(obstruction0 f p n+l*m*obstruction1 f p n) := by
  rw [eval4_eq f hf l,eval4_eq f hf m,← hn]
  unfold eval4 obstruction0 obstruction1
  ring

theorem weighted_difference_zero_iff (f : Polynomial F)
    (hf : f.natDegree≤4) (p n l m : F)
    (hn : l+m+p*l*m=n) (hne : l≠m) :
    (1+p*m)^2*f.eval l=(1+p*l)^2*f.eval m ↔
      obstruction0 f p n+l*m*obstruction1 f p n=0 := by
  have he := weighted_difference f hf p n l m hn
  constructor
  · intro h
    rw [h,sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr hne)
  · intro h
    rw [h,mul_zero] at he
    exact sub_eq_zero.mp he

end Scalar

section Physical
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def fixed0 (b : GraphBase F) (p : F) : M8 :=
  fun i j => obstruction0 (k2Poly b p i j) p (-(cg b.physical+b.A*p))

def fixed1 (b : GraphBase F) (p : F) : M8 :=
  fun i j => obstruction1 (k2Poly b p i j) p (-(cg b.physical+b.A*p))

/-- Actual K2: the two fixed-source matrices are the complete
antisymmetric obstruction, not a fitted surrogate for K2. -/
theorem actual_weighted_difference (b : GraphBase F) (p l m : F)
    (hmob : rulingD p l*m=rulingN b p l) :
    (rulingD p m)^2 • K2 b p l-(rulingD p l)^2 • K2 b p m=
      (l-m) • (fixed0 b p+(l*m) • fixed1 b p) := by
  have hn : l+m+p*l*m= -(cg b.physical+b.A*p) := by
    unfold rulingD rulingN at hmob
    linear_combination hmob
  have he (x : F) (i j : Fin 8) :
      (k2Poly b p i j).eval x=K2 b p x i j :=
    congrFun (congrFun (eval_k2Poly b p x) i) j
  ext i j
  simp only [fixed0,fixed1,Matrix.sub_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,rulingD]
  rw [← he l i j,← he m i j]
  exact weighted_difference _ (degree_k2 b p i j) p _ l m hn

/-- Physical transport with all nonzero factors retained.
This replaces the graph-value and graph-derivative obligations
for K2 by two fixed-source coefficient identities. -/
theorem source_quadratic_of_obstructions {b : GraphBase F} {v : Input F}
    {l m : F} (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hz0 : fixed0 b (rulingRatio b)=0)
    (hz1 : fixed1 b (rulingRatio b)=0) :
    pg b l • (Lfull b l*quadraticAxis b v l m)=
      pg b m • (Lfull b m*quadraticAxis b v m l) := by
  let p := rulingRatio b
  obtain ⟨hml,hmm,hql,hqm⟩ := actual_ruling_roots b v l m o.p0 o.sum o.prod
  have hdl := rulingD_ne b p l m hml o.mobius
  have hdm := rulingD_ne b p m l hmm o.mobius
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hl := K2_binding b o.graph.physical v p l m hd hc o.r o.refL o.gramL
    (source_f_binding o href he)
  have hm := K2_binding b o.graph.physical v p m l hd hc o.r o.refR o.gramR
    (source_f_binding o.swapped href he)
  have h := actual_weighted_difference b p l m hml
  change fixed0 b p=0 at hz0
  change fixed1 b p=0 at hz1
  rw [hz0,hz1,smul_zero,add_zero,smul_zero,hl,hm,
    e_root b p l m hml,e_root b p m l hmm] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.zero_apply,
    smul_eq_mul] at hij ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr o.distinct.symm))
    (mul_ne_zero (pow_ne_zero 2 hdl) (pow_ne_zero 2 hdm)))
  linear_combination hij

end Physical

section Marked
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent44OddClosure
open Agent30OddRankActual (physical physicalRef)
open Agent30OddRankPolynomial (rulingM)
local instance : DecidableEq K := Classical.decEq _

/-- Consumer of the actual two-coefficient obstruction and Agent64's
unconditional pivot cancellation. These two matrices still require
exact source-zero certificates. -/
theorem actual_quadratic_of_obstructions
    (h0 : fixed0 base (rulingRatio base)=0)
    (h1 : fixed1 base (rulingRatio base)=0) :
    QuadraticRulingClosure := by
  intro g
  rw [Agent64OddPivot.actual_pivotCorrection_zero]
  apply sub_eq_zero.mpr
  have o := Agent34PhysicalUnits.actual_openChart 0 0
  have hr := source_quadratic_of_obstructions o
    Agent52PhysicalUnits.genericLrow_nonzero
    Agent52PhysicalUnits.generic_eta_den_nonzero h0 h1
  have h := quadratic_ruling_block base o.graph.physical actualInput
    firstRoot secondRoot (Agent34PhysicalUnits.omega_nonzero 0) hr g
  simpa only [weightedDifference,rulingM,physical,physicalRef,if_true,if_false,
    blocks_agree,SmallDet.det4_eq,one_mul,← Lfull,Matrix.smul_mul] using h

end Marked
end Brent.Paper2.Nonlinear.Receiving.Agent86UltimateClosure
