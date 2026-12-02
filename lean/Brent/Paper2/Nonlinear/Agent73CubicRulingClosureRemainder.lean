import Brent.Paper2.Nonlinear.Agent42OddDivisibilityPhysicalRows
import Brent.Paper2.Nonlinear.Agent44OddClosureFinal
import Brent.Paper2.Nonlinear.Agent52PhysicalUnits
import Brent.Paper2.Nonlinear.Agent82OddCubicGraphRemainder

/-! C195-I cubic ruling: a strictly weaker sufficient coefficient identity.
The graph boundary need not prove K3 itself zero: its remainder modulo Q
need only be a constant matrix times D=1+pX. This uses the exact affine
physical numerator and does not use quadratic ruling closure. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent73CubicRulingClosure
open PhysicalSource ActualDonorCancellation ActualOddRulingDegree
open ActualAffineInverse CubicBalance ActualCrossReduction
open PhysicalReference (rulingRatio)
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

def f0 (b : GraphBase F) (p : F) (h : Fin 2) : M8 := rulingF b p 0 h
def f1 (b : GraphBase F) (p : F) (h : Fin 2) : M8 :=
  rulingF b p 1 h-rulingF b p 0 h
def Z (b : GraphBase F) : M8 := padj (PhysicalReference.weightedZ b)

def k0 (b : GraphBase F) (p : F) : M8 :=
  f0 b p 0*Z b*f0 b p 1-f0 b p 1*Z b*f0 b p 0
def k1 (b : GraphBase F) (p : F) : M8 :=
  f1 b p 0*Z b*f0 b p 1+f0 b p 0*Z b*f1 b p 1-
    (f1 b p 1*Z b*f0 b p 0+f0 b p 1*Z b*f1 b p 0)
def k2 (b : GraphBase F) (p : F) : M8 :=
  f1 b p 0*Z b*f1 b p 1-f1 b p 1*Z b*f1 b p 0

theorem affine_binding (b : GraphBase F) (p x : F) (h : Fin 2) :
    rulingF b p x h=f0 b p h+x • f1 b p h :=
  rulingF_affine b p x h

theorem cubic_expansion (b : GraphBase F) (p x : F) :
    K3 b p x=k0 b p+x • k1 b p+(x*x) • k2 b p := by
  unfold K3
  rw [affine_binding b p x 0,affine_binding b p x 1]
  change (f0 b p 0+x • f1 b p 0)*Z b*(f0 b p 1+x • f1 b p 1)-
    (f0 b p 1+x • f1 b p 1)*Z b*(f0 b p 0+x • f1 b p 0)=_
  simp only [k0,k1,k2,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,smul_add,smul_sub]
  module

def rem0 (b : GraphBase F) (p : F) : M8 := k0 b p+b.A • k2 b p
def rem1 (b : GraphBase F) (p : F) : M8 := k1 b p-cg b.physical • k2 b p
def obstruction (b : GraphBase F) (p : F) : M8 := rem1 b p-p • rem0 b p

/-- Exact quotient/remainder identity, without specialization of
an arbitrary fraction field at an algebraic root. -/
theorem cubic_decomposition (b : GraphBase F) (p x : F) :
    K3 b p x=qscalar b x • k2 b p+rulingD p x • rem0 b p+
      x • obstruction b p := by
  rw [cubic_expansion]
  simp only [qscalar,rulingD,rem0,obstruction,rem1,smul_add,smul_sub,
    smul_smul,add_smul,sub_smul,one_smul]
  module

/-- The actual two-point cubic difference has precisely one
fixed-source matrix obstruction, rather than two graph zeros. -/
theorem cubic_difference (b : GraphBase F) (p l m t : F)
    (hl : qscalar b l= -t*rulingD p l)
    (hm : qscalar b m= -t*rulingD p m) :
    rulingD p m • K3 b p l-rulingD p l • K3 b p m=
      (l-m) • obstruction b p := by
  rw [cubic_decomposition b p l,cubic_decomposition b p m,hl,hm]
  simp only [rulingD,smul_add,smul_sub,smul_smul]
  module

theorem cubic_difference_zero_iff (b : GraphBase F) (p l m t : F)
    (hne : l≠m)
    (hl : qscalar b l= -t*rulingD p l)
    (hm : qscalar b m= -t*rulingD p m) :
    rulingD p m • K3 b p l-rulingD p l • K3 b p m=0 ↔
      obstruction b p=0 := by
  rw [cubic_difference b p l m t hl hm]
  constructor
  · intro hz
    ext i j
    have h := congrFun (congrFun hz i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  · intro hz
    rw [hz,smul_zero]

/-- Transport the weaker, single matrix obstruction to the actual
physical cubic coefficients. All normalizations and root units
are supplied by the existing open-chart theorems. -/
theorem source_cubic_of_obstruction {b : GraphBase F} {v : Input F}
    {l m : F} (o : OpenChart b v l m)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hz : obstruction b (rulingRatio b)=0) :
    (rulingD (rulingRatio b) l*pg b l) • (Lfull b l*cubicAxis b v l m)=
      (rulingD (rulingRatio b) m*pg b m) • (Lfull b m*cubicAxis b v m l) := by
  let p := rulingRatio b
  obtain ⟨hml,hmm,hql,hqm⟩ := actual_ruling_roots b v l m o.p0 o.sum o.prod
  have hdl := rulingD_ne b p l m hml o.mobius
  have hdm := rulingD_ne b p m l hmm o.mobius
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hl := K3_binding b o.graph.physical v p l m hd hc o.r o.refL o.gramL
    (Agent42OddDivisibility.source_f_binding o href he)
  have hm := K3_binding b o.graph.physical v p m l hd hc o.r o.refR o.gramR
    (Agent42OddDivisibility.source_f_binding o.swapped href he)
  have h := (cubic_difference_zero_iff b p l m
    (v.u*Receiving.ruling b (gauge b) 0) o.distinct hql hqm).mpr hz
  rw [hl,hm,e_root b p l m hml,e_root b p m l hmm] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,Matrix.zero_apply] at hij ⊢
  apply mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero 2 (sub_ne_zero.mpr o.distinct.symm)) (mul_ne_zero hdl hdm))
  linear_combination hij


/-- Root-free form of the *single* cubic obstruction. The graph
remainders are evaluated symbolically at both conjugate roots; their
individual vanishing is unnecessary. -/
theorem obstruction_graph_factor (b : GraphBase F) (p x y : F)
    (hne : x≠y) (hs : x+y= -cg b.physical) (hp : x*y= -b.A)
    (hr : Ea b+p*Ec b=0) :
    obstruction b p =
      (1-p*cg b.physical-b.A*p^2) •
        (p • Agent82OddCubicGraph.remainder0 b+
          (1-p*cg b.physical) • Agent82OddCubicGraph.remainder1 b) := by
  have hx : qscalar b x= -(0:F)*rulingD p x := by
    unfold qscalar
    simp only [neg_zero,zero_mul]
    linear_combination x*hs-hp
  have hy : qscalar b y= -(0:F)*rulingD p y := by
    unfold qscalar
    simp only [neg_zero,zero_mul]
    linear_combination y*hs-hp
  have hprod : rulingD p x*rulingD p y=1-p*cg b.physical-b.A*p^2 := by
    unfold rulingD
    linear_combination p*hs+p^2*hp
  have h := cubic_difference b p x y 0 hx hy
  rw [Agent82OddCubicGraph.K3_graph_remainder b p x y hs hp hr,
    Agent82OddCubicGraph.K3_graph_remainder b p y x
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) hr] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul]
    at hij ⊢
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  calc
    _ = _ := hij.symm
    _ = (x-y)*(rulingD p x*rulingD p y*
        (p*Agent82OddCubicGraph.remainder0 b i j+
          (1+p*(x+y))*Agent82OddCubicGraph.remainder1 b i j)) := by
      unfold rulingD
      ring
    _ = _ := by rw [hprod,hs]; ring

/-- The final fixed graph matrix contains no ruling ratio, no eta,
no root, and no reference inverse in the root variable. -/
def fixedGraphObstruction (b : GraphBase F) : M8 :=
  (-Ea b) • Agent82OddCubicGraph.remainder0 b+
    (Ec b+Ea b*cg b.physical) • Agent82OddCubicGraph.remainder1 b


/-- All 32 off-block scalar entries vanish identically. The remaining
obligation is precisely two 4-by-4 physical blocks. -/
theorem fixedGraphObstruction_even (b : GraphBase F) :
    even (fixedGraphObstruction b) :=
  even_add (even_smul _ (Agent82OddCubicGraph.remainder0_even b))
    (even_smul _ (Agent82OddCubicGraph.remainder1_even b))

theorem fixedGraphObstruction_zero_iff_blocks (b : GraphBase F) :
    fixedGraphObstruction b=0 ↔
      ∀ g : Fin 2, block (fixedGraphObstruction b) g=0 := by
  constructor
  · intro h g
    rw [h] <;> rfl
  · intro h
    apply ActualDonorDivision.full_eq_of_blocks
    intro g k
    by_cases he : g=k
    · subst k
      change block (fixedGraphObstruction b) g=block (0 : M8 (K:=F)) g
      rw [h g] <;> rfl
    · rw [off_zero _ (fixedGraphObstruction_even b) _ _ he] <;> rfl


theorem obstruction_graph_scaled (b : GraphBase F) (p x y : F)
    (hne : x≠y) (hs : x+y= -cg b.physical) (hp : x*y= -b.A)
    (hr : Ea b+p*Ec b=0) :
    Ec b • obstruction b p =
      (1-p*cg b.physical-b.A*p^2) • fixedGraphObstruction b := by
  rw [obstruction_graph_factor b p x y hne hs hp hr]
  simp only [smul_smul]
  rw [mul_comm (Ec b) (1-p*cg b.physical-b.A*p^2), ← smul_smul]
  congr 1
  simp only [fixedGraphObstruction,smul_add,smul_smul]
  rw [show Ec b*p= -Ea b by linear_combination hr,
    show Ec b*(1-p*cg b.physical)=Ec b+Ea b*cg b.physical by
      linear_combination -cg b.physical*hr]

/-- On the physical unit-open locus, exactly one ratio-free graph
matrix must vanish. This is weaker than requiring both remainders
separately to vanish. -/
theorem obstruction_zero_iff_fixed_graph (b : GraphBase F) (p x y : F)
    (hne : x≠y) (hs : x+y= -cg b.physical) (hp : x*y= -b.A)
    (hr : Ea b+p*Ec b=0) (hc : Ec b≠0)
    (hd : 1-p*cg b.physical-b.A*p^2≠0) :
    obstruction b p=0 ↔ fixedGraphObstruction b=0 := by
  have h := obstruction_graph_scaled b p x y hne hs hp hr
  constructor
  · intro hz
    rw [hz,smul_zero] at h
    ext i j
    have hij := congrFun (congrFun h.symm i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left hd
  · intro hz
    rw [hz,smul_zero] at h
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_left hc

end

section Actual
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (physical)
open Agent44OddClosure (actualInput weightedDifference CubicRulingClosure)
local instance : DecidableEq K := Classical.decEq K

/-- Exact physical interface: no graph-root vanishing, quadratic
coefficient identity, or generic odd zero is a hypothesis. The
remaining hypothesis is the explicit affine numerator obstruction. -/
theorem actual_cubic_of_obstruction
    (hz : obstruction base (rulingRatio base)=0) :
    CubicRulingClosure := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  have h := source_cubic_of_obstruction o
    Agent52PhysicalUnits.genericLrow_nonzero
    Agent52PhysicalUnits.generic_eta_den_nonzero hz
  intro g
  have hb := cubic_ruling_block base o.graph.physical actualInput
    (rulingRatio base) firstRoot secondRoot
    (Agent34PhysicalUnits.omega_nonzero 0) h g
  apply sub_eq_zero.mpr
  simpa only [weightedDifference,Agent30OddRankPolynomial.rulingM,
    Agent30OddRankActual.physical,Agent30OddRankActual.physicalRef,
    if_false,if_true,SmallDet.det4_eq,ActualAffineInverse.Lfull,rulingD,
    Matrix.smul_mul] using hb

end Actual
end Brent.Paper2.Nonlinear.Receiving.Agent73CubicRulingClosure
