import Brent.Paper2.Nonlinear.Agent36GraphClosureEvenJet
import Brent.Paper2.Nonlinear.Agent26CrossBoundaryClearing

/-! Agent 39: exact graph-boundary numerator reduction. The eta
correction disappears by the graph quadratic, before any computation
of rational source coefficients. The cubic and cross numerators keep
the original common pivot and physical gauge. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent75ExactPolynomial
open PhysicalSource ActualNumerators ActualDonorCancellation ActualCrossReduction
open Agent26CrossBoundary CubicBalance ActualOddRulingDegree
open ActualAffineInverse SourceAffineBinding SourceAlternating
open PhysicalReference (refR refU refJ0 refJ1 weightedZ)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def boundarySlots (b : GraphBase K) (m : K) (j : Fin 4) : K :=
  m*boundaryRow b (gauge b) 0 j-boundaryRow b (gauge b) 2 j

theorem scaled_mixLeft (s : Source K) (l m : K)
    (hne : l≠m) (hm : qscalar s.base m=0) (j : Fin 4) :
    (m-l)*mixLeft s l m j=boundarySlots s.base m j := by
  have hd : m-l≠0 := sub_ne_zero.mpr hne.symm
  have hplane : cg s.base.physical*m+m^2+s.base.A*(-1)=0 := by
    unfold qscalar at hm
    linear_combination hm
  have hb : boundaryRow s.base (gauge s.base) 1 j=0 := rfl
  have hh := mixing_boundary s.base (gauge s.base) s.eta m (m^2) (-1) hplane j
  have hh' : m*mixing s.base (gauge s.base) s.eta 0 j+
      m^2*mixing s.base (gauge s.base) s.eta 1 j-
      mixing s.base (gauge s.base) s.eta 2 j=boundarySlots s.base m j := by
    simpa [Fin.sum_univ_three,hb,boundarySlots,sub_eq_add_neg] using hh
  unfold mixLeft
  rw [mul_comm (m-l),div_mul_cancel₀ _ hd]
  exact hh'

def boundaryOdd (b : GraphBase K) (m : K) (h : Fin 2) : M8 :=
  boundarySlots b m 0 • R b.physical (oddIndex h)+
    (if h=0 then boundarySlots b m 1 • D b.physical 2+
      boundarySlots b m 2 • D b.physical 3
     else boundarySlots b m 3 • D b.physical 2-
      boundarySlots b m 1 • D b.physical 3)

theorem scaled_axisT (b : GraphBase K) (a d l m : K) (h : Fin 2)
    (hQ : (Q b).det≠0) (hne : l≠m) (hm : qscalar b m=0) :
    (m-l) • axisT b ⟨0,a,d⟩ l m h=boundaryOdd b m h := by
  have he (j : Fin 4) : (m-l)*mixLeft (EtaArchive.actualSource b) l m j=
      boundarySlots b m j :=
    scaled_mixLeft (EtaArchive.actualSource b) l m hne hm j
  unfold axisT oddCoefficient
  rw [boundary_L (EtaArchive.actualSource b) a d hQ,one_mul]
  fin_cases h <;> simp [boundaryOdd,smul_add,smul_sub,smul_smul,he]

def graphDonor (b : GraphBase K) (x : K) : M8 :=
  D b.physical 0+x • D b.physical 1

def graphCubic (b : GraphBase K) (l m : K) : CubicReduction.Coeff K :=
  ActualCubic.difference
    (ActualCubic.coeff (block ((m-l) • R b.physical 1) 0)
      (block (-graphDonor b m) 0) (block (graphDonor b l) 0))
    (ActualCubic.coeff (block ((m-l) • R b.physical 1) 1)
      (block (-graphDonor b m) 1) (block (graphDonor b l) 1))

theorem graphCubic_binding {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m) :
    ActualCubic.chartCoeff b l m=graphCubic b l m := by
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  have hd := donorRefUnit b o.graph.physical o.donor
  have hl := Agent36GraphClosure.graph_U b o.graph.physical hd l m hs hp o.gramL
  have hm := Agent36GraphClosure.graph_U b o.graph.physical hd m l
    (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) o.gramR
  unfold ActualCubic.chartCoeff graphCubic graphDonor
  rw [ActualCubic.chartConstant_eq,hl,hm]

/-- The polynomial in the two graph roots, with only fixed-source
rational coefficients. No eta slot or root-dependent inverse occurs. -/
def graphNumerator (b : GraphBase K) (l m : K) (h : Fin 2) : M8 :=
  let L := Lfull b l
  let z := padj (weightedZ b)
  let g := padj (Gfull b l)
  let T := boundaryOdd b m h
  let q := graphCubic b l m
  ((m-l)*q.ccd) • CommutatorIdentities.cross (L*refR b m) z
      (L*R b.physical (oddIndex h))+
  q.ccd • CommutatorIdentities.cross (L*refR b m) g (L*T)-
  q.c • CommutatorIdentities.cross (L*graphDonor b l) z (L*T)

theorem graphNumerator_binding {b : GraphBase K} {a d l m : K}
    (o : OpenChart b ⟨0,a,d⟩ l m) (h : Fin 2)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    graphNumerator b l m h=
      ((m-l)*(ActualCubic.chartCoeff b l m).ccd*pg b l) •
        (Lfull b l*leftMatrix b ⟨0,a,d⟩ l m h 0) := by
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  have hm := Agent36GraphClosure.graph_root_right b l m hs hp
  have hd := donorRefUnit b o.graph.physical o.donor
  have hU := Agent36GraphClosure.graph_U b o.graph.physical hd m l
    (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) o.gramR
  have hT := scaled_axisT b a d l m h o.Qunit o.distinct hm
  have hJ0 := full_J0 b o.graph.physical l o.refL
  have hJ1 := full_J1 b o.graph.physical l hd
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL
  have h1 := cross_gauge_clear (Lfull b l) (refR b m) (refJ1 b l)
    (R b.physical (oddIndex h)) (padj (weightedZ b)) (pg b l) hJ1
  have h2 := cross_gauge_clear (Lfull b l) (refR b m) (refJ0 b l)
    (axisT b ⟨0,a,d⟩ l m h) (padj (Gfull b l)) (pg b l) hJ0
  have h3 := cross_gauge_clear (Lfull b l) (refU b m) (refJ1 b l)
    (axisT b ⟨0,a,d⟩ l m h) (padj (weightedZ b)) (pg b l) hJ1
  unfold graphNumerator
  dsimp only
  rw [← graphCubic_binding o,← show refU b m=graphDonor b l from hU,← hT]
  simp only [Matrix.mul_smul,cross_smul_last,smul_smul]
  rw [← h1,← h2,← h3]
  simp only [smul_smul]
  have ha := congrArg (fun M : M8 (K:=K) => ((m-l)*pg b l) • (Lfull b l*M))
    (left_axis_clear b ⟨0,a,d⟩ l m h hq)
  simp only [axisLinear,axisCubic,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_sub,
    smul_smul,smul_add,smul_sub] at ha
  rw [show (m-l)*(ActualCubic.chartCoeff b l m).ccd*pg b l=
    (m-l)*pg b l*(ActualCubic.chartCoeff b l m).ccd by ring,ha]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent75ExactPolynomial
