import Brent.Paper2.Nonlinear.Agent26CrossBoundaryAxis
import Brent.Paper2.Nonlinear.SpectralCofactorTraceBinding

/-! Exact pole clearing of the actual reduced cross axis. This
retains the original c²d pivot. The degree-two cancellation of this
expression is a separate obligation, not a premise of these identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
open PhysicalSource ActualCubic ActualCrossReduction ActualDonorCancellation
open ActualOddRulingDegree ActualAffineInverse SourceAffineBinding
open SourceAlternating CubicBalance
open PhysicalReference (refR refU refJ0 refJ1 weightedZ rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cross_smul_middle (H J N : M8 (K:=K)) (a : K) :
    CommutatorIdentities.cross H (a • J) N =
      a • CommutatorIdentities.cross H J N := by
  simp only [CommutatorIdentities.cross, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]

theorem cross_smul_last (H J N : M8 (K:=K)) (a : K) :
    CommutatorIdentities.cross H J (a • N) =
      a • CommutatorIdentities.cross H J N := by
  simp only [CommutatorIdentities.cross, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]

/-- Gauge both external factors, with the middle reference inverse
cleared by the common Pfaffian. No matrix inversion is performed here. -/
theorem cross_gauge_clear (L H J N B : M8 (K:=K)) (a : K)
    (ha : a • J=B*L) :
    a • (L*CommutatorIdentities.cross H J N)=
      CommutatorIdentities.cross (L*H) B (L*N) := by
  calc
    _ = L*CommutatorIdentities.cross H (a • J) N := by
      rw [cross_smul_middle,Matrix.mul_smul]
    _ = _ := by rw [ha]; simp only [CommutatorIdentities.cross,
      Matrix.mul_sub,mul_assoc]

/-- The poles of the left-axis inverse, donor quotient and cubic
subtraction are cleared simultaneously. Hm and Um still depend on
the second root; the complementary-minor cancellation is NOT
encoded as an assumption in this definition. -/
def clearedAxis (b : GraphBase K) (l m : K) (h : Fin 2) : M8 :=
  let L := Lfull b l
  let z := padj (weightedZ b)
  let g := padj (Gfull b l)
  let F := rulingF b (rulingRatio b) l h
  let a := (chartCoeff b l m).ccd
  let c := (chartCoeff b l m).c
  (e b (rulingRatio b) l*a) •
      CommutatorIdentities.cross (L*refR b m) z (L*R b.physical (ActualNumerators.oddIndex h))+
    a • CommutatorIdentities.cross (L*refR b m) g F-
    c • CommutatorIdentities.cross (L*refU b m) z F

theorem clearedAxis_binding {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (hq : (chartCoeff b l m).ccd≠0)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    clearedAxis b l m h =
      (e b (rulingRatio b) l*(chartCoeff b l m).ccd*pg b l) •
        (Lfull b l*leftMatrix b v l m h 0) := by
  let L := Lfull b l
  let z := padj (weightedZ b)
  let g := padj (Gfull b l)
  let F := rulingF b (rulingRatio b) l h
  let a := (chartCoeff b l m).ccd
  let c := (chartCoeff b l m).c
  let t := e b (rulingRatio b) l
  let p := pg b l
  let T := axisT b v l m h
  let N := R b.physical (ActualNumerators.oddIndex h)
  have hF : t • (L*T)=F := axisT_clear o h href he
  have hJ0 : p • refJ0 b l=g*L :=
    full_J0 b o.graph.physical l o.refL
  have hJ1 : p • refJ1 b l=z*L :=
    full_J1 b o.graph.physical l (donorRefUnit b o.graph.physical o.donor)
      (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL
  have h1 := cross_gauge_clear L (refR b m) (refJ1 b l) N z p hJ1
  have h2 := cross_gauge_clear L (refR b m) (refJ0 b l) T g p hJ0
  have h3 := cross_gauge_clear L (refU b m) (refJ1 b l) T z p hJ1
  change (t*a) • CommutatorIdentities.cross (L*refR b m) z (L*N)+
    a • CommutatorIdentities.cross (L*refR b m) g F-
    c • CommutatorIdentities.cross (L*refU b m) z F =
    (t*a*p) • (L*leftMatrix b v l m h 0)
  rw [← hF, cross_smul_last, cross_smul_last, ← h1, ← h2, ← h3]
  have haxis := left_axis_clear b v l m h hq
  change a • leftMatrix b v l m h 0 =
    a • axisLinear b v l m h-c • axisCubic b v l m h at haxis
  have hh := congrArg (fun M : M8 (K:=K) => (t*p) • (L*M)) haxis
  simp only [axisLinear,axisCubic,Matrix.mul_smul,Matrix.mul_add,
    Matrix.mul_sub,smul_add,smul_sub,smul_smul] at hh ⊢
  change (t*p*a) • (L*leftMatrix b v l m h 0) =
    (t*p*a) • (L*CommutatorIdentities.cross (refR b m) (refJ1 b l) N)+
    (t*p*a) • (L*CommutatorIdentities.cross (refR b m) (refJ0 b l) T)-
    (t*p*c) • (L*CommutatorIdentities.cross (refU b m) (refJ1 b l) T) at hh
  calc
    _ = (t*p*a) • (L*leftMatrix b v l m h 0) := by
      rw [hh]
      module
    _ = _ := by module

/-- The common Pfaffian converts to the determinant of the ACTUAL
parity block, not the determinant of the eight-by-eight reference. -/
theorem pg_det (b : GraphBase K) (u : UnitOpen b.physical) (x : K) (g : Fin 2) :
    pg b x=(block (refR b x) g).det*pf (block (Om b.physical) g) := by
  fin_cases g
  · exact SpectralCofactorTraceBinding.omega_pf_relation b x 0
  · rw [pg,pfG_common b u x]
    exact SpectralCofactorTraceBinding.omega_pf_relation b x 1

theorem pg_det_common (b : GraphBase K) (u : UnitOpen b.physical)
    (x y : K) (g : Fin 2) (hO : (Om b.physical).det≠0)
    (EL EM : M8 (K:=K))
    (h : pg b x • EL=pg b y • EM) :
    SmallDet.det4 (CrossPolynomialOperator.block (refR b x) g) • EL =
      SmallDet.det4 (CrossPolynomialOperator.block (refR b y) g) • EM := by
  rw [pg_det b u x g,pg_det b u y g] at h
  have hn := SpectralCofactorTraceBinding.omega_pf_unit b hO g
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hij ⊢
  rw [SmallDet.det4_eq,SmallDet.det4_eq]
  change (block (refR b x) g).det*EL i j=(block (refR b y) g).det*EM i j
  apply mul_left_cancel₀ hn
  calc
    _ = ((block (refR b x) g).det*pf (block (Om b.physical) g))*EL i j := by ring
    _ = ((block (refR b y) g).det*pf (block (Om b.physical) g))*EM i j := hij
    _ = _ := by ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent26CrossBoundary
