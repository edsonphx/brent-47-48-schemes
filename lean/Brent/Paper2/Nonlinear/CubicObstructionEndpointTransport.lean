import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.CubicObstructionEndpoint
import Brent.Paper2.Nonlinear.GraphAxisCertificateCompatibility

/-! Exact source transport at the rank-one graph endpoint. The old
even transition is now singular, so its inverse must NOT be used.
The odd transition remains invertible on the specified scalar open. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicObstruction
open PhysicalSource GraphReflection DonorDivisionBoundary
open GraphAxisCertificate
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def endpointZ (b : GraphBase K) (m : K) : K :=
  b.z*(endpointAlpha b m+endpointE b m)/endpointD b m
def endpointGraphY (b : GraphBase K) (m : K) : K :=
  (b.y*(endpointAlpha b m+endpointE b m)+endpointBeta b m)/endpointD b m
def endpointBase (b : GraphBase K) (m : K) : GraphBase K :=
  {b with z := endpointZ b m, y := endpointGraphY b m}

def endpointEvenW (b : GraphBase K) (m : K) : M2 (K:=K) :=
  (endpointD b m)⁻¹ •
    ((endpointAlpha b m+endpointE b m) • (1:M2)+
      endpointBeta b m • (gauge b).B)
def endpointOddW (b : GraphBase K) (m : K) : M2 (K:=K) :=
  ((b.z+1)/endpointDt b m) •
    ((endpointAlpha b m+endpointE b m) • (1:M2)+
      endpointBeta b m • (gauge b).Bo)
def endpointOddS (b : GraphBase K) (m : K) : M2 (K:=K) :=
  (endpointLg b m)⁻¹ • adj (endpointN b m)

theorem endpoint_even_pullback (b : GraphBase K) (u : GraphOpen b) (m : K) :
    graphY b.A b.T (endpointZ b m) (endpointGraphY b m) b.c =
      endpointEvenW b m*graphY b.A b.T b.z b.y b.c := by
  unfold endpointEvenW
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,graph_B_mul_Y b u]
  ext i j
  simp [endpointZ,endpointGraphY,graphY,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring

theorem endpoint_had_pullback (b : GraphBase K) (u : GraphOpen b) (m : K) :
    had b.physical (graphY b.A b.T (endpointZ b m) (endpointGraphY b m) b.c)=
      ((endpointD b m)⁻¹ •
        ((endpointAlpha b m+endpointE b m) • (1:M2)+
          endpointBeta b m • (gauge b).Bo))*
      had b.physical (graphY b.A b.T b.z b.y b.c) := by
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,graph_Bo_mul_hadY b u]
  ext i j
  simp [endpointZ,endpointGraphY,graphY,had,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring

theorem endpoint_z_one (b : GraphBase K) (m : K)
    (hu : endpointD b m≠0) :
    endpointZ b m+1=endpointDt b m/endpointD b m := by
  unfold endpointZ endpointDt
  field_simp [hu] <;> ring

theorem endpoint_odd_pullback (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) :
    OriginalTotal.graphOdd b.A b.T b.c (endpointZ b m) (endpointGraphY b m)=
      endpointOddW b m*OriginalTotal.graphOdd b.A b.T b.c b.z b.y := by
  have hnew :
      OriginalTotal.graphOdd b.A b.T b.c (endpointZ b m) (endpointGraphY b m)=
        (endpointZ b m+1)⁻¹ • had b.physical
          (graphY b.A b.T (endpointZ b m) (endpointGraphY b m) b.c) := by
    ext i j
    simp [OriginalTotal.graphOdd,OriginalTotal.graphEven,graphY,had,
      Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
  have hold :
      OriginalTotal.graphOdd b.A b.T b.c b.z b.y =
        (b.z+1)⁻¹ • had b.physical (graphY b.A b.T b.z b.y b.c) := by
    ext i j
    simp [OriginalTotal.graphOdd,OriginalTotal.graphEven,graphY,had,
      Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
  rw [hnew,hold,endpoint_had_pullback b u,endpoint_z_one b m hu]
  unfold endpointOddW
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul]
  have hz : b.z+1≠0 := u.physical.z1
  congr 1
  field_simp [hu,ht,hz] <;> ring

theorem endpoint_evenW_det (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) (hu : endpointD b m≠0) :
    det (endpointEvenW b m)=endpointE b m/endpointD b m := by
  unfold endpointEvenW
  rw [det_smul_two,det_linear_two]
  have he := endpoint_det_zero b u m hm
  unfold graphE at he
  have hd :
      (endpointAlpha b m+endpointE b m)^2+
      (endpointAlpha b m+endpointE b m)*endpointBeta b m*(gauge b).h+
      endpointBeta b m^2*(gauge b).d=endpointE b m*endpointD b m := by
    unfold endpointD endpointH
    linear_combination he
  change (endpointD b m)⁻¹^2 *
    ((endpointAlpha b m+endpointE b m)^2+
      (endpointAlpha b m+endpointE b m)*endpointBeta b m*(gauge b).h+
      endpointBeta b m^2*(gauge b).d)=_
  rw [hd]
  field_simp [hu] <;> ring

/-- The endpoint belongs to the same graph scalar fiber. This is
the leading C161 equation, with no specialization of a fraction
field at infinity. -/
theorem endpoint_graph_c (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0)
    (hg : ActualGraph.g1 b.A b.T (endpointZ b m) (endpointGraphY b m)≠0) :
    ActualGraph.cgraph b.A b.T (endpointZ b m) (endpointGraphY b m)=b.c := by
  let a := endpointAlpha b m
  let e := endpointE b m
  let d := endpointD b m
  let Y := det (graphY b.A b.T b.z b.y b.c)
  let k := kappa b.A b.T b.c
  have hc := endpoint_cubic_leading b m hL
  have h := graph_det_relation b u
  have hdet :
      det (graphY b.A b.T (endpointZ b m) (endpointGraphY b m) b.c)=
        e/d*Y := by
    rw [endpoint_even_pullback b u,det_eq,Matrix.det_mul,← det_eq,
      endpoint_evenW_det b u m hm hu,← det_eq]
  have hz :
      (endpointZ b m+2)*det
        (graphY b.A b.T (endpointZ b m) (endpointGraphY b m) b.c)-
        kappa b.A b.T b.c*endpointZ b m=0 := by
    rw [hdet]
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    rw [mul_zero]
    change d^2*((b.z*(a+e)/d+2)*(e/d*Y)-k*(b.z*(a+e)/d))=0
    calc
      _ = (b.z*(a+e)+2*d)*e*Y-(k*b.z)*(a+e)*d := by
        have hd : d≠0 := hu
        field_simp [hd] <;> ring
      _ = -(b.z*(a+e)*endpointH b m+2*a*d)*Y := by
        rw [← h]
        dsimp only [d]
        unfold endpointD
        ring
      _ = 0 := by rw [show b.z*(a+e)*endpointH b m+2*a*d=0 from hc,
        neg_zero,zero_mul]
  rw [graph_det_syzygy b.A b.T _ _ b.c u.physical.T
    u.physical.A1 (pow_ne_zero 2 u.plus)] at hz
  have hk : b.A+b.T^2≠0 := u.physical.k
  have hden : 4*b.T^2*(b.A+1)*(ActualGraph.q b.A b.T)^2≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 u.physical.T)) u.physical.A1)
      (pow_ne_zero 2 (pow_ne_zero 2 u.plus))
  have hh := (div_eq_iff hden).mp hz
  rw [zero_mul] at hh
  have hr := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hk)
  unfold ActualGraph.cgraph
  apply (div_eq_iff hg).2
  linear_combination -hr

theorem endpoint_oddW_complement (b : GraphBase K) (m : K)
    (ht : endpointDt b m≠0) :
    (1:M2)-endpointOddW b m=(endpointDt b m)⁻¹ • endpointN b m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointOddW,endpointN,Matrix.sub_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;>
    field_simp [ht] <;>
    unfold endpointDt endpointD endpointH <;> ring

theorem endpoint_odd_inverse (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (ht : endpointDt b m≠0) (hl : endpointLg b m≠0) :
    endpointOddS b m*((1:M2)-endpointOddW b m)=1 := by
  rw [endpoint_oddW_complement b m ht]
  unfold endpointOddS
  rw [Matrix.smul_mul,Matrix.mul_smul,adj_right_two,endpoint_odd_det b u m hm hL,
    smul_smul,smul_smul]
  have h : (endpointLg b m)⁻¹*(endpointDt b m)⁻¹*
      (endpointLg b m*endpointDt b m)=1 := by
    field_simp [ht,hl] <;> ring
  rw [h,one_smul]

/-- The singular even transition preserves the physical rank-one
direction. This replaces the illegal inverse at infinity. -/
theorem endpoint_even_preserves (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) (hu : endpointD b m≠0) :
    endpointY b m*endpointEvenW b m=endpointY b m := by
  let a := endpointAlpha b m
  let t := endpointBeta b m
  let Y := endpointY b m
  have hs : Y=a • (1:M2)+t • (gauge b).B := endpointY_span b u m hm
  have ht : tr Y=endpointH b m := by
    rw [hs]
    change tr (a • (1:M2)+t • (gauge b).B)=2*a+tr (gauge b).B*t
    simp [tr,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul,a,t] <;> ring
  have hd : det Y=0 := by
    rw [endpointY_rank_one b u m hm,det_smul_two]
    simp [det,endpointC] <;> ring
  have hsq : Y*Y=endpointH b m • Y := by
    rw [← ht]
    unfold det at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tr,Matrix.mul_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul] <;>
      first | ring | linear_combination hd | linear_combination -hd
  have hw : endpointEvenW b m=(endpointD b m)⁻¹ •
      (Y+endpointE b m • (1:M2)) := by
    unfold endpointEvenW
    rw [hs,add_smul]
    congr 1
    abel
  rw [hw,Matrix.mul_smul,Matrix.mul_add,hsq,Matrix.mul_smul,
    Matrix.mul_one,← add_smul,smul_smul]
  change ((endpointD b m)⁻¹*endpointD b m) • Y=Y
  rw [inv_mul_cancel₀ hu,one_smul]

structure EndpointSourceOpen (b : GraphBase K) (m : K) : Prop where
  physical : UnitOpen (endpointBase b m).physical
  g1 : ActualGraph.g1 b.A b.T (endpointZ b m) (endpointGraphY b m)≠0

def endpointW (b : GraphBase K) (m : K) (h : Fin 4) : M2 (K:=K) :=
  if h.val<2 then endpointEvenW b m else endpointOddW b m

theorem endpoint_shift_pullback (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (h : Fin 4) :
    OriginalTotal.graphShift b.A b.T b.c (endpointZ b m) (endpointGraphY b m) h=
      mix2 (endpointW b m h)
        (fun k => OriginalTotal.graphShift b.A b.T b.c b.z b.y k) h := by
  have he := endpoint_even_pullback b u m
  change OriginalTotal.graphEven b.A b.T b.c (endpointZ b m) (endpointGraphY b m)=
    endpointEvenW b m*OriginalTotal.graphEven b.A b.T b.c b.z b.y at he
  have ho := endpoint_odd_pullback b u m hu ht
  fin_cases h <;>
    simp [OriginalTotal.graphShift,OriginalTotal.mix,OriginalTotal.graph,
      endpointW,mix2,he,ho,Matrix.mul_apply,Fin.sum_univ_four,
      Fin.sum_univ_two,Fin.ofNat,smul_add,add_smul,smul_smul] <;> module

/-- Exact donor slices at the constructed endpoint. No ordinary
receiving compatibility is a hypothesis. Only explicitly stated
source denominators remain. -/
theorem endpoint_moved_donor (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0)
    (hg : EndpointSourceOpen b m) (h : Fin 4) :
    D (endpointBase b m).physical h=OriginalTotal.upper b.physical h-
      mix2 (endpointW b m h) (OriginalTotal.shiftFromPhysical b.physical) h := by
  have hg1 : ActualGraph.g1 b.A b.T (endpointZ b m) (endpointGraphY b m)≠0 := hg.g1
  have hc := endpoint_graph_c b u m hm hL hu hg1
  let b' := endpointBase b m
  have hp := hg.physical
  have hy : b'.y≠0 := by
    intro hz
    apply hp.wz
    simp [GraphBase.physical,OriginalTotal.physicalBase,hz]
  have hc' : b'.c≠0 := by
    change ActualGraph.cgraph b.A b.T (endpointZ b m) (endpointGraphY b m)≠0
    rw [hc]
    exact graph_c_ne b u
  have hs := OriginalTotal.graph_shift_binding b'.A b'.T b'.s b'.r b'.z b'.y
    hp.A hp.T hp.A1 u.minus u.plus u.Tp hp.k hp.z hp.z1 hp.z2
    hy hp.w hp.wz hp.G hc' hg.g1 h
  change OriginalTotal.graphShift b.A b.T
      (ActualGraph.cgraph b.A b.T (endpointZ b m) (endpointGraphY b m))
      (endpointZ b m) (endpointGraphY b m) h=
      OriginalTotal.shiftFromPhysical (endpointBase b m).physical h at hs
  rw [hc,endpoint_shift_pullback b u m hu ht h] at hs
  simp_rw [physical_shift_graph b u] at hs
  have he : OriginalTotal.upper (endpointBase b m).physical h=
      OriginalTotal.upper b.physical h := by ext i j; rfl
  rw [donor_upper_shift,he,← hs]

end
end Brent.Paper2.Nonlinear.Receiving.CubicObstruction
