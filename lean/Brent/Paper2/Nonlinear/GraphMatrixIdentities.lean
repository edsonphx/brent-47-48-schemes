import Brent.Paper2.GraphMatrixCoordinates
import Brent.Paper2.ActualGraph
import Brent.Paper2.Nonlinear.BoundaryPlane

/-! The two exact graph-matrix equations used by the zero section.
The second is obtained by a polynomial syzygy with the original
graph equation c*g1+g0, not by a test at the rank-84 anchor. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem adj_left (M : M2 (K:=K)) :
    M*adj M=det M • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,det,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem det_eq (M : M2 (K:=K)) : det M=M.det := by
  rw [Matrix.det_fin_two]
  rfl

theorem inv2 (M : M2 (K:=K)) (h : det M≠0) :
    inv M=(det M)⁻¹ • adj M := by
  apply inv_of_right
  rw [Matrix.mul_smul,adj_left,smul_smul,inv_mul_cancel₀ h,one_smul]

def graphNumer (A T z y c : K) : M2 (K := K) :=
  MarkedGraph.rawQ A T*adj (graphY A T z y c)

theorem graphNumer_cross (A T z y c : K)
    (hT : T≠0) (hA1 : A+1≠0) (hq : ActualGraph.q A T≠0) :
    graphNumer A T z y c 0 1=A*graphNumer A T z y c 1 0 := by
  simp [graphNumer,graphY,adj,MarkedGraph.rawP,MarkedGraph.rawQ,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul]
  field_simp [hT,hA1,hq] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Exact syzygy over the full six-dimensional graph base, with c
temporarily independent. The residual is a multiple of c*g1+g0. -/
theorem graphNumer_diagonal (A T s r z y c : K)
    (hT : T≠0) (hA1 : A+1≠0) (hq : ActualGraph.q A T≠0)
    (hAT : A-T≠0) (hTp : T+1≠0) (hz2 : z+2≠0)
    (hy : y≠0)
    (hw : (OriginalTotal.physicalBase A T s r z y).w≠0)
    (hwz : (OriginalTotal.physicalBase A T s r z y).w+z≠0) :
    graphNumer A T z y c 0 0-graphNumer A T z y c 1 1-
      cg (OriginalTotal.physicalBase A T s r z y)*graphNumer A T z y c 1 0 =
    (-z*(A+T^2))*(c*ActualGraph.g1 A T z y+ActualGraph.g0 A T z y)/
      (4*T^2*y*(A+1)*(ActualGraph.q A T)^2*(z+2)*
        (OriginalTotal.physicalBase A T s r z y).w) := by
  have hq' : (A+T)^2≠0 := hq
  have hApT : A+T≠0 := by
    intro hz
    exact hq' (by rw [hz]; norm_num)
  have hA : A≠0 := by
    intro h
    apply hwz
    simp [OriginalTotal.physicalBase,h]
  have hW : 4*A*T*y-(A+T)^2*z≠0 := by
    intro h
    apply hw
    change 4*A*T*y/(A+T)^2-z=0
    apply sub_eq_zero.mpr
    apply (div_eq_iff hq').mpr
    exact (sub_eq_zero.mp h).trans (mul_comm _ _)
  have hwEq : 4*A*T*y/(A+T)^2-z=
      (4*A*T*y-(A+T)^2*z)/(A+T)^2 := div_sub' hq'
  simp [graphNumer,graphY,adj,MarkedGraph.rawP,MarkedGraph.rawQ,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul,
    cg,OriginalTotal.physicalBase,ActualGraph.g1,ActualGraph.g0,ActualGraph.κbase,
    ActualGraph.pencil,ActualGraph.q]
  simp only [hwEq]
  generalize hWdef : (4*A*T*y-(A+T)^2*z)=W at hW ⊢
  field_simp [hT,hA1,hApT,hAT,hTp,hz2,hy,hA,hW]
  rw [← hWdef]
  ring

theorem gauge_B (b : GraphBase K)
    (hY : det (graphY b.A b.T b.z b.y b.c)≠0) :
    (gauge b).B=(det (graphY b.A b.T b.z b.y b.c))⁻¹ •
      graphNumer b.A b.T b.z b.y b.c := by
  change cache (MarkedGraph.rawQ b.A b.T*
      inv (cache (graphY b.A b.T b.z b.y b.c)))=_
  rw [cache_eq,cache_eq,inv2 _ hY,Matrix.mul_smul,graphNumer]

theorem gauge_B_cross (b : GraphBase K)
    (hT : b.T≠0) (hA1 : b.A+1≠0) (hq : ActualGraph.q b.A b.T≠0)
    (hY : det (graphY b.A b.T b.z b.y b.c)≠0) :
    (gauge b).B 0 1=b.A*(gauge b).B 1 0 := by
  rw [gauge_B b hY]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [graphNumer_cross _ _ _ _ _ hT hA1 hq]
  ring

theorem gauge_B_diagonal (b : GraphBase K)
    (hT : b.T≠0) (hA1 : b.A+1≠0) (hq : ActualGraph.q b.A b.T≠0)
    (hAT : b.A-b.T≠0) (hTp : b.T+1≠0) (hz2 : b.z+2≠0)
    (hy : b.y≠0) (hw : b.physical.w≠0) (hwz : b.physical.w+b.z≠0)
    (hg : ActualGraph.g1 b.A b.T b.z b.y≠0)
    (hY : det (graphY b.A b.T b.z b.y b.c)≠0) :
    (gauge b).B 0 0-(gauge b).B 1 1=cg b.physical*(gauge b).B 1 0 := by
  rw [gauge_B b hY]
  simp only [Matrix.smul_apply,smul_eq_mul]
  have hh := graphNumer_diagonal b.A b.T b.s b.r b.z b.y b.c
    hT hA1 hq hAT hTp hz2 hy hw hwz
  rw [show b.c*ActualGraph.g1 b.A b.T b.z b.y+ActualGraph.g0 b.A b.T b.z b.y=0
    from ActualGraph.graph_relation _ _ _ _ hg,mul_zero,zero_div] at hh
  change graphNumer b.A b.T b.z b.y b.c 0 0-
    graphNumer b.A b.T b.z b.y b.c 1 1-
    cg b.physical*graphNumer b.A b.T b.z b.y b.c 1 0=0 at hh
  linear_combination (det (graphY b.A b.T b.z b.y b.c))⁻¹*hh

theorem gauge_B_shape (b : GraphBase K)
    (hc : (gauge b).B 0 1=b.A*(gauge b).B 1 0)
    (hd : (gauge b).B 0 0-(gauge b).B 1 1=cg b.physical*(gauge b).B 1 0) :
    (gauge b).B=evenB b.A (cg b.physical) ((gauge b).B 1 0) ((gauge b).B 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenB,hc] <;> linear_combination hd

end Brent.Paper2.Nonlinear.Receiving
