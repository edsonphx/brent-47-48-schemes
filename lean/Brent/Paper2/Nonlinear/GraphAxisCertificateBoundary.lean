import Brent.Paper2.Nonlinear.GraphAxisCertificateSource
import Brent.Paper2.Nonlinear.DonorDivisionBoundary
import Brent.Paper2.Nonlinear.ActualBoundaryCorrection

/-! C192 boundary-plane coefficient binding. The parameter a,t of
the graph cubic is converted to the ACTUAL two root-free input
coordinates, without fitting either the even or the odd mixing. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
open PhysicalSource
open GraphReflection
open DonorDivisionBoundary
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def planeDelta (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  (a-(gauge b).av) • (1 : M2)+(t-(gauge b).bv) • (gauge b).B
def planeAe (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  inv ((gauge b).V*(gauge b).J)*planeDelta b a t

theorem adj_frame_trace (A v0 v1 x y : K) (B : M2 (K:=K))
    (hb : B 0 1=A*B 1 0) :
    tr (adj ((v0 • (1 : M2)+v1 • B)*vertexJ A)*
      (x • (1 : M2)+y • B))=0 := by
  simp [tr,adj,vertexJ,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul]
  rw [hb]
  ring

def planeLinear (A c : K) (M : M2 (K:=K)) : K :=
  c*M 0 0+M 0 1+A*M 1 0

theorem adj_frame_plane (A c v0 v1 x y : K) (B : M2 (K:=K))
    (hb : B 0 1=A*B 1 0) (hc : B 0 0=B 1 1+c*B 1 0) :
    planeLinear A c (adj ((v0 • (1 : M2)+v1 • B)*vertexJ A)*
      (x • (1 : M2)+y • B))=0 := by
  simp [planeLinear,adj,vertexJ,Matrix.mul_apply,Matrix.add_apply,
    Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul]
  rw [hb,hc]
  ring

theorem B_shape_entries (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B 0 1=b.A*(gauge b).B 1 0 ∧
    (gauge b).B 0 0=(gauge b).B 1 1+cg b.physical*(gauge b).B 1 0 := by
  have hY : det (graphY b.A b.T b.z b.y b.c)≠0 := by
    rw [det_eq]; exact u.evenGraph
  have hq : ActualGraph.q b.A b.T≠0 := pow_ne_zero 2 u.plus
  refine ⟨gauge_B_cross b u.physical.T u.physical.A1 hq hY,?_⟩
  have hd := gauge_B_diagonal b u.physical.T u.physical.A1 hq
    u.minus u.Tp u.physical.z2 (graph_y_ne b u)
    u.physical.w u.physical.wz u.g1 hY
  linear_combination hd

theorem planeAe_adjugate (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    planeAe b a t=
      (det ((gauge b).V*(gauge b).J))⁻¹ •
        (adj (((1+(gauge b).av) • (1 : M2)+(gauge b).bv • (gauge b).B)*
          vertexJ b.A)*planeDelta b a t) := by
  have h : det ((gauge b).V*(gauge b).J)≠0 := by
    rw [det_eq]; exact u.evenFrame
  unfold planeAe
  rw [inv2 _ h,Matrix.smul_mul]
  congr 1
  rw [V_formula]
  rfl

theorem planeAe_trace (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    tr (planeAe b a t)=0 := by
  rw [planeAe_adjugate b u]
  have hs (q : K) (M : M2 (K:=K)) : tr (q • M)=q*tr M := by
    simp [tr,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [hs]
  unfold planeDelta
  rw [adj_frame_trace _ _ _ _ _ _ (B_shape_entries b u).1,mul_zero]

theorem planeAe_linear (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    planeLinear b.A (cg b.physical) (planeAe b a t)=0 := by
  rw [planeAe_adjugate b u]
  have hs (q : K) (M : M2 (K:=K)) :
      planeLinear b.A (cg b.physical) (q • M)=
        q*planeLinear b.A (cg b.physical) M := by
    simp [planeLinear,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [hs]
  unfold planeDelta
  rw [adj_frame_plane _ _ _ _ _ _ _ (B_shape_entries b u).1
    (B_shape_entries b u).2,mul_zero]

def planeInput (b : GraphBase K) (a t : K) : Input K :=
  ⟨0,planeAe b a t 0 0,planeAe b a t 1 0⟩

theorem planeAe_basis (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    planeAe b a t=(planeInput b a t).a • boundaryVector b 0+
      (planeInput b a t).b • boundaryVector b 2 := by
  have ht := planeAe_trace b u a t
  have hp := planeAe_linear b u a t
  unfold tr at ht
  unfold planeLinear at hp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeInput,boundaryVector,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul] <;> first | ring | linear_combination ht | linear_combination hp

theorem planeAe_frame (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    (gauge b).V*(gauge b).J*planeAe b a t=planeDelta b a t := by
  rw [planeAe,← mul_assoc,inv_right _ u.evenFrame,one_mul]

def rowOfY (b : GraphBase K) (Y : M2 (K:=K)) : Fin 4 → K :=
  let g := gauge b
  let beta := Y 0 1/g.B 0 1
  let alpha := Y 0 0-beta*g.B 0 0
  let ell := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
  let N := (alpha+g.h*beta) • (1 : M2)-((b.z+1)*beta) • g.Bo
  let Ao := inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo)
  ![ell,Ao 0 0,Ao 0 1,Ao 1 0]

theorem rowOfY_linear (b : GraphBase K) (a t : K) (Y Z : M2 (K:=K))
    (j : Fin 4) :
    rowOfY b (a • Y+t • Z) j=a*rowOfY b Y j+t*rowOfY b Z j := by
  fin_cases j <;>
    simp [rowOfY,adj,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,
      div_eq_mul_inv] <;> ring

theorem rowOfY_boundary0 (b : GraphBase K) (j : Fin 4) :
    boundaryRow b (gauge b) 0 j=
      rowOfY b ((gauge b).V*(gauge b).J*boundaryVector b 0) j := by
  simp [boundaryRow,rowOfY,cache_eq]

theorem rowOfY_boundary2 (b : GraphBase K) (j : Fin 4) :
    boundaryRow b (gauge b) 2 j=
      rowOfY b ((gauge b).V*(gauge b).J*boundaryVector b 2) j := by
  simp [boundaryRow,rowOfY,cache_eq]

/-- The actual eta-dependent oddMix on the graph boundary equals
the original C192 linear map evaluated on the true graph-plane
displacement. In particular no generic odd coefficient is assumed. -/
theorem graph_plane_oddMix (b : GraphBase K) (u : GraphOpen b)
    (a t : K) (j : Fin 4) :
    oddMix (EtaArchive.actualSource b) (planeInput b a t) j=
      rowOfY b (planeDelta b a t) j := by
  have hY :
      (planeInput b a t).a •
        ((gauge b).V*(gauge b).J*boundaryVector b 0)+
      (planeInput b a t).b •
        ((gauge b).V*(gauge b).J*boundaryVector b 2)=planeDelta b a t := by
    rw [← Matrix.mul_smul,← Matrix.mul_smul,← Matrix.mul_add,
      ← planeAe_basis b u a t,planeAe_frame b u a t]
  rw [← hY,rowOfY_linear,← rowOfY_boundary0,← rowOfY_boundary2]
  rw [oddMix_exact]
  simp [boundaryMix,planeInput,boundaryRow,EtaArchive.actualSource]

def planeEll (b : GraphBase K) (a t : K) : K :=
  (2*(a-(gauge b).av)+b.z*(gauge b).h*(t-(gauge b).bv)/(b.z+1))/(gauge b).lv
def deltaN (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  ((a-(gauge b).av)+(gauge b).h*(t-(gauge b).bv)) • (1 : M2)-
    ((b.z+1)*(t-(gauge b).bv)) • (gauge b).Bo
def planeAo (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  inv ((gauge b).Vo*(gauge b).J)*
    ((gauge b).lv⁻¹ • adj (deltaN b a t)-planeEll b a t • (gauge b).Vo)

theorem rowOfY_delta (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    rowOfY b (planeDelta b a t)=
      ![planeEll b a t,planeAo b a t 0 0,planeAo b a t 0 1,planeAo b a t 1 0] := by
  have hb : planeDelta b a t 0 1/(gauge b).B 0 1=t-(gauge b).bv := by
    simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;>
      field_simp [B01_ne b u] <;> ring
  have ha : planeDelta b a t 0 0-(t-(gauge b).bv)*(gauge b).B 0 0=
      a-(gauge b).av := by
    simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  unfold rowOfY
  dsimp only
  rw [hb,ha]
  rfl

theorem graph_plane_slots (b : GraphBase K) (u : GraphOpen b) (a t : K) (j : Fin 4) :
    oddMix (EtaArchive.actualSource b) (planeInput b a t) j=
      (![planeEll b a t,planeAo b a t 0 0,planeAo b a t 0 1,planeAo b a t 1 0] :
        Fin 4 → K) j := by
  rw [graph_plane_oddMix b u,rowOfY_delta b u]

theorem graph_plane_qo (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    qo (EtaArchive.actualSource b) (planeInput b a t)=
      planeLg b a t/(gauge b).lv := by
  rw [qo,graph_plane_slots b u]
  change 1+planeEll b a t=_
  unfold planeEll planeLg graphLg
  have h := lv_formula b
  field_simp [u.physical.z1] at h
  field_simp [lv_ne b u,u.physical.z1]
  linear_combination h

end
end Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
