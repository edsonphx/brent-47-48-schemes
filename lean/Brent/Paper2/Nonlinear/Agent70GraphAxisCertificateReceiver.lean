import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateBoundary

/-! C192: the exact graph-plane odd matrix has trace zero, so the
three stored odd mixing entries recover all four matrix entries.
This connects the original graph-plane map to the root-free receiver. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
open PhysicalSource
open GraphReflection
open DonorDivisionBoundary
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem Bo_cross (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).Bo 0 1=b.A*(gauge b).Bo 1 0 := by
  rw [gaugeBo_binding b u]
  simp [ON,Matrix.smul_apply,smul_eq_mul] <;> ring

def vo0 (b : GraphBase K) : K :=
  (gauge b).lv⁻¹*(1+(gauge b).av+(gauge b).h*(gauge b).bv-
    (b.z+1)*(gauge b).bv*tr (gauge b).Bo)
def vo1 (b : GraphBase K) : K :=
  (gauge b).lv⁻¹*((b.z+1)*(gauge b).bv)
def delta0 (b : GraphBase K) (a t : K) : K :=
  a-(gauge b).av+(gauge b).h*(t-(gauge b).bv)-
    (b.z+1)*(t-(gauge b).bv)*tr (gauge b).Bo
def delta1 (b : GraphBase K) (t : K) : K :=
  (b.z+1)*(t-(gauge b).bv)

theorem Vo_span (b : GraphBase K) :
    (gauge b).Vo=vo0 b • (1 : M2)+vo1 b • (gauge b).Bo := by
  rw [Vo_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vo0,vo1,rawN,tr,adj,Matrix.add_apply,Matrix.sub_apply,
      Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem deltaAdj_span (b : GraphBase K) (a t : K) :
    adj (deltaN b a t)=delta0 b a t • (1 : M2)+delta1 b t • (gauge b).Bo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [deltaN,delta0,delta1,tr,adj,Matrix.add_apply,Matrix.sub_apply,
      Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem planeAo_trace (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    tr (planeAo b a t)=0 := by
  let x := (gauge b).lv⁻¹*delta0 b a t-planeEll b a t*vo0 b
  let y := (gauge b).lv⁻¹*delta1 b t-planeEll b a t*vo1 b
  have hy :
      (gauge b).lv⁻¹ • adj (deltaN b a t)-planeEll b a t • (gauge b).Vo =
        x • (1 : M2)+y • (gauge b).Bo := by
    rw [deltaAdj_span,Vo_span]
    dsimp only [x,y]
    simp only [smul_add,smul_sub,smul_smul]
    module
  have hd : det ((gauge b).Vo*(gauge b).J)≠0 := by
    rw [det_eq]; exact u.oddFrame
  unfold planeAo
  rw [hy,inv2 _ hd,Matrix.smul_mul]
  have hs (q : K) (M : M2 (K:=K)) : tr (q • M)=q*tr M := by
    simp [tr,Matrix.smul_apply,smul_eq_mul] <;> ring
  rw [hs,Vo_span,ActualDonorCompatibility.J_eq]
  change _ * tr (adj ((vo0 b • (1 : M2)+vo1 b • (gauge b).Bo)*vertexJ b.A)*
      (x • (1 : M2)+y • (gauge b).Bo))=0
  rw [adj_frame_trace _ _ _ _ _ _ (Bo_cross b u),mul_zero]

theorem planeAo_frame (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    (gauge b).Vo*(gauge b).J*planeAo b a t =
      (gauge b).lv⁻¹ • adj (deltaN b a t)-planeEll b a t • (gauge b).Vo := by
  rw [planeAo,← mul_assoc,inv_right _ u.oddFrame,one_mul]

theorem graphN_add (b : GraphBase K) (a t : K) :
    graphN b a t=rawN (gauge b) b.z+deltaN b a t := by
  ext i j
  simp [graphN,rawN,deltaN,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul] <;> ring

theorem adj_add_two (M N : M2 (K:=K)) : adj (M+N)=adj M+adj N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj,Matrix.add_apply] <;> ring

theorem plane_even_frame (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    (gauge b).V+(gauge b).V*(gauge b).J*planeAe b a t=evenS b a t := by
  rw [planeAe_frame b u,V_formula]
  unfold planeDelta evenS
  module

theorem plane_odd_frame (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hl : planeLg b a t≠0) :
    (gauge b).Vo+
      (qo (EtaArchive.actualSource b) (planeInput b a t))⁻¹ •
        ((gauge b).Vo*(gauge b).J*planeAo b a t)=oddS b a t := by
  rw [planeAo_frame b u,graph_plane_qo b u]
  let q := planeLg b a t/(gauge b).lv
  have hq : q≠0 := div_ne_zero hl (lv_ne b u)
  have hqell : 1+planeEll b a t=q := by
    have h := graph_plane_qo b u a t
    rw [qo,graph_plane_slots b u] at h
    exact h
  have hc : q⁻¹*(gauge b).lv⁻¹=(planeLg b a t)⁻¹ := by
    dsimp only [q]
    field_simp [hl,lv_ne b u] <;> ring
  have hf : 1-q⁻¹*planeEll b a t=q⁻¹ := by
    field_simp [hq]
    linear_combination -hqell
  change (gauge b).Vo+q⁻¹ •
    ((gauge b).lv⁻¹ • adj (deltaN b a t)-planeEll b a t • (gauge b).Vo)=_
  calc
    _ = (1-q⁻¹*planeEll b a t) • (gauge b).Vo+
        (q⁻¹*(gauge b).lv⁻¹) • adj (deltaN b a t) := by
      simp only [smul_sub,smul_smul,sub_smul,one_smul]
      module
    _ = _ := by
      rw [hf,hc,Vo_formula,smul_smul,hc,← smul_add,← adj_add_two,
        ← graphN_add]
      rfl

def receiverCorrection (b : GraphBase K) (a t : K) (h : Fin 4) : M2 :=
  if h.val<2 then planeAe b a t else
    (qo (EtaArchive.actualSource b) (planeInput b a t))⁻¹ • planeAo b a t

/-- Exact finite boundary identity for the actual root-free receiving
slices. The source eta is present in the definition and cancels by
graph_plane_slots, rather than being set to zero. -/
theorem graph_plane_receiving (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hQ : (Q b).det≠0) (h : Fin 4) :
    receiving (EtaArchive.actualSource b) (planeInput b a t) h=
      R b.physical h+mix2 (receiverCorrection b a t h) (D b.physical) h := by
  have hL := boundary_L (EtaArchive.actualSource b)
    (planeInput b a t).a (planeInput b a t).b hQ
  change L (EtaArchive.actualSource b) (planeInput b a t)=1 at hL
  have hm : mn (EtaArchive.actualSource b) (planeInput b a t)=
      -(cg b.physical)*(planeInput b a t).a-b.A*(planeInput b a t).b := by
    simp [mn,planeInput,EtaArchive.actualSource] <;> ring
  have htrace : planeAo b a t 1 1= -planeAo b a t 0 0 := by
    have htr := planeAo_trace b u a t
    unfold tr at htr
    linear_combination htr
  fin_cases h <;>
    simp [receiving,cache_eq,hL,hm,receiverCorrection,planeAe_basis b u a t,
      boundaryVector,graph_plane_slots b u a t,mix2,Fin.sum_univ_two,Fin.ofNat,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,smul_add,smul_sub,smul_smul,
      neg_smul,htrace] <;> module

theorem receiverCorrection_frame (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hl : planeLg b a t≠0) (h : Fin 4) :
    ActualDonorCompatibility.Vpair b h+
      ActualDonorCompatibility.Vpair b h*(gauge b).J*receiverCorrection b a t h=
        transitionS b a t h := by
  by_cases he : h.val<2
  · simpa [ActualDonorCompatibility.Vpair,receiverCorrection,transitionS,he]
      using plane_even_frame b u a t
  · simp only [ActualDonorCompatibility.Vpair,receiverCorrection,transitionS,he,if_false]
    rw [Matrix.mul_smul]
    exact plane_odd_frame b u a t hl

end
end Brent.Paper2.Nonlinear.Receiving.Agent70GraphAxisCertificate
