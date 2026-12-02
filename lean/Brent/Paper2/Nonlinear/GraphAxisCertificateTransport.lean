import Brent.Paper2.Nonlinear.GraphAxisCertificatePlane

/-! Actual odd/even graph transition matrices on the C161 plane.
The C192 affine adjugate numerator is obtained without choosing
a square root or interpolating any source evaluations. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
open PhysicalSource
open GraphReflection
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def planeDt (b : GraphBase K) (a t : K) : K :=
  graphDt b.z (gauge b).h (gauge b).d a t
def planeLg (b : GraphBase K) (a t : K) : K :=
  graphLg b.z (gauge b).h a t
def oddW (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  ((b.z+1)/planeDt b a t) •
    ((a+planeE b a t) • (1 : M2)+t • (gauge b).Bo)
def evenS (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  (1+a) • (1 : M2)+t • (gauge b).B
def oddS (b : GraphBase K) (a t : K) : M2 (K:=K) :=
  (planeLg b a t)⁻¹ • adj (graphN b a t)

theorem graph_Bo_mul_hadY (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).Bo * had b.physical (graphY b.A b.T b.z b.y b.c) =
      had b.physical (MarkedGraph.rawQ b.A b.T) := by
  rw [gaugeBo_binding b u,physicalY_binding b u]
  exact ON_binding b.physical u.physical u.plus u.minus u.Tp

theorem graph_had_pullback (b : GraphBase K) (u : GraphOpen b) (a t : K) :
    had b.physical (graphY b.A b.T (newZ b a t) (newY b a t) b.c) =
      ((planeD b a t)⁻¹ •
        ((a+planeE b a t) • (1 : M2)+t • (gauge b).Bo)) *
      had b.physical (graphY b.A b.T b.z b.y b.c) := by
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,graph_Bo_mul_hadY b u]
  ext i j
  simp [newZ,newY,graphY,had,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    div_eq_mul_inv] <;> ring

theorem newZ_one (b : GraphBase K) (a t : K) (hu : planeD b a t≠0) :
    newZ b a t+1=planeDt b a t/planeD b a t := by
  unfold newZ planeDt graphDt
  change b.z*(a+planeE b a t)/planeD b a t+1 =
    (planeD b a t+b.z*(a+planeE b a t))/planeD b a t
  field_simp [hu] <;> ring

theorem graph_odd_pullback (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) :
    OriginalTotal.graphOdd b.A b.T b.c (newZ b a t) (newY b a t) =
      oddW b a t * OriginalTotal.graphOdd b.A b.T b.c b.z b.y := by
  have hnew :
      OriginalTotal.graphOdd b.A b.T b.c (newZ b a t) (newY b a t) =
      (newZ b a t+1)⁻¹ •
        had b.physical (graphY b.A b.T (newZ b a t) (newY b a t) b.c) := by
    ext i j
    simp [OriginalTotal.graphOdd,OriginalTotal.graphEven,graphY,had,
      Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
  have hold :
      OriginalTotal.graphOdd b.A b.T b.c b.z b.y =
      (b.z+1)⁻¹ • had b.physical (graphY b.A b.T b.z b.y b.c) := by
    ext i j
    simp [OriginalTotal.graphOdd,OriginalTotal.graphEven,graphY,had,
      Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;> ring
  rw [hnew,hold,graph_had_pullback b u,newZ_one b a t hu]
  unfold oddW
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul]
  have hz : b.z+1≠0 := u.physical.z1
  congr 1
  field_simp [hu,ht,hz] <;> ring

theorem evenS_det (b : GraphBase K) (a t : K) :
    det (evenS b a t)=planeD b a t := by
  unfold evenS
  rw [det_linear_two]
  change (1+a)^2+(1+a)*t*(gauge b).h+t^2*(gauge b).d=_
  unfold planeD graphD graphE
  ring

theorem evenS_complement (b : GraphBase K) (a t : K) (hu : planeD b a t≠0) :
    (1 : M2)-evenW b a t=(planeD b a t)⁻¹ • adj (evenS b a t) := by
  have htr : (gauge b).h=(gauge b).B 0 0+(gauge b).B 1 1 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenS,evenW,adj,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul] <;>
    field_simp [hu] <;>
    simp only [planeD,graphD,planeE,graphE,htr] <;> ring

theorem evenS_inverse (b : GraphBase K) (a t : K) (hu : planeD b a t≠0) :
    evenS b a t*((1 : M2)-evenW b a t)=1 := by
  rw [evenS_complement b a t hu,Matrix.mul_smul,adj_left,evenS_det,
    smul_smul,inv_mul_cancel₀ hu,one_smul]

theorem oddW_complement (b : GraphBase K) (a t : K) (ht : planeDt b a t≠0) :
    (1 : M2)-oddW b a t=(planeDt b a t)⁻¹ • graphN b a t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddW,graphN,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul] <;>
    field_simp [ht] <;>
    unfold planeDt graphDt graphD planeE graphE <;> ring

theorem adj_right_two (M : M2 (K:=K)) : adj M*M=det M • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,det,Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_two,smul_eq_mul] <;> ring

/-- C192 supplies the exact inverse of 1-W_o on Phi=0.
Both parity transitions thus refer to the same actual graph point. -/
theorem oddS_inverse (b : GraphBase K) (u : GraphOpen b) (a t : K)
    (hp : planePhi b a t=0) (ht : planeDt b a t≠0)
    (hl : planeLg b a t≠0) :
    oddS b a t*((1 : M2)-oddW b a t)=1 := by
  have hd : det (graphN b a t)=planeLg b a t*planeDt b a t :=
    odd_transition_on_cubic b u a t hp
  rw [oddW_complement b a t ht]
  unfold oddS
  rw [Matrix.smul_mul,Matrix.mul_smul,adj_right_two,hd,smul_smul,smul_smul]
  have h : (planeLg b a t)⁻¹*(planeDt b a t)⁻¹*
      (planeLg b a t*planeDt b a t)=1 := by
    field_simp [ht,hl] <;> ring
  rw [h,one_smul]

end
end Brent.Paper2.Nonlinear.Receiving.GraphAxisCertificate
