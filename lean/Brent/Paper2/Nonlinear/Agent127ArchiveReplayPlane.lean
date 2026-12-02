import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateBoundary

/-! C195-G/I: the original graph plane is the entire physical u=0
plane, not just its vertex or diagonal.  Recover both intrinsic
coordinates by the original C192 even frame, using the actual B01
unit.  No compatibility or coefficient vanishing is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent127ArchiveReplay
open PhysicalSource GraphReflection DonorDivisionBoundary
open Agent70GraphAxisCertificate
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def boundaryDisplacement (b : GraphBase K) (a d : K) : M2 :=
  (gauge b).V*(gauge b).J*
    (a • boundaryVector b 0+d • boundaryVector b 2)

theorem boundaryDisplacement_shape (b : GraphBase K) (u : GraphOpen b)
    (a d : K) :
    boundaryDisplacement b a d 0 1=b.A*boundaryDisplacement b a d 1 0 ∧
    boundaryDisplacement b a d 0 0=boundaryDisplacement b a d 1 1+
      cg b.physical*boundaryDisplacement b a d 1 0 := by
  obtain ⟨h01,h00⟩ := B_shape_entries b u
  unfold boundaryDisplacement
  rw [V_formula,ActualDonorCompatibility.J_eq]
  constructor <;>
    simp [boundaryVector,cache_eq,Matrix.mul_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,
      h01,h00] <;> ring

def boundaryBeta (b : GraphBase K) (a d : K) : K :=
  boundaryDisplacement b a d 0 1/(gauge b).B 0 1

def boundaryAlpha (b : GraphBase K) (a d : K) : K :=
  boundaryDisplacement b a d 0 0-boundaryBeta b a d*(gauge b).B 0 0

def boundaryPlaneA (b : GraphBase K) (a d : K) : K :=
  (gauge b).av+boundaryAlpha b a d

def boundaryPlaneT (b : GraphBase K) (a d : K) : K :=
  (gauge b).bv+boundaryBeta b a d

theorem boundaryB10_ne (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B 1 0≠0 := by
  intro hz
  apply B01_ne b u
  rw [(B_shape_entries b u).1,hz,mul_zero]

theorem boundary_span (b : GraphBase K) (u : GraphOpen b) (a d : K) :
    boundaryDisplacement b a d=boundaryAlpha b a d • (1 : M2)+
      boundaryBeta b a d • (gauge b).B := by
  let Y := boundaryDisplacement b a d
  let B := (gauge b).B
  let beta := boundaryBeta b a d
  obtain ⟨hB01,hB00⟩ := B_shape_entries b u
  obtain ⟨hY01,hY00⟩ := boundaryDisplacement_shape b u a d
  change B 0 1=b.A*B 1 0 at hB01
  change B 0 0=B 1 1+cg b.physical*B 1 0 at hB00
  change Y 0 1=b.A*Y 1 0 at hY01
  change Y 0 0=Y 1 1+cg b.physical*Y 1 0 at hY00
  have hb : beta*B 0 1=Y 0 1 := div_mul_cancel₀ _ (B01_ne b u)
  have hb10 : beta*B 1 0=Y 1 0 := by
    apply mul_left_cancel₀ u.physical.A
    linear_combination hb-beta*hB01+hY01
  change Y=(Y 0 0-beta*B 0 0) • (1 : M2)+beta • B
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;>
    first | ring | exact hb.symm | exact hb10.symm |
      linear_combination -hY00+beta*hB00+cg b.physical*hb10

theorem planeDelta_from_boundary (b : GraphBase K) (u : GraphOpen b)
    (a d : K) :
    planeDelta b (boundaryPlaneA b a d) (boundaryPlaneT b a d)=
      boundaryDisplacement b a d := by
  unfold planeDelta boundaryPlaneA boundaryPlaneT
  rw [show (gauge b).av+boundaryAlpha b a d-(gauge b).av=
    boundaryAlpha b a d by ring,
    show (gauge b).bv+boundaryBeta b a d-(gauge b).bv=
    boundaryBeta b a d by ring]
  exact (boundary_span b u a d).symm

theorem planeAe_from_boundary (b : GraphBase K) (u : GraphOpen b)
    (a d : K) :
    planeAe b (boundaryPlaneA b a d) (boundaryPlaneT b a d)=
      a • boundaryVector b 0+d • boundaryVector b 2 := by
  rw [planeAe,planeDelta_from_boundary b u,boundaryDisplacement,
    ← mul_assoc,inv_left _ u.evenFrame,one_mul]

/-- The actual graph-plane coordinates cover every root-free u=0
input exactly.  In particular no density argument is needed for the
coordinate change itself. -/
theorem planeInput_from_boundary (b : GraphBase K) (u : GraphOpen b)
    (a d : K) :
    planeInput b (boundaryPlaneA b a d) (boundaryPlaneT b a d)=
      (⟨0,a,d⟩ : Input K) := by
  unfold planeInput
  rw [planeAe_from_boundary b u a d]
  simp [boundaryVector,cache_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem boundaryParameters_of_planeInput (b : GraphBase K)
    (u : GraphOpen b) (a t : K) :
    boundaryPlaneA b (planeInput b a t).a (planeInput b a t).b=a ∧
    boundaryPlaneT b (planeInput b a t).a (planeInput b a t).b=t := by
  let v := planeInput b a t
  have hY : boundaryDisplacement b v.a v.b=planeDelta b a t := by
    unfold boundaryDisplacement
    change (gauge b).V*(gauge b).J*
      ((planeInput b a t).a • boundaryVector b 0+
        (planeInput b a t).b • boundaryVector b 2)=_
    rw [← planeAe_basis b u a t,planeAe_frame b u a t]
  have hb : boundaryBeta b v.a v.b=t-(gauge b).bv := by
    unfold boundaryBeta
    rw [hY]
    simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul,B01_ne b u]
  have ha : boundaryAlpha b v.a v.b=a-(gauge b).av := by
    unfold boundaryAlpha
    rw [hY,hb]
    simp [planeDelta,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul]
  change boundaryPlaneA b v.a v.b=a ∧ boundaryPlaneT b v.a v.b=t
  unfold boundaryPlaneA boundaryPlaneT
  rw [ha,hb]
  constructor <;> ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent127ArchiveReplay
