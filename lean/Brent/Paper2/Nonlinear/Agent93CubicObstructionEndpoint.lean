import Brent.Paper2.Nonlinear.Agent70GraphAxisCertificateReceiver
import Brent.Paper2.Nonlinear.Agent93CubicObstructionDiscriminant

/-! The rank-one physical graph direction at a graph root.
This is the projective endpoint of the C161 graph-plane transition.
In particular the leading odd transition determinant can be proved
without the eta correction or a generic receiving compatibility. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource GraphReflection DonorDivisionBoundary
open Agent70GraphAxisCertificate
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def endpointA (b : GraphBase K) (m : K) : M2 :=
  m • boundaryVector b 0-boundaryVector b 2

def endpointC (b : GraphBase K) (m : K) : M2 :=
  !![b.A,b.A*m;m,m*m]

def endpointY (b : GraphBase K) (m : K) : M2 :=
  (gauge b).V*(gauge b).J*endpointA b m

theorem endpoint_J (b : GraphBase K) (m : K)
    (hm : m*m+cg b.physical*m=b.A) :
    (gauge b).J*endpointA b m=endpointC b m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointA,endpointC,boundaryVector,ActualDonorCompatibility.J_eq,
      Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_two,
      smul_eq_mul] <;> first | ring | linear_combination hm | linear_combination -hm

def endpointEigen (b : GraphBase K) (m : K) : K :=
  (gauge b).B 0 0+(gauge b).B 1 0*m

theorem endpoint_B (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) :
    (gauge b).B*endpointC b m=endpointEigen b m • endpointC b m := by
  obtain ⟨hb,hc⟩ := B_shape_entries b u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointC,endpointEigen,Matrix.mul_apply,Matrix.smul_apply,
      Fin.sum_univ_two,smul_eq_mul,hb,hc] <;>
    first | ring | linear_combination -(gauge b).B 1 0*hm |
      linear_combination -m*(gauge b).B 1 0*hm

def endpointScale (b : GraphBase K) (m : K) : K :=
  1+(gauge b).av+(gauge b).bv*endpointEigen b m

theorem endpointY_rank_one (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) :
    endpointY b m=endpointScale b m • endpointC b m := by
  rw [endpointY,mul_assoc,endpoint_J b m hm,V_formula,
    Matrix.add_mul,Matrix.smul_mul,one_mul,Matrix.smul_mul,
    endpoint_B b u m hm,smul_smul,← add_smul,endpointScale]

def endpointBeta (b : GraphBase K) (m : K) : K :=
  endpointScale b m*(m/(gauge b).B 1 0)

def endpointAlpha (b : GraphBase K) (m : K) : K :=
  endpointScale b m*(m*m-m/(gauge b).B 1 0*(gauge b).B 1 1)

theorem endpoint_B10_ne (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B 1 0≠0 := by
  intro hz
  have h := (B_shape_entries b u).1
  rw [hz,mul_zero] at h
  exact B01_ne b u h

theorem endpointY_span (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) :
    endpointY b m=endpointAlpha b m • (1 : M2)+endpointBeta b m • (gauge b).B := by
  rw [endpointY_rank_one b u m hm]
  obtain ⟨hb,hc⟩ := B_shape_entries b u
  have hn := endpoint_B10_ne b u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [endpointC,endpointAlpha,endpointBeta,Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hb,hc] <;>
    field_simp [hn] <;>
    first | ring | linear_combination -endpointScale b m*(gauge b).B 1 0*hm |
      linear_combination endpointScale b m*(gauge b).B 1 0*hm

theorem endpoint_det_zero (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) :
    graphE (gauge b).h (gauge b).d (endpointAlpha b m) (endpointBeta b m)=0 := by
  have hz : det (endpointY b m)=0 := by
    rw [endpointY_rank_one b u m hm,det_smul_two]
    simp [det,endpointC] <;> ring
  rw [endpointY_span b u m hm,det_linear_two] at hz
  exact hz

/-- Actual boundary row, including all four original odd slots.
This binds the projective direction to the C192 physical source. -/
theorem endpoint_boundary_slots (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A) (j : Fin 4) :
    m*boundaryRow b (gauge b) 0 j-boundaryRow b (gauge b) 2 j=
      rowOfY b (endpointAlpha b m • (1 : M2)+endpointBeta b m • (gauge b).B) j := by
  rw [← endpointY_span b u m hm,endpointY,endpointA,
    Matrix.mul_sub,Matrix.mul_smul,
    show ((gauge b).V*(gauge b).J*boundaryVector b 2) =
        (1:K) • ((gauge b).V*(gauge b).J*boundaryVector b 2) by simp]
  have he := rowOfY_linear b m (-1)
    ((gauge b).V*(gauge b).J*boundaryVector b 0)
    ((gauge b).V*(gauge b).J*boundaryVector b 2) j
  rw [rowOfY_boundary0,rowOfY_boundary2]
  simpa only [neg_one_smul,add_neg_eq_sub,neg_one_mul,one_smul] using he.symm

def endpointH (b : GraphBase K) (m : K) : K :=
  2*endpointAlpha b m+(gauge b).h*endpointBeta b m

def endpointE (b : GraphBase K) (m : K) : K :=
  -endpointAlpha b m*endpointH b m*(b.z+2)/
    (b.z*endpointH b m+2*endpointAlpha b m)

def endpointD (b : GraphBase K) (m : K) : K :=
  endpointH b m+endpointE b m

def endpointDt (b : GraphBase K) (m : K) : K :=
  endpointD b m+b.z*(endpointAlpha b m+endpointE b m)

def endpointLg (b : GraphBase K) (m : K) : K :=
  2*endpointAlpha b m+b.z*(gauge b).h*endpointBeta b m/(b.z+1)

def endpointN (b : GraphBase K) (m : K) : M2 :=
  (endpointAlpha b m+(gauge b).h*endpointBeta b m) • (1 : M2)-
    ((b.z+1)*endpointBeta b m) • (gauge b).Bo

theorem endpoint_cubic_leading (b : GraphBase K) (m : K)
    (hu : b.z*endpointH b m+2*endpointAlpha b m≠0) :
    b.z*(endpointAlpha b m+endpointE b m)*endpointH b m+
      2*endpointAlpha b m*endpointD b m=0 := by
  unfold endpointD endpointE
  field_simp [hu] <;> ring

/-- The rank-one endpoint odd determinant is already the product
of the two physical transition denominators. No graph-root
commutator zero has been used. -/
theorem endpoint_odd_det (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A)
    (hu : b.z*endpointH b m+2*endpointAlpha b m≠0) :
    det (endpointN b m)=endpointLg b m*endpointDt b m := by
  let a := endpointAlpha b m
  let t := endpointBeta b m
  let h := (gauge b).h
  let d := (gauge b).d
  have he : a^2+h*a*t+d*t^2=0 := endpoint_det_zero b u m hm
  have hc := endpoint_cubic_leading b m hu
  have hz : b.z+1≠0 := u.physical.z1
  have hex :
      det (endpointN b m) =
        (a+h*t)^2-(a+h*t)*((b.z+1)*t)*tr (gauge b).Bo+
          ((b.z+1)*t)^2*det (gauge b).Bo := by
    unfold endpointN
    change det ((a+h*t) • (1:M2)-((b.z+1)*t) • (gauge b).Bo)=_
    simp [det,tr,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    ring
  rw [hex,graph_odd_trace b u,graph_odd_det b u]
  change (a+h*t)^2-(a+h*t)*((b.z+1)*t)*(h/(b.z+1)^2)+
      ((b.z+1)*t)^2*(d/(b.z+1)^2)=_
  change b.z*(a+endpointE b m)*(2*a+h*t)+
      2*a*(2*a+h*t+endpointE b m)=0 at hc
  change _=(2*a+b.z*h*t/(b.z+1))*
      (2*a+h*t+endpointE b m+b.z*(a+endpointE b m))
  calc
    _ = (2*a+b.z*h*t/(b.z+1))*
        (2*a+h*t+endpointE b m+b.z*(a+endpointE b m))+
        (a^2+h*a*t+d*t^2)-
        (b.z*(a+endpointE b m)*(2*a+h*t)+
          2*a*(2*a+h*t+endpointE b m)) := by
      field_simp [hz] <;> ring
    _ = _ := by rw [he,hc,add_zero,sub_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
