import Brent.Paper2.Nonlinear.Agent93CubicObstructionEndpointTransport
import Brent.Paper2.Nonlinear.Agent93CubicObstructionMixed
import Brent.Paper2.Nonlinear.Agent82OddCubicGraphRemainder

/-! The physical odd graph-root numerator is a transported donor
linear combination at the rank-one endpoint. Only endpoint units
are hypotheses, not odd or cross compatibility. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
open PhysicalSource GraphReflection DonorDivisionBoundary
open Agent70GraphAxisCertificate ActualDonorCancellation ActualDonorDivision
open ActualNumerators ActualOddRulingDegree DonorDivisionActualCoefficients
open PhysicalReference (weightedZ)
open DonorCompatibility (commute_smul commute_inverse)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def endpointEll (b : GraphBase K) (m : K) : K :=
  endpointLg b m/(gauge b).lv
def endpointAO (b : GraphBase K) (m : K) : M2 :=
  planeAo b (endpointAlpha b m+(gauge b).av) (endpointBeta b m+(gauge b).bv)

theorem endpoint_slots (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) (j : Fin 4) :
    m*boundaryRow b (gauge b) 0 j-boundaryRow b (gauge b) 2 j=
      (![endpointEll b m,endpointAO b m 0 0,endpointAO b m 0 1,
        endpointAO b m 1 0] : Fin 4 → K) j := by
  have hd : planeDelta b (endpointAlpha b m+(gauge b).av)
      (endpointBeta b m+(gauge b).bv)=
        endpointAlpha b m • (1:M2)+endpointBeta b m • (gauge b).B := by
    simp [planeDelta]
  rw [endpoint_boundary_slots b u m hm j,← hd,rowOfY_delta b u]
  have he : planeEll b (endpointAlpha b m+(gauge b).av)
      (endpointBeta b m+(gauge b).bv)=endpointEll b m := by
    simp [planeEll,endpointEll,endpointLg]
  rw [he]
  rfl

theorem endpoint_boundary_matrix (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A) :
    m • boundaryMatrix b 0-boundaryMatrix b 2=endpointAO b m := by
  have h1 := endpoint_slots b u m hm 1
  have h2 := endpoint_slots b u m hm 2
  have h3 := endpoint_slots b u m hm 3
  have ht := planeAo_trace b u (endpointAlpha b m+(gauge b).av)
    (endpointBeta b m+(gauge b).bv)
  change endpointAO b m 0 0+endpointAO b m 1 1=0 at ht
  change _=endpointAO b m 0 0 at h1
  change _=endpointAO b m 0 1 at h2
  change _=endpointAO b m 1 0 at h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boundaryMatrix,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] <;>
    first | exact h1 | exact h2 | exact h3 | linear_combination -h1-ht

theorem endpoint_AO_frame (b : GraphBase K) (u : GraphOpen b) (m : K) :
    (gauge b).Vo*(gauge b).J*endpointAO b m =
      (gauge b).lv⁻¹ • adj (endpointN b m)-endpointEll b m • (gauge b).Vo := by
  unfold endpointAO
  rw [planeAo_frame b u]
  simp [deltaN,planeEll,endpointN,endpointEll,endpointLg]

def endpointBoundaryFamily (b : GraphBase K) (m : K) (k : Fin 4) : M8 :=
  endpointEll b m • R b.physical k+mix2 (endpointAO b m) (D b.physical) k

theorem endpoint_boundary_family (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A) (h : Fin 2) :
    Agent57GraphAxis.boundaryNumerator b m h=endpointBoundaryFamily b m (oddIndex h) := by
  have he : m*Ea b-Ec b=endpointEll b m := endpoint_slots b u m hm 0
  have hmix : m • Ba b h-Bc b h=fullMix b (endpointAO b m) h := by
    rw [← endpoint_boundary_matrix b u m hm]
    simp [Ba,Bc,fullMix,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,smul_add,sub_smul,smul_smul] <;> module
  rw [Agent57GraphAxis.boundaryNumerator,he]
  change endpointEll b m • R b.physical (oddIndex h)+
      m • Ba b h-Bc b h=_
  rw [add_sub_assoc,hmix,endpointBoundaryFamily]
  congr 1
  fin_cases h <;> simp [fullMix,mix2,oddIndex,Fin.sum_univ_two,Fin.ofNat]

private theorem mix2_scale_family (M : M2 (K:=K)) (c : K)
    (f : Fin 4 → M8 (K:=K)) (h : Fin 4) :
    mix2 M (fun j => c • f j) h=c • mix2 M f h := by
  simp [mix2,Fin.sum_univ_two,smul_add,smul_smul] <;> module

private theorem mix2_scale_matrix (M : M2 (K:=K)) (c : K)
    (f : Fin 4 → M8 (K:=K)) (h : Fin 4) :
    mix2 (c • M) f h=c • mix2 M f h := by
  simp [mix2,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,smul_add,smul_smul]

/-- Exact donor odd transport through the endpoint inverse. -/
theorem endpoint_odd_transport (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (hl : endpointLg b m≠0)
    (hg : GraphOpen (endpointBase b m)) (h : Fin 2) :
    mix2 (endpointOddS b m) (D (endpointBase b m).physical) (oddIndex h)=
      OriginalTotal.upper b.physical (oddIndex h)+
      mix2 (endpointOddS b m-1) (D b.physical) (oddIndex h) := by
  let S := endpointOddS b m
  let W := endpointOddW b m
  have hh : mix2 S (D (endpointBase b m).physical) (oddIndex h)=
      mix2 S (fun j => OriginalTotal.upper b.physical j-
        mix2 W (OriginalTotal.shiftFromPhysical b.physical) j) (oddIndex h) := by
    apply mix2_congr_pair
    intro j
    rw [endpoint_moved_donor b u m hm hL hu ht hg]
    fin_cases h <;> fin_cases j <;> rfl
  have hi := endpoint_odd_inverse b u m hm hL ht hl
  change S*(1-W)=1 at hi
  rw [Matrix.mul_sub,Matrix.mul_one] at hi
  have hw : S*W=S-1 := by rw [← hi]; abel
  rw [hh,mix2_sub_family,ActualDonorCompatibility.mix2_comp,hw]
  simp_rw [donor_upper_shift,mix2_sub_family,mix2_sub_matrix,
    ActualDonorCompatibility.mix2_one]
  abel

theorem endpoint_boundary_in_frame (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (hl : endpointLg b m≠0)
    (hg : GraphOpen (endpointBase b m)) (h : Fin 2) :
    mix2 ((gauge b).Vo*(gauge b).J) (endpointBoundaryFamily b m) (oddIndex h)=
      endpointEll b m •
        mix2 (endpointOddS b m) (D (endpointBase b m).physical) (oddIndex h) := by
  let F := (gauge b).Vo*(gauge b).J
  let S := endpointOddS b m
  let e := endpointEll b m
  have hf : fixedFrame b (oddIndex h)=F := by fin_cases h <;> rfl
  have hv : ActualDonorCompatibility.Vpair b (oddIndex h)=(gauge b).Vo := by
    fin_cases h <;> rfl
  have hb := frame_base b u (oddIndex h)
  rw [hf,hv] at hb
  have hC : F*endpointAO b m=e • S-e • (gauge b).Vo := by
    rw [endpoint_AO_frame b u m]
    change _=_
    unfold e S endpointEll endpointOddS
    simp only [smul_smul]
    rw [show endpointLg b m/(gauge b).lv*(endpointLg b m)⁻¹=
        (gauge b).lv⁻¹ by field_simp [hl,lv_ne b u] <;> ring]
  change mix2 F (fun k => e • R b.physical k+
    mix2 (endpointAO b m) (D b.physical) k) (oddIndex h)=_
  rw [mix2_add_family,mix2_scale_family,ActualDonorCompatibility.mix2_comp,hb,hC,
    endpoint_odd_transport b u m hm hL hu ht hl hg]
  simp only [mix2_sub_matrix,mix2_scale_matrix,smul_add,smul_sub,
    ActualDonorCompatibility.mix2_one]
  abel

/-- The original odd numerator is a scalar times a linear
combination of the two actual moved odd donors. -/
theorem endpoint_boundary_as_donor (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0) (hl : endpointLg b m≠0)
    (hg : GraphOpen (endpointBase b m)) (h : Fin 2) :
    Agent57GraphAxis.boundaryNumerator b m h =
      endpointEll b m • mix2 (inv ((gauge b).Vo*(gauge b).J)*endpointOddS b m)
        (D (endpointBase b m).physical) (oddIndex h) := by
  let F := (gauge b).Vo*(gauge b).J
  let f := endpointBoundaryFamily b m
  let S := endpointOddS b m
  let P := (endpointBase b m).physical
  rw [endpoint_boundary_family b u m hm h]
  change f (oddIndex h)=_
  calc
    _ = mix2 (inv F*F) f (oddIndex h) := by
      rw [inv_left _ u.oddFrame,ActualDonorCompatibility.mix2_one]
    _ = mix2 (inv F) (fun j => mix2 F f j) (oddIndex h) :=
      (ActualDonorCompatibility.mix2_comp _ _ _ _).symm
    _ = mix2 (inv F) (fun j => endpointEll b m • mix2 S (D P) j) (oddIndex h) := by
      apply mix2_congr_pair
      intro j
      fin_cases h <;> fin_cases j <;>
        first | exact endpoint_boundary_in_frame b u m hm hL hu ht hl hg 0 |
          exact endpoint_boundary_in_frame b u m hm hL hu ht hl hg 1
    _ = _ := by rw [mix2_scale_family,ActualDonorCompatibility.mix2_comp]

def endpointReference (b : GraphBase K) (m : K) : M8 :=
  D b.physical 0+m • D b.physical 1

theorem endpointScale_ne (b : GraphBase K) (u : GraphOpen b) (m : K)
    (hm : m*m+cg b.physical*m=b.A) : endpointScale b m≠0 := by
  intro hs
  have hY := endpointY_rank_one b u m hm
  rw [hs,zero_smul] at hY
  unfold endpointY at hY
  have h := congrArg (fun M : M2 => inv ((gauge b).V*(gauge b).J)*M) hY
  rw [← mul_assoc,inv_left _ u.evenFrame,one_mul,mul_zero] at h
  have he := congrFun (congrFun h 1) 0
  simp [endpointA,boundaryVector,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul] at he

/-- Even reference transport with the rank-one covector, not an
inverse of the singular even transition. -/
theorem endpoint_reference_as_donor (b : GraphBase K) (u : GraphOpen b)
    (m : K) (hm : m*m+cg b.physical*m=b.A)
    (hL : b.z*endpointH b m+2*endpointAlpha b m≠0)
    (hu : endpointD b m≠0) (ht : endpointDt b m≠0)
    (hg : GraphOpen (endpointBase b m)) :
    endpointReference b m =
      (endpointScale b m*m)⁻¹ •
        mix2 (endpointY b m) (D (endpointBase b m).physical) 1 := by
  have hm0 : m≠0 := by
    intro hz
    rw [hz,mul_zero,mul_zero,add_zero] at hm
    exact u.physical.A hm.symm
  let Y := endpointY b m
  let W := endpointEvenW b m
  have hh : mix2 Y (D (endpointBase b m).physical) 1=
      mix2 Y (fun j => OriginalTotal.upper b.physical j-
        mix2 W (OriginalTotal.shiftFromPhysical b.physical) j) 1 := by
    apply mix2_congr_pair
    intro j
    rw [endpoint_moved_donor b u m hm hL hu ht hg]
    fin_cases j <;> rfl
  rw [hh,mix2_sub_family,ActualDonorCompatibility.mix2_comp,
    endpoint_even_preserves b u m hm hu,← mix2_sub_family]
  have hD : (fun j => OriginalTotal.upper b.physical j-
      OriginalTotal.shiftFromPhysical b.physical j)=D b.physical := by
    funext j
    exact (donor_upper_shift b.physical j).symm
  rw [hD,endpointY_rank_one b u m hm]
  have hscalar : endpointScale b m*m≠0 := mul_ne_zero (endpointScale_ne b u m hm) hm0
  have hmix : mix2 (endpointScale b m • endpointC b m) (D b.physical) 1=
      (endpointScale b m*m) • endpointReference b m := by
    simp [mix2,endpointC,endpointReference,Fin.sum_univ_two,Fin.ofNat,
      Matrix.smul_apply,smul_eq_mul,smul_add,smul_smul] <;> module
  rw [hmix,smul_smul,inv_mul_cancel₀ hscalar,one_smul]

end
end Brent.Paper2.Nonlinear.Receiving.Agent93CubicObstruction
