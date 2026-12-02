import Brent.Paper2.Nonlinear.GraphCertificateSecants
import Brent.Paper2.Nonlinear.GraphGaugeCenter
import Brent.Paper2.Nonlinear.GraphSecantSampleRank

/-! Exact interpolation for the actual quadratic cross remainder.
The original six-point sample matrix supplies the rank certificate;
its central evaluation vanishes identically, so five physical graph
evaluations suffice. The proof retains the original affine plane
coordinates and separates reference-unit tests from exact polynomial
identities. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open scoped BigOperators
open PhysicalSource GraphReflection GraphAxisCertificate
open ActualCrossReduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def coord (b : GraphBase K) (l a t : K) : K :=
  (planeInput b a t).a+(planeInput b a t).b*l

theorem coord_affine (b : GraphBase K) (l a t : K) :
    coord b l a t=coord b l 0 0+
      a*(coord b l 1 0-coord b l 0 0)+
      t*(coord b l 0 1-coord b l 0 0) := by
  unfold coord planeInput planeAe planeDelta
  simp [Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem coords_injective (b : GraphBase K) (u : GraphOpen b)
    {l m a t a' t' : K} (hlm : l≠m)
    (hc : coord b l a t=coord b l a' t')
    (hd : coord b m a t=coord b m a' t') :
    a=a' ∧ t=t' := by
  unfold coord at hc hd
  have hz : ((planeInput b a t).b-(planeInput b a' t').b)*(l-m)=0 := by
    linear_combination hc-hd
  have hb : (planeInput b a t).b=(planeInput b a' t').b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hlm))
  have ha : (planeInput b a t).a=(planeInput b a' t').a := by
    linear_combination hc-l*hb
  apply planeInput_injective b u
  change Input.mk 0 (planeInput b a t).a (planeInput b a t).b =
    Input.mk 0 (planeInput b a' t').a (planeInput b a' t').b
  rw [ha,hb]

def cx (b : GraphBase K) (l : K) : K := coord b l 1 0-coord b l 0 0
def ct (b : GraphBase K) (l : K) : K := coord b l 0 1-coord b l 0 0
def coordDet (b : GraphBase K) (l m : K) : K :=
  cx b l*ct b m-ct b l*cx b m

theorem coord_line (b : GraphBase K) (l a t : K) :
    coord b l a t=coord b l 0 0+a*cx b l+t*ct b l :=
  coord_affine b l a t

theorem coordDet_ne (b : GraphBase K) (u : GraphOpen b) (l m : K)
    (hlm : l≠m) : coordDet b l m≠0 := by
  intro hz
  have h1 : coord b l (ct b l) (-cx b l)=coord b l 0 0 := by
    rw [coord_line]
    ring
  have h2 : coord b m (ct b l) (-cx b l)=coord b m 0 0 := by
    rw [coord_line]
    unfold coordDet at hz
    linear_combination -hz
  obtain ⟨ht,hx⟩ := coords_injective b u hlm h1 h2
  have hx' : cx b l=0 := neg_eq_zero.mp hx
  have h3 : coord b l (ct b m) (-cx b m)=coord b l 0 0 := by
    rw [coord_line,hx',ht]
    ring
  have h4 : coord b m (ct b m) (-cx b m)=coord b m 0 0 := by
    rw [coord_line]
    ring
  obtain ⟨_,hm⟩ := coords_injective b u hlm h3 h4
  have hm' : cx b m=0 := neg_eq_zero.mp hm
  have h5 : coord b l 1 0=coord b l 0 0 := by
    rw [coord_line,hx']
    ring
  have h6 : coord b m 1 0=coord b m 0 0 := by
    rw [coord_line,hm']
    ring
  exact one_ne_zero (coords_injective b u hlm h5 h6).1

/-- The two root coordinates really are arbitrary independent affine
coordinates on the C161 plane. -/
theorem coords_surjective (b : GraphBase K) (u : GraphOpen b) (l m c d : K)
    (hlm : l≠m) :
    ∃ a t, coord b l a t=c ∧ coord b m a t=d := by
  let D := coordDet b l m
  let C := c-coord b l 0 0
  let E := d-coord b m 0 0
  have hD : D≠0 := coordDet_ne b u l m hlm
  refine ⟨(C*ct b m-ct b l*E)/D,(cx b l*E-C*cx b m)/D,?_,?_⟩
  · rw [coord_line]
    dsimp only [C,E]
    field_simp [hD]
    dsimp only [D,coordDet]
    ring
  · rw [coord_line]
    dsimp only [C,E]
    field_simp [hD]
    dsimp only [D,coordDet]
    ring

/-- The original graph open supplies the same physical denominator
required by the first-chord center certificate. -/
theorem initial_sample_center (b : GraphBase K) (u : GraphOpen b)
    (hh : (gauge b).h≠0) :
    p4 b.z (gauge b).h (gauge b).d = ((gauge b).av,(gauge b).bv) := by
  have hd : centerDen b.z (gauge b).h (gauge b).d≠0 := by
    unfold centerDen
    rw [pow_two (gauge b).h,gauge_reflDen b u]
    exact div_ne_zero u.refl (pow_ne_zero 2 (denB_ne b.physical u.physical u.plus))
  exact initial_sample_center_of_denominator b u.physical.z1 hh hd

/-- Both ordered-root coordinates vanish exactly at the fixed gauge
center. This is an identity in the actual affine plane map. -/
theorem center_coord_zero (b : GraphBase K) (l : K) :
    coord b l (gauge b).av (gauge b).bv = 0 := by
  simp [coord,planeInput,planeAe,planeDelta]

/-- The central sample contributes the zero row to the five-monomial
cross evaluation, before any graph compatibility theorem is used. -/
theorem central_evaluation_zero (b : GraphBase K) (u : GraphOpen b)
    (hh : (gauge b).h≠0) (l m : K) (M : Fin 5 → M8 (K:=K)) :
    let p := samples b.z (gauge b).h (gauge b).d 2
    evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2) = 0 := by
  change evalFive M
    (coord b l (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2)
    (coord b m (p4 b.z (gauge b).h (gauge b).d).1
      (p4 b.z (gauge b).h (gauge b).d).2)=0
  rw [initial_sample_center b u hh]
  simp [center_coord_zero,evalFive,CrossCoefficient.mon,Fin.sum_univ_succ]

def scalarPullback (w : Fin 5 → K) (c0 cx ct d0 dx dt : K) : Fin 6 → K :=
  ![w 0*c0+w 1*d0+w 2*c0^2+w 3*c0*d0+w 4*d0^2,
    w 0*cx+w 1*dx+2*w 2*c0*cx+w 3*(c0*dx+cx*d0)+2*w 4*d0*dx,
    w 0*ct+w 1*dt+2*w 2*c0*ct+w 3*(c0*dt+ct*d0)+2*w 4*d0*dt,
    w 2*cx^2+w 3*cx*dx+w 4*dx^2,
    2*w 2*cx*ct+w 3*(cx*dt+ct*dx)+2*w 4*dx*dt,
    w 2*ct^2+w 3*ct*dt+w 4*dt^2]

def planeMon (a t : K) : Fin 6 → K := ![1,a,t,a*a,a*t,t*t]

theorem scalar_pullback_exact (w : Fin 5 → K) (c0 cx ct d0 dx dt a t : K) :
    ∑ k : Fin 5, CrossCoefficient.mon (c0+a*cx+t*ct) (d0+a*dx+t*dt) k*w k =
      ∑ k : Fin 6, planeMon a t k*scalarPullback w c0 cx ct d0 dx dt k := by
  simp [CrossCoefficient.mon,planeMon,scalarPullback,Fin.sum_univ_succ] <;> ring

def planeCoeffs (b : GraphBase K) (l m : K) (w : Fin 5 → K) : Fin 6 → K :=
  scalarPullback w (coord b l 0 0) (cx b l) (ct b l)
    (coord b m 0 0) (cx b m) (ct b m)

theorem evaluation_pullback (b : GraphBase K) (l m a t : K)
    (M : Fin 5 → M8 (K:=K)) (i j : Fin 8) :
    evalFive M (coord b l a t) (coord b m a t) i j =
      ∑ k : Fin 6, planeMon a t k*
        planeCoeffs b l m (fun k => M k i j) k := by
  rw [coord_line b l a t,coord_line b m a t]
  simpa only [evalFive,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,planeCoeffs]
    using scalar_pullback_exact (fun k => M k i j)
      (coord b l 0 0) (cx b l) (ct b l)
      (coord b m 0 0) (cx b m) (ct b m) a t

/-- Exact finite interpolation: six physical graph evaluations
annihilate every coefficient of the cross remainder. -/
theorem coefficients_of_six_points (b : GraphBase K) (u : GraphOpen b)
    (l m : K) (hlm : l≠m) (M : Fin 5 → M8 (K:=K))
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0)
    (he : ∀ n : Fin 6,
      let p := samples b.z (gauge b).h (gauge b).d n
      evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2)=0) :
    ∀ k : Fin 5, M k=0 := by
  have hzero (c d : K) : evalFive M c d=0 := by
    obtain ⟨a,t,ha,ht⟩ := coords_surjective b u l m c d hlm
    rw [← ha,← ht]
    ext i j
    let v := planeCoeffs b l m (fun k => M k i j)
    let B := sampleMatrix b.z (gauge b).h (gauge b).d
    have hv : B.mulVec v=0 := by
      funext n
      let p := samples b.z (gauge b).h (gauge b).d n
      have hh := congrArg (fun N : M8 (K:=K) => N i j) (he n)
      change evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2) i j=0 at hh
      rw [evaluation_pullback] at hh
      change (∑ k : Fin 6, planeMon p.1 p.2 k*v k)=0
      exact hh
    have hV : v=0 :=
      Closure.mulVec_zero_of_unit_det _ (isUnit_iff_ne_zero.mpr hr) _ hv
    rw [evaluation_pullback]
    change (∑ k : Fin 6, planeMon a t k*v k)=0
    rw [hV]
    simp
  intro k
  ext i j
  have h10 := congrArg (fun N : M8 (K:=K) => N i j) (hzero 1 0)
  have hN10 := congrArg (fun N : M8 (K:=K) => N i j) (hzero (-1) 0)
  have h01 := congrArg (fun N : M8 (K:=K) => N i j) (hzero 0 1)
  have h0N1 := congrArg (fun N : M8 (K:=K) => N i j) (hzero 0 (-1))
  have h11 := congrArg (fun N : M8 (K:=K) => N i j) (hzero 1 1)
  simp [evalFive,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    CrossCoefficient.mon,Fin.sum_univ_succ] at h10 hN10 h01 h0N1 h11
  change M k i j=0
  fin_cases k
  · linear_combination (h10-hN10)/2
  · linear_combination (h01-h0N1)/2
  · linear_combination (h10+hN10)/2
  · linear_combination h11-h10-h01
  · linear_combination (h01+h0N1)/2

/-- Five noncentral physical graph evaluations suffice. The sixth
sample is identically zero by the exact gauge-center identity above. -/
theorem coefficients_of_five_points (b : GraphBase K) (u : GraphOpen b)
    (l m : K) (hlm : l≠m) (M : Fin 5 → M8 (K:=K))
    (hr : (sampleMatrix b.z (gauge b).h (gauge b).d).det≠0)
    (he : ∀ n : Fin 6, n≠2 →
      let p := samples b.z (gauge b).h (gauge b).d n
      evalFive M (coord b l p.1 p.2) (coord b m p.1 p.2)=0) :
    ∀ k : Fin 5, M k=0 := by
  have hh := trace_ne_zero_of_sample_det_ne_zero _ _ _ hr
  apply coefficients_of_six_points b u l m hlm M hr
  intro n
  by_cases hn : n=2
  · subst n
    exact central_evaluation_zero b u hh l m M
  · exact he n hn

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
