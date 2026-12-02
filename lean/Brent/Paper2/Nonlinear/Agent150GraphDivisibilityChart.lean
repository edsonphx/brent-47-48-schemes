import Brent.Paper2.Nonlinear.Agent150GraphDivisibilityQuadratic
import Brent.Paper2.Nonlinear.Agent137GraphCertificate

/-! The C161 plane coordinates and the ACTUAL ordered root chart
coordinates are related by a nonsingular affine transformation.
This permits the degree-two exclusion to act on the original
five reduced cross coefficients, without any graph rank premise. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
open Polynomial PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualCrossReduction
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphCoord (b : GraphBase K) (l a t : K) : K :=
  (planeInput b a t).a+(planeInput b a t).b*l
def coord0 (b : GraphBase K) (l : K) := graphCoord b l 0 0
def coordA (b : GraphBase K) (l : K) := graphCoord b l 1 0-coord0 b l
def coordT (b : GraphBase K) (l : K) := graphCoord b l 0 1-coord0 b l

theorem graphCoord_affine (b : GraphBase K) (l a t : K) :
    graphCoord b l a t=coord0 b l+coordA b l*a+coordT b l*t := by
  simp [coord0,coordA,coordT,graphCoord,planeInput,planeAe,planeDelta,
    Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Fin.sum_univ_two,smul_eq_mul] <;> ring

theorem graphCoords_injective (b : GraphBase K) (u : GraphOpen b)
    {l m a t a' t' : K} (hne : l≠m)
    (hL : graphCoord b l a t=graphCoord b l a' t')
    (hM : graphCoord b m a t=graphCoord b m a' t') :
    a=a' ∧ t=t' := by
  unfold graphCoord at hL hM
  have hh : ((planeInput b a t).b-(planeInput b a' t').b)*(l-m)=0 := by
    linear_combination hL-hM
  have hb : (planeInput b a t).b=(planeInput b a' t').b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne))
  have ha : (planeInput b a t).a=(planeInput b a' t').a := by
    linear_combination hL-l*hb
  apply Agent137GraphCertificate.planeInput_injective b u
  change (⟨0,(planeInput b a t).a,(planeInput b a t).b⟩ : Input K)=
    ⟨0,(planeInput b a' t').a,(planeInput b a' t').b⟩
  rw [ha,hb]

def coordDet (b : GraphBase K) (l m : K) :=
  coordA b l*coordT b m-coordT b l*coordA b m

theorem coordDet_ne (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) : coordDet b l m≠0 := by
  intro hd
  have hL : graphCoord b l (coordT b l) (-coordA b l)=graphCoord b l 0 0 := by
    rw [graphCoord_affine b l (coordT b l) (-coordA b l)]
    change _=coord0 b l
    ring
  have hM : graphCoord b m (coordT b l) (-coordA b l)=graphCoord b m 0 0 := by
    rw [graphCoord_affine b m (coordT b l) (-coordA b l)]
    change _=coord0 b m
    unfold coordDet at hd
    linear_combination -hd
  obtain ⟨hTl,hAl'⟩ := graphCoords_injective b u hne hL hM
  have hAl : coordA b l=0 := neg_eq_zero.mp hAl'
  have hL' : graphCoord b l (coordT b m) (-coordA b m)=graphCoord b l 0 0 := by
    rw [graphCoord_affine b l (coordT b m) (-coordA b m),hAl,hTl]
    change _=coord0 b l
    ring
  have hM' : graphCoord b m (coordT b m) (-coordA b m)=graphCoord b m 0 0 := by
    rw [graphCoord_affine b m (coordT b m) (-coordA b m)]
    change _=coord0 b m
    ring
  obtain ⟨hTm,hAm'⟩ := graphCoords_injective b u hne hL' hM'
  have hAm : coordA b m=0 := neg_eq_zero.mp hAm'
  have hzL : graphCoord b l 1 0=graphCoord b l 0 0 := by
    rw [graphCoord_affine b l 1 0,hAl,hTl]
    change _=coord0 b l
    ring
  have hzM : graphCoord b m 1 0=graphCoord b m 0 0 := by
    rw [graphCoord_affine b m 1 0,hAm,hTm]
    change _=coord0 b m
    ring
  exact one_ne_zero (graphCoords_injective b u hne hzL hzM).1

/-- Exact affine inverse for the two physical chart coordinates. -/
theorem graphCoords_surjective (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) (c d : K) :
    ∃ a t, graphCoord b l a t=c ∧ graphCoord b m a t=d := by
  have hD := coordDet_ne b u hne
  let a := ((c-coord0 b l)*coordT b m-coordT b l*(d-coord0 b m))/coordDet b l m
  let t := (coordA b l*(d-coord0 b m)-(c-coord0 b l)*coordA b m)/coordDet b l m
  refine ⟨a,t,?_,?_⟩
  · rw [graphCoord_affine]
    dsimp [a,t]
    field_simp [hD] <;> simp only [coordDet] <;> ring
  · rw [graphCoord_affine]
    dsimp [a,t]
    field_simp [hD] <;> simp only [coordDet] <;> ring

def evalScalarFive (p : Fin 5 → K) (c d : K) : K :=
  p 0*c+p 1*d+p 2*c^2+p 3*c*d+p 4*d^2

/-- No coefficient can survive a zero polynomial in the intrinsic
plane: the actual affine chart is surjective. -/
theorem scalarFive_zero_of_plane_zero (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) (p : Fin 5 → K)
    (hz : ∀ a t, evalScalarFive p (graphCoord b l a t) (graphCoord b m a t)=0) :
    p=0 := by
  have hh (c d : K) : evalScalarFive p c d=0 := by
    obtain ⟨a,t,hc,hd⟩ := graphCoords_surjective b u hne c d
    simpa only [hc,hd] using hz a t
  have h1 := hh 1 0
  have h2 := hh (-1) 0
  have h3 := hh 0 1
  have h4 := hh 0 (-1)
  have h5 := hh 1 1
  unfold evalScalarFive at h1 h2 h3 h4 h5
  have e0 : p 0=0 := by
    have htwo : 2*(p 0)=0 := by linear_combination h1-h2
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have e1 : p 1=0 := by
    have htwo : 2*(p 1)=0 := by linear_combination h3-h4
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have e2 : p 2=0 := by
    have htwo : 2*(p 2)=0 := by linear_combination h1+h2
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have e4 : p 4=0 := by
    have htwo : 2*(p 4)=0 := by linear_combination h3+h4
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have e3 : p 3=0 := by linear_combination h5-h1-h3
  funext k
  fin_cases k <;> assumption

/-- A matrix version, directly on ActualCrossReduction.evalFive.
This does not invoke any 160-column rank or ruling-symmetry proof. -/
theorem fiveMatrices_zero_of_plane_zero (b : GraphBase K) (u : GraphOpen b)
    {l m : K} (hne : l≠m) (M : Fin 5 → M8 (K:=K))
    (hz : ∀ a t, evalFive M (graphCoord b l a t) (graphCoord b m a t)=0) :
    M=0 := by
  funext k
  ext i j
  have hs : ∀ a t, evalScalarFive (fun r => M r i j)
      (graphCoord b l a t) (graphCoord b m a t)=0 := by
    intro a t
    have h := congrArg (fun N : M8 (K:=K) => N i j) (hz a t)
    simp [evalFive,CrossCoefficient.mon,Fin.sum_univ_succ,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,evalScalarFive] at h ⊢
    linear_combination h
  have hp := scalarFive_zero_of_plane_zero b u hne (fun r => M r i j) hs
  have h := congrFun hp k
  simpa using h

end
end Brent.Paper2.Nonlinear.Receiving.Agent150GraphDivisibility
