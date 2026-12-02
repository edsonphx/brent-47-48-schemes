import Brent.Paper2.Nonlinear.Agent137GraphCertificate
import Brent.Paper2.Nonlinear.Agent128GraphPlaneClosure
import Brent.Paper2.Nonlinear.Agent101GraphSymmetryDefect

/-! Actual affine inversion of the C161/C192 graph coordinates.
The graph-plane evaluations are bound to one fixed-source cross
polynomial. No zero is inferred from a modular mark. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent141GraphSymmetry
open PhysicalSource GraphReflection Agent70GraphAxisCertificate
open ActualCrossReduction ActualNumerators Agent26CrossBoundary
open FirstJetPath (diagonalInput)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def frameInv (b : GraphBase K) : M2 :=
  inv ((gauge b).V*(gauge b).J)

def frameSlope (b : GraphBase K) : M2 :=
  frameInv b*(gauge b).B

def planeDet (b : GraphBase K) : K :=
  frameInv b 0 0*frameSlope b 1 0-
    frameSlope b 0 0*frameInv b 1 0

theorem planeInput_offsets (b : GraphBase K) (x y : K) :
    planeInput b ((gauge b).av+x) ((gauge b).bv+y)=
      ⟨0,frameInv b 0 0*x+frameSlope b 0 0*y,
        frameInv b 1 0*x+frameSlope b 1 0*y⟩ := by
  have hAe : planeAe b ((gauge b).av+x) ((gauge b).bv+y)=
      x • frameInv b+y • frameSlope b := by
    unfold planeAe planeDelta frameSlope frameInv
    rw [show (gauge b).av+x-(gauge b).av=x by ring,
      show (gauge b).bv+y-(gauge b).bv=y by ring,
      Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one]
  unfold planeInput
  rw [hAe]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  congr 1 <;> ring

theorem offset_kernel (b : GraphBase K) (u : GraphOpen b)
    (x y : K)
    (h0 : frameInv b 0 0*x+frameSlope b 0 0*y=0)
    (h1 : frameInv b 1 0*x+frameSlope b 1 0*y=0) :
    x=0 ∧ y=0 := by
  have e : planeInput b ((gauge b).av+x) ((gauge b).bv+y)=
      planeInput b ((gauge b).av+0) ((gauge b).bv+0) := by
    rw [planeInput_offsets,planeInput_offsets,h0,h1]
    simp
  obtain ⟨hx,hy⟩ := Agent137GraphCertificate.planeInput_injective b u e
  exact ⟨by linear_combination hx,by linear_combination hy⟩

/-- The actual coordinate determinant is a unit, using the original
graph frame, not an additional physical regularity assumption. -/
theorem planeDet_ne (b : GraphBase K) (u : GraphOpen b) :
    planeDet b≠0 := by
  intro hz
  unfold planeDet at hz
  obtain ⟨hb,ha⟩ := offset_kernel b u (frameSlope b 0 0)
    (-frameInv b 0 0) (by ring) (by linear_combination -hz)
  have ha' : frameInv b 0 0=0 := by linear_combination -ha
  obtain ⟨hd,hc⟩ := offset_kernel b u (frameSlope b 1 0)
    (-frameInv b 1 0) (by rw [hb,ha']; ring) (by ring)
  have hc' : frameInv b 1 0=0 := by linear_combination -hc
  have hbad := offset_kernel b u 1 0
    (by rw [ha']; ring) (by rw [hc']; ring)
  exact one_ne_zero hbad.1

def graphPreimage (b : GraphBase K) (x y : K) : K × K :=
  ((gauge b).av+(frameSlope b 1 0*x-frameSlope b 0 0*y)/planeDet b,
   (gauge b).bv+(frameInv b 0 0*y-frameInv b 1 0*x)/planeDet b)

theorem graphPreimage_input (b : GraphBase K) (u : GraphOpen b) (x y : K) :
    planeInput b (graphPreimage b x y).1 (graphPreimage b x y).2=
      ⟨0,x,y⟩ := by
  let a := (frameSlope b 1 0*x-frameSlope b 0 0*y)/planeDet b
  let t := (frameInv b 0 0*y-frameInv b 1 0*x)/planeDet b
  change planeInput b ((gauge b).av+a) ((gauge b).bv+t)=_
  have hdet := planeDet_ne b u
  have hx : frameInv b 0 0*a+frameSlope b 0 0*t=x := by
    dsimp [a,t]
    field_simp [hdet] <;> unfold planeDet <;> ring
  have hy : frameInv b 1 0*a+frameSlope b 1 0*t=y := by
    dsimp [a,t]
    field_simp [hdet] <;> unfold planeDet <;> ring
  rw [planeInput_offsets,hx,hy]

/-- Every ordered-root chart coordinate pair has an explicit preimage. -/
theorem graphPreimage_root_coords (b : GraphBase K) (u : GraphOpen b)
    (l m c d : K) (hne : l≠m) :
    let p := graphPreimage b ((m*c-l*d)/(m-l)) ((d-c)/(m-l))
    let v := planeInput b p.1 p.2
    v.a+v.b*l=c ∧ v.a+v.b*m=d := by
  dsimp only
  rw [graphPreimage_input b u]
  have hn : m-l≠0 := sub_ne_zero.mpr hne.symm
  constructor <;> dsimp only <;> field_simp [hn] <;> ring

/-- On the graph plane, all five original left coefficient matrices
are constant as functions of the point coordinates. -/
theorem fixed_leftMatrix (b : GraphBase K) (x y x' y' l m : K)
    (hQ : (Q b).det≠0) (h : Fin 2) :
    leftMatrix b ⟨0,x,y⟩ l m h=leftMatrix b ⟨0,x',y'⟩ l m h := by
  unfold leftMatrix leftReduced crossCoeff
  rw [Agent137GraphCertificate.graph_oddAffine_independent b x y x' y' l m hQ h]

/-- The exact graph-plane vanishing now evaluates the same fixed
polynomial as the constant-vector argument. The remaining descent
requires the generic graph cubic and moved-source units. -/
theorem fixed_graph_plane_left (b : GraphBase K) (a t l m : K)
    (o : OpenChart b (planeInput b a t) l m)
    (hu : planeD b a t≠0) (ht : planeDt b a t≠0) (hl : planeLg b a t≠0)
    (hp : planePhi b a t=0) (hg : GraphOpen (movedBase b a t))
    (hd : DonorAlgebra.delta (movedBase b a t).physical≠0)
    (hq : AffineReferenceInverse.q (PhysicalReference.refS b l)
      (PhysicalReference.refB b l) ((planeInput b a t).a+(planeInput b a t).b*l)≠0)
    (hccd : (ActualCubic.chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (h : Fin 2) :
    let v := planeInput b a t
    evalFive (leftMatrix b (diagonalInput b) l m h)
      (v.a+v.b*l) (v.a+v.b*m)=0 := by
  dsimp only
  let v := planeInput b a t
  have hv : v=⟨0,v.a,v.b⟩ := rfl
  have e : leftMatrix b (diagonalInput b) l m h=leftMatrix b v l m h := by
    rw [hv]
    exact fixed_leftMatrix b 0 b.A⁻¹ v.a v.b l m o.Qunit h
  rw [e]
  exact Agent128GraphPlaneClosure.graph_plane_left_remainder b a t l m o
    hu ht hl hp hg hd hq hccd hR h

end
end Brent.Paper2.Nonlinear.Receiving.Agent141GraphSymmetry
