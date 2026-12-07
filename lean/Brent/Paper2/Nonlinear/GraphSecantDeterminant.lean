import Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant
import Brent.Paper2.Nonlinear.GraphSecantPolynomials

/-! An inverse-free determinant certificate for the original ordered
graph chord samples. Three collinear rows reduce the six-dimensional
determinant to a Vandermonde block and a triangle block. The final
specialization retains the original `chordC / chordA` parameters,
including their values at zero denominators.
-/
namespace Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant

variable {R : Type*} [CommRing R]

/-- A three-point oriented area, without a division by two. -/
def triangleArea (p q r : R × R) : R :=
  (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

/-- Exact determinant factor of the original four successive chords. -/
def chordChainFactor (u v w x : R) : R :=
  u^2*(u-1)*v*w*(1-v)^2*(1-w)*(1-x)*(1-x+x*w*(1-v))

/-- Three points on the first coordinate axis give a triangular
decomposition after swapping the two middle monomial columns. -/
theorem three_collinear_evaluation_det (a t : Fin 6 → R)
    (h0 : t 0=0) (h1 : t 1=0) (h2 : t 2=0) :
    (sixPointEvaluation a t).det =
      -(a 1-a 0)*(a 2-a 0)*(a 2-a 1)*t 3*t 4*t 5*
        ((a 4-a 3)*(t 5-t 3)-(a 5-a 3)*(t 4-t 3)) := by
  let B := (sixPointEvaluation a t).submatrix id (Equiv.swap (2 : Fin 6) 3)
  let A : Matrix (Fin 3) (Fin 3) R :=
    !![1,a 0,(a 0)^2; 1,a 1,(a 1)^2; 1,a 2,(a 2)^2]
  let C : Matrix (Fin 3) (Fin 3) R :=
    !![1,a 3,(a 3)^2; 1,a 4,(a 4)^2; 1,a 5,(a 5)^2]
  let D : Matrix (Fin 3) (Fin 3) R :=
    !![t 3,a 3*t 3,(t 3)^2; t 4,a 4*t 4,(t 4)^2; t 5,a 5*t 5,(t 5)^2]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hblocks : B.submatrix e e=Matrix.fromBlocks A 0 C D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [B,A,C,D,e,sixPointEvaluation,quadraticRow,Matrix.submatrix_apply,
        Equiv.swap_apply_def,finSumFinEquiv,Fin.castAdd,Fin.natAdd,h0,h1,h2]
  have hB : B.det=A.det*D.det := by
    rw [← Matrix.det_submatrix_equiv_self e B,hblocks,Matrix.det_fromBlocks_zero₁₂]
  have hperm : B.det=-(sixPointEvaluation a t).det := by
    have hswap : (2 : Fin 6)≠3 := by decide
    norm_num [B,Matrix.det_permute',Equiv.Perm.sign_swap,hswap]
  have he : (sixPointEvaluation a t).det=-(A.det*D.det) := by
    rw [← hB,hperm,neg_neg]
  rw [he]
  simp [A,D,Matrix.det_fin_three]
  ring

/-- The coordinate map `(a,t) ↦ (t,a+t-1)` has determinant minus
one, whose fourth power in quadratic evaluation is one. -/
theorem line_coordinates_det (a t : Fin 6 → R) :
    (sixPointEvaluation t (fun i => a i+t i-1)).det=
      (sixPointEvaluation a t).det := by
  calc
    _ = (sixPointEvaluation (fun i => 0+a i*0+t i*1)
        (fun i => -1+a i*1+t i*1)).det := by
      congr 1
      ext i j
      fin_cases j <;> simp [sixPointEvaluation,quadraticRow] <;> ring
    _ = _ := by
      rw [sixPointEvaluation_affine_det]
      norm_num

def normalizedChordFirst (u v w x : R) : Fin 6 → R :=
  ![1,0,1-u,v*(1-u),1-w+w*v*(1-u),x*(1-w+w*v*(1-u))]

def normalizedChordSecond (u v w x : R) : Fin 6 → R :=
  ![0,1,u,v*u,w*v*u,x*w*v*u]

/-- The original chord order in the frame with initial points
`(0,0)`, `(1,0)`, `(0,1)`. Only two three-by-three determinants
are expanded in this proof. -/
theorem normalized_chord_evaluation_det (u v w x : R) :
    (sixPointEvaluation (normalizedChordFirst u v w x)
      (normalizedChordSecond u v w x)).det=chordChainFactor u v w x := by
  let a := normalizedChordFirst u v w x
  let t := normalizedChordSecond u v w x
  have h0 : a 0+t 0-1=0 := by simp [a,t,normalizedChordFirst,normalizedChordSecond]
  have h1 : a 1+t 1-1=0 := by simp [a,t,normalizedChordFirst,normalizedChordSecond]
  have h2 : a 2+t 2-1=0 := by
    simp [a,t,normalizedChordFirst,normalizedChordSecond]
  change (sixPointEvaluation a t).det=chordChainFactor u v w x
  rw [← line_coordinates_det a t,three_collinear_evaluation_det _ _ h0 h1 h2]
  simp [a,t,normalizedChordFirst,normalizedChordSecond,chordChainFactor]
  ring

def affineChord (p q : R × R) (u : R) : R × R :=
  (p.1+u*(q.1-p.1),p.2+u*(q.2-p.2))

/-- The six samples retain the order second point, third point,
then the four successive chord points. -/
def chordChain (p q r : R × R) (u v w x : R) : Fin 6 → R × R :=
  let d := affineChord q r u
  let e := affineChord p d v
  let f := affineChord q e w
  let g := affineChord p f x
  ![q,r,d,e,f,g]

/-- Affine transport binds the normalized determinant certificate
to arbitrary initial points. The initial area need not be a unit. -/
theorem chord_chain_evaluation_det (p q r : R × R) (u v w x : R) :
    (sixPointEvaluation (fun i => (chordChain p q r u v w x i).1)
      (fun i => (chordChain p q r u v w x i).2)).det=
      chordChainFactor u v w x*(triangleArea p q r)^4 := by
  let a : Fin 6 → R := fun i => (chordChain p q r u v w x i).1
  let t : Fin 6 → R := fun i => (chordChain p q r u v w x i).2
  have ha : a=(fun i => p.1+normalizedChordFirst u v w x i*(q.1-p.1)+
      normalizedChordSecond u v w x i*(r.1-p.1)) := by
    funext i
    fin_cases i <;>
      simp [a,chordChain,affineChord,normalizedChordFirst,normalizedChordSecond] <;> ring
  have ht : t=(fun i => p.2+normalizedChordFirst u v w x i*(q.2-p.2)+
      normalizedChordSecond u v w x i*(r.2-p.2)) := by
    funext i
    fin_cases i <;>
      simp [t,chordChain,affineChord,normalizedChordFirst,normalizedChordSecond] <;> ring
  change (sixPointEvaluation a t).det=chordChainFactor u v w x*(triangleArea p q r)^4
  rw [ha,ht,sixPointEvaluation_affine_det,normalized_chord_evaluation_det]
  change (triangleArea p q r)^4*chordChainFactor u v w x=
    chordChainFactor u v w x*(triangleArea p q r)^4
  exact mul_comm _ _

end Brent.Paper2.Nonlinear.AffineQuadraticEvaluationDeterminant

namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate

open AffineQuadraticEvaluationDeterminant

variable {F : Type*} [Field F]

/-- The original ordered graph sample determinant, expressed through
its four actual chord parameters. This identity assumes no denominator
is nonzero and does not change any physical point or normalization. -/
theorem sampleMatrix_det_chord_factors (z h d : F) :
    let u := chordC z h d (p2 z) (p3 h)/chordA z h d (p2 z) (p3 h)
    let v := chordC z h d p1 (p4 z h d)/chordA z h d p1 (p4 z h d)
    let w := chordC z h d (p2 z) (p5 z h d)/chordA z h d (p2 z) (p5 z h d)
    let x := chordC z h d p1 (p6 z h d)/chordA z h d p1 (p6 z h d)
    (sampleMatrix z h d).det=
      chordChainFactor u v w x*(triangleArea p1 (p2 z) (p3 h))^4 := by
  let u := chordC z h d (p2 z) (p3 h)/chordA z h d (p2 z) (p3 h)
  let v := chordC z h d p1 (p4 z h d)/chordA z h d p1 (p4 z h d)
  let w := chordC z h d (p2 z) (p5 z h d)/chordA z h d (p2 z) (p5 z h d)
  let x := chordC z h d p1 (p6 z h d)/chordA z h d p1 (p6 z h d)
  change (sampleMatrix z h d).det=
    chordChainFactor u v w x*(triangleArea p1 (p2 z) (p3 h))^4
  have h4 : affineChord (p2 z) (p3 h) u=p4 z h d := rfl
  have h5 : affineChord p1 (p4 z h d) v=p5 z h d := rfl
  have h6 : affineChord (p2 z) (p5 z h d) w=p6 z h d := rfl
  have h7 : affineChord p1 (p6 z h d) x=p7 z h d := rfl
  have hchain : chordChain p1 (p2 z) (p3 h) u v w x=samples z h d := by
    dsimp only [chordChain]
    rw [h4,h5,h6,h7]
    rfl
  have he := chord_chain_evaluation_det (p1 : F × F) (p2 z) (p3 h) u v w x
  rw [hchain] at he
  have hm : sampleMatrix z h d=
      sixPointEvaluation (fun i => (samples z h d i).1)
        (fun i => (samples z h d i).2) := by
    ext i j
    fin_cases j <;> simp only [sampleMatrix,sixPointEvaluation,quadraticRow,pow_two,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  rw [hm]
  exact he

end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
