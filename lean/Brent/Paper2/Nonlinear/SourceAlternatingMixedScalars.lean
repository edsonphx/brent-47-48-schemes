import Brent.Paper2.Nonlinear.SourceAlternatingWeighted

/-! Sparse scalar certificates for the mixed receiving Pfaffians.
The reduced receiving quadric is proved directly, without multiplying by or
canceling the possibly zero physical coordinate `z`. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def reducedReceiverQuadric (A B t g z w : K) (d : Fin 4 → K) : K :=
  A*t*g*(w+z)*d 0*d 2+
    B*(g*w*d 0*d 3+(w+z)*d 1*d 2)-t*w*d 1*d 3

def diagonalQuadric (b : Base K) (d : Fin 4 → K) : K :=
  reducedReceiverQuadric b.A (b.A-b.T) (b.T+1) (G b) b.z b.w d

theorem reducedReceiverQuadric_factor (A B t U z w r x y a : K) :
    reducedReceiverQuadric A B t
      (B^2*z*r-U+(B^2+A*t^2)*w*r) z w
      ![a,-A*B*t*z*r*a+U*r*(A*t*(w+z)*x-B*w*y),
        B*a-U*x,-A*t*a+U*y] =
      -U*(r*(B*(w+z)*x+t*w*y)-a)*
        (-A*B*t*z*a+U*(A*t*(w+z)*x-B*w*y)) := by
  dsimp [reducedReceiverQuadric]
  ring

theorem reducedReceiverQuadric_graph (A B t u z w x y : K) :
    reducedReceiverQuadric A B t
      (HomogeneousGraphParity.graph A B t u z w) z w
      (HomogeneousGraphParity.receiverGraph A B t u z w x y)=0 := by
  rw [HomogeneousGraphParity.receiver_graph_normal_form]
  have h := reducedReceiverQuadric_factor A B t (A*u) z w (z+2) x y
    ((z+2)*(B*(w+z)*x+t*w*y))
  simpa only [HomogeneousGraphParity.graph,HomogeneousGraphParity.base,
    HomogeneousGraphParity.scale,sub_self,mul_zero,zero_mul] using h

theorem receiverDiagonal_linear (b : Base K) (x y : K) :
    x • receiverDiagonal b 0+y • receiverDiagonal b 1=
      HomogeneousGraphParity.receiverGraph b.A (b.A-b.T) (b.T+1)
        (4*b.T) b.z b.w x y := by
  ext i
  fin_cases i <;>
    simp [receiverDiagonal,HomogeneousGraphParity.receiverGraph,
      HomogeneousGraphParity.base,HomogeneousGraphParity.reflected,
      HomogeneousGraphParity.lower,W,f,L,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    ring

theorem mixed_graph_value (b : Base K) :
    G b=HomogeneousGraphParity.graph b.A (b.A-b.T) (b.T+1)
      (4*b.T) b.z b.w := by
  simp [G,G0,k,HomogeneousGraphParity.graph,HomogeneousGraphParity.base,
    HomogeneousGraphParity.scale]
  ring

theorem diagonalQuadric_receiver_linear (b : Base K) (x y : K) :
    diagonalQuadric b (x • receiverDiagonal b 0+y • receiverDiagonal b 1)=0 := by
  unfold diagonalQuadric
  rw [receiverDiagonal_linear,mixed_graph_value]
  exact reducedReceiverQuadric_graph ..

theorem diagonal_mixed_flip_defect (b : Base K) (d : Fin 4 → K) :
    mixed (Matrix.diagonal d*rr (PhysicalSource.flip b)*Matrix.diagonal d)
        (tiny (PhysicalSource.flip b))-
      mixed (Matrix.diagonal d*rr b*Matrix.diagonal d) (tiny b)=
      -4*b.r^2*b.s*diagonalQuadric b d := by
  have hg : G (PhysicalSource.flip b)=G b := rfl
  have hk : k (PhysicalSource.flip b)=k b := rfl
  simp only [rr,tiny,hg,hk]
  simp [mixed,SkewProduct.skew,Matrix.diagonal_mul,Matrix.mul_diagonal,
    PhysicalSource.flip,diagonalQuadric,reducedReceiverQuadric]
  ring

theorem diagonal_mixed_flip_receiver_linear (b : Base K) (x y : K) :
    let d := x • receiverDiagonal b 0+y • receiverDiagonal b 1
    mixed (Matrix.diagonal d*rr (PhysicalSource.flip b)*Matrix.diagonal d)
        (tiny (PhysicalSource.flip b))=
      mixed (Matrix.diagonal d*rr b*Matrix.diagonal d) (tiny b) := by
  have h := diagonal_mixed_flip_defect b
    (x • receiverDiagonal b 0+y • receiverDiagonal b 1)
  rw [diagonalQuadric_receiver_linear,mul_zero] at h
  exact sub_eq_zero.mp h

theorem squareCorrection_mixed_flip (b : Base K) :
    mixed (squareCorrection (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=
      mixed (squareCorrection b) (tiny b) := by
  simp [mixed,squareCorrection,tiny,SkewProduct.skew,PhysicalSource.flip,k]
  ring

theorem crossCorrection_mixed_flip (b : Base K) :
    mixed (crossCorrection (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=
      mixed (crossCorrection b) (tiny b) := by
  simp [mixed,crossCorrection,tiny,SkewProduct.skew,PhysicalSource.flip,k]
  ring

theorem zero_pattern_mixed_flip (b : Base K) :
    let c := fun p : Base K => SkewProduct.skew
      ![0,p.s*(p.A-p.T)*(p.r+1),0,-p.A*p.r*(p.T+1)*(p.s-1),0,0]
    mixed (c (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=
      mixed (c b) (tiny b) := by
  dsimp only
  simp [mixed,tiny,SkewProduct.skew,PhysicalSource.flip,k]
  ring

end Brent.Paper2.Nonlinear.SourceAlternating
