import Brent.Paper2.Nonlinear.CubicSmooth
import Brent.Paper2.Nonlinear.ReceivingAnchorData

/-! All 96 entries of the actual three even blocks used in the
smoothness specialization. These are compared to the original
root-free formulas, before evaluating the determinant polynomial. -/
namespace Brent.Paper2.Nonlinear.Receiving
open PhysicalSource
open scoped BigOperators

def cubicRef : Fin 2 → Matrix (Fin 4) (Fin 4) Rat :=
  ![!![-83/10944,-56/171,7/342,0;23/1710,289051/2435040,-7/855,0;
    2/57,-224/95,1299/9880,-79/11970;16/57,280/19,-71/57,-403/9576],
    !![-31/54720,98/855,-49/1710,0;13/3420,-69797/2435040,7/1710,0;
    14/285,-112/95,197/5928,-8/5985;8/57,392/19,-26/19,-403/9576]]

def cubicD0 : Fin 2 → Matrix (Fin 4) (Fin 4) Rat :=
  ![!![655043/1623360,56/57,-7/114,0;-23/570,125713/36480,7/285,0;
    -2/19,672/95,-132827/19000,79/3990;-16/19,-840/19,71/19,-1307/3192],
    !![620867/1623360,-98/285,49/570,0;-13/1140,141841/36480,-7/570,0;
    -14/95,336/95,-127227/19000,8/1995;-8/19,-1176/19,78/19,-1307/3192]]

def cubicD1 : Fin 2 → Matrix (Fin 4) (Fin 4) Rat :=
  ![!![-195097/1623360,308/285,0,2/855;-2/57,469/7296,0,1/1368;
    6/19,224/285,403/2280,-67/11970;48/19,-280/57,-79/57,-10693/124488],
    !![-92569/1623360,42/95,0,-1/855;-49/1140,1379/12160,0,-7/6840;
    42/95,112/285,403/2280,1/315;24/19,-392/57,-16/57,-103/6552]]

theorem ref_entries : ∀ g : Fin 2, ∀ i j : Fin 4,
    block (R anchorBase.physical 1) g i j=cubicRef g i j := by decide
theorem d0_entries : ∀ g : Fin 2, ∀ i j : Fin 4,
    block (D anchorBase.physical 0) g i j=cubicD0 g i j := by decide
theorem d1_entries : ∀ g : Fin 2, ∀ i j : Fin 4,
    block (D anchorBase.physical 1) g i j=cubicD1 g i j := by decide

theorem ref_eq (g : Fin 2) : block (R anchorBase.physical 1) g=cubicRef g :=
  Matrix.ext (ref_entries g)
theorem d0_eq (g : Fin 2) : block (D anchorBase.physical 0) g=cubicD0 g :=
  Matrix.ext (d0_entries g)
theorem d1_eq (g : Fin 2) : block (D anchorBase.physical 1) g=cubicD1 g :=
  Matrix.ext (d1_entries g)

def reducedPencil (g : Fin 2) (a b w : Rat) : Matrix (Fin 4) (Fin 4) Rat :=
  w • cubicRef g+b • cubicD0 g-a • cubicD1 g

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem determinant_binding (a b w : Rat) :
    SmallDet.det4 (reducedPencil 0 a b w)-
      SmallDet.det4 (reducedPencil 1 a b w)=
        w*(7/17580209587200000)*CubicSmooth.cubic a b w := by
  norm_num [SmallDet.det4,SmallDet.det3,reducedPencil,cubicRef,cubicD0,cubicD1,
    CubicSmooth.cubic,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- The actual affine receiving determinant at u=0, with the
irrelevant common Q factor removed. The factor w above is the
homogenized cancellation of the degree-four donor determinant. -/
theorem actual_reduced_cubic (a b : Rat) :
    SmallDet.det4 (block (R anchorBase.physical 1+b • D anchorBase.physical 0-
      a • D anchorBase.physical 1) 0)-
    SmallDet.det4 (block (R anchorBase.physical 1+b • D anchorBase.physical 0-
      a • D anchorBase.physical 1) 1)=
      (7/17580209587200000)*CubicSmooth.cubic a b 1 := by
  have h (g : Fin 2) :
      block (R anchorBase.physical 1+b • D anchorBase.physical 0-
        a • D anchorBase.physical 1) g=reducedPencil g a b 1 := by
    ext i j
    simp only [block,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    change block (R anchorBase.physical 1) g i j+b*block (D anchorBase.physical 0) g i j-
      a*block (D anchorBase.physical 1) g i j=_
    rw [ref_eq,d0_eq,d1_eq]
    simp [reducedPencil]
  rw [h 0,h 1,determinant_binding,one_mul]

end Brent.Paper2.Nonlinear.Receiving
