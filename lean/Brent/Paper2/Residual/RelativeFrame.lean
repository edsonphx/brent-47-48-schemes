import Brent.Paper2.Nonlinear.ReceivingMap
import Brent.Paper2.Nonlinear.ReceiverRank
import Brent.Paper2.Geometry.CommonTotalFrame

/-!
Exact first-mode transport from a moving graph gauge to a reference
graph gauge.  Both total flattenings are expressed using the same
upper and lower tensors.  The lower-coordinate transport is a genuine
unit change of frame; the upper-right block compensates the change
of graph.  In particular, the receiver remains rank at most four,
although its first four slices need no longer vanish.

The formula is before the fixed sliceChange of the physical chart.
That change is an invertible first-mode operation and therefore does
not change the rank conclusion.

This file supplies the frame identities, not the independent nonlinear
spectral compatibility or the nine-dimensional differential.
-/
namespace Brent.Paper2.Residual.RelativeFrame
open scoped BigOperators
open Nonlinear
open PhysicalSource (M8)
open Receiving (GraphBase Source)

section Abstract
variable {K : Type*} [CommRing K]
abbrev M := Matrix (Fin 4) (Fin 4) K
abbrev Slice := Matrix (Fin 4) (Fin 64) K

def upperRight (Pβ Pγ : M (K:=K)) (Bγ : (M (K:=K))ˣ) : M (K:=K) :=
  (Pγ-Pβ)*(↑Bγ⁻¹ : M (K:=K))

def lowerRight (Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ) : M (K:=K) :=
  Bβ*(↑Bγ⁻¹ : M (K:=K))

def top (Pβ Pγ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (t b : Slice (K:=K)) : Slice (K:=K) :=
  t+upperRight Pβ Pγ Bγ*b

def bottom (Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (b : Slice (K:=K)) : Slice (K:=K) :=
  lowerRight Bβ Bγ*b

theorem upperRight_cancel (Pβ Pγ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (N : Slice (K:=K)) :
    upperRight Pβ Pγ Bγ*((Bγ : M (K:=K))*N)=(Pγ-Pβ)*N := by
  unfold upperRight
  calc
    _ = (Pγ-Pβ)*(((↑Bγ⁻¹ : M (K:=K))*(Bγ : M (K:=K)))*N) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul, Matrix.one_mul]

theorem lowerRight_cancel (Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (N : Slice (K:=K)) :
    lowerRight Bβ Bγ*((Bγ : M (K:=K))*N)=Bβ*N := by
  unfold lowerRight
  calc
    _ = Bβ*(((↑Bγ⁻¹ : M (K:=K))*(Bγ : M (K:=K)))*N) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul, Matrix.one_mul]

/-- The actual common-total transformation, with no rank argument
or spectral compatibility used to prove its equality. -/
theorem common_total (Pβ Pγ Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (H N : Slice (K:=K)) :
    top Pβ Pγ Bγ (H-Pγ*N) ((Bγ : M (K:=K))*N)=H-Pβ*N ∧
    bottom Bβ Bγ ((Bγ : M (K:=K))*N)=Bβ*N := by
  constructor
  · unfold top
    rw [upperRight_cancel,Matrix.sub_mul]
    abel
  · exact lowerRight_cancel Bβ Bγ N

theorem top_add (Pβ Pγ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (t₀ t₁ b₀ b₁ : Slice (K:=K)) :
    top Pβ Pγ Bγ (t₀+t₁) (b₀+b₁)=
      top Pβ Pγ Bγ t₀ b₀+top Pβ Pγ Bγ t₁ b₁ := by
  unfold top
  rw [Matrix.mul_add]
  abel

theorem bottom_add (Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (b₀ b₁ : Slice (K:=K)) :
    bottom Bβ Bγ (b₀+b₁)=bottom Bβ Bγ b₀+bottom Bβ Bγ b₁ := by
  unfold bottom
  exact Matrix.mul_add _ _ _

theorem inverse_upper (Pβ Pγ : M (K:=K)) (Bβ Bγ : (M (K:=K))ˣ)
    (t b : Slice (K:=K)) :
    top Pγ Pβ Bβ (top Pβ Pγ Bγ t b) (bottom Bβ Bγ b)=t := by
  have hc : upperRight Pγ Pβ Bβ*bottom Bβ Bγ b =
      - (upperRight Pβ Pγ Bγ*b) := by
    unfold upperRight bottom lowerRight
    calc
      _ = (Pβ-Pγ)*(((↑Bβ⁻¹ : M (K:=K))*(Bβ : M (K:=K)))*
            ((↑Bγ⁻¹ : M (K:=K))*b)) := by simp only [Matrix.mul_assoc]
      _ = (Pβ-Pγ)*((↑Bγ⁻¹ : M (K:=K))*b) := by rw [Units.inv_mul,Matrix.one_mul]
      _ = _ := by rw [← Matrix.mul_assoc, show Pβ-Pγ=-(Pγ-Pβ) by abel,
        Matrix.neg_mul,Matrix.neg_mul]
  unfold top
  rw [hc]
  abel

theorem inverse_lower (Bβ Bγ : (M (K:=K))ˣ) (b : Slice (K:=K)) :
    bottom Bγ Bβ (bottom Bβ Bγ b)=b := by
  unfold bottom lowerRight
  calc
    _ = (Bγ : M (K:=K))*(((↑Bβ⁻¹ : M (K:=K))*(Bβ : M (K:=K)))*
        ((↑Bγ⁻¹ : M (K:=K))*b)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Units.inv_mul,Matrix.one_mul,← Matrix.mul_assoc,
        Units.mul_inv,Matrix.one_mul]

theorem equal_frame_top (P : M (K:=K)) (B : (M (K:=K))ˣ)
    (t b : Slice (K:=K)) : top P P B t b=t := by
  simp [top,upperRight]

theorem equal_frame_bottom (B : (M (K:=K))ˣ) (b : Slice (K:=K)) :
    bottom B B b=b := by
  simp [bottom,lowerRight,Units.mul_inv]

def stack {n : Type*} (t b : Matrix (Fin 4) n K) : Matrix (Fin 8) n K :=
  fun i j => if i.val<4 then t (Fin.ofNat 4 i.val) j else b (Fin.ofNat 4 i.val) j

/-- Explicit 8 by 4 factor of the transported receiver. -/
theorem stack_mul (A B : M (K:=K)) (Z : Slice (K:=K)) :
    stack (A*Z) (B*Z)=stack A B*Z := by
  ext i j
  by_cases hi : i.val<4 <;> simp [stack,hi,Matrix.mul_apply]

theorem receiver_factor (Pβ Pγ Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (Z : Slice (K:=K)) :
    stack (top Pβ Pγ Bγ 0 Z) (bottom Bβ Bγ Z)=
      stack (upperRight Pβ Pγ Bγ) (lowerRight Bβ Bγ)*Z := by
  simp only [top,zero_add,bottom,stack_mul]

end Abstract

section Field
variable {K : Type*} [Field K] [DecidableEq K]

theorem receiver_rank_le (Pβ Pγ Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (Z : Slice (K:=K)) (L : Matrix (Fin 8) (Fin 8) K) :
    (L*stack (top Pβ Pγ Bγ 0 Z) (bottom Bβ Bγ Z)).rank≤4 := by
  rw [receiver_factor,← Matrix.mul_assoc]
  calc
    _ ≤ (L*stack (upperRight Pβ Pγ Bγ) (lowerRight Bβ Bγ)).rank :=
      Matrix.rank_mul_le_left _ _
    _ ≤ 4 := by
      simpa using Matrix.rank_le_card_width
        (L*stack (upperRight Pβ Pγ Bγ) (lowerRight Bβ Bγ))

theorem receiver_minor_zero (Pβ Pγ Bβ : M (K:=K)) (Bγ : (M (K:=K))ˣ)
    (Z : Slice (K:=K)) (L : Matrix (Fin 8) (Fin 8) K)
    (i : Fin 5 → Fin 8) (j : Fin 5 → Fin 64) :
    ((L*stack (top Pβ Pγ Bγ 0 Z) (bottom Bβ Bγ Z)).submatrix i j).det=0 :=
  Census.Minors.det_submatrix_eq_zero _ i j (by
    have h := receiver_rank_le Pβ Pγ Bβ Bγ Z L
    omega)

def flatten (s : Fin 4 → M8 (K:=K)) : Slice (K:=K) :=
  fun h i => s h (Fin.ofNat 8 (i.val/8)) (Fin.ofNat 8 i.val)

def graphMatrix (b : GraphBase K) : M (K:=K) :=
  OriginalTotal.graph b.A b.T b.c b.z b.y

def lowerTensor (b : GraphBase K) : Slice (K:=K) :=
  flatten (OriginalTotal.lower b.A b.T b.c)

def upperTensor (b : GraphBase K) : Slice (K:=K) :=
  flatten (OriginalTotal.upper b.physical)

/-- The actual inverse vertex factors in the lower four total slices. -/
def lowerFrame (b : GraphBase K) : M (K:=K) :=
  let g := Receiving.gauge b
  Receiving.blockdiag (Receiving.inv (g.V*g.J)) (Receiving.inv (g.Vo*g.J))

def lowerGraph (b : GraphBase K) : M (K:=K) :=
  lowerFrame b*graphMatrix b

theorem flatten_mix (P : M (K:=K)) (s : Fin 4 → M8 (K:=K)) :
    flatten (OriginalTotal.mix P s)=P*flatten s := by
  ext h i
  simp [flatten,OriginalTotal.mix,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]

theorem flatten_graph (b : GraphBase K) :
    flatten (OriginalTotal.graphShift b.A b.T b.c b.z b.y)=
      graphMatrix b*lowerTensor b :=
  flatten_mix _ _

/-- The upper physical tensor depends on A,T,s,r only, independently
of the two moving graph coordinates. -/
theorem upper_independent (A T s r z y z' y' : K) :
    upperTensor (⟨A,T,s,r,z,y⟩ : GraphBase K)=
      upperTensor (⟨A,T,s,r,z',y'⟩ : GraphBase K) := by
  ext h i
  by_cases hi : i.val/8%8<4 <;>
    fin_cases h <;> simp [upperTensor,flatten,OriginalTotal.upper,hi,
    PhysicalSource.graded,GraphBase.physical,OriginalTotal.physicalBase,
    PhysicalSource.H,PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
    PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,
    PhysicalSource.flipT]

theorem lower_independent (β γ : GraphBase K)
    (hA : β.A=γ.A) (hT : β.T=γ.T) (hc : β.c=γ.c) :
    lowerTensor β=lowerTensor γ := by
  unfold lowerTensor
  rw [hA,hT,hc]

theorem flatten_block_mix (U V : Receiving.M2 (K:=K))
    (s : Fin 4 → M8 (K:=K)) :
    flatten (fun h => Receiving.mix2 (if h.val<2 then U else V) s h)=
      Receiving.blockdiag U V*flatten s := by
  ext h i
  fin_cases h <;>
    norm_num [flatten,Receiving.mix2,Receiving.blockdiag,Matrix.mul_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,Fin.ofNat] <;> rfl

theorem flatten_shift (b : GraphBase K) :
    flatten (Receiving.shiftInPhysical b (Receiving.gauge b))=
      lowerFrame b*flatten (OriginalTotal.shiftFromPhysical b.physical) := by
  unfold Receiving.shiftInPhysical lowerFrame
  simp only [Receiving.cache_eq]
  exact flatten_block_mix _ _ _

/-- The physical shift is bound by the full-field graph identity;
the two graph factors are kept explicit rather than fitted to the
anchor. -/
theorem flatten_shift_graph (b : GraphBase K)
    (hg : ∀ h, OriginalTotal.graphShift b.A b.T b.c b.z b.y h=
      OriginalTotal.shiftFromPhysical b.physical h) :
    flatten (Receiving.shiftInPhysical b (Receiving.gauge b))=
      lowerGraph b*lowerTensor b := by
  rw [flatten_shift,show OriginalTotal.shiftFromPhysical b.physical=
    OriginalTotal.graphShift b.A b.T b.c b.z b.y from (funext hg).symm,
    flatten_graph,lowerGraph,Matrix.mul_assoc]

end Field
end Brent.Paper2.Residual.RelativeFrame
