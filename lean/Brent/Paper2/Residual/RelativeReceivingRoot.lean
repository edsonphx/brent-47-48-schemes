import Brent.Paper2.Residual.RelativeMovingRegular
import Brent.Paper2.Nonlinear.EtaSource
import Brent.Paper2.Residual.ReceivingPencilAnchor

/-! The actual receiving cubic as a polynomial over the nine-variable
formal source. Its coefficient matrices are lifted from the physical
formula; they are not arbitrary matrices with the correct residue.
The derivative is computed on the actual u=1 rational pencil. -/
namespace Brent.Paper2.Residual.RelativeReceivingRoot
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase rulingU receivingA rulingU_mark receivingA_mark)
open RelativeMovingRegular
open PhysicalSource (M8)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

local notation "b₀" => Receiving.anchorBase
local notation "b" => movingBase
local notation "g" => Receiving.gauge b
local notation "g₀" => Receiving.gauge b₀

theorem X_regular : MatAt ctx (Receiving.X b) (Receiving.X b₀) := by
  have hu : (PhysicalSource.D Receiving.anchorBase.physical 1).det≠0 := by
    intro hz
    have hd := congrArg Matrix.det Receiving.anchor_donor_inverse_left
    rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hd
    exact zero_ne_one hd
  exact cache ctx (matrix_mul ctx (donor_regular 0)
    (matrix_inv ctx (donor_regular 1) hu))

theorem Q_regular : MatAt ctx (Receiving.Q b) (Receiving.Q b₀) :=
  cache ctx (matrix_sub ctx
    (matrix_sub ctx (matrix_mul ctx X_regular X_regular)
      (matrix_smul ctx cg_regular X_regular))
    (matrix_smul ctx A_regular (matrix_one ctx)))

theorem neg_matrix_regular {I J : Type*} {A : Matrix I J K} {A₀ : Matrix I J Rat}
    (h : MatAt ctx A A₀) : MatAt ctx (-A) (-A₀) :=
  fun i j => RegularAt.neg ctx (h i j)

theorem powers_regular (n : Nat) :
    At ctx (Receiving.powers (b).A (PhysicalSource.cg (b).physical) n).1
      (Receiving.powers (b₀).A (PhysicalSource.cg (b₀).physical) n).1 ∧
    At ctx (Receiving.powers (b).A (PhysicalSource.cg (b).physical) n).2
      (Receiving.powers (b₀).A (PhysicalSource.cg (b₀).physical) n).2 := by
  induction n with
  | zero => exact ⟨RegularAt.one ctx,RegularAt.zero ctx⟩
  | succ n ih =>
    exact ⟨RegularAt.mul ctx A_regular ih.2,
      RegularAt.sub ctx ih.1 (RegularAt.mul ctx cg_regular ih.2)⟩

theorem coefficient_regular {A : Matrix (Fin 4) (Fin 4) K}
    {A₀ : Matrix (Fin 4) (Fin 4) Rat} (h : MatAt ctx A A₀) (i : Fin 5) :
    At ctx (SmallDet.coeff A i.val) (SmallDet.coeff A₀ i.val) := by
  obtain ⟨L,he,hm⟩ := matrix_lift ctx h
  refine ⟨SmallDet.coeff L i.val,?_,?_⟩
  · simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,he]
  · simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,hm]

theorem remainder_regular (j : Fin 2) :
    At ctx (Receiving.quarticRemainder b j)
      (Receiving.quarticRemainder b₀ j) := by
  have hblock : MatAt ctx (Receiving.block (Receiving.X b) 0)
      (Receiving.block (Receiving.X b₀) 0) := fun i j => X_regular _ _
  unfold Receiving.quarticRemainder
  apply RegularAt.sum
  intro i _
  apply RegularAt.mul ctx (coefficient_regular (neg_matrix_regular hblock) i)
  split
  · exact (powers_regular i.val).1
  · exact (powers_regular i.val).2

def rulingMatrix {F : Type*} [Field F] («b» : Receiving.GraphBase F)
    (G : Receiving.Gauge F) : Matrix (Fin 2) (Fin 2) F :=
  let p := G.tg 1 1
  let q := -G.tg 1 0
  !![p,«b».A*q;q,p-PhysicalSource.cg «b».physical*q]

theorem rulingMatrix_regular :
    MatAt ctx (rulingMatrix b g) (rulingMatrix b₀ g₀) := by
  have hp := tg_regular 1 1
  have hq := RegularAt.neg ctx (tg_regular 1 0)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [rulingMatrix,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const]
  · exact hp
  · exact RegularAt.mul ctx A_regular hq
  · exact hq
  · exact RegularAt.sub ctx hp (RegularAt.mul ctx cg_regular hq)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rulingMatrix_anchor_nonzero : (rulingMatrix b₀ g₀).det≠0 := by
  simp only [rulingMatrix,Receiving.anchor_gauge_tg,Receiving.anchor_cg]
  norm_num [Matrix.det_fin_two,Receiving.anchorBase]

theorem ruling_regular (i : Fin 2) :
    At ctx (Receiving.ruling b g i) (Receiving.ruling b₀ g₀ i) := by
  have hi := matrix_inv ctx rulingMatrix_regular rulingMatrix_anchor_nonzero
  change At ctx ((Receiving.inv (rulingMatrix b g)).mulVec
      (Receiving.quarticRemainder b) i)
    ((Receiving.inv (rulingMatrix b₀ g₀)).mulVec
      (Receiving.quarticRemainder b₀) i)
  unfold Matrix.mulVec dotProduct
  exact RegularAt.sum ctx Finset.univ _ _
    (fun j _ => RegularAt.mul ctx (hi i j) (remainder_regular j))

def actualSource : Receiving.Source K :=
  Receiving.EtaArchive.actualSource b

def input (v : K) : Receiving.Input K := ⟨ctx.emb rulingU,ctx.emb receivingA,v⟩

theorem U_regular : At ctx (ctx.emb rulingU) Receiving.anchorInput.u :=
  ⟨rulingU,rfl,rulingU_mark⟩
theorem a_regular : At ctx (ctx.emb receivingA) Receiving.anchorInput.a :=
  ⟨receivingA,rfl,receivingA_mark⟩

theorem S_regular (v : K) :
    MatAt ctx (Receiving.S actualSource (input v))
      (Receiving.S Receiving.anchorSource Receiving.anchorInput) := by
  unfold Receiving.S
  apply cache
  exact matrix_add ctx Q_regular
    (matrix_smul ctx U_regular
      (matrix_sub ctx (matrix_smul ctx (ruling_regular 0) (matrix_one ctx))
        (matrix_smul ctx (ruling_regular 1) X_regular)))

theorem offset_regular :
    MatAt ctx (offset actualSource (ctx.emb rulingU) (ctx.emb receivingA)) offsetMark := by
  unfold offset offsetMark
  exact matrix_sub ctx (matrix_mul ctx (S_regular 0) (receiver_regular 1))
    (matrix_mul ctx Q_regular (matrix_smul ctx a_regular (donor_regular 1)))

theorem slope_regular : MatAt ctx (slope actualSource) slopeMark :=
  matrix_mul ctx Q_regular (donor_regular 0)

def coeff0 : M8 (K:=Source) := fun i j => RegularAt.lift ctx (offset_regular i j)
def coeff1 : M8 (K:=Source) := fun i j => RegularAt.lift ctx (slope_regular i j)

theorem coeff0_emb : coeff0.map ctx.emb=
    offset actualSource (ctx.emb rulingU) (ctx.emb receivingA) :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem coeff1_emb : coeff1.map ctx.emb=slope actualSource :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem coeff0_mark : coeff0.map constantCoeff=offsetMark :=
  Matrix.ext fun i j => RegularAt.lift_mark ctx _
theorem coeff1_mark : coeff1.map constantCoeff=slopeMark :=
  Matrix.ext fun i j => RegularAt.lift_mark ctx _


def p : Polynomial Source := cubicPolynomial coeff0 coeff1

theorem p_mark : p.map constantCoeff=cubicPolynomial offsetMark slopeMark := by
  rw [p,map_cubicPolynomial,coeff0_mark,coeff1_mark]

theorem root_exists :
    ∃ v : Source, constantCoeff v=Receiving.anchorInput.b ∧ p.eval v=0 := by
  let x : Source := C Receiving.anchorInput.b
  have hz : constantCoeff (p.eval x)=0 := by
    rw [← Polynomial.eval_map_apply,p_mark]
    simpa [x] using anchor_eval
  have hu : IsUnit (constantCoeff (p.derivative.eval x)) := by
    rw [← Polynomial.eval_map_apply,← Polynomial.derivative_map,p_mark]
    exact (isUnit_iff_ne_zero.mpr (by simpa [x] using anchor_derivative_nonzero))
  obtain ⟨v,hv,hm⟩ := Spectral.AdicRoot.lift_simple_root p x hz hu
  exact ⟨v,by simpa [x] using hm,hv⟩

def receivingB : Source := Classical.choose root_exists

theorem receivingB_mark : constantCoeff receivingB=Receiving.anchorInput.b :=
  (Classical.choose_spec root_exists).1
theorem receivingB_root : p.eval receivingB=0 :=
  (Classical.choose_spec root_exists).2

def actualInput : Receiving.Input K := input (ctx.emb receivingB)

theorem actual_cubic : Receiving.cubic actualSource actualInput=0 := by
  have hz := congrArg ctx.emb receivingB_root
  rw [map_zero,← Polynomial.eval_map_apply,p,map_cubicPolynomial,
    coeff0_emb,coeff1_emb,cubicPolynomial_eval] at hz
  have he := pencil_identity actualSource actualInput
  change Receiving.cubicMatrix actualSource actualInput=
    offset actualSource (ctx.emb rulingU) (ctx.emb receivingA)+
      ctx.emb receivingB • slope actualSource at he
  rw [← he] at hz
  exact hz

theorem b_regular : At ctx actualInput.b Receiving.anchorInput.b :=
  ⟨receivingB,rfl,receivingB_mark⟩

end
end Brent.Paper2.Residual.RelativeReceivingRoot
