import Brent.Paper2.Residual.RelativeFixedGraphJets

/-! Fixed graph directions for the actual ruling coefficients.
The quartic coefficient calculation is polynomial and therefore
commutes with the first-order jet map. -/
namespace Brent.Paper2.Residual.RelativeFixedRuling
open scoped BigOperators
open MvPowerSeries Nonlinear
open RelativeJetArithmetic RelativeFixedGraphJets
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase)
open PhysicalSource (M8)
noncomputable section

local notation "b" => movingBase
local notation "b₀" => Receiving.anchorBase
local notation "g" => Receiving.gauge b
local notation "g₀" => Receiving.gauge b₀

variable (j : Fin 3) (hj : j≠0)
include hj

theorem X_fixed : MatAt j (Receiving.X b) (Receiving.X b₀) :=
  cache (matrix_mul (donor_regular j hj 0)
    (matrix_inv (donor_regular j hj 1) (by decide)))

theorem Q_fixed : MatAt j (Receiving.Q b) (Receiving.Q b₀) :=
  cache (matrix_sub
    (matrix_sub (matrix_mul (X_fixed j hj) (X_fixed j hj))
      (matrix_smul (cg_regular j hj) (X_fixed j hj)))
    (matrix_smul (A_regular j hj) (matrix_one j)))

theorem powers_fixed (n : Nat) :
    Fixed j (Receiving.powers b.A (PhysicalSource.cg b.physical) n).1
      (Receiving.powers b₀.A (PhysicalSource.cg b₀.physical) n).1 ∧
    Fixed j (Receiving.powers b.A (PhysicalSource.cg b.physical) n).2
      (Receiving.powers b₀.A (PhysicalSource.cg b₀.physical) n).2 := by
  induction n with
  | zero => exact ⟨one j,zero j⟩
  | succ n ih =>
    exact ⟨mul (A_regular j hj) ih.2,
      sub ih.1 (mul (cg_regular j hj) ih.2)⟩

omit hj in
theorem coefficient_fixed {A : Matrix (Fin 4) (Fin 4) K}
    {A₀ : Matrix (Fin 4) (Fin 4) Rat} (h : MatAt j A A₀) (i : Fin 5) :
    Fixed j (SmallDet.coeff A i.val) (SmallDet.coeff A₀ i.val) := by
  let L : Matrix (Fin 4) (Fin 4) Source :=
    fun a b => RegularAt.lift ctx (h a b).choose
  have he : L.map ctx.emb=A :=
    Matrix.ext fun a b => RegularAt.lift_emb ctx _
  have hm : L.map constantCoeff=A₀ :=
    Matrix.ext fun a b => RegularAt.lift_mark ctx _
  have hz : L.map (RelativeSourceJets.jet j)=
      A₀.map (TrivSqZeroExt.inl : Rat → DualNumber Rat) := by
    ext a b
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun hm a) b
    · exact (h a b).choose_spec
  refine ⟨RelativeReceivingRoot.coefficient_regular
    (fun a b => (h a b).choose) i,?_⟩
  have he' : ctx.emb (SmallDet.coeff L i.val)=SmallDet.coeff A i.val := by
    simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,he]
  unfold d
  rw [RegularAt.lift_unique ctx _ (SmallDet.coeff L i.val) he']
  -- Direct polynomial naturality in the dual-number ring.
  have hc : RelativeSourceJets.jet j (SmallDet.coeff L i.val)=
      TrivSqZeroExt.inl (SmallDet.coeff A₀ i.val) := by
    simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,hz]
    rw [← Matrix.charpoly_map,Polynomial.coeff_map]
    rfl
  exact congrArg (fun z : DualNumber Rat => z.snd) hc

theorem remainder_fixed (k : Fin 2) :
    Fixed j (Receiving.quarticRemainder b k)
      (Receiving.quarticRemainder b₀ k) := by
  have hblock : MatAt j (Receiving.block (Receiving.X b) 0)
      (Receiving.block (Receiving.X b₀) 0) := fun i l => X_fixed j hj _ _
  have hneg : MatAt j (-Receiving.block (Receiving.X b) 0)
      (-Receiving.block (Receiving.X b₀) 0) := fun i l => neg (hblock i l)
  unfold Receiving.quarticRemainder
  apply sum
  intro i _
  apply mul (coefficient_fixed j hneg i)
  split
  · exact (powers_fixed j hj i.val).1
  · exact (powers_fixed j hj i.val).2

theorem rulingMatrix_fixed :
    MatAt j (RelativeReceivingRoot.rulingMatrix b g)
      (RelativeReceivingRoot.rulingMatrix b₀ g₀) := by
  have hp := tg_regular j hj 1 1
  have hq := neg (tg_regular j hj 1 0)
  intro i l
  fin_cases i <;> fin_cases l <;>
    simp only [RelativeReceivingRoot.rulingMatrix,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
  · exact hp
  · exact mul (A_regular j hj) hq
  · exact hq
  · exact sub hp (mul (cg_regular j hj) hq)

theorem ruling_fixed (k : Fin 2) :
    Fixed j (Receiving.ruling b g k) (Receiving.ruling b₀ g₀ k) := by
  have hi := matrix_inv (rulingMatrix_fixed j hj)
    RelativeReceivingRoot.rulingMatrix_anchor_nonzero
  change Fixed j ((Receiving.inv (RelativeReceivingRoot.rulingMatrix b g)).mulVec
      (Receiving.quarticRemainder b) k)
    ((Receiving.inv (RelativeReceivingRoot.rulingMatrix b₀ g₀)).mulVec
      (Receiving.quarticRemainder b₀) k)
  unfold Matrix.mulVec dotProduct
  exact sum Finset.univ _ _ (fun l _ => mul (hi k l) (remainder_fixed j hj l))

end
end Brent.Paper2.Residual.RelativeFixedRuling
