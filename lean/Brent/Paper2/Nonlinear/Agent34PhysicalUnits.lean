import Brent.Paper2.Nonlinear.ActualCrossReduction
import Brent.Paper2.Nonlinear.Agent27RankReference

/-! Units on the actual ordered cover, transferred through the mixed-characteristic
localization. This does not identify that localization with the marked formal
receiving local ring. -/
namespace Brent.Paper2.Nonlinear.Agent34PhysicalUnits
open Agent27RankSource Agent27RankPhysical ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem generic_ne {o : Fin 2} {x : K} {a : E}
    (h : At (ctx o) x a) (ha : a ≠ 0) : x ≠ 0 := by
  obtain ⟨r,hr,hm⟩ := h
  intro hx
  have hz : (ctx o).emb r = (ctx o).emb 0 := by
    rw [hr,hx,map_zero]
  have he : r = 0 := (ctx o).inj hz
  exact ha (by rw [← hm,he,map_zero])

theorem lifted_unit {o : Fin 2} {x : K} {a : E}
    (h : At (ctx o) x a) (ha : a ≠ 0) :
    ∃ r : Local o, emb o r = x ∧ mark o r = a ∧ IsUnit r := by
  obtain ⟨r,hr,hm⟩ := h
  exact ⟨r,hr,hm, (ctx o).unit r (by rw [hm]; exact ha)⟩

local macro "scalar_regular" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | apply ModularRegularAt.div
    | decide))

theorem physical_G_regular (o : Fin 2) :
    At (ctx o) (PhysicalSource.G base.physical)
      (PhysicalSource.G anchor.physical) := by
  have hA : At (ctx o) base.physical.A anchor.physical.A := A_regular o
  have hT : At (ctx o) base.physical.T anchor.physical.T := T_regular o
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hw := w_regular o
  unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
  scalar_regular

theorem physical_open (o : Fin 2) : PhysicalSource.UnitOpen base.physical := by
  have hA : At (ctx o) base.physical.A anchor.physical.A := A_regular o
  have hT : At (ctx o) base.physical.T anchor.physical.T := T_regular o
  have hs : At (ctx o) base.physical.s anchor.physical.s := s_regular o
  have hr : At (ctx o) base.physical.r anchor.physical.r := r_regular o
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hw := w_regular o
  have h1 := ModularRegularAt.one (ctx o)
  have h2 := ModularRegularAt.nat (ctx o) 2
  exact ⟨generic_ne hA (by decide), generic_ne hT (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hA h1) (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hA
      (ModularRegularAt.pow (ctx o) hT 2)) (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hs hr) (by decide),
    generic_ne (ModularRegularAt.add (ctx o)
      (ModularRegularAt.mul (ctx o) hs hr) h1) (by decide),
    generic_ne hz (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hz h1) (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hz h2) (by decide),
    generic_ne hw (by decide),
    generic_ne (ModularRegularAt.add (ctx o) hw hz) (by decide),
    generic_ne (physical_G_regular o) (by decide)⟩

theorem original_source_den (o : Fin 2) :
    PhysicalSource.sourceDen base.physical ≠ 0 :=
  PhysicalSource.sourceDen_ne_zero _ (physical_open o)

theorem r_nonzero (o : Fin 2) : base.r ≠ 0 :=
  generic_ne (r_regular o) (by decide)

theorem donor_reference (o : Fin 2) :
    (PhysicalSource.D base.physical 1).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (donor_regular o 1)) (by decide)

theorem receiver_reference (o : Fin 2) :
    (PhysicalSource.R base.physical 1).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (receiver_regular o 1)) (by decide)

theorem omega_nonzero (o : Fin 2) :
    (PhysicalSource.Om base.physical).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (Agent27RankReference.om_regular o)) (by decide)

theorem Q_nonzero (o : Fin 2) : (Receiving.Q base).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (Agent27RankReference.q_regular o)) (by decide)

theorem ruling_matrix_nonzero (o : Fin 2) :
    (Receiving.ActualRulingRatio.rulingMatrix base).det ≠ 0 :=
  generic_ne (matrix_det (ctx o)
    (Agent27RankReference.ruling_matrix_regular o)) (by decide)

theorem ruling_zero_nonzero (o : Fin 2) :
    Receiving.ruling base (Receiving.gauge base) 0 ≠ 0 :=
  generic_ne (Agent27RankReference.ruling_regular o 0) (by decide)

theorem companion_den_nonzero (o : Fin 2) :
    1 + PhysicalReference.rulingRatio base * firstRoot ≠ 0 :=
  generic_ne (ModularRegularAt.add (ctx o) (ModularRegularAt.one (ctx o))
    (ModularRegularAt.mul (ctx o) (Agent27RankReference.ratio_regular o)
      (first_regular o))) (by fin_cases o <;> decide)

theorem ordered_distinct (o : Fin 2) : firstRoot ≠ secondRoot := by
  have h := generic_ne (ModularRegularAt.sub (ctx o) (first_regular o)
    (Agent27RankReference.second_regular o)) (by fin_cases o <;> decide)
  exact sub_ne_zero.mp h

theorem mobius_nonzero (o : Fin 2) :
    PhysicalReference.rulingRatio base * PhysicalSource.cg base.physical +
      base.A * (PhysicalReference.rulingRatio base)^2 - 1 ≠ 0 :=
  generic_ne (ModularRegularAt.sub (ctx o)
    (ModularRegularAt.add (ctx o)
      (ModularRegularAt.mul (ctx o) (Agent27RankReference.ratio_regular o)
        (cg_regular o))
      (ModularRegularAt.mul (ctx o) (A_regular o)
        (ModularRegularAt.pow (ctx o) (Agent27RankReference.ratio_regular o) 2)))
    (ModularRegularAt.one (ctx o))) (by decide)

def orderedInput (a b : K) : Receiving.Input K :=
  ⟨(firstRoot * secondRoot + base.A) /
    Receiving.ruling base (Receiving.gauge base) 0,a,b⟩

theorem ordered_sum_prod (o : Fin 2) (a b : K) :
    firstRoot + secondRoot = -PhysicalSource.cg base.physical -
      (orderedInput a b).u * Receiving.ruling base (Receiving.gauge base) 1 ∧
    firstRoot * secondRoot = (orderedInput a b).u *
      Receiving.ruling base (Receiving.gauge base) 0 - base.A := by
  exact companion_sum_prod base.A (PhysicalSource.cg base.physical)
    (Receiving.ruling base (Receiving.gauge base) 0)
    (Receiving.ruling base (Receiving.gauge base) 1) firstRoot
    (ruling_zero_nonzero o) (companion_den_nonzero o)

theorem left_reference_nonzero (o : Fin 2) :
    (PhysicalReference.refR base firstRoot).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (Agent27RankReference.left_regular o).r)
    (by fin_cases o <;> decide)

theorem right_reference_nonzero (o : Fin 2) :
    (PhysicalReference.refR base secondRoot).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (Agent27RankReference.right_regular o).r)
    (by fin_cases o <;> decide)

theorem left_gram_nonzero (o : Fin 2) :
    (Receiving.ActualAffineInverse.Lfull base firstRoot).det ≠ 0 := by
  unfold Receiving.ActualAffineInverse.Lfull
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (left_reference_nonzero o) (omega_nonzero o)

theorem right_gram_nonzero (o : Fin 2) :
    (Receiving.ActualAffineInverse.Lfull base secondRoot).det ≠ 0 := by
  unfold Receiving.ActualAffineInverse.Lfull
  rw [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (right_reference_nonzero o) (omega_nonzero o)

theorem intertwiner_nonzero (o : Fin 2) :
    (Receiving.CubicBalance.blockAt
      (Receiving.CubicBalance.intertwiner base) 0 1).det ≠ 0 := by
  have h := matrix_mul (ctx o) (donor_regular o 2)
    (matrix_inv (ctx o) (donor_regular o 1) (by decide))
  have hblock : MatAt (ctx o)
      (Receiving.CubicBalance.blockAt (Receiving.CubicBalance.intertwiner base) 0 1)
      (Receiving.CubicBalance.blockAt (Receiving.CubicBalance.intertwiner anchor) 0 1) :=
    fun i j => h _ _
  exact generic_ne (matrix_det (ctx o) hblock) (by decide)

theorem fixed_pencil_nonzero (o : Fin 2) :
    (Receiving.ActualMixedCubic.fixedPencil base
      (PhysicalReference.rulingRatio base)).det ≠ 0 :=
  generic_ne (matrix_det (ctx o) (matrix_sub (ctx o) (donor_regular o 1)
    (matrix_smul (ctx o) (Agent27RankReference.ratio_regular o)
      (donor_regular o 0)))) (by decide)

end
end Brent.Paper2.Nonlinear.Agent34PhysicalUnits
