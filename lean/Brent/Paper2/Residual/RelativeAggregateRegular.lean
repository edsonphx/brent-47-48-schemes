import Brent.Paper2.Nonlinear.EtaArchive
import Brent.Paper2.Residual.RationalAnchorData
import Brent.Paper2.Residual.RelativeReceivingRoot
import Brent.Paper2.Nonlinear.EtaAnchorCertificates
import Mathlib.Algebra.Module.NatInt

/-! Exact regularity of the archived odd correction and of the actual
receiving aggregate. The integer polynomial archive is lifted by
functorial evaluation, not by checking finitely many parameter values.
All divisions are justified by nonzero rational marked denominators. -/
namespace Brent.Paper2.Residual.RelativeAggregateRegular
open scoped BigOperators
open Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase)
open RelativeMovingRegular
open RelativeReceivingRoot
open Receiving.EtaArchive
open PhysicalSource (M8)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

local notation "b" => movingBase
local notation "b₀" => Receiving.anchorBase
local notation "g" => Receiving.gauge b
local notation "g₀" => Receiving.gauge b₀
local notation "s" => actualSource
local notation "s₀" => Receiving.anchorSource
local notation "v" => actualInput
local notation "v₀" => Receiving.anchorInput

section Archive
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_term {n : Nat} (f : R →+* S) (x : Fin n → R) (t : String) :
    f (term x t)=term (f ∘ x) t := by
  simp [term,map_prod]

theorem map_eval {n : Nat} (f : R →+* S) (x : Fin n → R) (t : String) :
    f (eval x t)=eval (f ∘ x) t := by
  unfold eval
  generalize t.splitOn "."=ts
  induction ts with
  | nil => simp
  | cons a as ih => simp [map_term,ih]

end Archive

theorem eval_regular {n : Nat} {x : Fin n → K} {x₀ : Fin n → Rat}
    (hx : ∀ i, At ctx (x i) (x₀ i)) (t : String) :
    At ctx (eval x t) (eval x₀ t) := by
  let l : Fin n → Source := fun i => RegularAt.lift ctx (hx i)
  have he : ctx.emb ∘ l=x := funext fun i => RegularAt.lift_emb ctx (hx i)
  have hm : ctx.mark ∘ l=x₀ := funext fun i => RegularAt.lift_mark ctx (hx i)
  exact ⟨eval l t,by rw [map_eval,he],by rw [map_eval,hm]⟩

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | apply RegularAt.inv
    | (solve | norm_num [Receiving.anchorBase])))

theorem four_regular (i : Fin 4) :
    At ctx ((![(b).A,(b).T,(b).z,(b).physical.w] : Fin 4 → K) i)
      ((![(b₀).A,(b₀).T,(b₀).z,(b₀).physical.w] : Fin 4 → Rat) i) := by
  fin_cases i
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem six_regular (i : Fin 6) :
    At ctx ((![(b).s,(b).r,(b).A,(b).T,(b).z,(b).physical.w] : Fin 6 → K) i)
      ((![(b₀).s,(b₀).r,(b₀).A,(b₀).T,(b₀).z,(b₀).physical.w] : Fin 6 → Rat) i) := by
  fin_cases i
  · exact s_regular
  · exact r_regular
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem factors_regular (i : Fin 19) :
    At ctx (factors (b).A (b).T (b).z (b).physical.w i)
      (factors (b₀).A (b₀).T (b₀).z (b₀).physical.w i) := by
  fin_cases i
  · exact RegularAt.sub ctx T_regular (RegularAt.one ctx)
  · exact RegularAt.add ctx T_regular (RegularAt.one ctx)
  · exact RegularAt.add ctx z_regular w_regular
  · exact RegularAt.add ctx z_regular (RegularAt.nat ctx 2)
  · exact w_regular
  · exact RegularAt.sub ctx
      (RegularAt.mul ctx (RegularAt.sub ctx A_regular T_regular) z_regular)
      (RegularAt.mul ctx (RegularAt.nat ctx 2) T_regular)
  · exact RegularAt.add ctx
      (RegularAt.mul ctx (RegularAt.sub ctx A_regular T_regular) z_regular)
      (RegularAt.mul ctx (RegularAt.nat ctx 2) A_regular)
  · exact eval_regular four_regular f7
  · exact RegularAt.add ctx z_regular (RegularAt.one ctx)
  · exact eval_regular four_regular f9
  · exact eval_regular four_regular f10
  · exact A_regular
  · exact RegularAt.add ctx
      (RegularAt.mul ctx (RegularAt.add ctx T_regular (RegularAt.one ctx)) z_regular)
      (RegularAt.nat ctx 2)
  · exact RegularAt.add ctx
      (RegularAt.mul ctx (RegularAt.add ctx T_regular (RegularAt.one ctx)) z_regular)
      (RegularAt.mul ctx (RegularAt.nat ctx 2) T_regular)
  · exact RegularAt.sub ctx A_regular T_regular
  · exact RegularAt.add ctx A_regular T_regular
  · exact eval_regular four_regular f16
  · exact eval_regular four_regular f17
  · exact eval_regular four_regular f18

theorem slot_regular (i j : Fin 4) :
    At ctx (slot (b).A (b).T (b).z (b).physical.w i j)
      (slot (b₀).A (b₀).T (b₀).z (b₀).physical.w i j) := by
  have hf := factors_regular
  have hd := anchor_slot_denominator_nonzero
  have hdA := anchor_slot_denominator_with_A_nonzero
  fin_cases i <;> fin_cases j <;>
    simp only [slot,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
      Matrix.head_fin_const,Fin.reduceFinMk] <;>
    (repeat' first
      | assumption
      | exact hf _
      | apply RegularAt.neg
      | apply RegularAt.mul
      | apply RegularAt.pow
      | apply RegularAt.div
      | apply RegularAt.inv
      | (solve | norm_num [Receiving.anchorBase]))

theorem denominator_regular :
    At ctx (denominator (b).A (b).T (b).s (b).r (b).z (b).physical.w)
      (denominator (b₀).A (b₀).T (b₀).s (b₀).r (b₀).z (b₀).physical.w) :=
  eval_regular six_regular _

theorem slot_weight_regular (i : Fin 4) :
    At ctx ((![(b).r,(b).s,(b).s*(b).r^2,(b).s^2*(b).r] : Fin 4 → K) i)
      ((![(b₀).r,(b₀).s,(b₀).s*(b₀).r^2,(b₀).s^2*(b₀).r] : Fin 4 → Rat) i) := by
  fin_cases i
  · exact r_regular
  · exact s_regular
  · exact RegularAt.mul ctx s_regular (RegularAt.pow ctx r_regular 2)
  · exact RegularAt.mul ctx (RegularAt.pow ctx s_regular 2) r_regular

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem eta_regular (j : Fin 3) : At ctx ((s).eta j) ((s₀).eta j) := by
  change At ctx (correction b j) (Receiving.anchorEta j)
  rw [← correction_at_anchor j]
  unfold correction
  apply RegularAt.div ctx _ denominator_regular anchor_eta_denominator_nonzero
  apply RegularAt.sum
  intro i _
  exact RegularAt.mul ctx (slot_weight_regular i) (slot_regular i _)

theorem boundaryVector_regular (i : Fin 3) :
    MatAt ctx (Receiving.boundaryVector b i) (Receiving.boundaryVector b₀ i) := by
  have hA := A_regular
  have hc := cg_regular
  intro p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;>
    simp only [Receiving.boundaryVector,Fin.reduceEq,if_true,if_false,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.head_fin_const,Matrix.zero_apply] <;> reg

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem boundaryRow_regular (i : Fin 3) (j : Fin 4) :
    At ctx (Receiving.boundaryRow b g i j) (Receiving.boundaryRow b₀ g₀ i j) := by
  by_cases hi : i=1
  · simp [Receiving.boundaryRow,hi,RegularAt.zero]
  obtain ⟨hB,hBo,hV,hVo,hJ,hh,hd,ha,hbv,hlv⟩ := gauge_regular
  let Y := Receiving.cache ((g).V*(g).J*Receiving.boundaryVector b i)
  let Y₀ := Receiving.cache ((g₀).V*(g₀).J*Receiving.boundaryVector b₀ i)
  have hY : MatAt ctx Y Y₀ := cache ctx
    (matrix_mul ctx (matrix_mul ctx hV hJ) (boundaryVector_regular i))
  let beta := Y 0 1/(g).B 0 1
  let beta₀ := Y₀ 0 1/(g₀).B 0 1
  have hbeta : At ctx beta beta₀ :=
    RegularAt.div ctx (hY 0 1) (hB 0 1) (by
      rw [Receiving.anchor_gauge_B]
      norm_num)
  let alpha := Y 0 0-beta*(g).B 0 0
  let alpha₀ := Y₀ 0 0-beta₀*(g₀).B 0 0
  have halpha : At ctx alpha alpha₀ :=
    RegularAt.sub ctx (hY 0 0) (RegularAt.mul ctx hbeta (hB 0 0))
  let ell := (2*alpha+(b).z*(g).h*beta/((b).z+1))/(g).lv
  let ell₀ := (2*alpha₀+(b₀).z*(g₀).h*beta₀/((b₀).z+1))/(g₀).lv
  have hz := z_regular
  have hlv₀ : (g₀).lv≠0 := Receiving.anchor_gauge_lv_nonzero
  have hell : At ctx ell ell₀ := by dsimp only [ell,ell₀]; reg
  let N := (alpha+(g).h*beta) • (1 : M2 K)-(((b).z+1)*beta) • (g).Bo
  let N₀ := (alpha₀+(g₀).h*beta₀) • (1 : M2 Rat)-(((b₀).z+1)*beta₀) • (g₀).Bo
  have hN : MatAt ctx N N₀ := matrix_sub ctx
    (matrix_smul ctx (RegularAt.add ctx halpha (RegularAt.mul ctx hh hbeta))
      (matrix_one ctx))
    (matrix_smul ctx (RegularAt.mul ctx (RegularAt.add ctx hz (one ctx)) hbeta) hBo)
  have hAdj : MatAt ctx (Receiving.adj N) (Receiving.adj N₀) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact hN 1 1
    · exact RegularAt.neg ctx (hN 0 1)
    · exact RegularAt.neg ctx (hN 1 0)
    · exact hN 0 0
  let Ao := Receiving.cache
    (Receiving.inv ((g).Vo*(g).J)*((g).lv⁻¹ • Receiving.adj N-ell • (g).Vo))
  let Ao₀ := Receiving.cache
    (Receiving.inv ((g₀).Vo*(g₀).J)*((g₀).lv⁻¹ • Receiving.adj N₀-ell₀ • (g₀).Vo))
  have hAo : MatAt ctx Ao Ao₀ := cache ctx
    (matrix_mul ctx (matrix_inv ctx (matrix_mul ctx hVo hJ) Receiving.anchor_odd_frame_nonzero)
      (matrix_sub ctx (matrix_smul ctx (RegularAt.inv ctx hlv Receiving.anchor_gauge_lv_nonzero) hAdj)
        (matrix_smul ctx hell hVo)))
  simp only [Receiving.boundaryRow,hi,if_false]
  change At ctx ((![ell,Ao 0 0,Ao 0 1,Ao 1 0] : Fin 4 → K) j)
    ((![ell₀,Ao₀ 0 0,Ao₀ 0 1,Ao₀ 1 0] : Fin 4 → Rat) j)
  fin_cases j
  · exact hell
  · exact hAo 0 0
  · exact hAo 0 1
  · exact hAo 1 0

theorem xi_regular (i : Fin 3) :
    At ctx (Receiving.xi b i) (Receiving.xi b₀ i) := by
  fin_cases i
  · exact cg_regular
  · exact RegularAt.one ctx
  · exact A_regular

theorem mixing_regular (i : Fin 3) (j : Fin 4) :
    At ctx (Receiving.mixing b g (s).eta i j)
      (Receiving.mixing b₀ g₀ (s₀).eta i j) := by
  unfold Receiving.mixing
  apply RegularAt.add ctx (boundaryRow_regular i j)
  apply RegularAt.mul ctx (xi_regular i)
  fin_cases j
  · exact RegularAt.zero ctx
  · exact eta_regular 0
  · exact eta_regular 1
  · exact eta_regular 2

theorem mn_regular : At ctx (Receiving.mn s v) (Receiving.mn s₀ v₀) := by
  unfold Receiving.mn
  have ha := a_regular
  have hb := b_regular
  have hu := U_regular
  have hc := cg_regular
  have hA := A_regular
  have h0 := ruling_regular 0
  have h1 := ruling_regular 1
  change At ctx
    ((v).a*(-PhysicalSource.cg (b).physical-(v).u*Receiving.ruling b g 1)+
      (v).b*((v).u*Receiving.ruling b g 0-(b).A))
    ((v₀).a*(-PhysicalSource.cg (b₀).physical-(v₀).u*Receiving.ruling b₀ g₀ 1)+
      (v₀).b*((v₀).u*Receiving.ruling b₀ g₀ 0-(b₀).A))
  exact RegularAt.add ctx
    (RegularAt.mul ctx ha (RegularAt.sub ctx (RegularAt.neg ctx hc)
      (RegularAt.mul ctx hu h1)))
    (RegularAt.mul ctx hb (RegularAt.sub ctx (RegularAt.mul ctx hu h0) hA))

theorem oddMix_regular (j : Fin 4) :
    At ctx (Receiving.oddMix s v j) (Receiving.oddMix s₀ v₀ j) :=
  RegularAt.add ctx
    (RegularAt.add ctx (RegularAt.mul ctx a_regular (mixing_regular 0 j))
      (RegularAt.mul ctx mn_regular (mixing_regular 1 j)))
    (RegularAt.mul ctx b_regular (mixing_regular 2 j))

theorem qo_regular : At ctx (Receiving.qo s v) (Receiving.qo s₀ v₀) :=
  RegularAt.add ctx (RegularAt.one ctx) (oddMix_regular 0)

theorem S_anchor_nonzero : (Receiving.S s₀ v₀).det≠0 := by
  intro hz
  have hd := congrArg Matrix.det Receiving.anchor_s_inverse_left
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

theorem L_regular : MatAt ctx (Receiving.L s v) (Receiving.L s₀ v₀) :=
  cache ctx (matrix_mul ctx Q_regular
    (matrix_inv ctx (S_regular (v).b) S_anchor_nonzero))

theorem receiving_regular (h : Fin 4) :
    MatAt ctx (Receiving.receiving s v h) (Receiving.receiving s₀ v₀ h) := by
  unfold Receiving.receiving
  apply cache
  apply matrix_add ctx (receiver_regular h)
  have hi := RegularAt.inv ctx qo_regular Receiving.anchor_units.2.2
  fin_cases h
  · exact matrix_mul ctx L_regular (matrix_add ctx
      (matrix_smul ctx a_regular (donor_regular 0))
      (matrix_smul ctx mn_regular (donor_regular 1)))
  · exact matrix_mul ctx L_regular (matrix_sub ctx
      (matrix_smul ctx b_regular (donor_regular 0))
      (matrix_smul ctx a_regular (donor_regular 1)))
  · exact matrix_smul ctx hi (matrix_mul ctx L_regular (matrix_add ctx
      (matrix_smul ctx (oddMix_regular 1) (donor_regular 2))
      (matrix_smul ctx (oddMix_regular 2) (donor_regular 3))))
  · exact matrix_smul ctx hi (matrix_mul ctx L_regular (matrix_sub ctx
      (matrix_smul ctx (oddMix_regular 3) (donor_regular 2))
      (matrix_smul ctx (oddMix_regular 1) (donor_regular 3))))

theorem aggregate_regular (i : Fin 2) (h : Fin 8) :
    MatAt ctx (Receiving.aggregate s v i h) (Receiving.aggregate s₀ v₀ i h) := by
  unfold Receiving.aggregate
  split
  · split
    · exact matrix_zero ctx
    · exact receiving_regular _
  · split
    · exact donor_regular _
    · exact matrix_sub ctx (shifted_regular _) (receiving_regular _)

/-- The actual marked pair, before the common-total change of
frame, has all 512 entries in the nine-variable formal ring. -/
theorem sliced_regular (i : Fin 2) (h : Fin 8) :
    MatAt ctx (Receiving.sliceChange (Receiving.aggregate s v i) h)
      (RationalAnchor.T i h) := by
  simp only [RationalAnchor.T,Receiving.anchorAggregate,Receiving.cache_eq]
  unfold Receiving.sliceChange
  split
  · apply matrix_add ctx (aggregate_regular i 6)
    simpa only [Nat.cast_smul_eq_nsmul] using
      (matrix_smul ctx (RegularAt.nat ctx 3) (aggregate_regular i 7))
  · exact aggregate_regular i h

end
end Brent.Paper2.Residual.RelativeAggregateRegular
