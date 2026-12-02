import Brent.Paper2.Nonlinear.Agent27RankPhysical
import Brent.Paper2.Nonlinear.Agent31GraphRankBoundary
import Brent.Paper2.Nonlinear.Agent29FinalBoundaryUnits

/-! Graph-prime analogue of Agent30OddRankMixing. The generic odd mark
has characteristic 1013 and cannot supply these characteristic 1021
localizations. The original eta formulas are evaluated at both graph marks. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundaryMixing
open scoped BigOperators
open Agent27RankSource Agent27RankPhysical ModularRegularAt
open Receiving Receiving.EtaArchive
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
variable (o : Fin 2)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

local macro "reg" : tactic =>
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
    | apply ModularRegularAt.inv
    | decide))

theorem product_regular {I : Type*} (t : Finset I)
    (a : I → K) (b : I → E) (h : ∀ i ∈ t, At (ctx o) (a i) (b i)) :
    At (ctx o) (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ModularRegularAt.one (ctx o)
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact ModularRegularAt.mul (ctx o) (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem term_regular {n : Nat} {a : Fin n → K} {b : Fin n → E}
    (h : ∀ i, At (ctx o) (a i) (b i)) (s : String) :
    At (ctx o) (EtaArchive.term a s) (EtaArchive.term b s) := by
  unfold EtaArchive.term
  apply ModularRegularAt.mul (ctx o) (ModularRegularAt.int (ctx o) _)
  apply product_regular o
  intro i _
  exact ModularRegularAt.pow (ctx o) (h i) _

theorem eval_regular {n : Nat} {a : Fin n → K} {b : Fin n → E}
    (h : ∀ i, At (ctx o) (a i) (b i)) (s : String) :
    At (ctx o) (EtaArchive.eval a s) (EtaArchive.eval b s) := by
  have aux (ss : List String) :
      At (ctx o) ((ss.map (EtaArchive.term a)).sum)
        ((ss.map (EtaArchive.term b)).sum) := by
    induction ss with
    | nil => exact ModularRegularAt.zero (ctx o)
    | cons t ts ih =>
      exact ModularRegularAt.add (ctx o) (term_regular o h t) ih
  exact aux _

theorem factors_regular (i : Fin 19) :
    At (ctx o) (factors base.A base.T base.z base.physical.w i)
      (factors anchor.A anchor.T anchor.z anchor.physical.w i) := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hw := w_regular o
  have he (s : String) := eval_regular o
    (a := (![base.A,base.T,base.z,base.physical.w] : Fin 4 → K))
    (b := (![anchor.A,anchor.T,anchor.z,anchor.physical.w] : Fin 4 → E))
    (by intro j; fin_cases j <;> assumption) s
  fin_cases i <;> simp only [factors,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.head_fin_const] <;>
    first | apply he | reg

theorem slot_regular (i j : Fin 4) :
    At (ctx o) (slot base.A base.T base.z base.physical.w i j)
      (slot anchor.A anchor.T anchor.z anchor.physical.w i j) := by
  have hf := factors_regular o
  fin_cases i <;> fin_cases j <;>
    simp only [slot,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;>
    (repeat' first
      | apply hf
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
      | apply ModularRegularAt.inv
      | decide)

theorem denominator_regular :
    At (ctx o) (denominator base.A base.T base.s base.r base.z base.physical.w)
      (denominator anchor.A anchor.T anchor.s anchor.r anchor.z anchor.physical.w) := by
  unfold denominator
  apply eval_regular o
  intro i
  fin_cases i
  · exact s_regular o
  · exact r_regular o
  · exact A_regular o
  · exact T_regular o
  · exact z_regular o
  · exact w_regular o

theorem correction_regular (j : Fin 3) :
    At (ctx o) (correction base j) (correction anchor j) := by
  unfold correction
  apply ModularRegularAt.div (ctx o)
  · apply ModularRegularAt.sum
    intro i _
    apply ModularRegularAt.mul (ctx o)
    · have hr := r_regular o
      have hs := s_regular o
      fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.head_cons,Matrix.head_fin_const] <;> reg
    · exact slot_regular o i (Fin.ofNat 4 j.val)
  · exact denominator_regular o
  · decide

theorem boundary_regular (i : Fin 3) :
    MatAt (ctx o) (boundaryVector base i) (boundaryVector anchor i) := by
  have hA := A_regular o
  have hc := cg_regular o
  intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [boundaryVector] <;> reg

theorem boundaryRow_regular (i : Fin 3) (j : Fin 4) :
    At (ctx o) (boundaryRow base (gauge base) i j)
      (boundaryRow anchor (gauge anchor) i j) := by
  let g := gauge base
  let g₀ := gauge anchor
  obtain ⟨hB,hBo,hV,hVo,hJ,hh,_,_,_,hlv⟩ := gauge_regular o
  by_cases hi : i=1
  · simp [boundaryRow,hi,ModularRegularAt.zero]
  let Y := cache (g.V*g.J*boundaryVector base i)
  let Y₀ := cache (g₀.V*g₀.J*boundaryVector anchor i)
  have hY : MatAt (ctx o) Y Y₀ := ModularRegularAt.cache (ctx o)
    (matrix_mul (ctx o) (matrix_mul (ctx o) hV hJ) (boundary_regular o i))
  let beta := Y 0 1/g.B 0 1
  let beta₀ := Y₀ 0 1/g₀.B 0 1
  have hb : At (ctx o) beta beta₀ := ModularRegularAt.div (ctx o)
    (hY 0 1) (hB 0 1) (by decide)
  let alpha := Y 0 0-beta*g.B 0 0
  let alpha₀ := Y₀ 0 0-beta₀*g₀.B 0 0
  have ha : At (ctx o) alpha alpha₀ := ModularRegularAt.sub (ctx o)
    (hY 0 0) (ModularRegularAt.mul (ctx o) hb (hB 0 0))
  have hz := z_regular o
  let ell := (2*alpha+base.z*g.h*beta/(base.z+1))/g.lv
  let ell₀ := (2*alpha₀+anchor.z*g₀.h*beta₀/(anchor.z+1))/g₀.lv
  have he : At (ctx o) ell ell₀ := by dsimp only [ell,ell₀]; reg
  have hn₁ : At (ctx o) (alpha+g.h*beta) (alpha₀+g₀.h*beta₀) := by reg
  have hn₂ : At (ctx o) ((base.z+1)*beta) ((anchor.z+1)*beta₀) := by reg
  let N := (alpha+g.h*beta) • (1 : M2 (K:=K))-((base.z+1)*beta) • g.Bo
  let N₀ := (alpha₀+g₀.h*beta₀) • (1 : M2 (K:=E))-((anchor.z+1)*beta₀) • g₀.Bo
  have hN : MatAt (ctx o) N N₀ := matrix_sub (ctx o)
    (matrix_smul (ctx o) hn₁ (matrix_one (ctx o))) (matrix_smul (ctx o) hn₂ hBo)
  have hAdj : MatAt (ctx o) (adj N) (adj N₀) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [adj,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact ModularRegularAt.neg (ctx o) (hN _ _)
  let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo))
  let Ao₀ := cache (inv (g₀.Vo*g₀.J)*(g₀.lv⁻¹ • adj N₀-ell₀ • g₀.Vo))
  have hAo : MatAt (ctx o) Ao Ao₀ := ModularRegularAt.cache (ctx o)
    (matrix_mul (ctx o) (matrix_inv (ctx o) (matrix_mul (ctx o) hVo hJ) (by decide))
      (matrix_sub (ctx o) (matrix_smul (ctx o)
        (ModularRegularAt.inv (ctx o) hlv (by decide)) hAdj)
        (matrix_smul (ctx o) he hVo)))
  unfold boundaryRow
  simp only [hi,if_false]
  change At (ctx o) (![ell,Ao 0 0,Ao 0 1,Ao 1 0] j)
    (![ell₀,Ao₀ 0 0,Ao₀ 0 1,Ao₀ 1 0] j)
  fin_cases j
  · exact he
  · exact hAo 0 0
  · exact hAo 0 1
  · exact hAo 1 0

theorem mixing_regular :
    MatAt (ctx o) (mixing base (gauge base) (correction base))
      (mixing anchor (gauge anchor) (correction anchor)) := by
  intro i j
  unfold mixing
  apply ModularRegularAt.add (ctx o) (boundaryRow_regular o i j)
  apply ModularRegularAt.mul (ctx o)
  · fin_cases i
    · exact cg_regular o
    · exact ModularRegularAt.one (ctx o)
    · exact A_regular o
  · fin_cases j
    · exact ModularRegularAt.zero (ctx o)
    · exact correction_regular o 0
    · exact correction_regular o 1
    · exact correction_regular o 2

theorem mixing_archive : ∀ i : Fin 3, ∀ j : Fin 4,
    mixing anchor (gauge anchor) (correction anchor) i j=OddJet.mix i j := by decide

theorem mixing_binding :
    MatAt (ctx o) (mixing base (gauge base) (correction base)) OddJet.mix := by
  intro i j
  rw [← mixing_archive i j]
  exact mixing_regular o i j

end
end Brent.Paper2.Nonlinear.Agent51GraphBoundaryMixing
