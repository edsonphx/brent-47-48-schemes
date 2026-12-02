import Brent.Paper2.Nonlinear.Agent31GraphRankCross
import Brent.Paper2.Nonlinear.Agent28OddJetPhysical
import Brent.Paper2.Nonlinear.Agent29FinalBoundaryTransfer

/-! The two physical scalar slots at the graph boundary, and the
actual donor-only line and quadratic. These are calculated from
the gauge and the determinant pencil, not from the two archived
boundary points. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankBoundary
open scoped BigOperators
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankCross ModularRegularAt
open Receiving (GraphBase)
open CrossPolynomialOperator (Data)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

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

theorem scalar_source_regular (i : Fin 3) :
    At (ctx o) (Receiving.boundaryRow base (Receiving.gauge base) i 0)
      (Receiving.boundaryRow anchor (Receiving.gauge anchor) i 0) := by
  let g := Receiving.gauge base
  let g₀ := Receiving.gauge anchor
  obtain ⟨hB,_,hV,_,hJ,hh,_,_,_,hlv⟩ := Agent27RankPhysical.gauge_regular o
  have hA := Agent27RankPhysical.A_regular o
  have hc := Agent27RankPhysical.cg_regular o
  have hz := Agent27RankPhysical.z_regular o
  have hvec : MatAt (ctx o) (Receiving.boundaryVector base i)
      (Receiving.boundaryVector anchor i) := by
    intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [Receiving.boundaryVector,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.head_cons,Matrix.head_fin_const] <;> reg
  let Y := Receiving.cache (g.V*g.J*Receiving.boundaryVector base i)
  let Y₀ := Receiving.cache (g₀.V*g₀.J*Receiving.boundaryVector anchor i)
  have hY : MatAt (ctx o) Y Y₀ :=
    cache (ctx o) (matrix_mul (ctx o) (matrix_mul (ctx o) hV hJ) hvec)
  let beta := Y 0 1/g.B 0 1
  let beta₀ := Y₀ 0 1/g₀.B 0 1
  have hb : At (ctx o) beta beta₀ :=
    ModularRegularAt.div (ctx o) (hY 0 1) (hB 0 1) (by decide)
  let alpha := Y 0 0-beta*g.B 0 0
  let alpha₀ := Y₀ 0 0-beta₀*g₀.B 0 0
  have ha : At (ctx o) alpha alpha₀ :=
    ModularRegularAt.sub (ctx o) (hY 0 0)
      (ModularRegularAt.mul (ctx o) hb (hB 0 0))
  have he : At (ctx o)
      ((2*alpha+base.z*g.h*beta/(base.z+1))/g.lv)
      ((2*alpha₀+anchor.z*g₀.h*beta₀/(anchor.z+1))/g₀.lv) := by reg
  by_cases hi : i=1
  · simp [Receiving.boundaryRow,hi,ModularRegularAt.zero]
  · simpa [Receiving.boundaryRow,hi,Y,Y₀,g,g₀,alpha,alpha₀,beta,beta₀] using he

theorem scalar_anchor (i : Fin 3) :
    Receiving.boundaryRow anchor (Receiving.gauge anchor) i 0=OddJet.mix i 0 := by
  fin_cases i <;> decide

def ea : L o :=
  baseFieldMap o (Receiving.ActualDonorCancellation.Ea base)
def ec : L o :=
  baseFieldMap o (Receiving.ActualDonorCancellation.Ec base)

theorem ea_regular : At (context o) (ea o) (OddJet.mix 0 0) := by
  rw [← scalar_anchor 0]
  exact transport_at o (scalar_source_regular o 0)

theorem ec_regular : At (context o) (ec o) (OddJet.mix 2 0) := by
  rw [← scalar_anchor 2]
  exact transport_at o (scalar_source_regular o 2)

def el : L o := (graphOther o*ea o-ec o)/(graphOther o-graphRoot o)
def em : L o := (ec o-graphRoot o*ea o)/(graphOther o-graphRoot o)

theorem el_regular : At (context o) (el o) (OddJet.el o) :=
  ModularRegularAt.div (context o)
    (ModularRegularAt.sub (context o)
      (ModularRegularAt.mul (context o) (other_regular o) (ea_regular o))
      (ec_regular o))
    (ModularRegularAt.sub (context o) (other_regular o) (root_regular o))
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm)

theorem em_regular : At (context o) (em o) (OddJet.em o) :=
  ModularRegularAt.div (context o)
    (ModularRegularAt.sub (context o) (ec_regular o)
      (ModularRegularAt.mul (context o) (root_regular o) (ea_regular o)))
    (ModularRegularAt.sub (context o) (other_regular o) (root_regular o))
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm)

theorem el_ne : el o≠0 := regular_ne o (el_regular o) (by fin_cases o <;> decide)
theorem em_ne : em o≠0 := regular_ne o (em_regular o) (by fin_cases o <;> decide)

def d0 : L o := -1/em o
def d1 : L o := -el o/em o

theorem d0_regular : At (context o) (d0 o) (-1/OddJet.em o) :=
  ModularRegularAt.div (context o) (ModularRegularAt.neg (context o)
    (ModularRegularAt.one (context o))) (em_regular o) (by fin_cases o <;> decide)

theorem d1_regular : At (context o) (d1 o) (-OddJet.el o/OddJet.em o) :=
  ModularRegularAt.div (context o) (ModularRegularAt.neg (context o)
    (el_regular o)) (em_regular o) (by fin_cases o <;> decide)

theorem boundary_line (c d : L o)
    (h : 1+el o*c+em o*d=0) : d=d0 o+d1 o*c := by
  unfold d0 d1
  field_simp [em_ne o]
  linear_combination h

theorem infinity_line : el o*em o+em o*(-el o)=0 := by ring

def value (c : L o) : L o :=
  CrossPolynomialOperator.cubic (graphData o) c (d0 o+d1 o*c)

def witnessValue (c : E) : E :=
  CrossPolynomialOperator.cubic (CrossPolynomialOperator.witness o) c
    (-1/OddJet.em o+(-OddJet.el o/OddJet.em o)*c)

theorem value_regular {c : L o} {a : E} (hc : At (context o) c a) :
    At (context o) (value o c) (witnessValue o a) := by
  obtain ⟨D,hD,hD'⟩ := lift_data o
  obtain ⟨r,hr,hr'⟩ := hc
  obtain ⟨s,hs,hs'⟩ := d0_regular o
  obtain ⟨t,ht,ht'⟩ := d1_regular o
  refine ⟨CrossPolynomialOperator.cubic D r (s+t*r),?_,?_⟩
  · change embed o (CrossPolynomialOperator.cubic D r (s+t*r))=_
    rw [CrossPolynomialOperator.cubic_map,hD,map_add,map_mul]
    rw [show embed o r=c from hr,show embed o s=d0 o from hs,
      show embed o t=d1 o from ht]
    rfl
  · change residue o (CrossPolynomialOperator.cubic D r (s+t*r))=_
    rw [CrossPolynomialOperator.cubic_map,hD',map_add,map_mul]
    rw [show residue o r=a from hr',
      show residue o s= -1/OddJet.em o from hs',
      show residue o t= -OddJet.el o/OddJet.em o from ht']
    rfl

-- These finite differences recover twice each coefficient of the
-- boundary quadratic when the exact cubic-on-line identity is supplied.
def coeff0 {F : Type*} [Field F] (v : F → F) := 2*v 0
def coeff1 {F : Type*} [Field F] (v : F → F) := v 1-v (-1)
def coeff2 {F : Type*} [Field F] (v : F → F) := v 1+v (-1)-2*v 0

theorem coeff_regular :
    At (context o) (coeff0 (value o)) (coeff0 (witnessValue o)) ∧
    At (context o) (coeff1 (value o)) (coeff1 (witnessValue o)) ∧
    At (context o) (coeff2 (value o)) (coeff2 (witnessValue o)) := by
  have h0 := value_regular o (ModularRegularAt.zero (context o))
  have h1 := value_regular o (ModularRegularAt.one (context o))
  have hn := value_regular o (ModularRegularAt.neg (context o)
    (ModularRegularAt.one (context o)))
  have ht := ModularRegularAt.mul (context o) (ModularRegularAt.nat (context o) 2) h0
  exact ⟨ht,ModularRegularAt.sub (context o) h1 hn,
    ModularRegularAt.sub (context o) (ModularRegularAt.add (context o) h1 hn) ht⟩

theorem witness_coeff2_ne : coeff2 (witnessValue o)≠0 := by
  fin_cases o <;> decide

def bs : L o := coeff1 (value o)/coeff2 (value o)
def bt : L o := coeff0 (value o)/coeff2 (value o)
def witnessBs : E := coeff1 (witnessValue o)/coeff2 (witnessValue o)
def witnessBt : E := coeff0 (witnessValue o)/coeff2 (witnessValue o)

theorem bs_regular : At (context o) (bs o) (witnessBs o) :=
  ModularRegularAt.div (context o) (coeff_regular o).2.1
    (coeff_regular o).2.2 (witness_coeff2_ne o)
theorem bt_regular : At (context o) (bt o) (witnessBt o) :=
  ModularRegularAt.div (context o) (coeff_regular o).1
    (coeff_regular o).2.2 (witness_coeff2_ne o)

theorem boundary_residue_line : ∀ t : Fin 2,
    -1/OddJet.em o+(-OddJet.el o/OddJet.em o)*(OddJet.boundaryPoints o t).1=
      (OddJet.boundaryPoints o t).2 := by
  fin_cases o <;> decide

theorem boundary_residue_quadratic : ∀ t : Fin 2,
    (OddJet.boundaryPoints o t).1^2+
      witnessBs o*(OddJet.boundaryPoints o t).1+witnessBt o=0 := by
  fin_cases o <;> decide

theorem boundary_discriminant_ne : (bs o)^2-4*bt o≠0 := by
  apply regular_ne o (ModularRegularAt.sub (context o)
    (ModularRegularAt.pow (context o) (bs_regular o) 2)
    (ModularRegularAt.mul (context o) (ModularRegularAt.nat (context o) 4)
      (bt_regular o)))
  fin_cases o <;> decide

end
end Brent.Paper2.Nonlinear.Agent31GraphRankBoundary
