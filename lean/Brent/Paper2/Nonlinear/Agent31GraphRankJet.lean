import Brent.Paper2.Nonlinear.Agent31GraphRankLocal

/-! The normalized first jet on the actual graph component. All
coefficients are taken from the physical ruling at the original
graph source. No generic seventh-variable root is specialized
inside a fraction field. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankJet
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)

def p0 : L o := graphEmbedding o
  (ModularRegularAt.lift (ctx o) (Agent27RankReference.ruling_regular o 0))
def p1 : L o := graphEmbedding o
  (ModularRegularAt.lift (ctx o) (Agent27RankReference.ruling_regular o 1))
def p : L o := p1 o/p0 o

theorem p0_regular :
    At (context o) (p0 o) (Receiving.ruling anchor (Receiving.gauge anchor) 0) :=
  ⟨baseLift o _,baseLift_emb o _,(baseLift_mark o _).trans
    (ModularRegularAt.lift_mark (ctx o) (Agent27RankReference.ruling_regular o 0))⟩

theorem p1_regular :
    At (context o) (p1 o) (Receiving.ruling anchor (Receiving.gauge anchor) 1) :=
  ⟨baseLift o _,baseLift_emb o _,(baseLift_mark o _).trans
    (ModularRegularAt.lift_mark (ctx o) (Agent27RankReference.ruling_regular o 1))⟩

theorem p0_ne : p0 o ≠ 0 :=
  regular_ne o (p0_regular o) (by decide)

theorem p_regular : At (context o) (p o) CrossRuling.p := by
  rw [← Agent27RankReference.ratio_binding]
  exact ModularRegularAt.div (context o) (p1_regular o) (p0_regular o) (by decide)

theorem left_den_regular : At (context o)
    (1+p o*graphRoot o) (1+CrossRuling.p*CrossRuling.ell o) :=
  ModularRegularAt.add (context o) (ModularRegularAt.one (context o))
    (ModularRegularAt.mul (context o) (p_regular o) (root_regular o))

theorem right_den_regular : At (context o)
    (1+p o*graphOther o) (1+CrossRuling.p*CrossRuling.mu o) :=
  ModularRegularAt.add (context o) (ModularRegularAt.one (context o))
    (ModularRegularAt.mul (context o) (p_regular o) (other_regular o))

theorem left_den_ne : 1+p o*graphRoot o≠0 :=
  regular_ne o (left_den_regular o) (by fin_cases o <;> decide)

theorem right_den_ne : 1+p o*graphOther o≠0 :=
  regular_ne o (right_den_regular o) (by fin_cases o <;> decide)

theorem companion_at_graph :
    graphOther o=companion (graphA o) (graphCg o) (p o) (graphRoot o) := by
  unfold companion
  apply (eq_div_iff (left_den_ne o)).mpr
  linear_combination graph_sum o+p o*graph_product o

theorem companion_at_graph_swapped :
    graphRoot o=companion (graphA o) (graphCg o) (p o) (graphOther o) := by
  unfold companion
  apply (eq_div_iff (right_den_ne o)).mpr
  linear_combination graph_sum o+p o*graph_product o

def dl : L o := -(1+p o*graphRoot o)/(graphRoot o-graphOther o)
def dm : L o := -(1+p o*graphOther o)/(graphOther o-graphRoot o)

theorem dl_regular :
    At (context o) (dl o)
      (-(1+CrossRuling.p*CrossRuling.ell o)/(CrossRuling.ell o-CrossRuling.mu o)) :=
  ModularRegularAt.div (context o)
    (ModularRegularAt.neg (context o) (left_den_regular o)) (gap_regular o)
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2)

theorem dm_regular :
    At (context o) (dm o)
      (-(1+CrossRuling.p*CrossRuling.mu o)/(CrossRuling.mu o-CrossRuling.ell o)) :=
  ModularRegularAt.div (context o)
    (ModularRegularAt.neg (context o) (right_den_regular o))
    (ModularRegularAt.sub (context o) (other_regular o) (root_regular o))
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2.symm)

theorem velocity_sum : dl o+dm o= -p o := by
  unfold dl dm
  field_simp [sub_ne_zero.mpr (distinct o),sub_ne_zero.mpr (distinct o).symm]
  <;> ring

theorem velocity_product :
    graphOther o*dl o+graphRoot o*dm o=1 := by
  unfold dl dm
  field_simp [sub_ne_zero.mpr (distinct o),sub_ne_zero.mpr (distinct o).symm]
  <;> ring

abbrev J := DualNumber (L o)
def c (x : L o) : J o := ⟨x,0⟩
def leftJet : J o := ⟨graphRoot o,dl o⟩
def rightJet : J o := ⟨graphOther o,dm o⟩
def normalizedJet : J o := ⟨0,1⟩
def originalJet : J o := ⟨0,(p0 o)⁻¹⟩

theorem jet_sum :
    leftJet o+rightJet o= c o (-graphCg o)-c o (p o)*normalizedJet o := by
  apply TrivSqZeroExt.ext
  · simpa [leftJet,rightJet,c,normalizedJet,TrivSqZeroExt.fst_mul]
      using graph_sum o
  · simpa [leftJet,rightJet,c,normalizedJet,DualNumber.snd_mul,smul_eq_mul]
      using velocity_sum o

theorem jet_product :
    leftJet o*rightJet o=normalizedJet o-c o (graphA o) := by
  apply TrivSqZeroExt.ext
  · simpa [leftJet,rightJet,c,normalizedJet,TrivSqZeroExt.fst_mul]
      using graph_product o
  · simpa [leftJet,rightJet,c,normalizedJet,DualNumber.snd_mul,
      smul_eq_mul,mul_comm,add_comm] using velocity_product o

theorem normalized_parameter :
    c o (p0 o)*originalJet o=normalizedJet o := by
  apply TrivSqZeroExt.ext <;>
    simp [c,originalJet,normalizedJet,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul,p0_ne o]

theorem original_parameter :
    c o (p1 o)*originalJet o=c o (p o)*normalizedJet o := by
  apply TrivSqZeroExt.ext <;>
    simp [c,originalJet,normalizedJet,p,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem original_sum :
    leftJet o+rightJet o=c o (-graphCg o)-c o (p1 o)*originalJet o := by
  rw [original_parameter,jet_sum]

theorem original_product :
    leftJet o*rightJet o=c o (p0 o)*originalJet o-c o (graphA o) := by
  rw [normalized_parameter,jet_product]

/-- Companion identity in the dual algebra. This is the
denominator-cleared rational companion equation on the moving cover,
including the first derivative, not just its graph value. -/
theorem companion_jet :
    rightJet o*(1+c o (p o)*leftJet o)=
      -(leftJet o+c o (graphCg o)+c o (p o)*c o (graphA o)) := by
  have hs := jet_sum o
  have hp := jet_product o
  have hc : c o (-graphCg o)= -c o (graphCg o) := by rfl
  rw [hc] at hs
  linear_combination hs+c o (p o)*hp

def companionDenInv : J o :=
  ⟨(1+p o*graphRoot o)⁻¹,
    -(p o*dl o)/(1+p o*graphRoot o)^2⟩

theorem companion_den_cancel :
    (1+c o (p o)*leftJet o)*companionDenInv o=1 := by
  apply TrivSqZeroExt.ext <;>
    simp [c,leftJet,companionDenInv,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul] <;>
    field_simp [left_den_ne o] <;> ring

theorem companion_quotient_jet :
    rightJet o=
      -(leftJet o+c o (graphCg o)+c o (p o)*c o (graphA o))*
        companionDenInv o := by
  rw [← companion_jet, mul_assoc,companion_den_cancel,mul_one]

/-- Explicit derivative of the moving rational companion. -/
theorem companion_velocity :
    dm o= -(dl o*(1+p o*graphRoot o)-
      (graphRoot o+graphCg o+p o*graphA o)*(p o*dl o))/
        (1+p o*graphRoot o)^2 := by
  have h := congrArg TrivSqZeroExt.snd (companion_quotient_jet o)
  simp [c,leftJet,rightJet,companionDenInv,DualNumber.snd_mul,
    smul_eq_mul,TrivSqZeroExt.fst_mul] at h
  rw [h]
  field_simp [left_den_ne o] <;> ring

/-- Both moving roots solve the normalized quadratic in dual
numbers. Thus the graph constant and the first jet are compatible
with the actual moving-root defining polynomial. -/
theorem moving_left_equation :
    leftJet o^2+(c o (graphCg o)+c o (p o)*normalizedJet o)*leftJet o+
      normalizedJet o-c o (graphA o)=0 := by
  -- The moving polynomial has constant A with the opposite sign
  -- of the normalized ruling parameter: product = t - A.
  have hs := jet_sum o
  have hp := jet_product o
  rw [show c o (-graphCg o)= -c o (graphCg o) by rfl] at hs
  linear_combination leftJet o*hs-hp

theorem moving_right_equation :
    rightJet o^2+(c o (graphCg o)+c o (p o)*normalizedJet o)*rightJet o+
      normalizedJet o-c o (graphA o)=0 := by
  have hs := jet_sum o
  have hp := jet_product o
  rw [show c o (-graphCg o)= -c o (graphCg o) by rfl] at hs
  linear_combination rightJet o*hs-hp

end
end Brent.Paper2.Nonlinear.Agent31GraphRankJet
