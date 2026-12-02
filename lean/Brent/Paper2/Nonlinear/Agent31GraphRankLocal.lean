import Brent.Paper2.Nonlinear.Agent27RankGraph
import Brent.Paper2.Nonlinear.FirstJetPath

/-! Residue-local coefficient ring on each selected graph component.
The map to the residue field is defined only on the local ring, never
on the fraction field. The seventh generic coordinate of Agent27 is
not used as the graph root. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankLocal
open Agent27RankSource Agent27RankGraph
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)

def denominatorsGraph : Submonoid (D o) where
  carrier := {a | quotientMark o a ≠ 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change quotientMark o (a*b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb

abbrev R := Localization (denominatorsGraph o)
abbrev L := GraphField o

theorem denom_ne (s : denominatorsGraph o) : (s : D o) ≠ 0 := by
  intro h
  exact s.property (by rw [h,map_zero])

theorem field_unit (s : denominatorsGraph o) :
    IsUnit (algebraMap (D o) (L o) s) :=
  Ne.isUnit (fun h => denom_ne o s
    (IsFractionRing.injective (D o) (L o) (by simpa using h)))

theorem residue_unit (s : denominatorsGraph o) :
    IsUnit (quotientMark o s) := Ne.isUnit s.property

def embed : R o →+* L o := IsLocalization.lift (field_unit o)
def residue : R o →+* E := IsLocalization.lift (residue_unit o)

theorem embed_inj : Function.Injective (embed o) := by
  apply (injective_iff_map_eq_zero (embed o)).mpr
  intro x hx
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq (denominatorsGraph o) x
  have h : algebraMap (D o) (L o) a =
      algebraMap (D o) (L o) (s : D o)*0 :=
    (IsLocalization.lift_mk'_spec (field_unit o) a 0 s).mp hx
  have ha : a=0 := IsFractionRing.injective (D o) (L o) (by simpa using h)
  rw [ha,IsLocalization.mk'_zero]

theorem residue_of (a : D o) :
    residue o (algebraMap (D o) (R o) a)=quotientMark o a :=
  IsLocalization.lift_eq (residue_unit o) a

theorem embed_of (a : D o) :
    embed o (algebraMap (D o) (R o) a)=algebraMap (D o) (L o) a :=
  IsLocalization.lift_eq (field_unit o) a

theorem unit_of_residue (x : R o) (hx : residue o x ≠ 0) : IsUnit x := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (denominatorsGraph o) x
  have ha : quotientMark o a ≠ 0 := by
    have h := congrArg (residue o) hs
    rw [map_mul,residue_of,residue_of] at h
    exact h ▸ mul_ne_zero hx s.property
  have hu : IsUnit (x*algebraMap (D o) (R o) (s : D o)) := by
    rw [hs]
    exact IsLocalization.map_units (R o) (⟨a,ha⟩ : denominatorsGraph o)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  exact isUnit_iff_exists_inv.mpr ⟨algebraMap (D o) (R o) (s : D o)*y,
    by rw [← mul_assoc,hy]⟩

def context : Context (R o) (L o) E :=
  ⟨embed o,residue o,embed_inj o,unit_of_residue o⟩

def baseLift : Local o →+* R o :=
  (algebraMap (D o) (R o)).comp (baseD o)

theorem baseLift_emb (a : Local o) :
    embed o (baseLift o a)=graphEmbedding o a :=
  embed_of o (baseD o a)

theorem baseLift_mark (a : Local o) :
    residue o (baseLift o a)=mark o a := by
  rw [baseLift,RingHom.comp_apply,residue_of]
  change graphMark o (incl o a)=mark o a
  exact graphMark_incl o a

/-- Actual graph root and the opposite root, in the SAME selected
component, with their prescribed residue order. -/
def rootLift : R o :=
  algebraMap (D o) (R o) (quotientMap o (AdjoinRoot.root (graphPoly o)))

theorem root_regular :
    At (context o) (graphRoot o) (CrossRuling.ell o) := by
  refine ⟨rootLift o,embed_of o _,?_⟩
  change residue o (rootLift o)=CrossRuling.ell o
  rw [rootLift,residue_of]
  exact graphMark_root o

theorem A_regular :
    At (context o) (graphA o) CrossRuling.A :=
  ⟨baseLift o (aLift o),baseLift_emb o _,(baseLift_mark o _).trans (mark_a o)⟩

theorem cg_regular :
    At (context o) (graphCg o) CrossRuling.cg :=
  ⟨baseLift o (cgLift o),baseLift_emb o _,(baseLift_mark o _).trans (mark_cg o)⟩

theorem residue_order :
    ∀ t : Fin 2, -CrossRuling.cg-CrossRuling.ell t=CrossRuling.mu t := by decide

theorem residue_swap :
    ∀ t : Fin 2, CrossRuling.mu t=CrossRuling.ell (CrossRuling.other t) := by decide

theorem other_regular :
    At (context o) (graphOther o) (CrossRuling.mu o) := by
  rw [← residue_order o]
  exact ModularRegularAt.sub (context o)
    (ModularRegularAt.neg (context o) (cg_regular o)) (root_regular o)

theorem regular_ne {x : L o} {a : E} (h : At (context o) x a) (ha : a≠0) :
    x≠0 := by
  obtain ⟨r,hr,hm⟩ := h
  intro hx
  have h0 : r=0 := embed_inj o (by
    change embed o r=embed o 0
    rw [map_zero,← hx]
    exact hr)
  exact ha (by rw [← hm,h0]; exact map_zero _)

theorem gap_regular :
    At (context o) (graphRoot o-graphOther o) (CrossRuling.ell o-CrossRuling.mu o) :=
  ModularRegularAt.sub (context o) (root_regular o) (other_regular o)

theorem distinct : graphRoot o ≠ graphOther o :=
  sub_ne_zero.mp (regular_ne o (gap_regular o)
    (sub_ne_zero.mpr (CrossRuling.root_checks o).2.2))

theorem discriminant_eq :
    graphCg o^2+4*graphA o=(graphRoot o-graphOther o)^2 := by
  unfold graphOther
  linear_combination -4*graph_root_equation o

theorem discriminant_ne : graphCg o^2+4*graphA o ≠ 0 := by
  rw [discriminant_eq]
  exact pow_ne_zero _ (sub_ne_zero.mpr (distinct o))

end
end Brent.Paper2.Nonlinear.Agent31GraphRankLocal
