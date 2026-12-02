import Brent.Paper2.Nonlinear.Agent49CrossRigidityFixedField
import Brent.Paper2.Nonlinear.Agent54CommonQuadraticGraphBridge
import Brent.Paper2.Nonlinear.Agent62BoundaryJetLift
import Brent.Paper2.Nonlinear.Agent79JetProjectorMoving

/-! Agent 2: regular ordered-root specialization, with the actual
first-order motion. The domain is the existing modularly regular
localization, NOT the generic fraction field. Its characteristic-zero
embedding detects exact equalities. Its residue only proves units.
This module does not assert the remaining mixed or archive equations.
-/
namespace Brent.Paper2.Nonlinear.Agent2RegularRootJet
open Receiving Receiving.Agent26CrossBoundary
open Receiving.Agent60CrossRulingJet (constantHom)
open Agent27RankSource Agent27RankGraph
open Agent31GraphRankLocal (L R context rootLift root_regular baseLift
  baseLift_mark embed residue regular_ne)
open Agent49CrossRigidityFixedField
open Agent33MarkedDescentNaturality
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq F6 := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Only the seventh coordinate moves. The first six are the original
physical source coordinates, not specialized to the modular mark. -/
def graphVariable (i : Fin 7) : R o :=
  if i=6 then rootLift o else
    baseLift o (algebraMap P (Local o) (MvPolynomial.X i))

def graphPolyLift : P →+* R o :=
  MvPolynomial.eval₂Hom (Int.castRingHom (R o)) (graphVariable o)

def jetVariable (i : Fin 7) : DualNumber (L o) :=
  if i=6 then Agent31GraphRankJet.leftJet o else
    constantJet (embed o (graphVariable o i))

def jetPoly : P →+* DualNumber (L o) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (DualNumber (L o))) (jetVariable o)

theorem graphVariable_mark (i : Fin 7) :
    residue o (graphVariable o i)=marks o i := by
  by_cases hi : i=6
  · subst i
    change residue o (rootLift o)=CrossRuling.ell o
    rw [rootLift,Agent31GraphRankLocal.residue_of]
    exact graphMark_root o
  · rw [graphVariable,if_neg hi,baseLift_mark]
    have h := x_regular o i
    change mark o (algebraMap P (Local o) (MvPolynomial.X i))=_
    rw [mark,IsLocalization.lift_eq]
    simp [evalMark]

theorem graphPoly_mark :
    (residue o).comp (graphPolyLift o)=evalMark o := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [graphPolyLift,evalMark]
  · intro i
    change residue o (graphPolyLift o (MvPolynomial.X i))=
      evalMark o (MvPolynomial.X i)
    simp only [graphPolyLift,evalMark,MvPolynomial.eval₂Hom_X]
    exact graphVariable_mark o i

theorem jetVariable_fst (i : Fin 7) :
    (jetVariable o i).fst=embed o (graphVariable o i) := by
  by_cases hi : i=6
  · subst i
    change graphRoot o=embed o (rootLift o)
    exact (Agent31GraphRankLocal.embed_of o _).symm
  · simp [jetVariable,hi,constantJet]

theorem jetPoly_fst :
    (jetFst : DualNumber (L o) →+* L o).comp (jetPoly o)=
      (embed o).comp (graphPolyLift o) := by
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [jetPoly,graphPolyLift]
  · intro i
    change (jetPoly o (MvPolynomial.X i)).fst=
      embed o (graphPolyLift o (MvPolynomial.X i))
    simp only [jetPoly,graphPolyLift,MvPolynomial.eval₂Hom_X]
    exact jetVariable_fst o i

/-- All denominators already admitted by the ordered-root localization
have nonzero graph value. This is the only use of the residue here. -/
theorem jet_den_unit (s : denominators o) :
    IsUnit (jetPoly o (s : P)) := by
  apply Agent62BoundaryJet.dual_unit
  apply Ne.isUnit
  have h := DFunLike.congr_fun (jetPoly_fst o) (s : P)
  change (jetPoly o (s : P)).fst=embed o (graphPolyLift o (s : P)) at h
  rw [h]
  apply regular_ne o (a:=evalMark o (s : P))
  · refine ⟨graphPolyLift o (s : P),rfl,?_⟩
    exact DFunLike.congr_fun (graphPoly_mark o) (s : P)
  · exact s.property

def localJet : Local o →+* DualNumber (L o) :=
  IsLocalization.lift (jet_den_unit o)

theorem localJet_of (a : P) :
    localJet o (algebraMap P (Local o) a)=jetPoly o a :=
  IsLocalization.lift_eq (jet_den_unit o) a

theorem emb_of_poly (a : P) :
    emb o (algebraMap P (Local o) a)=algebraMap P K a :=
  IsLocalization.lift_eq (generic_unit o) a

/-- The first ordered root maps to the chosen moving graph root;
there is no map from the generic field to a dual-number ring. -/
theorem localJet_first :
    localJet o (algebraMap P (Local o) (MvPolynomial.X 6))=
      Agent31GraphRankJet.leftJet o := by
  rw [localJet_of,jetPoly,MvPolynomial.eval₂Hom_X]
  rfl

/-- Exact rational zero transport, not residue-zero transport. -/
theorem localJet_eq_of_generic_eq (a b : Local o)
    (h : emb o a=emb o b) : localJet o a=localJet o b :=
  congrArg (localJet o) (emb_inj o h)

theorem localJet_zero_of_generic_zero (a : Local o)
    (h : emb o a=0) : localJet o a=0 := by
  have hz : a=0 := emb_inj o (by simpa only [map_zero] using h)
  rw [hz,map_zero]

theorem localJet_matrix_zero {m n : Nat}
    (A : Matrix (Fin m) (Fin n) (Local o))
    (h : A.map (emb o)=0) : A.map (localJet o)=0 := by
  ext i j
  exact localJet_zero_of_generic_zero o (A i j)
    (congrFun (congrFun h i) j)

/-- The first six variables enter the dual ring through the constant
embedding. This equality is on the polynomial ring, not a field
specialization. -/
theorem jetPoly_fixed (a : P6) :
    jetPoly o (includePoly a)=
      constantJet (intoGraph o (algebraMap P6 F6 a)) := by
  have he : (jetPoly o).comp includePoly=
      constantHom.comp ((intoGraph o).comp (algebraMap P6 F6)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [jetPoly,includePoly]
    · intro i
      change jetPoly o (includePoly (MvPolynomial.X i))=
        constantJet (intoGraph o (coord6 i))
      rw [includePoly,MvPolynomial.eval₂Hom_X,jetPoly,MvPolynomial.eval₂Hom_X]
      have hi : i.castSucc≠(6 : Fin 7) := by
        intro h
        have hval := congrArg Fin.val h
        have hb := i.isLt
        change i.val=6 at hval
        omega
      rw [jetVariable,if_neg hi,graphVariable,if_neg hi,Agent31GraphRankLocal.baseLift_emb]
      congr 1
      unfold intoGraph
      rw [RingHom.comp_apply,coord6_map,x,baseFieldMap,IsFractionRing.lift_algebraMap]
      rfl
  exact DFunLike.congr_fun he a

theorem localJet_fixed_poly (a : P6) :
    localJet o (algebraMap P (Local o) (includePoly a))=
      constantJet (intoGraph o (algebraMap P6 F6 a)) := by
  rw [localJet_of,jetPoly_fixed]

/-- Freeze every regular lift of a fixed-field fraction, even when
its particular representative uses the seventh variable. The fixed
denominator need not have a nonzero modular mark: it is nonzero
in the characteristic-zero graph field by injectivity. -/
theorem localJet_fixed (a : Local o) (z : F6)
    (h : emb o a=intoK z) :
    localJet o a=constantJet (intoGraph o z) := by
  obtain ⟨⟨n,d⟩,hd⟩ := IsLocalization.surj (nonZeroDivisors P6) z
  let N := algebraMap P (Local o) (includePoly n)
  let D := algebraMap P (Local o) (includePoly (d : P6))
  have hmap (w : P6) :
      intoK (algebraMap P6 F6 w)=algebraMap P K (includePoly w) := by
    rw [intoK,IsFractionRing.lift_algebraMap]
    rfl
  have hND : a*D=N := by
    apply emb_inj o
    rw [map_mul,h]
    change intoK z*emb o (algebraMap P (Local o) (includePoly (d : P6)))=
      emb o (algebraMap P (Local o) (includePoly n))
    rw [emb_of_poly,emb_of_poly,← hmap,← hmap,← map_mul,hd]
  have hj := congrArg (localJet o) hND
  rw [map_mul] at hj
  change localJet o a*localJet o (algebraMap P (Local o) (includePoly (d : P6)))=
    localJet o (algebraMap P (Local o) (includePoly n)) at hj
  rw [localJet_fixed_poly,localJet_fixed_poly] at hj
  have hz := congrArg (constantHom.comp (intoGraph o)) hd
  change constantHom (intoGraph o (z*algebraMap P6 F6 (d : P6)))=
    constantHom (intoGraph o (algebraMap P6 F6 n)) at hz
  simp only [map_mul] at hz
  change constantJet (intoGraph o z)*constantJet
    (intoGraph o (algebraMap P6 F6 (d : P6)))=
    constantJet (intoGraph o (algebraMap P6 F6 n)) at hz
  have hu : (constantJet (intoGraph o (algebraMap P6 F6 (d : P6)))).fst≠0 := by
    change intoGraph o (algebraMap P6 F6 (d : P6))≠0
    exact fun hzero => (IsLocalization.map_units F6 d).ne_zero
      ((intoGraph o).injective (by simpa only [map_zero] using hzero))
  have hc : constantJet (intoGraph o (algebraMap P6 F6 (d : P6)))*
      (localJet o a-constantJet (intoGraph o z))=0 := by
    linear_combination hj-hz
  exact sub_eq_zero.mp (Receiving.Agent79JetProjector.cancel_jet _ _ hu hc)

/-- Canonical evaluation of a generic regular value. It is independent
of its chosen lift, by the existing injective generic embedding. -/
def value {x : K} {q : E} (h : At (ctx o) x q) : DualNumber (L o) :=
  localJet o (ModularRegularAt.lift (ctx o) h)

theorem value_of_lift {x : K} {q : E} (h : At (ctx o) x q)
    (a : Local o) (ha : emb o a=x) :
    value o h=localJet o a := by
  unfold value
  apply localJet_eq_of_generic_eq o
  exact (ModularRegularAt.lift_emb (ctx o) h).trans ha.symm

theorem value_fixed {x : K} {q : E} (h : At (ctx o) x q)
    (z : F6) (hz : x=intoK z) :
    value o h=constantJet (intoGraph o z) :=
  localJet_fixed o _ z ((ModularRegularAt.lift_emb (ctx o) h).trans hz)

theorem value_first :
    value o (first_regular o)=Agent31GraphRankJet.leftJet o := by
  rw [value_of_lift o (first_regular o)
    (algebraMap P (Local o) (MvPolynomial.X 6)) (emb_of_poly o _)]
  exact localJet_first o

end
end Brent.Paper2.Nonlinear.Agent2RegularRootJet
