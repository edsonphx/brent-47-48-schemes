import Brent.Paper2.Nonlinear.Agent31GraphRankJet

/-! Graph-specialized cross coefficient data. The reference pencils
are rebuilt at the algebraic roots from the physical source matrices,
not from the generic seventh-coordinate reference and not by lifting
the entries of the archived rank matrix independently. -/
namespace Brent.Paper2.Nonlinear.Agent31GraphRankCross
open scoped BigOperators
open Agent27RankSource Agent27RankGraph Agent31GraphRankLocal
open ModularRegularAt
open CrossPolynomialOperator (Ref Data)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The base-field inclusion and the local-ring inclusion agree.
This is NOT specialization of the generic seventh coordinate. -/
theorem base_field_local :
    (baseFieldMap o).comp (emb o)=graphEmbedding o := by
  apply IsLocalization.ringHom_ext (Agent27RankSource.denominators o)
  ext a
  change baseFieldMap o (emb o (algebraMap P (Local o) a))=
    graphEmbedding o (algebraMap P (Local o) a)
  rw [emb,IsLocalization.lift_eq]
  exact IsFractionRing.lift_algebraMap (polynomialEmbedding_inj o) a

theorem transport_at {x : K} {a : E} (h : At (ctx o) x a) :
    At (context o) (baseFieldMap o x) a := by
  obtain ⟨r,hr,hm⟩ := h
  refine ⟨baseLift o r,?_,(baseLift_mark o r).trans hm⟩
  change embed o (baseLift o r)=baseFieldMap o x
  rw [baseLift_emb,← hr]
  exact (congrArg (fun f : Local o →+* L o => f r) (base_field_local o)).symm

theorem transport_matrix {I J : Type*}
    {x : Matrix I J K} {a : Matrix I J E} (h : MatAt (ctx o) x a) :
    MatAt (context o) (x.map (baseFieldMap o)) a :=
  fun i j => transport_at o (h i j)

theorem A_physical :
    graphA o=baseFieldMap o base.A := by
  have h := congrArg (fun f : Local o →+* L o => f (aLift o))
    (base_field_local o)
  change baseFieldMap o (emb o (aLift o))=graphA o at h
  rw [aLift,ModularRegularAt.lift_emb] at h
  exact h.symm

theorem cg_physical :
    graphCg o=baseFieldMap o (PhysicalSource.cg base.physical) := by
  have h := congrArg (fun f : Local o →+* L o => f (cgLift o))
    (base_field_local o)
  change baseFieldMap o (emb o (cgLift o))=graphCg o at h
  rw [cgLift,ModularRegularAt.lift_emb] at h
  exact h.symm

theorem p_physical :
    Agent31GraphRankJet.p o=baseFieldMap o (PhysicalReference.rulingRatio base) := by
  have hp (i : Fin 2) :=
    congrArg (fun f : Local o →+* L o =>
      f (ModularRegularAt.lift (ctx o) (Agent27RankReference.ruling_regular o i)))
      (base_field_local o)
  unfold Agent31GraphRankJet.p Agent31GraphRankJet.p0 Agent31GraphRankJet.p1
    PhysicalReference.rulingRatio
  rw [← hp 1,← hp 0]
  simp [ModularRegularAt.lift_emb,map_div₀]

abbrev M := Matrix (Fin 8) (Fin 8)
def sourceR (h : Fin 4) : M (L o) :=
  (PhysicalSource.R base.physical h).map (baseFieldMap o)
def sourceOm : M (L o) :=
  (PhysicalSource.Om base.physical).map (baseFieldMap o)
def sourceZ : M (L o) :=
  (PhysicalReference.weightedZ base).map (baseFieldMap o)

theorem sourceR_regular (h : Fin 4) :
    MatAt (context o) (sourceR o h) (PhysicalSource.R anchor.physical h) :=
  transport_matrix o (Agent27RankPhysical.receiver_regular o h)

theorem sourceOm_regular :
    MatAt (context o) (sourceOm o) (PhysicalSource.Om anchor.physical) :=
  transport_matrix o (Agent27RankReference.om_regular o)

theorem sourceZ_regular :
    MatAt (context o) (sourceZ o) (PhysicalReference.weightedZ anchor) :=
  transport_matrix o (Agent27RankReference.weighted_regular o)

def refR (x : L o) : M (L o) :=
  Receiving.cache (sourceR o 0+x • sourceR o 1)
def refU (x : L o) : M (L o) :=
  Receiving.cache (Receiving.inv (Receiving.cache ((refR o x).transpose*sourceOm o))*
    sourceZ o)
def refJ0 (x : L o) : M (L o) := Receiving.inv (refR o x)
def refA (x : L o) : M (L o) := Receiving.cache (refU o x*refJ0 o x)
def refS (x : L o) : L o :=
  (∑ i : Fin 4, refA o x (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2
def refB (x : L o) : L o := (refS o x • refA o x-refA o x*refA o x) 0 0
def refJ1 (x : L o) : M (L o) :=
  Receiving.cache (refJ0 o x*(refS o x • (1 : M (L o))-refA o x))

def reference (x : L o) : Ref (L o) :=
  ⟨refR o x,refU o x,refJ0 o x,refJ1 o x,refS o x,refB o x⟩

structure RefAt (x : L o) (a : E) : Prop where
  r : MatAt (context o) (refR o x) (PhysicalReference.refR anchor a)
  u : MatAt (context o) (refU o x) (PhysicalReference.refU anchor a)
  j0 : MatAt (context o) (refJ0 o x) (PhysicalReference.refJ0 anchor a)
  j1 : MatAt (context o) (refJ1 o x) (PhysicalReference.refJ1 anchor a)
  s : At (context o) (refS o x) (PhysicalReference.refS anchor a)
  b : At (context o) (refB o x) (PhysicalReference.refB anchor a)

theorem reference_regular {x : L o} {a : E} (hx : At (context o) x a)
    (hr : (PhysicalReference.refR anchor a).det≠0)
    (hg : (Receiving.cache ((PhysicalReference.refR anchor a).transpose*
      PhysicalSource.Om anchor.physical)).det≠0) :
    RefAt o x a := by
  let C := context o
  have hR : MatAt C (refR o x) (PhysicalReference.refR anchor a) := by
    unfold refR PhysicalReference.refR
    exact cache C (matrix_add C (sourceR_regular o 0)
      (matrix_smul C hx (sourceR_regular o 1)))
  have hU : MatAt C (refU o x) (PhysicalReference.refU anchor a) := by
    unfold refU PhysicalReference.refU
    exact cache C (matrix_mul C (matrix_inv C (cache C
      (matrix_mul C (matrix_transpose C hR) (sourceOm_regular o))) hg)
      (sourceZ_regular o))
  have hJ : MatAt C (refJ0 o x) (PhysicalReference.refJ0 anchor a) :=
    matrix_inv C hR hr
  have hM : MatAt C (refA o x) (PhysicalReference.refA anchor a) :=
    cache C (matrix_mul C hU hJ)
  have hS : At C (refS o x) (PhysicalReference.refS anchor a) := by
    unfold refS PhysicalReference.refS
    apply ModularRegularAt.div C
    · exact ModularRegularAt.sum C Finset.univ _ _ (fun i _ =>
        hM (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))
    · exact ModularRegularAt.nat C 2
    · decide
  have hB : At C (refB o x) (PhysicalReference.refB anchor a) :=
    matrix_sub C (matrix_smul C hS hM) (matrix_mul C hM hM) 0 0
  have hJ1 : MatAt C (refJ1 o x) (PhysicalReference.refJ1 anchor a) :=
    cache C (matrix_mul C hJ (matrix_sub C
      (matrix_smul C hS (matrix_one C)) hM))
  exact ⟨hR,hU,hJ,hJ1,hS,hB⟩

theorem left_regular :
    RefAt o (graphRoot o) (CrossRuling.ell o) :=
  reference_regular o (root_regular o)
    (by fin_cases o <;> decide) (by fin_cases o <;> decide)

theorem right_regular :
    RefAt o (graphOther o) (CrossRuling.mu o) :=
  reference_regular o (other_regular o)
    (by fin_cases o <;> decide) (by fin_cases o <;> decide)

theorem lift_ref {x : L o} {a : E} (h : RefAt o x a) :
    ∃ M : Ref (Agent31GraphRankLocal.R o),
      M.map (embed o)=reference o x ∧
      M.map (residue o)=CrossPolynomialOperator.physicalRef anchor a := by
  let C := context o
  obtain ⟨r,hr,hr'⟩ := matrix_lift C h.r
  obtain ⟨u,hu,hu'⟩ := matrix_lift C h.u
  obtain ⟨j,hj,hj'⟩ := matrix_lift C h.j0
  obtain ⟨k,hk,hk'⟩ := matrix_lift C h.j1
  obtain ⟨s,hs,hs'⟩ := h.s
  obtain ⟨b,hb,hb'⟩ := h.b
  refine ⟨⟨r,u,j,k,s,b⟩,?_,?_⟩
  · exact Agent27RankReference.ref_ext hr hu hj hk hs hb
  · exact Agent27RankReference.ref_ext hr' hu' hj' hk' hs' hb'

def graphData : Data (L o) :=
  ⟨reference o (graphRoot o),reference o (graphOther o),
    graphRoot o/graphA o,graphOther o/graphA o⟩

/-- The entire graph-specialized reference data lift simultaneously
to the actual two ordered roots and to the independent modular mark. -/
theorem lift_data :
    ∃ a : Data (Agent31GraphRankLocal.R o),
      a.map (embed o)=graphData o ∧
      a.map (residue o)=CrossPolynomialOperator.witness o := by
  obtain ⟨l,hl,hl'⟩ := lift_ref o (left_regular o)
  obtain ⟨m,hm,hm'⟩ := lift_ref o (right_regular o)
  obtain ⟨c,hc,hc'⟩ := ModularRegularAt.div (context o)
    (root_regular o) (Agent31GraphRankLocal.A_regular o) (by decide)
  obtain ⟨d,hd,hd'⟩ := ModularRegularAt.div (context o)
    (other_regular o) (Agent31GraphRankLocal.A_regular o) (by decide)
  refine ⟨⟨l,m,c,d⟩,?_,?_⟩
  · change Data.mk (l.map (embed o)) (m.map (embed o)) (embed o c) (embed o d)=_
    rw [hl,hm]
    change Data.mk _ _ ((context o).emb c) ((context o).emb d)=_
    rw [hc,hd]
    rfl
  · change Data.mk (l.map (residue o)) (m.map (residue o))
      (residue o c) (residue o d)=_
    rw [hl',hm']
    change Data.mk _ _ ((context o).mark c) ((context o).mark d)=_
    rw [hc',hd']
    have hL := Agent27RankReference.anchor_ref_binding o 0
    have hM := Agent27RankReference.anchor_ref_binding o 1
    simp only [if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false] at hL hM
    rw [hL,hM]
    rfl

open CrossPolynomialOperator MvPolynomial

/-- The diagonal rows are used here only at the graph boundary.
The vector is unrestricted in the characteristic-zero graph field;
no integrality hypothesis on its 160 entries is needed. -/
theorem graph_cross_kernel (g : Fin 2) (v : Fin 160 → L o)
    (hv : ∀ i, polyCubic (graphData o) ∣
      ∑ k : Fin 160,v k • polyRow (graphData o) g i k) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data o
  apply CrossPolynomialOperator.kernel (residue o) (embed o) (embed_inj o)
    a o g hm v
  intro i
  simpa only [Agent27RankCoefficient.map_poly_cubic,
    Agent27RankCoefficient.map_poly_row,he] using hv i

theorem graph_cross_weighted_kernel (g : Fin 2) (v : Fin 160 → L o)
    (hv : ∀ i, polyCubic (graphData o) ∣
      ∑ k : Fin 160,v k • WeightedCrossRank.weightedRow (graphData o) g i k) :
    v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data o
  apply WeightedCrossRank.kernel (residue o) (embed o) (embed_inj o)
    a o g hm v
  intro i
  simpa only [Agent27RankCoefficient.map_poly_cubic,
    Agent27RankCoefficient.map_weighted_row,he] using hv i

end
end Brent.Paper2.Nonlinear.Agent31GraphRankCross
