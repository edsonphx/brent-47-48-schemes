import Brent.Paper2.Nonlinear.Agent30OddRankWitness

/-! The odd polynomial coefficient kernel over the actual characteristic
zero ordered physical cover. All coefficients have explicit common-ring
lifts; the only remaining hypotheses are the physical row divisibilities. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankActual
open scoped BigOperators
open Agent30OddRankSource ModularRegularAt
open Agent30OddRankPolynomial
open Agent30OddRankReference (RefAt left_regular right_regular second_regular)
open Agent30OddRankInterfaces (referenceAt)
open Receiving PhysicalReference
open Receiving.ActualNumerators
open Receiving.Agent29FinalBoundary (actualValue q0 q1 q2)
open Receiving.Agent29FinalBoundaryTransfer (line0 line1 normalized_regular)
open CrossPolynomialOperator (Ref)
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def physicalRef (x : K) : Ref K :=
  ⟨refR base x,refU base x,refJ0 base x,refJ1 base x,refS base x,refB base x⟩

def aLeft : K := mixLeft (EtaArchive.actualSource base) firstRoot secondRoot 0
def aRight : K := mixRight (EtaArchive.actualSource base) firstRoot secondRoot 0
def boundaryS : K := q1 (actualValue base firstRoot secondRoot)/q2 (actualValue base firstRoot secondRoot)
def boundaryT : K := q0 (actualValue base firstRoot secondRoot)/q2 (actualValue base firstRoot secondRoot)

def physical : Data K :=
  ⟨physicalRef firstRoot,physicalRef secondRoot,PhysicalSource.Om base.physical,
    rulingRatio base,firstRoot,secondRoot,aLeft,aRight,
    line0 aRight,line1 aLeft aRight,boundaryS,boundaryT⟩

theorem ref_ext {L : Type*} {a b : Ref L}
    (hr : a.r=b.r) (hu : a.u=b.u) (hj : a.j0=b.j0)
    (hk : a.j1=b.j1) (hs : a.s=b.s) (hb : a.b=b.b) : a=b := by
  cases a
  cases b
  simp_all

theorem ref_lift (o : Unit) {x : K} {a : E} (h : RefAt o x a) :
    ∃ r : Ref (Local o), r.map (emb o)=physicalRef x ∧
      r.map (mark o)=⟨refR anchor a,refU anchor a,refJ0 anchor a,
        refJ1 anchor a,refS anchor a,refB anchor a⟩ := by
  obtain ⟨r,hr,hr'⟩ := matrix_lift (ctx o) h.r
  obtain ⟨u,hu,hu'⟩ := matrix_lift (ctx o) h.u
  obtain ⟨j,hj,hj'⟩ := matrix_lift (ctx o) h.j0
  obtain ⟨k,hk,hk'⟩ := matrix_lift (ctx o) h.j1
  obtain ⟨s,hs,hs'⟩ := h.s
  obtain ⟨b,hb,hb'⟩ := h.b
  refine ⟨⟨r,u,j,k,s,b⟩,?_,?_⟩
  · exact ref_ext hr hu hj hk hs hb
  · exact ref_ext hr' hu' hj' hk' hs' hb'

theorem archive_ref (t : Fin 2) :
    let a := if t=0 then OddRuling.ell else OddRuling.mu
    (⟨refR anchor a,refU anchor a,refJ0 anchor a,refJ1 anchor a,
        refS anchor a,refB anchor a⟩ : Ref E)=
      Agent30OddRankWitness.ofWitness (OddRuling.ref a) := by
  dsimp only
  have h := Agent30OddRankReference.anchor_ref_entries t
  have hs := Agent30OddRankReference.anchor_ref_scalars t
  apply ref_ext
  · exact Matrix.ext (fun i j => (h i j).1)
  · exact Matrix.ext (fun i j => (h i j).2.1)
  · exact Matrix.ext (fun i j => (h i j).2.2.1)
  · exact Matrix.ext (fun i j => (h i j).2.2.2)
  · exact hs.1
  · exact hs.2

theorem lift_data (o : Unit) :
    ∃ a : Data (Local o), a.map (emb o)=physical ∧
      a.map (mark o)=Agent30OddRankWitness.witness := by
  obtain ⟨l,hl,hl'⟩ := ref_lift o (left_regular o)
  obtain ⟨m,hm,hm'⟩ := ref_lift o (right_regular o)
  have hOm : MatAt (ctx o) (PhysicalSource.Om base.physical) OddRuling.Om := by
    intro i j
    rw [← Agent30OddRankReference.omega_all_entries i j]
    exact Agent30OddRankReference.om_regular o i j
  have hp : At (ctx o) (rulingRatio base) OddRuling.p := by
    rw [← Agent30OddRankReference.ratio_binding]
    exact Agent30OddRankReference.ratio_regular o
  have h := referenceAt o
  obtain ⟨O,hO,hO'⟩ := matrix_lift (ctx o) hOm
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨x,hx,hx'⟩ := first_regular o
  obtain ⟨y,hy,hy'⟩ := second_regular o
  obtain ⟨e,he,he'⟩ := h.a
  obtain ⟨f,hf,hf'⟩ := h.e
  obtain ⟨d0,hd0,hd0'⟩ := ModularRegularAt.div (ctx o)
    (ModularRegularAt.neg (ctx o) (ModularRegularAt.one (ctx o))) h.e
    (by decide)
  obtain ⟨d1,hd1,hd1'⟩ := ModularRegularAt.div (ctx o)
    (ModularRegularAt.neg (ctx o) h.a) h.e (by decide)
  obtain ⟨hs,ht⟩ := normalized_regular (ctx o) h
  obtain ⟨s,hs,hs'⟩ := hs
  obtain ⟨t,ht,ht'⟩ := ht
  refine ⟨⟨l,m,O,p,x,y,e,f,d0,d1,s,t⟩,?_,?_⟩
  · change Data.mk (l.map (emb o)) (m.map (emb o)) (O.map (ctx o).emb)
      ((ctx o).emb p) ((ctx o).emb x) ((ctx o).emb y)
      ((ctx o).emb e) ((ctx o).emb f) ((ctx o).emb d0) ((ctx o).emb d1)
      ((ctx o).emb s) ((ctx o).emb t)=_
    rw [hl,hm,hO,hp,hx,hy,he,hf,hd0,hd1,hs,ht]
    rfl
  · change Data.mk (l.map (mark o)) (m.map (mark o)) (O.map (ctx o).mark)
      ((ctx o).mark p) ((ctx o).mark x) ((ctx o).mark y)
      ((ctx o).mark e) ((ctx o).mark f) ((ctx o).mark d0) ((ctx o).mark d1)
      ((ctx o).mark s) ((ctx o).mark t)=_
    rw [hl',hm',hO',hp',hx',hy',he',hf',hd0',hd1',hs',ht']
    have hL := archive_ref 0
    have hM := archive_ref 1
    simp only [if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false] at hL hM
    rw [hL,hM]
    rfl

/-- Actual generic coefficient-kernel transfer. The divisibilities
are exact polynomial identities in K, not values on finite samples.
For boundary rows they are divisibilities by the actual normalized
quadratic; for constant rows they are equivalent to zero coefficients. -/
theorem physical_kernel (v : Fin 448 → K)
    (hv : ∀ i, polyEquation physical i ∣
      ∑ j : Fin 448,v j • polyRow physical i j) : v=0 := by
  obtain ⟨a,he,hm⟩ := lift_data ()
  apply Agent30OddRankWitness.kernel (mark ()) (emb ()) (emb_inj ()) a hm v
  intro i
  simp only [map_polyEquation,map_polyRow,he]
  exact hv i

/-- Explicit correspondence of the full archived operator with the
residue of the actual polynomial rows. No choice of lifted points. -/
theorem all_archived_rows :
    ∃ a : Data (Local ()), a.map (emb ())=physical ∧
      ∀ (i : Fin 1504) (j : Fin 448),
        MvPolynomial.eval (Agent30OddRankWitness.point i)
          (MvPolynomial.map (mark ()) (polyRow a (Agent30OddRankWitness.rowIndex i) j))=
          OddRuling.operator i j := by
  obtain ⟨a,he,hm⟩ := lift_data ()
  refine ⟨a,he,?_⟩
  intro i j
  unfold Agent30OddRankWitness.point
  rw [eval_row,hm,Agent30OddRankWitness.witness_row,
    OddRulingCoefficient.witness_operator]

end
end Brent.Paper2.Nonlinear.Agent30OddRankActual
