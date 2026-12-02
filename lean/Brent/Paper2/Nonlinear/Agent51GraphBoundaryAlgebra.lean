import Brent.Paper2.Nonlinear.Agent31GraphRankElimination
import Brent.Paper2.Nonlinear.Agent30OddRankBoundaryUnits

/-! The graph-specialized quadratic boundary is defined over the actual
residue-local graph ring for each root order. Both finite boundary marks
are used for the norm; no map from the graph fraction field to F_1021
is asserted. -/
namespace Brent.Paper2.Nonlinear.Agent51GraphBoundary
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankOdd Agent31GraphRankOddOperator
open Agent31GraphRankBoundary (bs bt d0 d1)
open BoundaryQuadraticRankTransfer Polynomial
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def localData : Data (Agent31GraphRankLocal.R o) :=
  Classical.choose (lift_odd_data o)

theorem local_emb : (localData o).map (embed o)=graphOddData o :=
  (Classical.choose_spec (lift_odd_data o)).1

theorem local_mark : (localData o).map (Agent31GraphRankLocal.residue o)=witness o :=
  (Classical.choose_spec (lift_odd_data o)).2

def localQuad : Polynomial (Agent31GraphRankLocal.R o) :=
  quad (localData o).source.bs (localData o).source.bt

abbrev LocalBoundary := AdjoinRoot (localQuad o)
abbrev GraphBoundary := Agent31GraphRankElimination.BoundaryAlgebra o

def ofLocal : Agent31GraphRankLocal.R o →+* LocalBoundary o :=
  AdjoinRoot.of (localQuad o)
def z : LocalBoundary o := AdjoinRoot.root (localQuad o)
def ofGraph : L o →+* GraphBoundary o :=
  AdjoinRoot.of (Agent31GraphRankElimination.boundaryQuadratic o)
def graphZ : GraphBoundary o :=
  AdjoinRoot.root (Agent31GraphRankElimination.boundaryQuadratic o)

theorem quadratic_emb : (localQuad o).map (embed o)=
    Agent31GraphRankElimination.boundaryQuadratic o := by
  rw [localQuad,Agent30OddRankBoundary.quad_map]
  have hs := congrArg (fun a => a.source.bs) (local_emb o)
  have ht := congrArg (fun a => a.source.bt) (local_emb o)
  change embed o (localData o).source.bs=bs o at hs
  change embed o (localData o).source.bt=bt o at ht
  rw [hs,ht]
  rfl

theorem residue_root (i : Fin 2) :
    (localQuad o).eval₂ (Agent31GraphRankLocal.residue o)
      (OddJet.boundaryPoints o i).1=0 := by
  have hs := congrArg (fun a => a.source.bs) (local_mark o)
  have ht := congrArg (fun a => a.source.bt) (local_mark o)
  change Agent31GraphRankLocal.residue o (localData o).source.bs=
    Agent31GraphRankBoundary.witnessBs o at hs
  change Agent31GraphRankLocal.residue o (localData o).source.bt=
    Agent31GraphRankBoundary.witnessBt o at ht
  simp only [localQuad,quad,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,hs,ht]
  exact Agent31GraphRankBoundary.boundary_residue_quadratic o i

def boundaryMark (i : Fin 2) : LocalBoundary o →+* Agent27RankSource.E :=
  AdjoinRoot.lift (Agent31GraphRankLocal.residue o)
    (OddJet.boundaryPoints o i).1 (residue_root o i)

def boundaryMap : LocalBoundary o →+* GraphBoundary o :=
  AdjoinRoot.map (embed o) (localQuad o)
    (Agent31GraphRankElimination.boundaryQuadratic o)
    (by rw [quadratic_emb] <;> exact dvd_rfl)

theorem mark_of (i : Fin 2) (a : Agent31GraphRankLocal.R o) :
    boundaryMark o i (ofLocal o a)=Agent31GraphRankLocal.residue o a := by
  simp [boundaryMark,ofLocal]

theorem mark_z (i : Fin 2) :
    boundaryMark o i (z o)=(OddJet.boundaryPoints o i).1 := by
  simp [boundaryMark,z]

theorem map_of (a : Agent31GraphRankLocal.R o) :
    boundaryMap o (ofLocal o a)=ofGraph o (embed o a) := by
  simp [boundaryMap,ofLocal,ofGraph,AdjoinRoot.map_of]

theorem map_z : boundaryMap o (z o)=graphZ o := by
  simp [boundaryMap,z,graphZ,AdjoinRoot.map_root]

theorem z_relation :
    z o^2+ofLocal o (localData o).source.bs*z o+
      ofLocal o (localData o).source.bt=0 := by
  have h := AdjoinRoot.eval₂_root (localQuad o)
  simpa [localQuad,quad,ofLocal,z] using h

theorem graph_z_relation :
    graphZ o^2+ofGraph o (bs o)*graphZ o+ofGraph o (bt o)=0 := by
  have h := AdjoinRoot.eval₂_root (Agent31GraphRankElimination.boundaryQuadratic o)
  simpa [Agent31GraphRankElimination.boundaryQuadratic,ofGraph,graphZ] using h

def localSecond : LocalBoundary o :=
  ofLocal o (localData o).source.d0+ofLocal o (localData o).source.d1*z o
def graphSecond : GraphBoundary o :=
  ofGraph o (d0 o)+ofGraph o (d1 o)*graphZ o

theorem second_mark (i : Fin 2) :
    boundaryMark o i (localSecond o)=(OddJet.boundaryPoints o i).2 := by
  have h0 := congrArg (fun a => a.source.d0) (local_mark o)
  have h1 := congrArg (fun a => a.source.d1) (local_mark o)
  change Agent31GraphRankLocal.residue o (localData o).source.d0=
    -1/OddJet.em o at h0
  change Agent31GraphRankLocal.residue o (localData o).source.d1=
    -OddJet.el o/OddJet.em o at h1
  rw [localSecond,map_add,map_mul,mark_of,mark_of,mark_z,h0,h1]
  exact Agent31GraphRankBoundary.boundary_residue_line o i

theorem second_map : boundaryMap o (localSecond o)=graphSecond o := by
  have h0 := congrArg (fun a => a.source.d0) (local_emb o)
  have h1 := congrArg (fun a => a.source.d1) (local_emb o)
  change embed o (localData o).source.d0=d0 o at h0
  change embed o (localData o).source.d1=d1 o at h1
  rw [localSecond,map_add,map_mul,map_of,map_of,map_z,h0,h1,graphSecond]

theorem root_sum :
    (OddJet.boundaryPoints o 0).1+(OddJet.boundaryPoints o 1).1=
      -Agent31GraphRankLocal.residue o (localData o).source.bs := by
  have h := congrArg (fun a => a.source.bs) (local_mark o)
  change Agent31GraphRankLocal.residue o (localData o).source.bs=
    Agent31GraphRankBoundary.witnessBs o at h
  rw [h]
  fin_cases o <;> decide

theorem root_prod :
    (OddJet.boundaryPoints o 0).1*(OddJet.boundaryPoints o 1).1=
      Agent31GraphRankLocal.residue o (localData o).source.bt := by
  have h := congrArg (fun a => a.source.bt) (local_mark o)
  change Agent31GraphRankLocal.residue o (localData o).source.bt=
    Agent31GraphRankBoundary.witnessBt o at h
  rw [h]
  fin_cases o <;> decide

theorem affine_form (x : LocalBoundary o) :
    ∃ a b : Agent31GraphRankLocal.R o, x=ofLocal o a+ofLocal o b*z o := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨a,b,H,hp⟩ := reduce (localData o).source.bs (localData o).source.bt p
  refine ⟨a,b,?_⟩
  rw [hp,← show localQuad o=quad (localData o).source.bs
    (localData o).source.bt from rfl]
  simp [ofLocal,z,AdjoinRoot.of,AdjoinRoot.root]

theorem conjugate_product (a b : Agent31GraphRankLocal.R o) :
    (ofLocal o a+ofLocal o b*z o)*
      (ofLocal o a-ofLocal o (localData o).source.bs*ofLocal o b-ofLocal o b*z o)=
      ofLocal o (norm (localData o).source.bs (localData o).source.bt a b) := by
  simp only [norm,map_add,map_sub,map_mul,map_pow]
  linear_combination -(ofLocal o b)^2*z_relation o

theorem unit_of_two_marks (x : LocalBoundary o)
    (h0 : boundaryMark o 0 x≠0) (h1 : boundaryMark o 1 x≠0) : IsUnit x := by
  obtain ⟨a,b,hx⟩ := affine_form o x
  let N := norm (localData o).source.bs (localData o).source.bt a b
  have hn : Agent31GraphRankLocal.residue o N≠0 := by
    dsimp only [N]
    rw [norm_map,norm_split _ _ _ _ _ _ (root_sum o) (root_prod o)]
    rw [hx,map_add,map_mul,mark_of,mark_of,mark_z] at h0 h1
    exact mul_ne_zero h0 h1
  have hu : IsUnit (ofLocal o N) :=
    (unit_of_residue o N hn).map (ofLocal o)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr
    ⟨(ofLocal o a-ofLocal o (localData o).source.bs*ofLocal o b-ofLocal o b*z o)*w,?_⟩
  rw [←mul_assoc,hx,conjugate_product]
  exact hw

theorem matrix_unit_of_two_marks {n : Nat}
    (A : Matrix (Fin n) (Fin n) (LocalBoundary o))
    (h : ∀ i : Fin 2,(A.map (boundaryMark o i)).det≠0) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply unit_of_two_marks o
  · rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact h 0
  · rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact h 1

theorem graph_matrix_unit {n : Nat}
    (A : Matrix (Fin n) (Fin n) (LocalBoundary o))
    (h : ∀ i : Fin 2,(A.map (boundaryMark o i)).det≠0) :
    IsUnit (A.map (boundaryMap o)) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (matrix_unit_of_two_marks o A h)).map _

end
end Brent.Paper2.Nonlinear.Agent51GraphBoundary
