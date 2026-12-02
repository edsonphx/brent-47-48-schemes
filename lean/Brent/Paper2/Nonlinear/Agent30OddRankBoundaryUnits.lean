import Brent.Paper2.Nonlinear.Agent30OddRankBoundary

/-! Unit transfer in the actual local quadratic algebra. Its norm
is a unit whenever both archived residue values are nonzero.
This is stronger than nonvanishing at each field-valued root:
it gives an inverse already in the (possibly nonsplit) algebra. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankBoundaryUnits
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankBoundary
open BoundaryQuadraticRankTransfer
open Receiving.Agent29FinalBoundary (witness_sum witness_prod)
open Polynomial
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

abbrev L := Local ()
def ofLocal : L →+* LocalBoundary := AdjoinRoot.of localQuadratic
def z : LocalBoundary := AdjoinRoot.root localQuadratic

theorem z_relation : z^2+ofLocal localData.bs*z+ofLocal localData.bt=0 := by
  have h := AdjoinRoot.eval₂_root localQuadratic
  simpa [localQuadratic,quad,ofLocal,z] using h

theorem residue_of (i : Fin 2) (a : L) :
    residue i (ofLocal a)=mark () a := by
  simp [residue,ofLocal]

theorem residue_z (i : Fin 2) :
    residue i z=(OddRuling.boundaryPoints i).1 := residue_first i

theorem root_sum :
    (OddRuling.boundaryPoints 0).1+(OddRuling.boundaryPoints 1).1=
      -mark () localData.bs := by
  have h := congrArg Agent30OddRankPolynomial.Data.bs localData_mark
  change mark () localData.bs=Agent30OddRankWitness.witness.bs at h
  rw [h]
  exact witness_sum

theorem root_prod :
    (OddRuling.boundaryPoints 0).1*(OddRuling.boundaryPoints 1).1=
      mark () localData.bt := by
  have h := congrArg Agent30OddRankPolynomial.Data.bt localData_mark
  change mark () localData.bt=Agent30OddRankWitness.witness.bt at h
  rw [h]
  exact witness_prod

theorem affine_form (x : LocalBoundary) :
    ∃ a b : L, x=ofLocal a+ofLocal b*z := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨a,b,H,hp⟩ := reduce localData.bs localData.bt p
  refine ⟨a,b,?_⟩
  rw [hp,← show localQuadratic=quad localData.bs localData.bt from rfl]
  simp [ofLocal,z,AdjoinRoot.of,AdjoinRoot.root]

theorem conjugate_product (a b : L) :
    (ofLocal a+ofLocal b*z)*
      (ofLocal a-ofLocal localData.bs*ofLocal b-ofLocal b*z)=
      ofLocal (norm localData.bs localData.bt a b) := by
  simp only [norm,map_add,map_sub,map_mul,map_pow]
  linear_combination -(ofLocal b)^2*z_relation

/-- Exact inverse construction using the norm and the local unit
criterion. Neither a field instance nor splitting is used. -/
theorem unit_of_two_residues (x : LocalBoundary)
    (h0 : residue 0 x≠0) (h1 : residue 1 x≠0) : IsUnit x := by
  obtain ⟨a,b,hx⟩ := affine_form x
  let N := norm localData.bs localData.bt a b
  have hn : mark () N≠0 := by
    dsimp only [N]
    rw [norm_map,norm_split _ _ _ _ _ _ root_sum root_prod]
    rw [hx,map_add,map_mul,residue_of,residue_of,residue_z] at h0 h1
    exact mul_ne_zero h0 h1
  have hu : IsUnit (ofLocal N) := (unit_of_mark () N hn).map ofLocal
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hu
  refine isUnit_iff_exists_inv.mpr
    ⟨(ofLocal a-ofLocal localData.bs*ofLocal b-ofLocal b*z)*w,?_⟩
  rw [←mul_assoc,hx,conjugate_product]
  exact hw

theorem matrix_unit_of_two_residues {n : Nat}
    (A : Matrix (Fin n) (Fin n) LocalBoundary)
    (h : ∀ i : Fin 2,(A.map (residue i)).det≠0) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply unit_of_two_residues
  · rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact h 0
  · rw [RingHom.map_det,RingHom.mapMatrix_apply]
    exact h 1

def localLeftJ : Matrix (Fin 8) (Fin 8) LocalBoundary :=
  localData.left.j0.map ofLocal+z • localData.left.j1.map ofLocal

theorem localLeftJ_residue (i : Fin 2) :
    localLeftJ.map (residue i)=Receiving.Agent29FinalBoundaryUnits.leftJ i := by
  have h := congrArg Agent30OddRankPolynomial.Data.left localData_mark
  have h0 := congrArg CrossPolynomialOperator.Ref.j0 h
  have h1 := congrArg CrossPolynomialOperator.Ref.j1 h
  change localData.left.j0.map (mark ())=OddRuling.leftRef.j0 at h0
  change localData.left.j1.map (mark ())=OddRuling.leftRef.j1 at h1
  ext a b
  simp only [localLeftJ,Receiving.Agent29FinalBoundaryUnits.leftJ,
    Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    map_add,map_mul,residue_of,residue_z]
  rw [← h0,← h1]
  rfl

theorem localLeftJ_unit : IsUnit localLeftJ := by
  apply matrix_unit_of_two_residues
  intro i
  rw [localLeftJ_residue]
  exact Receiving.Agent29FinalBoundaryUnits.leftJ_nonzero i

def genericLeftJ : Matrix (Fin 8) (Fin 8) GenericBoundary :=
  (PhysicalReference.refJ0 base firstRoot).map (AdjoinRoot.of genericQuadratic)+
    AdjoinRoot.root genericQuadratic •
      (PhysicalReference.refJ1 base firstRoot).map (AdjoinRoot.of genericQuadratic)

theorem genericLeftJ_binding : localLeftJ.map genericMap=genericLeftJ := by
  have h := congrArg Agent30OddRankPolynomial.Data.left localData_emb
  have h0 := congrArg CrossPolynomialOperator.Ref.j0 h
  have h1 := congrArg CrossPolynomialOperator.Ref.j1 h
  change localData.left.j0.map (emb ())=PhysicalReference.refJ0 base firstRoot at h0
  change localData.left.j1.map (emb ())=PhysicalReference.refJ1 base firstRoot at h1
  ext a b
  simp only [localLeftJ,genericLeftJ,Matrix.map_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,map_add,map_mul,ofLocal,z,genericMap,
    AdjoinRoot.map_of,AdjoinRoot.map_root]
  rw [← h0,← h1]
  rfl

theorem genericLeftJ_unit : IsUnit genericLeftJ := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← genericLeftJ_binding,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (((Matrix.isUnit_iff_isUnit_det _).mp localLeftJ_unit).map genericMap)

end
end Brent.Paper2.Nonlinear.Agent30OddRankBoundaryUnits
