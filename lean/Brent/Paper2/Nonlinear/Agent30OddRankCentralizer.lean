import Brent.Paper2.Nonlinear.Agent30OddRankBoundaryUnits

/-! The two selected rank-15 centralizer minors are units in the
actual generic boundary algebra, not merely nonzero at two samples. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankCentralizer
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankBoundary
open Agent30OddRankBoundaryUnits ModularRegularAt
open Agent30OddRankInterfaces (referenceAt)
open Receiving
open BoundaryCentralizerRank (minor)
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def secondGeneric : GenericBoundary :=
  AdjoinRoot.of genericQuadratic physical.d0+
    AdjoinRoot.of genericQuadratic physical.d1*AdjoinRoot.root genericQuadratic

theorem secondGeneric_binding : genericMap localSecond=secondGeneric := by
  have h0 := congrArg Agent30OddRankPolynomial.Data.d0 localData_emb
  have h1 := congrArg Agent30OddRankPolynomial.Data.d1 localData_emb
  change emb () localData.d0=physical.d0 at h0
  change emb () localData.d1=physical.d1 at h1
  simp [localSecond,secondGeneric,genericMap,AdjoinRoot.map_of,AdjoinRoot.map_root,h0,h1]

def affineM {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R)
    (x : R) : Matrix (Fin 4) (Fin 4) R := A+x • B

theorem affineM_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix (Fin 4) (Fin 4) R) (x : R) :
    (affineM A B x).map f=affineM (A.map f) (B.map f) (f x) := by
  ext i j
  simp [affineM,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

def genericMinor (g : Fin 2) : Matrix (Fin 15) (Fin 15) GenericBoundary :=
  let f := AdjoinRoot.of genericQuadratic
  minor ((Receiving.block (X base) g).map f)
    (affineM ((Receiving.block (PhysicalReference.refR base secondRoot) g).map f)
      ((Receiving.block (PhysicalReference.refU base secondRoot) g).map f) secondGeneric *
     affineM ((Receiving.block (PhysicalReference.refJ0 base firstRoot) g).map f)
      ((Receiving.block (PhysicalReference.refJ1 base firstRoot) g).map f)
      (AdjoinRoot.root genericQuadratic))

theorem genericMinor_unit (g : Fin 2) : IsUnit (genericMinor g) := by
  let C := ctx ()
  have h := referenceAt ()
  obtain ⟨A,hAj,hAm⟩ := matrix_lift C (ModularRegularAt.block C h.x g)
  obtain ⟨R,hRj,hRm⟩ := matrix_lift C (ModularRegularAt.block C h.rm g)
  obtain ⟨U,hUj,hUm⟩ := matrix_lift C (ModularRegularAt.block C h.um g)
  obtain ⟨J,hJj,hJm⟩ := matrix_lift C (ModularRegularAt.block C h.jl0 g)
  obtain ⟨V,hVj,hVm⟩ := matrix_lift C (ModularRegularAt.block C h.jl1 g)
  let N := minor (A.map ofLocal)
    (affineM (R.map ofLocal) (U.map ofLocal) localSecond *
      affineM (J.map ofLocal) (V.map ofLocal) z)
  have hm (i : Fin 2) : (N.map (residue i)).det≠0 := by
    have hx (B : Matrix (Fin 4) (Fin 4) (Local ())) :
        (B.map ofLocal).map (residue i)=B.map (mark ()) := by
      ext a b
      exact residue_of i (B a b)
    rw [show N.map (residue i)=minor ((A.map ofLocal).map (residue i))
      (((affineM (R.map ofLocal) (U.map ofLocal) localSecond).map (residue i)) *
        ((affineM (J.map ofLocal) (V.map ofLocal) z).map (residue i))) by
          simp only [N,BoundaryCentralizerRank.minor_map,Matrix.map_mul]]
    rw [affineM_map,affineM_map,hx,hx,hx,hx,hx,residue_second,residue_z,
      hAm,hRm,hUm,hJm,hVm]
    have hw := BoundaryCentralizerRank.witness_nonzero i g
    unfold BoundaryCentralizerRank.witnessA BoundaryCentralizerRank.boundaryA at hw
    rw [BoundaryCentralizerRank.cache_eq] at hw
    have hb : OddRuling.block
        ((OddRuling.rightRef.r+(OddRuling.boundaryPoints i).2 • OddRuling.rightRef.u)*
          (OddRuling.leftRef.j0+(OddRuling.boundaryPoints i).1 • OddRuling.leftRef.j1)) g.val =
        (OddRuling.block OddRuling.rightRef.r g.val+
          (OddRuling.boundaryPoints i).2 • OddRuling.block OddRuling.rightRef.u g.val)*
        (OddRuling.block OddRuling.leftRef.j0 g.val+
          (OddRuling.boundaryPoints i).1 • OddRuling.block OddRuling.leftRef.j1 g.val) := by
      ext a b
      fin_cases i <;> fin_cases g <;> fin_cases a <;> fin_cases b <;> decide
    rw [hb] at hw
    exact hw
  have hu := matrix_unit_of_two_residues N hm
  have hg (B : Matrix (Fin 4) (Fin 4) (Local ())) :
      (B.map ofLocal).map genericMap=(B.map (emb ())).map (AdjoinRoot.of genericQuadratic) := by
    ext i j
    simp [Matrix.map_apply,ofLocal,genericMap,AdjoinRoot.map_of]
  have hz : genericMap z=AdjoinRoot.root genericQuadratic := by
    simp [z,genericMap,AdjoinRoot.map_root]
  have hN : N.map genericMap=genericMinor g := by
    simp only [N,BoundaryCentralizerRank.minor_map,Matrix.map_mul,affineM_map,
      hg,secondGeneric_binding,hz,hAj,hRj,hUj,hJj,hVj,genericMinor]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [← hN,← RingHom.mapMatrix_apply,← RingHom.map_det]
  exact (((Matrix.isUnit_iff_isUnit_det _).mp hu).map genericMap)

end
end Brent.Paper2.Nonlinear.Agent30OddRankCentralizer
