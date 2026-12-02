import Brent.Paper2.Nonlinear.Agent30OddRankActual
import Mathlib.RingTheory.AdjoinRoot

/-! The boundary is a genuine quadratic algebra, not two assumed
characteristic-zero sample points. Both residue maps use the same
monic quadratic over the mixed-characteristic local source. -/
namespace Brent.Paper2.Nonlinear.Agent30OddRankBoundary
open Agent30OddRankSource Agent30OddRankActual Agent30OddRankPolynomial
open BoundaryQuadraticRankTransfer
open Polynomial
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K

def localData : Data (Local ()) := Classical.choose (lift_data ())
theorem localData_emb : localData.map (emb ())=physical :=
  (Classical.choose_spec (lift_data ())).1
theorem localData_mark : localData.map (mark ())=Agent30OddRankWitness.witness :=
  (Classical.choose_spec (lift_data ())).2

def localQuadratic : Polynomial (Local ()) := quad localData.bs localData.bt
def genericQuadratic : Polynomial K := quad boundaryS boundaryT
abbrev LocalBoundary := AdjoinRoot localQuadratic
abbrev GenericBoundary := AdjoinRoot genericQuadratic

theorem quad_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s t : R) :
    (quad s t).map f=quad (f s) (f t) := by
  simp [quad]

theorem quadratic_emb : localQuadratic.map (emb ())=genericQuadratic := by
  rw [localQuadratic,quad_map]
  have hs := congrArg Data.bs localData_emb
  have ht := congrArg Data.bt localData_emb
  change emb () localData.bs=boundaryS at hs
  change emb () localData.bt=boundaryT at ht
  rw [hs,ht]
  rfl

theorem residue_root (i : Fin 2) :
    localQuadratic.eval₂ (mark ()) (OddRuling.boundaryPoints i).1=0 := by
  have hs := congrArg Data.bs localData_mark
  have ht := congrArg Data.bt localData_mark
  change mark () localData.bs=Agent30OddRankWitness.witness.bs at hs
  change mark () localData.bt=Agent30OddRankWitness.witness.bt at ht
  simp only [localQuadratic,quad,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,hs,ht]
  exact Agent30OddRankWitness.boundary_equation i

def residue (i : Fin 2) : LocalBoundary →+* E :=
  AdjoinRoot.lift (mark ()) (OddRuling.boundaryPoints i).1 (residue_root i)

def genericMap : LocalBoundary →+* GenericBoundary :=
  AdjoinRoot.map (emb ()) localQuadratic genericQuadratic
    (by rw [quadratic_emb] <;> exact dvd_rfl)

theorem residue_first (i : Fin 2) :
    residue i (AdjoinRoot.root localQuadratic)=(OddRuling.boundaryPoints i).1 := by
  simp [residue]

def localSecond : LocalBoundary :=
  AdjoinRoot.of localQuadratic localData.d0+
    AdjoinRoot.of localQuadratic localData.d1*AdjoinRoot.root localQuadratic

theorem residue_second (i : Fin 2) :
    residue i localSecond=(OddRuling.boundaryPoints i).2 := by
  have h0 := congrArg Data.d0 localData_mark
  have h1 := congrArg Data.d1 localData_mark
  change mark () localData.d0=Agent30OddRankWitness.witness.d0 at h0
  change mark () localData.d1=Agent30OddRankWitness.witness.d1 at h1
  simp only [localSecond,map_add,map_mul,residue_first,residue,AdjoinRoot.lift_of,AdjoinRoot.lift_root,h0,h1]
  exact Agent30OddRankWitness.boundary_coordinate i

section Degree
variable {R : Type*} [CommRing R] [Nontrivial R]

theorem quad_degree (s t : R) : (quad s t).natDegree=2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    simp [quad,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C,h0,h1,h2,
      Ne.symm h0,Ne.symm h1,Ne.symm h2]
  · simp [quad,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

theorem quad_monic (s t : R) : (quad s t).Monic := by
  unfold Monic leadingCoeff
  rw [quad_degree]
  simp [quad,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]

theorem affine_degree (a b : R) : (C a+C b*X).natDegree≤1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h0 : n≠0 := by omega
  have h1 : n≠1 := by omega
  simp [coeff_C_mul,coeff_X,coeff_C,h0,h1,Ne.symm h0,Ne.symm h1]

theorem affine_zero (s t a b : R)
    (h : AdjoinRoot.mk (quad s t) (C a+C b*X)=0) : a=0 ∧ b=0 := by
  have hp : C a+C b*X=0 := by
    by_contra hn
    apply (AdjoinRoot.mk_ne_zero_of_natDegree_lt (quad_monic s t) hn _ ) h
    rw [quad_degree]
    exact lt_of_le_of_lt (affine_degree a b) (by decide)
  have ha := congrArg (fun p : Polynomial R => p.coeff 0) hp
  have hb := congrArg (fun p : Polynomial R => p.coeff 1) hp
  constructor
  · simpa [coeff_C_mul,coeff_C,coeff_X] using ha
  · simpa [coeff_C_mul,coeff_C,coeff_X] using hb

end Degree

/-- Faithful descent of the whole local quadratic algebra to the
generic quadratic algebra. Irreducibility or splitting is not needed. -/
theorem genericMap_injective : Function.Injective genericMap := by
  apply (injective_iff_map_eq_zero genericMap).mpr
  intro x hx
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨a,b,H,hp⟩ := reduce localData.bs localData.bt p
  have hform : AdjoinRoot.mk localQuadratic p=
      AdjoinRoot.of localQuadratic a+AdjoinRoot.of localQuadratic b*
        AdjoinRoot.root localQuadratic := by
    rw [hp,← show localQuadratic=quad localData.bs localData.bt from rfl]
    simp [AdjoinRoot.of,AdjoinRoot.root]
  rw [hform] at hx ⊢
  have hz : AdjoinRoot.mk genericQuadratic
      (C (emb () a)+C (emb () b)*X)=0 := by
    rw [map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    simpa only [map_add,map_mul,genericMap,AdjoinRoot.map_of,AdjoinRoot.map_root] using hx
  obtain ⟨ha,hb⟩ := affine_zero boundaryS boundaryT (emb () a) (emb () b) hz
  have ha' : a=0 := emb_inj () (by simpa using ha)
  have hb' : b=0 := emb_inj () (by simpa using hb)
  rw [ha',hb',map_zero,map_zero,zero_mul,add_zero]

/-- A generic boundary expression vanishes precisely when its
polynomial numerator is divisible by the actual normalized quadratic. -/
theorem generic_zero_iff (p : Polynomial K) :
    AdjoinRoot.mk genericQuadratic p=0 ↔ genericQuadratic∣p :=
  AdjoinRoot.mk_eq_zero

/-- Exact descent from generic vanishing to BOTH modular boundary
points for any regular polynomial numerator. -/
theorem residue_descent (p : Polynomial (Local ()))
    (h : genericMap (AdjoinRoot.mk localQuadratic p)=0) (i : Fin 2) :
    p.eval₂ (mark ()) (OddRuling.boundaryPoints i).1=0 := by
  have hp : AdjoinRoot.mk localQuadratic p=0 :=
    genericMap_injective (by simpa using h)
  have hr := congrArg (residue i) hp
  simpa [residue,AdjoinRoot.lift_mk] using hr

end
end Brent.Paper2.Nonlinear.Agent30OddRankBoundary
