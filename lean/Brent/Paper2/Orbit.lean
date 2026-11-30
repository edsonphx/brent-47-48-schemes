import Brent.Paper2.BinaryLift
import Brent.Paper2.GermFamily
import Brent.Census.Minors

/-! Symmetry orbit lower bound through the actual binary decompositions.
A generator is a vertex matrix unit or one of the two term scalings.
The parameter family is exact, not a formal addition of tangent vectors. -/
namespace Brent.Paper2.Orbit
open Brent.PackedRank
open Brent.Paper2.GermFamily

abbrev Generator (r : Nat) := Fin (48+2*r)

def matrixDirection {R : Type*} [CommRing R] {r : Nat}
    (g : Generator r) (h : Fin 3) : Matrix Vertex Vertex R :=
  if g.val < 48 then
    Decomposition.vertexUnit (Fin.ofNat 3 (g.val/16)) h
      (Fin.ofNat 4 (g.val/4)) (Fin.ofNat 4 g.val)
  else 0

def scalarDirection {R : Type*} [CommRing R] {r : Nat}
    (g : Generator r) (s : Fin r) (m : Fin 2) : R :=
  if 48 ≤ g.val ∧ (g.val-48)/2 = s.val ∧ (g.val-48)%2 = m.val then 1 else 0

def coefficient {R : Type*} [CommRing R] {r : Nat}
    (p : Decomposition R Vertex (Fin r)) (g : Generator r)
    (x : Variable Vertex (Fin r)) : R :=
  let (s,m,(a,b)) := x
  if g.val < 48 then p.vertexUnitCoefficient (Fin.ofNat 3 (g.val/16))
    (Fin.ofNat 4 (g.val/4)) (Fin.ofNat 4 g.val) s m a b
  else
    match m with
    | .u => scalarDirection g s 0 * p.u s (a,b)
    | .v => scalarDirection g s 1 * p.v s (a,b)
    | .w => -(scalarDirection g s 0 + scalarDirection g s 1) * p.w s (a,b)

theorem coefficient_map {R S : Type*} [CommRing R] [CommRing S] {r : Nat}
    (f : R →+* S) (p : Decomposition R Vertex (Fin r))
    (g : Generator r) (x : Variable Vertex (Fin r)) :
    coefficient (p.map f) g x = f (coefficient p g x) := by
  obtain ⟨s,m,a,b⟩ := x
  cases m <;> simp [coefficient,scalarDirection,Decomposition.vertexUnitCoefficient,
    Decomposition.map,apply_ite f]

def original (p : BinaryPoint) (g : Generator 47) : SparseRow.Row :=
  SparseRow.ofIndexed (fun i : Fin 2256 =>
    (i.val,coefficient (binaryInt p) g ((variableNumber 47).symm i)))

theorem original_correct (p : BinaryPoint) (g : Generator 47) (x : Variable Vertex Term47) :
    SparseRow.coefficient (variableNumber 47 x).val (original p g) =
      coefficient (binaryInt p) g x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def orbitTrace (p : BinaryPoint) : Trace 142 2256 139 := build 2 (original p)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem orbit_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (original p) (orbitTrace p) i = true := by cases p <;> decide
private theorem orbit_pivots (p : BinaryPoint) :
    ∀ i, checkPivot 2 (orbitTrace p) i = true := by cases p <;> decide
private theorem orbit_cover (p : BinaryPoint) :
    ∀ i, checkCover (orbitTrace p) i = true := by cases p <;> decide
private theorem orbit_order (p : BinaryPoint) :
    ∀ i, checkOrder (orbitTrace p) i = true := by cases p <;> decide

theorem orbit_rank (p : BinaryPoint) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range (coefficient (binary p)))) = 139 := by
  have h := rank_of_checks (p := 2) (by decide) (variableNumber 47) (original p)
    (orbitTrace p) (orbit_steps p) (orbit_pivots p) (orbit_cover p)
    (order_of_checks _ (orbit_order p))
  have he (g : Generator 47) : SparseRow.decode (K := ZMod 2)
      (fun x : Variable Vertex Term47 => (variableNumber 47 x).val) (original p g) =
      coefficient (binary p) g := by
    funext x
    rw [SparseRow.decode,original_correct]
    exact (coefficient_map (Int.castRingHom (ZMod 2)) (binaryInt p) g x).symm
  simpa only [he] using h

section Families
variable {K : Type} [Field K] {n r : Nat}
variable (p : Decomposition K Vertex (Fin r))
variable (dir : Fin n → Generator r)

noncomputable def vertexParameter (h : Fin 3) : (Matrix Vertex Vertex (Germ K n))ˣ :=
  (isUnit_germMatrix K n (fun i => matrixDirection (dir i) h)).unit

noncomputable def scaleParameter (s : Fin r) (m : Fin 2) : (Germ K n)ˣ :=
  (isUnit_germScalar K n (fun i => scalarDirection (dir i) s m)).unit

noncomputable def family : Decomposition (Germ K n) Vertex (Fin r) :=
  ((p.map (algebraMap K (Germ K n))).changeBasis
    (vertexParameter dir 0) (vertexParameter dir 1) (vertexParameter dir 2)).rescale
      (fun s => scaleParameter dir s 0) (fun s => scaleParameter dir s 1)

theorem family_solves (hp : p.Solves) : (family p dir).Solves :=
  Decomposition.solves_rescale
    (Decomposition.solves_changeBasis (Decomposition.solves_map _ hp) _ _ _) _ _

private theorem vertex_residue (h : Fin 3) :
    Units.map (residue K n).mapMatrix.toMonoidHom (vertexParameter dir h) = 1 := by
  apply Units.ext
  exact map_residue_germMatrix K n _

private theorem scale_residue (s : Fin r) (m : Fin 2) :
    Units.map (residue K n).toMonoidHom (scaleParameter dir s m) = 1 := by
  apply Units.ext
  exact residue_germScalar K n _

private theorem rescale_identity {R : Type*} [CommRing R]
    (d : Decomposition R Vertex (Fin r)) : d.rescale (fun _ => 1) (fun _ => 1) = d := by
  cases d
  simp [Decomposition.rescale]

theorem family_residue :
    (family p dir).map (residue K n) = p := by
  rw [family,Decomposition.map_rescale,Decomposition.map_changeBasis]
  simp only [vertex_residue,scale_residue,Decomposition.changeBasis_identity,rescale_identity]
  apply Decomposition.eq_of_components <;> funext s a <;>
    simp [Decomposition.map,residue_algebraMap_k]

theorem family_base (x : Variable Vertex (Fin r)) :
    residue K n ((family p dir).coordinates x) = p.coordinates x := by
  have h := congrArg (fun d : Decomposition K Vertex (Fin r) => d.coordinates x)
    (family_residue p dir)
  obtain ⟨s,m,a⟩ := x
  cases m <;> exact h

private theorem vertex_jet (i : Fin n) (h : Fin 3) :
    Units.map (germJet K n i).mapMatrix.toMonoidHom (vertexParameter dir h) =
      matrixJet (matrixDirection (dir i) h) := by
  apply Units.ext
  ext a b
  exact germJet_germMatrix K n _ i a b

private theorem scale_jet (i : Fin n) (s : Fin r) (m : Fin 2) :
    Units.map (germJet K n i).toMonoidHom (scaleParameter dir s m) =
      Jets.scalarJet (scalarDirection (dir i) s m) := by
  apply Units.ext
  exact germJet_germScalar K n _ i

private theorem matrixJet_zero :
    matrixJet (0 : Matrix Vertex Vertex K) = 1 := by
  apply Units.ext
  ext a b <;> simp [matrixJet_val]
private theorem scalarJet_zero : Jets.scalarJet (0 : K) = 1 := by
  apply Units.ext
  rfl

theorem family_jet (i : Fin n) (x : Variable Vertex (Fin r)) :
    (germJet K n i ((family p dir).coordinates x)).snd = coefficient p (dir i) x := by
  have hconst : (p.map (algebraMap K (Germ K n))).map (germJet K n i) =
      p.map (Jets.constant K) := by
    apply Decomposition.eq_of_components <;> funext s a <;>
      simp [Decomposition.map,germJet_algebraMap_k,Jets.constant,TrivSqZeroExt.algebraMap_eq_inl]
  have hmap : (family p dir).map (germJet K n i) =
      ((p.map (Jets.constant K)).changeBasis
        (matrixJet (matrixDirection (dir i) 0))
        (matrixJet (matrixDirection (dir i) 1))
        (matrixJet (matrixDirection (dir i) 2))).rescale
        (fun s => Jets.scalarJet (scalarDirection (dir i) s 0))
        (fun s => Jets.scalarJet (scalarDirection (dir i) s 1)) := by
    rw [family,Decomposition.map_rescale,Decomposition.map_changeBasis,hconst]
    simp only [vertex_jet,scale_jet]
  change (((family p dir).map (germJet K n i)).tangentPart).coordinates x = _
  rw [hmap]
  by_cases hg : (dir i).val < 48
  · have hz (s : Fin r) (m : Fin 2) : scalarDirection (R := K) (dir i) s m = 0 := by
      unfold scalarDirection
      split_ifs with h
      · omega
      · rfl
    simp only [hz,scalarJet_zero,rescale_identity,tangent_changeBasis]
    obtain ⟨s,m,a,b⟩ := x
    simp only [matrixDirection,if_pos hg,coefficient]
    exact Decomposition.vertexVariation_unit p _ _ _ s m a b
  · simp only [matrixDirection,if_neg hg,matrixJet_zero,Decomposition.changeBasis_identity]
    obtain ⟨s,m,a,b⟩ := x
    cases m <;> simp [coefficient,hg,Decomposition.tangentPart,Decomposition.coordinates,
      Decomposition.rescale,Decomposition.map,Jets.constant,Jets.scalarJet] <;> ring

theorem lower_of_directions (hp : p.Solves)
    (hind : LinearIndependent K (coefficient p ∘ dir)) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (PointLocalRing p hp) := by
  apply GermFamily.lower_of_independent p hp (family p dir)
    (family_solves p dir hp) (family_base p dir)
  have he : (GermFamily.derivative (family p dir)).row = coefficient p ∘ dir := by
    funext i x
    exact family_jet p dir i x
  rw [he]
  exact hind

end Families

theorem binary_localDimension_ge_139 (p : BinaryPoint) :
    139 ≤ ringKrullDim (BinaryLocalRing p) := by
  obtain ⟨dir,hdir⟩ := Census.Minors.exists_independent_subfamily
    (coefficient (binary p)) (n := 139) (by rw [orbit_rank])
  exact lower_of_directions (binary p) dir (binary_solves p) hdir

theorem binary_localDimension_eq_139 (p : BinaryPoint) :
    ringKrullDim (BinaryLocalRing p) = 139 :=
  le_antisymm (binary_localDimension_le_139 p) (binary_localDimension_ge_139 p)

end Brent.Paper2.Orbit
