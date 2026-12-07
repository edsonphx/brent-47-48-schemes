import Brent.Paper2.Orbit.Base
import Brent.Paper2.GermFamily
import Brent.Census.Minors

namespace Brent.Paper2.Orbit
open Brent.PackedRank

open Brent.Paper2.GermFamily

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
  apply Matrix.ext
  intro a b
  rw [matrixJet_val]
  change germJet K n i
    (germMatrix K n (fun j => matrixDirection (dir j) h) a b) = _
  exact germJet_germMatrix K n _ i a b

private theorem scale_jet (i : Fin n) (s : Fin r) (m : Fin 2) :
    Units.map (germJet K n i).toMonoidHom (scaleParameter dir s m) =
      Jets.scalarJet (scalarDirection (dir i) s m) := by
  apply Units.ext
  exact germJet_germScalar K n _ i

private theorem matrixJet_zero :
    matrixJet (0 : Matrix Vertex Vertex K) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  rw [matrixJet_val]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab] <;> rfl
private theorem scalarJet_zero : Jets.scalarJet (0 : K) = 1 := by
  apply Units.ext
  rfl

theorem family_jet (i : Fin n) (x : Variable Vertex (Fin r)) :
    (germJet K n i ((family p dir).coordinates x)).snd = coefficient p (dir i) x := by
  have hconst : (p.map (algebraMap K (Germ K n))).map (germJet K n i) =
      p.map (Jets.constant K) := by
    apply Decomposition.eq_of_components <;> funext s a <;>
      simp [Decomposition.map,germJet_algebraMap_k,Jets.constant,TrivSqZeroExt.algebraMap_eq_inl] <;> rfl
  have hmap : (family p dir).map (germJet K n i) =
      ((p.map (Jets.constant K)).changeBasis
        (matrixJet (matrixDirection (dir i) 0))
        (matrixJet (matrixDirection (dir i) 1))
        (matrixJet (matrixDirection (dir i) 2))).rescale
        (fun s => Jets.scalarJet (scalarDirection (dir i) s 0))
        (fun s => Jets.scalarJet (scalarDirection (dir i) s 1)) := by
    rw [family,Decomposition.map_rescale,Decomposition.map_changeBasis,hconst]
    simp only [vertex_jet,scale_jet]
  have hcoord :
      (((family p dir).map (germJet K n i)).tangentPart).coordinates x =
        (germJet K n i ((family p dir).coordinates x)).snd := by
    obtain ⟨s,m,a⟩ := x
    cases m <;> rfl
  rw [← hcoord,hmap]
  by_cases hg : (dir i).val < 48
  · have hz (s : Fin r) (m : Fin 2) : scalarDirection (R := K) (dir i) s m = 0 := by
      unfold scalarDirection
      split_ifs with h
      · omega
      · rfl
    simp only [hz,scalarJet_zero,rescale_identity]
    rw [Decomposition.tangent_changeBasis]
    obtain ⟨s,m,a,b⟩ := x
    simp only [matrixDirection,if_pos hg,coefficient]
    exact Decomposition.vertexVariation_unit p _ _ _ s m a b
  · simp only [matrixDirection,if_neg hg,matrixJet_zero,Decomposition.changeBasis_identity]
    obtain ⟨s,m,a,b⟩ := x
    cases m <;> simp [coefficient,hg,Decomposition.tangentPart,Decomposition.coordinates,
      Decomposition.rescale,Decomposition.map,Jets.constant,Jets.scalarJet,
      TrivSqZeroExt.fst_mul] <;> ring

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


end Brent.Paper2.Orbit
