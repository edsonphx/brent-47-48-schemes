import Brent.Paper2.SymmetryClassification.Catalogue.IntegralTransport

/-! Source-independent transport for an explicit rank-47 catalogue
certificate. The finite checks are separate from this proof: no rank
fingerprint, assumed tensor identity or external oracle is used. -/
namespace Brent.Paper2.SourceProvenance.Kauers
open Brent.BinaryScheme Brent.Paper2.BinaryScheme Brent.Paper2.BinaryOrbit
open Brent.Paper2.SymmetryClassification.Catalogue

def maskMatrix (n : Nat) : M2 :=
  fun i j => if n.testBit (4*i.val+j.val) then 1 else 0

/-- The 141 masks encode cyclic matrices in row-major bit order.
The third factor is transposed back into direct-output coordinates. -/
def point (rows : Array Nat) : BinaryTable :=
  ⟨fun s a => maskMatrix (rows.getD (3*s.val) 0) a.1 a.2,
   fun s a => maskMatrix (rows.getD (3*s.val+1) 0) a.1 a.2,
   fun s a => maskMatrix (rows.getD (3*s.val+2) 0) a.2 a.1⟩

noncomputable def rotateOnce (d : BinaryTable) : BinaryTable :=
  (rotation (ZMod 2) Vertex Term47).pullPoint d

noncomputable def reverseOnce (d : BinaryTable) : BinaryTable :=
  (reversal (ZMod 2) Vertex Term47).pullPoint d

noncomputable def rotateBy (n : Nat) (d : BinaryTable) : BinaryTable :=
  if n = 0 then d else if n = 1 then rotateOnce d
  else rotateOnce (rotateOnce d)

theorem rotateBy_equiv (n : Nat) (d : BinaryTable) :
    ActualEquivalence d (rotateBy n d) := by
  unfold rotateBy
  split
  · exact ActualEquivalence.refl d
  · split
    · exact ActualEquivalence.rotate d
    · exact ActualEquivalence.trans (ActualEquivalence.rotate d)
        (ActualEquivalence.rotate (rotateOnce d))

/-- The archived positional code reverses the triple then transposes
each factor. The repository reversal swaps modes zero and one; two
cyclic rotations convert it into the archived reversal. -/
noncomputable def position (f : Fin 6) (d : BinaryTable) : BinaryTable :=
  if f.val < 3 then rotateBy f.val d
  else rotateBy ((f.val+2)%3) (reverseOnce d)

theorem position_equiv (f : Fin 6) (d : BinaryTable) :
    ActualEquivalence d (position f d) := by
  unfold position
  split
  · exact rotateBy_equiv _ _
  · exact ActualEquivalence.trans (ActualEquivalence.reverse d)
      (rotateBy_equiv _ _)

theorem actual_equiv_of_cross (d : BinaryTable) (p : BinaryPoint) (f : Fin 6)
    (G Gi : Fin 3 → M2) (perm : Term47 → Term47)
    (hr : ∀ m, G m * Gi m = 1) (hl : ∀ m, Gi m * G m = 1)
    (hp : Function.Injective perm)
    (cross : ∀ s m, G m * cyclicOf (position f d) s m =
      cyclicFactor p (perm s) m * G (m+1)) :
    ActualEquivalence d (binary p) := by
  let q := position f d
  let σ := Equiv.ofBijective perm ⟨hp,Finite.injective_iff_surjective.mp hp⟩
  let U : Fin 3 → M2ˣ := fun m => ⟨G m,Gi m,hr m,hl m⟩
  let a := (termPermutation (ZMod 2) Vertex Term47 σ.symm).pullPoint q
  let g : Action (R:=ZMod 2) :=
    ⟨transposeUnit (U 0),transposeUnit (U 1),transposeUnit (U 2),
      fun _ => 1,fun _ => 1⟩
  have hv (m : Fin 3) : vertexGauge g m = U m := by
    fin_cases m <;> simp [vertexGauge,g]
  have hs (s : Term47) (m : Fin 3) : scalarGauge g s m = 1 := by
    fin_cases m <;> simp [scalarGauge,g]
  have hact : g.act (RingHom.id (ZMod 2)) a = binary p := by
    apply cyclicOf_injective
    funext t m
    rw [cyclic_connected,hv,hv,hs,Units.val_one,one_smul]
    change G m * cyclicOf a t m * Gi (m+1) = cyclicFactor p t m
    rw [show cyclicOf a t m = cyclicOf q (σ.symm t) m from
      cyclic_relabel q σ.symm t m]
    have h := cross (σ.symm t) m
    change G m * cyclicOf q (σ.symm t) m =
      cyclicFactor p (σ (σ.symm t)) m * G (m+1) at h
    rw [Equiv.apply_symm_apply] at h
    rw [h,Matrix.mul_assoc,hr,Matrix.mul_one]
  have h1 : ActualEquivalence d q := position_equiv f d
  have h2 : ActualEquivalence d a :=
    ActualEquivalence.trans h1 (ActualEquivalence.relabel q σ.symm)
  have h3 := ActualEquivalence.trans h2 (ActualEquivalence.connected a g)
  rwa [hact] at h3

theorem source_solves {d : BinaryTable} {p : BinaryPoint}
    (h : ActualEquivalence d (binary p)) : d.Solves :=
  (actualEquivalence_solves_iff h).mpr (binary_solves p)

/-- Actual integral marked geometry, transported from the explicit
representative rather than from a numerical rank match. -/
theorem source_integral_geometry {d : BinaryTable} {p : BinaryPoint}
    (h : ActualEquivalence d (binary p)) :
    (2 : IntegerLocal d (source_solves h)) = 0 ∧
    ringKrullDim (IntegerLocal d (source_solves h)) = 139 ∧
    IsRegularLocalRing (IntegerLocal d (source_solves h)) := by
  exact ⟨matched_integer_two_eq_zero p d h.symm (source_solves h),
    matched_integer_dimension p d h.symm (source_solves h),
    matched_integer_regular p d h.symm (source_solves h)⟩

end Brent.Paper2.SourceProvenance.Kauers
