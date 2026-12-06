import Brent.Paper2.JetCertificate.OriginalPivot.Certificate

/-! End-to-end mathematical reconstruction of the original finite jet.
The only coefficient inputs to the recurrence are the marked point and
the ten original linear seed rows. Five successive exact solves recover
degrees two through six. The already checked archive residuals establish
correctness; they are not arguments of the reconstruction function.

This is a symbolic exact recovery theorem, not a second execution of the
historical external program. No dense inverse is reduced in the proofs.
-/
namespace Brent.Paper2.JetCertificate
open Brent MvPolynomial
open scoped BigOperators

noncomputable section

/-- Only the degree-zero and degree-one inputs of the upstream solver. -/
def seedRows : JetRows := fun d i x =>
  if d.val = 0 then dps48Int.coordinates x
  else if d.val = 1 then linearInt (Fin.ofNat 10 i.val) x
  else 0

def seedValue (z : Transverse → Int) : Degree → V → Int :=
  factorValue seedRows z

theorem seedValue_eq_archived (z : Transverse → Int) (d : Degree)
    (hd : d.val ≤ 1) : seedValue z d = factorValue archivedRows z d := by
  funext x
  change factorValue seedRows z d x = factorValue archivedRows z d x
  rw [factorValue_eq_dense, factorValue_eq_dense]
  apply Finset.sum_congr rfl
  intro i _
  have he : d.val = 0 ∨ d.val = 1 := by omega
  rcases he with h | h <;> simp [seedRows,archivedRows,h]

/-- Stages are structurally recursive. At stage n+1 only degree n+2
is updated. The numerator operation recovers an integer after the exact
rational solve; its correctness is established, not assumed. -/
def rebuild (z : Transverse → Int) : Nat → Degree → V → Int
  | 0 => seedValue z
  | n+1 => fun d x =>
    if d.val = n+2 then
      (regenerate OriginalPivot.eqAt OriginalPivot.colAt
        (rebuild z n) d 0 x).num
    else rebuild z n d x

theorem rebuild_prefix (z : Transverse → Int) (n : Nat) (d : Degree)
    (hd : d.val ≤ n+1) :
    rebuild z n d = factorValue archivedRows z d := by
  induction n generalizing d with
  | zero =>
    exact seedValue_eq_archived z d (by omega)
  | succ n ih =>
    by_cases hn : d.val = n+2
    · have hl : ∀ k : Degree, k.val < d.val → ∀ x : V,
          rebuild z n k x = factorValue archivedRows z k x := by
        intro k hk x
        exact congrFun (ih k (by omega)) x
      have he := regenerate_congr_lower OriginalPivot.eqAt OriginalPivot.colAt
        (rebuild z n) (factorValue archivedRows z) d 0 hl
      rw [OriginalPivot.original_degree_regenerated z d (by omega)] at he
      funext x
      change (if d.val = n+2 then
        (regenerate OriginalPivot.eqAt OriginalPivot.colAt
          (rebuild z n) d 0 x).num else rebuild z n d x) =
        factorValue archivedRows z d x
      rw [if_pos hn, congrFun he x, Rat.num_intCast]
    · funext x
      change (if d.val = n+2 then
        (regenerate OriginalPivot.eqAt OriginalPivot.colAt
          (rebuild z n) d 0 x).num else rebuild z n d x) =
        factorValue archivedRows z d x
      rw [if_neg hn]
      exact congrFun (ih d (by omega)) x

/-- This reconstruction depends only on the original seed and the
certified original minor, and returns all seven homogeneous degrees. -/
theorem original_jet_regenerated (z : Transverse → Int) (d : Degree) (x : V) :
    rebuild z 5 d x = factorValue archivedRows z d x :=
  congrFun (rebuild_prefix z 5 d (by have := d.isLt; omega)) x

def archivedPolynomial (d : Degree) (x : V) : P :=
  MvPolynomial.map (Int.castRingHom Rat) (homogeneousFactor archivedRows d x)

theorem archivedPolynomial_hom (d : Degree) (x : V) :
    (archivedPolynomial d x).IsHomogeneous d.val :=
  (homogeneousFactor_hom archivedRows d x).map _

theorem archivedPolynomial_sample (d : Degree) (x : V) (j : NodeIndex) :
    eval (fun i => (node j i : Rat)) (archivedPolynomial d x) =
      (rebuild (integerNode j) 5 d x : Rat) := by
  rw [original_jet_regenerated]
  let f : Int →+* Rat := Int.castRingHom Rat
  have he := congrArg f (eval_homogeneousFactor archivedRows (integerNode j) d x)
  unfold archivedPolynomial
  rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp]
  simpa [f,integerNode] using he

/-- The regenerated values uniquely determine the full rational
homogeneous polynomial, not merely finitely many matching evaluations.
Thus every polynomial coefficient is determined by the original seed. -/
theorem original_regenerated_polynomial_unique (d : Degree) (x : V) :
    ∃! p : P, p.IsHomogeneous d.val ∧
      ∀ j : NodeIndex, eval (fun i => (node j i : Rat)) p =
        (rebuild (integerNode j) 5 d x : Rat) := by
  refine ⟨archivedPolynomial d x,
    ⟨archivedPolynomial_hom d x, archivedPolynomial_sample d x⟩, ?_⟩
  intro p hp
  apply sub_eq_zero.mp
  apply homogeneous_zero_of_nodes (p - archivedPolynomial d x)
    (Nat.le_of_lt_succ d.isLt) (hp.1.sub (archivedPolynomial_hom d x))
  intro j
  rw [map_sub, hp.2 j, archivedPolynomial_sample d x j, sub_self]

/-- Equality of every coefficient for any homogeneous polynomial
reconstructed solely from the regenerated evaluations. -/
theorem original_regenerated_coefficients (d : Degree) (x : V) (p : P)
    (hp : p.IsHomogeneous d.val)
    (hs : ∀ j : NodeIndex, eval (fun i => (node j i : Rat)) p =
      (rebuild (integerNode j) 5 d x : Rat)) (a : Exponent) :
    coeff a p = (coeff a (homogeneousFactor archivedRows d x) : Rat) := by
  have he : p = archivedPolynomial d x := by
    apply sub_eq_zero.mp
    apply homogeneous_zero_of_nodes (p - archivedPolynomial d x)
      (Nat.le_of_lt_succ d.isLt) (hp.sub (archivedPolynomial_hom d x))
    intro j
    rw [map_sub, hs j, archivedPolynomial_sample d x j, sub_self]
  rw [he,archivedPolynomial,MvPolynomial.coeff_map] <;> rfl

end
end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.seedValue_eq_archived
#print axioms Brent.Paper2.JetCertificate.rebuild_prefix
#print axioms Brent.Paper2.JetCertificate.original_jet_regenerated
#print axioms Brent.Paper2.JetCertificate.original_regenerated_polynomial_unique
#print axioms Brent.Paper2.JetCertificate.original_regenerated_coefficients
