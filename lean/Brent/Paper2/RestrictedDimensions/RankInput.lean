import Brent.Paper2.RestrictedDimensions.EmbeddingDimension
import Brent.Paper2.Rank.WitnessData
import Brent.Paper2.Rank.CheckBlocks
import Brent.Paper2.Residual.ModularMinor
import Brent.Census.Minors

/-! Source-bound integer rank inputs for the eight item-7 marks.
The denominator-cleared numerator at 1/4 is 16 times the LWH numerator;
at 2 it is the LWH numerator itself. The respective factor scales are
32 and 16. No reduction map from Q to F_3 is assumed. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
set_option Elab.async false

def specialNumerator (i : Fin 2) (q : Coeffs) : Int :=
  if i = 0 then 16 * q.getD 0 0 + 4 * q.getD 1 0 + q.getD 2 0
  else eval (2 : Int) q

def markScale (i : Fin 2) : Int := if i = 0 then 32 else 16

private theorem eval_map_coeff {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (t : R) (q : Coeffs) :
    f (eval t q) = eval (f t) q := by
  induction q with
  | nil => simp [eval]
  | cons z q ih => simp [eval, ih]

private theorem quarter_eval {K : Type*} [Field K] [CharZero K]
    (q : Coeffs) (hq : q.length ≤ 3) :
    (specialNumerator 0 q : K) = 16 * eval (1/4 : K) q := by
  rcases q with _ | ⟨a, q⟩
  · norm_num [specialNumerator, eval]
  rcases q with _ | ⟨b,q⟩
  · norm_num [specialNumerator, eval] <;> ring
  rcases q with _ | ⟨c,q⟩
  · norm_num [specialNumerator, eval] <;> ring
  have he : q = [] := List.length_eq_zero_iff.mp (by simp at hq; omega)
  subst q
  norm_num [specialNumerator, eval] <;> ring

theorem specialNumerator_binding {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (q : Coeffs) (hq : q.length ≤ 3) :
    (specialNumerator i q : K) =
      (markScale i : K) * (eval (specialParameter i) q /
        eval (specialParameter i) Lwh.family.den) := by
  fin_cases i
  · rw [quarter_eval q hq]
    norm_num [markScale, specialParameter, Lwh.family, eval] <;> ring
  · have h := eval_map_coeff (Int.castRingHom K) (2 : Int) q
    change ((eval (2 : Int) q : Int) : K) = eval (2 : K) q at h
    change ((eval (2 : Int) q : Int) : K) =
      (16 : K) * (eval (2 : K) q / eval (2 : K) Lwh.family.den)
    rw [h]
    norm_num [Lwh.family, eval] <;> ring

private theorem u_degree (a : Entry) (s : Terms) :
    (Lwh.family.u a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.u (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

private theorem v_degree (a : Entry) (s : Terms) :
    (Lwh.family.v a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.v (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

private theorem w_degree (a : Entry) (s : Terms) :
    (Lwh.family.w a s).length ≤ 3 := by
  rcases a with ⟨j,k⟩
  have h : ∀ s : Terms, (Lwh.family.w (j,k) s).length ≤ 3 := by
    fin_cases j <;> fin_cases k <;> decide +kernel
  exact h s

def integralPoint (i : Fin 2) (c : Fin 4) :
    Decomposition Int (Fin 4) (Fin 12) where
  u s a := specialNumerator i (Lwh.family.u a (active c s))
  v s a := specialNumerator i (Lwh.family.v a (active c s))
  w s a := specialNumerator i (Lwh.family.w a (active c s))

theorem integralPoint_u {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (s : Fin 12) (a : Entry) :
    ((integralPoint i c).u s a : K) =
      (markScale i : K) * (restrictedPoint (K:=K) i c).u s a :=
  specialNumerator_binding i _ (u_degree a (active c s))

theorem integralPoint_v {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (s : Fin 12) (a : Entry) :
    ((integralPoint i c).v s a : K) =
      (markScale i : K) * (restrictedPoint (K:=K) i c).v s a :=
  specialNumerator_binding i _ (v_degree a (active c s))

theorem integralPoint_w {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (s : Fin 12) (a : Entry) :
    ((integralPoint i c).w s a : K) =
      (markScale i : K) * (restrictedPoint (K:=K) i c).w s a :=
  specialNumerator_binding i _ (w_degree a (active c s))

/-- Numbered rows are variables; numbered columns are tensor equations. -/
def intJac (i : Fin 2) (c : Fin 4) : Matrix (Fin 576) (Fin 4096) Int :=
  fun x e =>
    let v := (variableNumber 12).symm x
    let abc := equationNumber.symm e
    (integralPoint i c).jacobianColumn v abc.1 abc.2.1 abc.2.2

theorem intJac_entry_cast {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (x : Fin 576) (e : Fin 4096) :
    (intJac i c x e : K) =
      (markScale i : K)^2 *
        (restrictedJacobian (restrictedPoint (K:=K) i c))
          (equationNumber.symm e) ((variableNumber 12).symm x) := by
  let p := integralPoint i c
  let q := restrictedPoint (K:=K) i c
  let abc := equationNumber.symm e
  let v := (variableNumber 12).symm x
  change (p.jacobianColumn v abc.1 abc.2.1 abc.2.2 : K) =
    (markScale i : K)^2 * q.jacobianColumn v abc.1 abc.2.1 abc.2.2
  rcases v with ⟨s,m,a⟩
  rcases abc with ⟨b,d,g⟩
  cases m with
  | u => by_cases h : a = b <;>
      simp [Decomposition.jacobianColumn_eq,h,p,q,integralPoint_v,integralPoint_w] <;> ring
  | v => by_cases h : a = d <;>
      simp [Decomposition.jacobianColumn_eq,h,p,q,integralPoint_u,integralPoint_w] <;> ring
  | w => by_cases h : a = g <;>
      simp [Decomposition.jacobianColumn_eq,h,p,q,integralPoint_u,integralPoint_v] <;> ring

/-- The selected square minor is built from the original Jacobian, not
from the generator's precomputed matrix. -/
def minorOriginal (i : Fin 2) (c : Fin 4)
    (vars : Fin 551 → Fin 576) (eqs : Fin 551 → Fin 4096)
    (j : Fin 551) : SparseRow.Row :=
  SparseRow.ofIndexed fun k : Fin 551 => (k.val, intJac i c (vars j) (eqs k))

theorem minorOriginal_entry (i : Fin 2) (c : Fin 4)
    (vars : Fin 551 → Fin 576) (eqs : Fin 551 → Fin 4096) (j k : Fin 551) :
    SparseRow.decode (K:=ZMod 3) Fin.val (minorOriginal i c vars eqs j) k =
      (intJac i c (vars j) (eqs k) : ZMod 3) := by
  rw [SparseRow.decode, minorOriginal, SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

open Brent.PackedRank Brent.Paper2.RankWitness

/-- Compressed witness representation, with bounded lookup. No supplied
array is accepted until all replay and triangular-pivot checks hold. -/
structure MinorWitness where
  -- The generator provides bounded, index-addressed chunks rather than
  -- one array rebuilt at every kernel lookup.
  vars : Fin 551 → Fin 576
  eqs : Fin 551 → Fin 4096
  rows : Fin 551 → Row
  ops : Fin 551 → Nat × Nat
  selected : Fin 551 → Fin 551
  coverage : Fin 551 → Option (Fin 551)

def MinorWitness.var (w : MinorWitness) (j : Fin 551) := w.vars j
def MinorWitness.eqn (w : MinorWitness) (j : Fin 551) := w.eqs j

def MinorWitness.trace (w : MinorWitness) : Trace 551 551 551 where
  reduced := w.rows
  operations j := let p := w.ops j; decodeOps p.1 p.2
  select := w.selected
  pivot j := ⟨550-j.val,by omega⟩
  cover := w.coverage

def MinorWitness.original (w : MinorWitness) (i : Fin 2) (c : Fin 4) :=
  minorOriginal i c w.var w.eqn

theorem witness_order (w : MinorWitness) :
    ∀ j k : Fin 551, j < k → w.trace.pivot k < w.trace.pivot j := by
  intro j k h
  change j.val < k.val at h
  change 550-k.val < 550-j.val
  omega

theorem witness_rank (i : Fin 2) (c : Fin 4) (w : MinorWitness)
    (hs : ∀ j, checkStep 3 (w.original i c) w.trace j = true)
    (hp : ∀ j, checkPivot 3 w.trace j = true)
    (hc : ∀ j, checkCover w.trace j = true) :
    ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3))).rank = 551 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h := rank_of_checks (p:=3) (by decide) (Equiv.refl (Fin 551))
    (w.original i c) w.trace hs hp hc (witness_order w)
  have he : (fun j : Fin 551 => SparseRow.decode (K:=ZMod 3)
      (fun k : Fin 551 => ((Equiv.refl (Fin 551)) k).val) (w.original i c j)) =
      ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3))).row := by
    funext j k
    exact minorOriginal_entry i c w.var w.eqn j k
  rw [← he]
  exact h

/-- Characteristic-zero transfer uses a nonvanishing integer minor,
then removes the nonzero common factor normalization. -/
theorem actual_rank_ge_of_witness {K : Type*} [Field K] [CharZero K]
    (i : Fin 2) (c : Fin 4) (w : MinorWitness)
    (h : ((intJac i c).submatrix w.var w.eqn |>.map (Int.castRingHom (ZMod 3))).rank = 551) :
    551 ≤ (restrictedJacobian (restrictedPoint (K:=K) i c)).rank := by
  let M := (intJac i c).submatrix w.var w.eqn
  obtain ⟨f,g,hfg⟩ := Census.Minors.exists_minor_ne_zero
    (M.map (Int.castRingHom (ZMod 3))) (n:=551) (by simpa [M] using h.ge)
  have hZ : (M.submatrix f g).det ≠ 0 :=
    Residual.ModularMinor.det_int_ne_zero_of_modular _ hfg
  have hK : ((M.submatrix f g).map (Int.castRingHom K)).det ≠ 0 := by
    rw [← (Int.castRingHom K).map_det]
    exact_mod_cast hZ
  let J := restrictedJacobian (restrictedPoint (K:=K) i c)
  let a : Fin 551 → RestrictedVariable := fun j => (variableNumber 12).symm (w.var (f j))
  let b : Fin 551 → EquationIndex (Fin 4) := fun j => equationNumber.symm (w.eqn (g j))
  have he : (M.submatrix f g).map (Int.castRingHom K) =
      (markScale i : K)^2 • J.transpose.submatrix a b := by
    ext j k
    exact intJac_entry_cast i c (w.var (f j)) (w.eqn (g k))
  by_contra hn
  have hlt : J.transpose.rank < 551 := by
    rw [Matrix.rank_transpose]
    omega
  have hz := Census.Minors.det_submatrix_eq_zero J.transpose a b hlt
  rw [he, Matrix.det_smul, hz, mul_zero] at hK
  exact hK rfl

end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.specialNumerator_binding
#print axioms Brent.Paper2.RestrictedDimensions.intJac_entry_cast
#print axioms Brent.Paper2.RestrictedDimensions.witness_rank
#print axioms Brent.Paper2.RestrictedDimensions.actual_rank_ge_of_witness
