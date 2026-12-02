import Brent.Paper2.Nonlinear.Agent146FourEntryClosure
import Mathlib.Algebra.Polynomial.Roots

/-! Agent 117. Independent characteristic-zero four-entry replay.
The original C195 actual-anchor source was reconstructed using the frozen
graph_input.txt and the physical receiving map, without evaluating at its
selected cubic root. At the six-base rational anchor, with u=1 and the
actual rational a, each of the four degree-five numerators has a degree-two
quotient and zero remainder. The proof below uses seven exact rational
evaluations with a proved degree bound (at most six), so it is an identity
in the entire last-coordinate polynomial ring, not a root sample.
This is an anchor certificate only; it does not assert generic vanishing.
-/
namespace Brent.Paper2.Nonlinear.Agent153FourScalarReplay
open scoped BigOperators
open Residual Receiving Polynomial
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (block4 pencil actualInput)
open ActualReceiverAffine (N cubic)
open Agent130MarkedRows (compactEntry compactNumerator oddUpper leftBlock)
noncomputable section

section Degree
variable {F : Type*} [Field F]
local notation "P" => Polynomial F

private theorem addB {p q : P} {d : Nat}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p+q).natDegree ≤ d :=
  (natDegree_add_le p q).trans (max_le hp hq)

private theorem subB {p q : P} {d : Nat}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p-q).natDegree ≤ d :=
  (natDegree_sub_le p q).trans (max_le hp hq)

private theorem mulB {p q : P} {d e : Nat}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ e) :
    (p*q).natDegree ≤ d+e :=
  natDegree_mul_le.trans (add_le_add hp hq)

private theorem sumB {I : Type*} (s : Finset I) (f : I → P) (d : Nat)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addB (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def Bounded {m n : Nat} (A : Matrix (Fin m) (Fin n) P) (d : Nat) : Prop :=
  ∀ i j, (A i j).natDegree ≤ d

theorem mul_bound {m n k d e : Nat}
    {A : Matrix (Fin m) (Fin n) P} {B : Matrix (Fin n) (Fin k) P}
    (ha : Bounded A d) (hb : Bounded B e) : Bounded (A*B) (d+e) := by
  intro i j
  rw [Matrix.mul_apply]
  exact sumB Finset.univ _ _ (fun t _ => mulB (ha i t) (hb t j))

theorem sub_bound {m n d : Nat}
    {A B : Matrix (Fin m) (Fin n) P}
    (ha : Bounded A d) (hb : Bounded B d) : Bounded (A-B) d :=
  fun i j => subB (ha i j) (hb i j)

theorem pencil_bound (A B : Matrix (Fin 8) (Fin 8) F) :
    Bounded (pencil A B) 1 := by
  intro i j
  change (C (A i j)+C (B i j)*X).natDegree ≤ 1
  apply addB
  · simp
  · simpa using (mulB (p:=C (B i j)) (q:=X) (d:=0) (e:=1) (by simp) (by simp))

theorem const_bound (A : Matrix (Fin 4) (Fin 4) F) :
    Bounded (A.map (C : F →+* P)) 0 := by
  intro i j
  simp [Matrix.map_apply]

def off (A : Matrix (Fin 8) (Fin 8) P) (g h : Fin 2) :
    Matrix (Fin 4) (Fin 4) P :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

theorem off_bound {A : Matrix (Fin 8) (Fin 8) P} {d : Nat}
    (ha : Bounded A d) (g h : Fin 2) : Bounded (off A g h) d :=
  fun i j => ha _ _

theorem block_bound {A : Matrix (Fin 8) (Fin 8) P} {d : Nat}
    (ha : Bounded A d) (g : Fin 2) : Bounded (block4 A g) d :=
  fun i j => ha _ _

private theorem triple_bound {p q r : P}
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1)
    (hr : r.natDegree ≤ 1) : (p*q*r).natDegree ≤ 3 :=
  mulB (mulB hp hq) hr

private theorem det3_bound (A : Matrix (Fin 3) (Fin 3) P)
    (ha : Bounded A 1) : (SmallDet.det3 A).natDegree ≤ 3 := by
  unfold SmallDet.det3
  repeat' first | apply addB | apply subB | exact triple_bound (ha _ _) (ha _ _) (ha _ _)

theorem adj_bound (A : Matrix (Fin 4) (Fin 4) P)
    (ha : Bounded A 1) : Bounded A.adjugate 3 := by
  intro i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← SmallDet.det3_eq]
  have hs : ((-1 : P)^(j.val+i.val)).natDegree ≤ 0 := by
    apply le_trans natDegree_pow_le
    simp
  have hd := det3_bound (A.submatrix j.succAbove i.succAbove)
    (fun a b => ha _ _)
  simpa using mulB hs hd

theorem det_bound (A : Matrix (Fin 4) (Fin 4) P)
    (ha : Bounded A 1) : A.det.natDegree ≤ 4 := by
  rw [← SmallDet.det4_eq]
  unfold SmallDet.det4
  apply sumB
  intro j _
  have hs : ((-1 : P)^j.val).natDegree ≤ 0 := by
    apply le_trans natDegree_pow_le
    simp
  have hd := det3_bound (A.submatrix Fin.succ j.succAbove)
    (fun a b => ha _ _)
  simpa using mulB (mulB hs (ha 0 j)) hd

def fourNumerator (L : Matrix (Fin 4) (Fin 4) P)
    (A B C : Matrix (Fin 8) (Fin 8) P) :
    Matrix (Fin 4) (Fin 4) P :=
  L*(off B 0 1*(block4 A 1).adjugate*off C 1 0-
     off C 0 1*(block4 A 1).adjugate*off B 1 0)

theorem numerator_bound {L : Matrix (Fin 4) (Fin 4) P}
    {A B C : Matrix (Fin 8) (Fin 8) P}
    (hl : Bounded L 0) (ha : Bounded A 1)
    (hb : Bounded B 1) (hc : Bounded C 1) :
    Bounded (fourNumerator L A B C) 5 := by
  unfold fourNumerator
  exact mul_bound hl (sub_bound
    (mul_bound (mul_bound (off_bound hb 0 1)
      (adj_bound _ (block_bound ha 1))) (off_bound hc 1 0))
    (mul_bound (mul_bound (off_bound hc 0 1)
      (adj_bound _ (block_bound ha 1))) (off_bound hb 1 0)))

end Degree

/-- Actual formal numerator has degree at most five. This statement
is over K, not the rational anchor, and uses the actual affine pencils. -/
theorem actual_entry_degree (j : Fin 4) :
    (compactEntry j).natDegree ≤ 5 := by
  have hn (i : Fin 4) : Bounded (N i) 1 := by
    unfold N ReceiverAffine.P
    exact pencil_bound _ _
  change (fourNumerator (leftBlock.adjugate.map (C : K →+* Polynomial K))
    (N 1) (N 2) (N 3) 0 j).natDegree ≤ 5
  exact numerator_bound (const_bound _) (hn 1) (hn 2) (hn 3) 0 j

/-- Actual formal receiving polynomial is at most quartic before
leading-coefficient cancellation. -/
theorem actual_cubic_degree_bound : cubic.natDegree ≤ 4 := by
  rw [Agent146FourEntryClosure.cubic_is_reference_det_difference]
  have hn : Bounded (N 1) 1 := by
    unfold N ReceiverAffine.P
    exact pencil_bound _ _
  exact subB (det_bound _ (block_bound hn 0))
    (det_bound _ (block_bound hn 1))

section Anchor
abbrev QP := Polynomial Rat
abbrev RM := Matrix (Fin 8) (Fin 8) Rat

def AP (i : Fin 4) : Matrix (Fin 8) (Fin 8) QP :=
  ReceiverAffine.P anchorBase anchorInput.u anchorInput.a i

def AV (i : Fin 4) (x : Rat) : RM :=
  ReceiverAffine.A anchorBase anchorInput.u anchorInput.a i+
    x • ReceiverAffine.C anchorBase anchorInput.u anchorInput.a i

def AL : Matrix (Fin 4) (Fin 4) Rat :=
  block (ReceiverAffine.evenS anchorBase anchorInput.u anchorInput.a) 0

def acubic : QP := (block4 (AP 1) 0).det-(block4 (AP 1) 1).det

def aentry (j : Fin 4) : QP :=
  fourNumerator (AL.adjugate.map (C : Rat →+* QP))
    (AP 1) (AP 2) (AP 3) 0 j

def rblock (A : RM) (g h : Fin 2) : Matrix (Fin 4) (Fin 4) Rat :=
  fun i j => A (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*h.val+j.val))

def cv (x : Rat) : Rat :=
  (rblock (AV 1 x) 0 0).det-(rblock (AV 1 x) 1 1).det

def nv (j : Fin 4) (x : Rat) : Rat :=
  (AL.adjugate*
    (rblock (AV 2 x) 0 1*(rblock (AV 1 x) 1 1).adjugate*rblock (AV 3 x) 1 0-
     rblock (AV 3 x) 0 1*(rblock (AV 1 x) 1 1).adjugate*rblock (AV 2 x) 1 0)) 0 j

theorem AP_eval (i : Fin 4) (x : Rat) :
    (AP i).map (evalRingHom x) = AV i x :=
  ReceiverAffine.eval_P _ _ _ _ _

theorem block_eval (A : Matrix (Fin 8) (Fin 8) QP) (g : Fin 2) (x : Rat) :
    (block4 A g).map (evalRingHom x) = rblock (A.map (evalRingHom x)) g g := rfl

theorem off_eval (A : Matrix (Fin 8) (Fin 8) QP) (g h : Fin 2) (x : Rat) :
    (off A g h).map (evalRingHom x) = rblock (A.map (evalRingHom x)) g h := rfl

theorem acubic_eval (x : Rat) : acubic.eval x = cv x := by
  change evalRingHom x acubic = _
  unfold acubic cv
  rw [map_sub, RingHom.map_det, RingHom.map_det]
  simp only [RingHom.mapMatrix_apply, block_eval, AP_eval]

theorem aentry_eval (j : Fin 4) (x : Rat) : (aentry j).eval x = nv j x := by
  have h : (AL.adjugate.map (C : Rat →+* QP)).map (evalRingHom x) = AL.adjugate := by
    ext i k
    simp [Matrix.map_apply]
  have hadj (A : Matrix (Fin 4) (Fin 4) QP) :
      A.adjugate.map (evalRingHom x) = (A.map (evalRingHom x)).adjugate :=
    (evalRingHom x).map_adjugate A
  change ((fourNumerator (AL.adjugate.map (C : Rat →+* QP))
    (AP 1) (AP 2) (AP 3)).map (evalRingHom x)) 0 j = _
  simp only [fourNumerator, Matrix.map_mul, Matrix.map_sub, hadj,
    h, block_eval, off_eval, AP_eval, nv]

/-- Exact Newton interpolation of the quotient from x=0,1,2.
The other four rational nodes are independently checked. -/
def ratio (j : Fin 4) (x : Rat) := nv j x / cv x
def q0 (j : Fin 4) := ratio j 0
def q2 (j : Fin 4) := (ratio j 2-2*ratio j 1+ratio j 0)/2
def q1 (j : Fin 4) := ratio j 1-q0 j-q2 j
def aq (j : Fin 4) : QP := C (q0 j)+C (q1 j)*X+C (q2 j)*X^2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem quotient_nodes :
    ∀ (j : Fin 4) (k : Fin 7),
      nv j (k.val : Rat) = cv (k.val : Rat)*
        (q0 j+q1 j*(k.val : Rat)+q2 j*(k.val : Rat)^2) := by
  decide

theorem aq_bound (j : Fin 4) : (aq j).natDegree ≤ 2 := by
  unfold aq
  apply addB
  · apply addB
    · simp
    · have h := mulB (p:=C (q1 j)) (q:=X) (d:=0) (e:=1) (by simp) (by simp)
      exact h.trans (by decide)
  · simpa using (mulB (p:=C (q2 j)) (q:=X^2) (d:=0) (e:=2) (by simp) (by simp))

theorem anchor_polynomial_identity (j : Fin 4) : aentry j = acubic * aq j := by
  have hp (i : Fin 4) : Bounded (AP i) 1 := by
    unfold AP ReceiverAffine.P
    exact pencil_bound _ _
  have ha : (aentry j).natDegree ≤ 5 :=
    numerator_bound (const_bound _) (hp 1) (hp 2) (hp 3) 0 j
  have hc : acubic.natDegree ≤ 4 :=
    subB (det_bound _ (block_bound (hp 1) 0))
      (det_bound _ (block_bound (hp 1) 1))
  have hq := mulB hc (aq_bound j)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun k : Fin 7 => (k.val : Rat))
  · intro i k h
    apply Fin.ext
    exact_mod_cast h
  · intro k
    rw [aentry_eval, Polynomial.eval_mul, acubic_eval]
    simpa [aq] using quotient_nodes j k
  · simp only [Fintype.card_fin]
    omega

theorem anchor_four_divisibilities (j : Fin 4) : acubic ∣ aentry j :=
  ⟨aq j, anchor_polynomial_identity j⟩

theorem anchor_four_remainders (j : Fin 4) : aentry j % acubic = 0 :=
  EuclideanDomain.mod_eq_zero.mpr (anchor_four_divisibilities j)

end Anchor
end
end Brent.Paper2.Nonlinear.Agent153FourScalarReplay
