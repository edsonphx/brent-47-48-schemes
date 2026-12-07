import Brent.Paper2.JetCertificate.HomogeneousResidual

/-! Exact signed radix contractions. This is not modular arithmetic.
The radix bound is essential: unrestricted signed packing is not
injective. The proof decodes zero by induction, without an oracle for
integer digit extraction or a trusted external multiplication routine. -/
namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators

def signedPack (B : Int) : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + B * signedPack B n (fun i => f i.succ)

theorem signedPack_zero_fun (B : Int) (n : Nat) :
    signedPack B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signedPack,ih]

theorem signedPack_add (B : Int) (n : Nat) (f g : Fin n → Int) :
    signedPack B n (fun i => f i + g i) =
      signedPack B n f + signedPack B n g := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    simp only [signedPack,ih]
    ring

theorem signedPack_scale (B a : Int) (n : Nat) (f : Fin n → Int) :
    signedPack B n (fun i => a * f i) = a * signedPack B n f := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    simp only [signedPack,ih]
    ring

theorem signedPack_sum {I : Type*} (S : Finset I) (B : Int) (n : Nat)
    (f : I → Fin n → Int) :
    signedPack B n (fun i => ∑ j ∈ S, f j i) =
      ∑ j ∈ S, signedPack B n (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signedPack_zero_fun]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha,signedPack_add,ih]

/-- Signed digits of magnitude below the positive radix have no
nontrivial zero packed expansion. -/
theorem signedPack_zero (B : Int) (hB : 0 < B) (n : Nat) (f : Fin n → Int)
    (hf : ∀ i, |f i| < B) (hz : signedPack B n f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let t := signedPack B n (fun i => f i.succ)
    have h0 : f 0 + B*t = 0 := hz
    have ht : t = 0 := by
      by_contra hn
      have hp : 0 < |t| := abs_pos.mpr hn
      have h1 : 1 ≤ |t| := by omega
      have hmul : B ≤ B*|t| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hB.le
      have heq : f 0 = -(B*t) := by linarith
      have habs : |f 0| = B*|t| := by rw [heq,abs_neg,abs_mul,abs_of_pos hB]
      have hb := hf 0
      rw [habs] at hb
      exact (not_lt_of_ge hmul) hb
    have hfirst : f 0 = 0 := by simpa [ht] using h0
    intro i
    refine Fin.cases hfirst (fun j => ?_) i
    exact ih (fun j => f j.succ) (fun j => hf j.succ) ht j

/-- The absolute bound on a signed packed block, needed to decode
successive tensor axes without mixing coefficients. -/
theorem signedPack_abs_lt_pow (B : Int) (hB : 0 < B) (n : Nat)
    (f : Fin n → Int) (hf : ∀ i, |f i| < B) :
    |signedPack B n f| < B^n := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 : |f 0| ≤ B-1 := by have h := hf 0; omega
    have h1 : |signedPack B n (fun i => f i.succ)| ≤ B^n-1 := by omega
    rw [signedPack,pow_succ]
    calc
      |f 0 + B * signedPack B n (fun i => f i.succ)| ≤
          |f 0| + |B * signedPack B n (fun i => f i.succ)| := abs_add_le _ _
      _ ≤ (B-1) + B*(B^n-1) := by
        rw [abs_mul,abs_of_pos hB]
        exact add_le_add h0 (mul_le_mul_of_nonneg_left h1 hB.le)
      _ < B^n * B := by ring_nf; omega

abbrev Axis := Fin 16

def axisEntry : Axis ≃ MatEntry := (finProdFinEquiv : MatEntry ≃ Fin (4*4)).symm

/-- U, V, W axes are disjoint: powers have strides 256, 16 and 1.
No enormous dense 4096 by 2304 matrix is introduced. -/
def packCube (B : Int) (f : Axis → Axis → Axis → Int) : Int :=
  signedPack (B^256) 16 (fun a =>
    signedPack (B^16) 16 (fun b =>
      signedPack B 16 (f a b)))

theorem packCube_sum {I : Type*} (S : Finset I) (B : Int)
    (f : I → Axis → Axis → Axis → Int) :
    packCube B (fun a b c => ∑ j ∈ S, f j a b c) =
      ∑ j ∈ S, packCube B (f j) := by
  simp only [packCube,signedPack_sum]

theorem packCube_product (B : Int) (u v w : Axis → Int) :
    packCube B (fun a b c => u a * v b * w c) =
      signedPack (B^256) 16 u * signedPack (B^16) 16 v * signedPack B 16 w := by
  unfold packCube
  have hinner (a b : Axis) :
      signedPack B 16 (fun c => u a * v b * w c) =
        (u a * v b) * signedPack B 16 w :=
    signedPack_scale B (u a * v b) 16 w
  simp only [hinner]
  have hmiddle (a : Axis) :
      signedPack (B^16) 16 (fun b => (u a * v b) * signedPack B 16 w) =
        (u a * signedPack B 16 w) * signedPack (B^16) 16 v := by
    calc
      _ = signedPack (B^16) 16
          (fun b => (u a * signedPack B 16 w) * v b) := by
        apply congrArg (signedPack (B^16) 16)
        funext b
        ring
      _ = _ := signedPack_scale (B^16) (u a * signedPack B 16 w) 16 v
  simp only [hmiddle]
  calc
    _ = signedPack (B^256) 16
        (fun a => (signedPack (B^16) 16 v * signedPack B 16 w) * u a) := by
      apply congrArg (signedPack (B^256) 16)
      funext a
      ring
    _ = (signedPack (B^16) 16 v * signedPack B 16 w) *
        signedPack (B^256) 16 u :=
      signedPack_scale (B^256)
        (signedPack (B^16) 16 v * signedPack B 16 w) 16 u
    _ = _ := by ring

theorem packCube_zero (B : Int) (hB : 0 < B)
    (f : Axis → Axis → Axis → Int)
    (hf : ∀ a b c, |f a b c| < B) (hz : packCube B f = 0) :
    ∀ a b c, f a b c = 0 := by
  have hB16 : 0 < B^16 := pow_pos hB _
  have hB256 : 0 < B^256 := pow_pos hB _
  have hinner (a b : Axis) : |signedPack B 16 (f a b)| < B^16 :=
    signedPack_abs_lt_pow B hB 16 (f a b) (hf a b)
  have hmid (a : Axis) :
      |signedPack (B^16) 16 (fun b => signedPack B 16 (f a b))| < B^256 := by
    have h := signedPack_abs_lt_pow (B^16) hB16 16
      (fun b => signedPack B 16 (f a b)) (hinner a)
    rwa [← pow_mul] at h
  have ha := signedPack_zero (B^256) hB256 16
    (fun a => signedPack (B^16) 16 (fun b => signedPack B 16 (f a b))) hmid hz
  intro a b c
  have hb := signedPack_zero (B^16) hB16 16
    (fun b => signedPack B 16 (f a b)) (hinner a) (ha a)
  exact signedPack_zero B hB 16 (f a b) (hf a b) (hb b) c

def valueBound : Int := 2^48
def radix : Int := 2^160

def NodeBound (v : Degree → V → Int) : Prop :=
  ∀ d x, |v d x| ≤ valueBound

theorem nodeTerm_bound (v : Degree → V → Int) (hv : NodeBound v)
    (p : Powers) (s : Term48) (e : E) :
    |nodeTerm v p s e| ≤ valueBound^3 := by
  rw [nodeTerm,abs_mul,abs_mul,pow_succ,pow_two]
  exact mul_le_mul
    (mul_le_mul (hv _ _) (hv _ _) (abs_nonneg _) (by norm_num [valueBound]))
    (hv _ _) (abs_nonneg _) (by positivity)

theorem tensorValue_bound (v : Degree → V → Int) (hv : NodeBound v)
    (d : Nat) (e : E) : |tensorValue v d e| < radix := by
  unfold tensorValue
  calc
    |∑ s : Term48, ∑ p : Powers, if weight p = d then nodeTerm v p s e else 0| ≤
      ∑ s : Term48, |∑ p : Powers, if weight p = d then nodeTerm v p s e else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Term48, ∑ _p : Powers, valueBound^3 := by
      apply Finset.sum_le_sum
      intro s _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro p _
      split_ifs
      · exact nodeTerm_bound v hv p s e
      · norm_num [valueBound]
    _ < radix := by
      norm_num [Term48,Powers,Degree,Fintype.card_prod,valueBound,radix]

def packFactor (v : Degree → V → Int) (d : Degree) (s : Term48) (m : Mode) : Int :=
  signedPack (match m with
    | .u => radix^256
    | .v => radix^16
    | .w => radix) 16 (fun a => v d (s,m,axisEntry a))

/-- The original dense packed contraction is kept as its specification. -/
def packedTensorDense (v : Degree → V → Int) (d : Nat) : Int :=
  ∑ s : Term48, ∑ p : Powers, if weight p = d then
    packFactor v p.1 s .u * packFactor v p.2.1 s .v * packFactor v p.2.2 s .w
    else 0

/-- Enumerate the requested homogeneous component once, not all 343
triples separately for each summand. -/
def degreeTriples (d : Nat) : Finset Powers :=
  Finset.univ.filter (fun p => weight p = d)

/-- A reusable table of exact signed packed factors. Construct a node-local
table before checking all homogeneous degrees. Each factor contains only
16 original coordinates. -/
abbrev PackedFactors := Degree → Term48 → Mode → Int

def packFactors (v : Degree → V → Int) : PackedFactors := packFactor v

def PackedFactors.Valid (t : PackedFactors) (v : Degree → V → Int) : Prop :=
  ∀ d s m, t d s m = packFactor v d s m

theorem packFactors_valid (v : Degree → V → Int) : (packFactors v).Valid v :=
  fun _ _ _ => rfl

/-- Materialize each packed factor once, independently of the number
of degree triples that use it. The nested arrays have dimensions 7 × 48;
each cell contains the three mode-specific packs. -/
def packedFactorRows (v : Degree → V → Int) : Array (Array (Int × Int × Int)) :=
  Array.ofFn (fun d : Degree =>
    Array.ofFn (fun s : Term48 =>
      (packFactor v d s .u, packFactor v d s .v, packFactor v d s .w)))

def packedFactorAt (a : Array (Array (Int × Int × Int))) : PackedFactors :=
  fun d s m =>
    let t := (a.getD d.val #[]).getD s.val (0,0,0)
    match m with
    | .u => t.1
    | .v => t.2.1
    | .w => t.2.2

theorem packedFactorAt_valid (v : Degree → V → Int) :
    (packedFactorAt (packedFactorRows v)).Valid v := by
  intro d s m
  cases m <;> simp only [packedFactorAt, packedFactorRows,
    Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos d.isLt, dif_pos s.isLt, Option.getD_some]

/-- The two smaller radix axes are convolved before multiplying by
the much wider U-axis. This is just distributivity in the integers:
no digits are dropped, and the same dense specification is retained.
For total degrees 1--6, each summand needs at most 27 wide-axis
multiplications instead of 83 (zero convolutions are skipped). -/
def degreePairs (d : Nat) (i : Degree) : Finset (Degree × Degree) :=
  Finset.univ.filter (fun b => weight (i,b) = d)

def packedPairSum (t : PackedFactors) (d : Nat) (s : Term48)
    (i : Degree) : Int :=
  ∑ b ∈ degreePairs d i, t b.1 s .v * t b.2 s .w

/-- Materialize the seven degree-pair lists outside the summand loop.
This keeps the grouped version from rebuilding each 49-pair filter
for every one of the 48 summands. -/
def packedTensorWithFactors (t : PackedFactors) (d : Nat) : Int :=
  let pairs := Array.ofFn (degreePairs d)
  ∑ s : Term48, ∑ i : Degree,
    let vw := ∑ b ∈ pairs.getD i.val ∅, t b.1 s .v * t b.2 s .w
    if vw = 0 then 0 else t i s .u * vw

/-- Representation-independent contraction identity. Downstream narrow
radix implementations should use this theorem, rather than unfolding
the optimized implementation. -/
theorem packedTensorWithFactors_eq_sum (t : PackedFactors) (d : Nat) :
    packedTensorWithFactors t d =
      ∑ s : Term48, ∑ p : Powers, if weight p = d then
        t p.1 s .u * t p.2.1 s .v * t p.2.2 s .w else 0 := by
  unfold packedTensorWithFactors
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dif_pos i.isLt,Option.getD_some]
  let vw := packedPairSum t d s i
  change (if vw = 0 then 0 else t i s .u * vw) =
    ∑ b : Degree × Degree, if weight (i,b) = d then
      t i s .u * t b.1 s .v * t b.2 s .w else 0
  have he : (if vw = 0 then 0 else t i s .u * vw) = t i s .u * vw := by
    by_cases h : vw = 0 <;> simp [h]
  rw [he]
  dsimp only [vw,packedPairSum,degreePairs]
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : weight (i,b) = d
  · simp only [h,if_true,mul_assoc]
  · simp only [h,if_false,mul_zero]

theorem packedTensorWithFactors_eq_dense (v : Degree → V → Int)
    (t : PackedFactors) (ht : t.Valid v) (d : Nat) :
    packedTensorWithFactors t d = packedTensorDense v d := by
  rw [packedTensorWithFactors_eq_sum]
  simp only [packedTensorDense,ht]

def packedTensor (v : Degree → V → Int) (d : Nat) : Int :=
  packedTensorWithFactors (packFactors v) d

theorem packedTensor_eq_dense (v : Degree → V → Int) (d : Nat) :
    packedTensor v d = packedTensorDense v d :=
  packedTensorWithFactors_eq_dense v (packFactors v) (packFactors_valid v) d

theorem packedTensorWithFactors_eq (v : Degree → V → Int)
    (t : PackedFactors) (ht : t.Valid v) (d : Nat) :
    packedTensorWithFactors t d = packedTensor v d :=
  (packedTensorWithFactors_eq_dense v t ht d).trans (packedTensor_eq_dense v d).symm

/-- Evaluate a node once, pack its evaluated factors once, and expose
all seven homogeneous contractions from the same exact tables. A consumer
should materialize this result per bounded node batch. -/
def nodePackedTensors (c : JetRows) (w : NodePlan) : Array Int :=
  let values := nodeFactorRows c w
  let packs := packedFactorRows (nodeFactorAt values)
  Array.ofFn (fun d : Degree => packedTensorWithFactors (packedFactorAt packs) d.val)

theorem nodePackedTensors_getD (c : JetRows) (z : Transverse → Int)
    (w : NodePlan) (hw : w.Valid z) (d : Degree) :
    (nodePackedTensors c w).getD d.val 0 = packedTensor (factorValue c z) d.val := by
  simp only [nodePackedTensors, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos d.isLt, Option.getD_some]
  rw [nodeFactorAt_eq c z w hw]
  exact packedTensorWithFactors_eq _ _ (packedFactorAt_valid _) _

theorem packedTensor_eq (v : Degree → V → Int) (d : Nat) :
    packCube radix (fun a b c =>
      tensorValue v d (axisEntry a,axisEntry b,axisEntry c)) =
      packedTensor v d := by
  rw [packedTensor_eq_dense]
  simp only [tensorValue,packCube_sum,packedTensorDense]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : weight p = d
  · simp only [h,if_true,nodeTerm,packCube_product,packFactor]
  · simp [h,packCube,signedPack_zero_fun]

/-- One exact packed equality covers all original 4096 tensor entries.
The statement retains the required digit bound as an explicit premise. -/
theorem tensorValue_zero_of_packed (v : Degree → V → Int) (d : Nat)
    (hv : NodeBound v) (hz : packedTensor v d = 0) (e : E) :
    tensorValue v d e = 0 := by
  have hp := packCube_zero radix (by norm_num [radix])
    (fun a b c => tensorValue v d (axisEntry a,axisEntry b,axisEntry c))
    (fun a b c => tensorValue_bound v hv d _) ((packedTensor_eq v d).trans hz)
  obtain ⟨a,b,c⟩ := e
  simpa only [Equiv.apply_symm_apply] using
    hp (axisEntry.symm a) (axisEntry.symm b) (axisEntry.symm c)

/-- End-to-end exact contraction soundness, independent of any archive
generator, reconstruction prime, or all-order completion theorem. -/
theorem residual_zero_of_packed_nodes (c : JetRows) (d : Nat) (hd : d ≤ 6)
    (hb : ∀ j : NodeIndex, NodeBound (factorValue c (integerNode j)))
    (hz : ∀ j : NodeIndex, packedTensor (factorValue c (integerNode j)) d = 0) :
    ∀ e : E, residual c d e = 0 := by
  intro e
  apply residual_zero_of_nodes c d hd e
  intro j
  exact tensorValue_zero_of_packed _ _ (hb j) (hz j) e

/-- Direct entry point for the independent higher-order archive checker.
Both the digit bound and packed equalities are checked against the
same node-local caches. Plan validity prevents omission or alteration of
any coefficient. The original exact residual is the conclusion. -/
theorem residual_zero_of_cached_nodes (c : JetRows) (d : Degree)
    (w : NodeIndex → NodePlan)
    (hw : ∀ j, (w j).Valid (integerNode j))
    (hb : ∀ j, NodeBound (nodeFactorAt (nodeFactorRows c (w j))))
    (hz : ∀ j, (nodePackedTensors c (w j)).getD d.val 0 = 0) :
    ∀ e : E, residual c d.val e = 0 := by
  apply residual_zero_of_packed_nodes c d.val (Nat.le_of_lt_succ d.isLt)
  · intro j
    rw [← nodeFactorAt_eq c (integerNode j) (w j) (hw j)]
    exact hb j
  · intro j
    rw [← nodePackedTensors_getD c (integerNode j) (w j) (hw j) d]
    exact hz j

/-- The positive-degree checks establish the actual seventh-power
congruence. Degree zero is the original constant tensor, not a zero
residual, so the certificate consumer must never require its packed
contraction to vanish. -/
theorem totalTensor_mod_seventh_of_cached_nodes (c : JetRows)
    (w : NodeIndex → NodePlan)
    (hw : ∀ j, (w j).Valid (integerNode j))
    (hb : ∀ j, NodeBound (nodeFactorAt (nodeFactorRows c (w j))))
    (hz : ∀ (d : Degree), 0 < d.val → ∀ j : NodeIndex,
      (nodePackedTensors c (w j)).getD d.val 0 = 0)
    (e : E) :
    totalTensor c e - residual c 0 e ∈ MvPolynomial.idealOfVars Transverse Int ^ 7 := by
  apply totalTensor_mod_seventh c e
  intro d hd h6
  let k : Degree := ⟨d, Nat.lt_succ_of_le h6⟩
  have hk : 0 < k.val := hd
  exact residual_zero_of_cached_nodes c k w hw hb (hz k hk) e

end Brent.Paper2.JetCertificate

#print axioms Brent.Paper2.JetCertificate.totalTensor_mod_seventh_of_cached_nodes
#print axioms Brent.Paper2.JetCertificate.residual_zero_of_cached_nodes
#print axioms Brent.Paper2.JetCertificate.packedTensorWithFactors_eq_dense
#print axioms Brent.Paper2.JetCertificate.signedPack_zero
#print axioms Brent.Paper2.JetCertificate.packCube_zero
#print axioms Brent.Paper2.JetCertificate.residual_zero_of_packed_nodes
