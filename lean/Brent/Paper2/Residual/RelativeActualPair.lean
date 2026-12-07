import Brent.Paper2.Residual.RelativeCommuteTransport
import Brent.Paper2.Residual.RelativeSourceSubstitution

/-! Exact support of the actual physical aggregates and of the
first-mode transport. Inverses preserve the even block support
because they commute with the projection onto the first block.
This is an all-orders matrix identity, not an anchor check. -/
namespace Brent.Paper2.Residual.RelativeActualPair
open scoped BigOperators
open Nonlinear RegularAt RelativeSpectralCoordinates
open RelativeSourceSubstitution (K ctx)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeFrameAt (slices slices_regular)
open RelativeCommuteTransport (weights preMix upperMix lowerMix linear
  slices_linear oldReference reference_nonzero generator_commutes)
open RelativeCenteredPair (RegularPair reference generator)
noncomputable section

section Support
variable {F : Type*} [Field F] [DecidableEq F]

/-- Matrices with no entries between the two halves of Fin (2*d). -/
def BlockEven {n : Nat} (d : Nat) (A : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, (i.val<d) ≠ (j.val<d) → A i j=0

def projection {n : Nat} (d : Nat) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal (fun i => if i.val<d then 1 else 0)

theorem block_iff_commute {n d : Nat} (A : Matrix (Fin n) (Fin n) F) :
    BlockEven d A ↔ Commute (projection d) A := by
  constructor
  · intro h
    show projection d*A=A*projection d
    ext i j
    simp only [projection,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hi : i.val<d <;> by_cases hj : j.val<d
    · simp [hi,hj]
    · have hz := h i j (by simp [hi,hj])
      simp [hi,hj,hz]
    · have hz := h i j (by simp [hi,hj])
      simp [hi,hj,hz]
    · simp [hi,hj]
  · intro h i j hij
    have he := congrFun (congrFun h.eq i) j
    simp only [projection,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
    by_cases hi : i.val<d <;> by_cases hj : j.val<d
    · exact (hij (by simp [hi,hj])).elim
    · simpa [hi,hj] using he
    · simpa [hi,hj,eq_comm] using he
    · exact (hij (by simp [hi,hj])).elim

theorem block_mul {n d : Nat} {A B : Matrix (Fin n) (Fin n) F}
    (ha : BlockEven d A) (hb : BlockEven d B) : BlockEven d (A*B) :=
  (block_iff_commute _).2
    (((block_iff_commute A).1 ha).mul_right ((block_iff_commute B).1 hb))

theorem block_sub {n d : Nat} {A B : Matrix (Fin n) (Fin n) F}
    (ha : BlockEven d A) (hb : BlockEven d B) : BlockEven d (A-B) :=
  (block_iff_commute _).2
    (((block_iff_commute A).1 ha).sub_right ((block_iff_commute B).1 hb))

theorem block_inv_of_left {n d : Nat} {A B : Matrix (Fin n) (Fin n) F}
    (ha : BlockEven d A) (hBA : B*A=1) (hAB : A*B=1) : BlockEven d B := by
  apply (block_iff_commute _).2
  have h := (block_iff_commute A).1 ha
  show projection d*B=B*projection d
  calc
    _ = (B*A)*projection d*B := by rw [hBA,one_mul]
    _ = B*(A*projection d)*B := by noncomm_ring
    _ = B*(projection d*A)*B := by rw [h.eq]
    _ = B*projection d*(A*B) := by noncomm_ring
    _ = _ := by rw [hAB,mul_one]

theorem even_iff_block (A : Matrix (Fin 8) (Fin 8) F) :
    Graded 0 A ↔ BlockEven 4 A := by
  constructor
  · intro h i j hij
    apply h
    have hi := i.isLt
    have hj := j.isLt
    by_cases ha : i.val<4 <;> by_cases hb : j.val<4 <;>
      simp [ha,hb] at hij <;> omega
  · intro h i j hij
    apply h
    have hi := i.isLt
    have hj := j.isLt
    by_cases ha : i.val<4 <;> by_cases hb : j.val<4 <;>
      simp [ha,hb] <;> omega

theorem graded_inv_even (A : Matrix (Fin 8) (Fin 8) F)
    (hA : Graded 0 A) (hd : A.det≠0) : Graded 0 (Receiving.inv A) :=
  (even_iff_block _).2 (block_inv_of_left ((even_iff_block _).1 hA)
    (Receiving.inv_left A hd) (Receiving.inv_right A hd))

theorem grade_add {e : Nat} {A B : Matrix (Fin 8) (Fin 8) F}
    (hA : Graded e A) (hB : Graded e B) : Graded e (A+B) := by
  intro i j h
  simp [Matrix.add_apply,hA i j h,hB i j h]

theorem grade_zero (e : Nat) : Graded e (0 : Matrix (Fin 8) (Fin 8) F) :=
  fun _ _ _ => rfl

theorem physical_graded (b : PhysicalSource.Base F) (k : Fin 4)
    (B : PhysicalSource.Base F → Fin 4 → Matrix (Fin 4) (Fin 4) F) :
    Graded (k.val/2) (PhysicalSource.graded b k B) := by
  intro i j h
  simp [PhysicalSource.graded,h]

theorem donor_grade (b : PhysicalSource.Base F) (k : Fin 4) :
    Graded (k.val/2) (PhysicalSource.D b k) :=
  physical_graded b k PhysicalSource.donor

theorem receiver_grade (b : PhysicalSource.Base F) (k : Fin 4) :
    Graded (k.val/2) (PhysicalSource.R b k) :=
  physical_graded b k PhysicalSource.receiver

theorem shift_grade (b : Receiving.GraphBase F) (h : Fin 4) :
    Graded (h.val/2) (Receiving.shiftInPhysical b (Receiving.gauge b) h) := by
  rw [Receiving.shiftInPhysical,Receiving.cache_eq,Receiving.mix2]
  apply graded_sum
  intro j _
  apply graded_smul
  have hh : (Fin.ofNat 4 (2*(h.val/2)+j.val)).val/2=h.val/2 := by
    have := h.isLt
    have := j.isLt
    simp [Fin.ofNat]
    omega
  rw [← hh]
  exact physical_graded _ _ _

end Support

section Actual
local notation "s" => actualSource
local notation "v" => actualInput
local notation "b" => actualSource.base

theorem donor_det_nonzero : (PhysicalSource.D b.physical 1).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det (PhysicalSource.D b.physical 1)).mp
    (det_unit_of_regular ctx (RelativeMovingRegular.donor_regular 1)
      (InverseReplay.det_nonzero _ Receiving.anchor_units.1))).ne_zero

theorem S_det_nonzero : (Receiving.S s v).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det (Receiving.S s v)).mp
    (det_unit_of_regular ctx (RelativeReceivingRoot.S_regular v.b)
      RelativeAggregateRegular.S_anchor_nonzero)).ne_zero

theorem X_grade : Graded 0 (Receiving.X b) := by
  rw [Receiving.X,Receiving.cache_eq]
  exact graded_mul (donor_grade b.physical 0)
    (graded_inv_even _ (donor_grade b.physical 1) donor_det_nonzero)

theorem Q_grade : Graded 0 (Receiving.Q b) := by
  rw [Receiving.Q,Receiving.cache_eq]
  exact graded_sub (graded_sub (graded_mul X_grade X_grade)
    (graded_smul X_grade _)) (graded_smul graded_one _)

theorem S_grade : Graded 0 (Receiving.S s v) := by
  rw [Receiving.S,Receiving.cache_eq]
  exact grade_add Q_grade
    (graded_smul (graded_sub (graded_smul graded_one _)
      (graded_smul X_grade _)) _)

theorem L_grade : Graded 0 (Receiving.L s v) := by
  rw [Receiving.L,Receiving.cache_eq]
  exact graded_mul Q_grade (graded_inv_even _ S_grade S_det_nonzero)

theorem receiving_grade (h : Fin 4) :
    Graded (h.val/2) (Receiving.receiving s v h) := by
  rw [Receiving.receiving,Receiving.cache_eq]
  apply grade_add (receiver_grade b.physical h)
  fin_cases h
  · exact graded_mul L_grade (grade_add
      (graded_smul (donor_grade b.physical 0) _)
      (graded_smul (donor_grade b.physical 1) _))
  · exact graded_mul L_grade (graded_sub
      (graded_smul (donor_grade b.physical 0) _)
      (graded_smul (donor_grade b.physical 1) _))
  · exact graded_smul (graded_mul L_grade (grade_add
      (graded_smul (donor_grade b.physical 2) _)
      (graded_smul (donor_grade b.physical 3) _))) _
  · exact graded_smul (graded_mul L_grade (graded_sub
      (graded_smul (donor_grade b.physical 2) _)
      (graded_smul (donor_grade b.physical 3) _))) _

theorem aggregate_grade (g : Fin 2) (k : Fin 8) :
    Graded (RationalAnchor.parity k) (Receiving.aggregate s v g k) := by
  have he : (Fin.ofNat 4 k.val).val/2=RationalAnchor.parity k := by
    have := k.isLt
    simp [RationalAnchor.parity,ActualAnchor.parity,Fin.ofNat]
    omega
  rw [← he,Receiving.aggregate]
  split
  · split
    · exact grade_zero _
    · exact receiving_grade _
  · split
    · exact donor_grade _ _
    · exact graded_sub (shift_grade _ _) (receiving_grade _)

theorem graph_block (p : Receiving.GraphBase K) :
    BlockEven 2 (RelativeFrame.graphMatrix p) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have he : i.val/2≠j.val/2 := by
    intro he
    apply h
    omega
  simp [RelativeFrame.graphMatrix,OriginalTotal.graph,he]

theorem lowerFrame_block (p : Receiving.GraphBase K) :
    BlockEven 2 (RelativeFrame.lowerFrame p) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have he : i.val/2≠j.val/2 := by
    intro he
    apply h
    omega
  simp [RelativeFrame.lowerFrame,Receiving.blockdiag,he]

theorem lowerGraph_block (p : Receiving.GraphBase K) :
    BlockEven 2 (RelativeFrame.lowerGraph p) :=
  block_mul (lowerFrame_block p) (graph_block p)

theorem movingInverse_block :
    BlockEven 2 (↑RelativeFrameAt.movingUnit⁻¹ : Matrix (Fin 4) (Fin 4) K) := by
  apply block_inv_of_left
    (A := (RelativeFrameAt.movingUnit : Matrix (Fin 4) (Fin 4) K))
  · rw [RelativeFrameAt.movingUnit_val]
    exact lowerGraph_block _
  · exact Units.inv_mul _
  · exact Units.mul_inv _

theorem upperMix_block : BlockEven 2 upperMix :=
  block_mul (block_sub (graph_block _) (graph_block _)) movingInverse_block

theorem lowerMix_block : BlockEven 2 lowerMix :=
  block_mul (lowerGraph_block _) movingInverse_block

theorem preMix_support (i j : Fin 8)
    (h : RationalAnchor.parity i≠RationalAnchor.parity j) : preMix i j=0 := by
  have hi := i.isLt
  have hj := j.isLt
  unfold preMix
  split
  · split
    · split
      · rename_i he
        subst j
        exact (h rfl).elim
      · rfl
    · apply upperMix_block
      simp [RationalAnchor.parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
      omega
  · split
    · rfl
    · apply lowerMix_block
      simp [RationalAnchor.parity,ActualAnchor.parity,Fin.ofNat] at h ⊢
      omega

theorem weights_support (i j : Fin 8)
    (h : RationalAnchor.parity i≠RationalAnchor.parity j) : weights i j=0 := by
  unfold weights
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : RationalAnchor.parity i=RationalAnchor.parity k
  · rw [preMix_support k j (fun hk => h (he.trans hk)),mul_zero]
  · have hn : i≠k := fun h' => he (congrArg RationalAnchor.parity h')
    have hn' : ¬ (i=6 ∧ k=7) := by
      rintro ⟨rfl,rfl⟩
      exact he (by decide)
    simp [RelativeTransport.sliceMatrix,hn,hn']

theorem slices_grade (g : Fin 2) (k : Fin 8) :
    Graded (RationalAnchor.parity k) (slices g k) := by
  rw [slices_linear,linear]
  apply graded_sum
  intro l _
  by_cases h : RationalAnchor.parity k=RationalAnchor.parity l
  · rw [h]
    exact graded_smul (aggregate_grade g l) _
  · rw [weights_support k l h,zero_smul]
    exact grade_zero _

theorem generator_grade (g : Fin 2) : Graded 1 (generator slices g) := by
  unfold generator reference
  exact graded_mul (slices_grade g 6)
    (graded_inv_even _ (slices_grade g 4) (reference_nonzero g))

/-- Only the original nonlinear commutators remain as input.
The actual matrices, regularity, grading and reference changes
are all instantiated by their previously constructed formulas. -/
def actualPair
    (h : ∀ g i j,
      Commute (Receiving.aggregate s v g i*Receiving.inv (oldReference g))
      (Receiving.aggregate s v g j*Receiving.inv (oldReference g))) :
    RegularPair ctx where
  T := slices
  regular := slices_regular
  graded := slices_grade
  genGrade := generator_grade
  commutes := generator_commutes h

theorem actual_rankFour
    (h : ∀ g i j,
      Commute (Receiving.aggregate s v g i*Receiving.inv (oldReference g))
      (Receiving.aggregate s v g j*Receiving.inv (oldReference g))) :
    MvPowerSeries.subst (RelativeSourceSubstitution.a (actualPair h))
      RelativeAugmentedChart.h=0 :=
  RelativeSourceSubstitution.rankFour (actualPair h) RelativeFrameAt.actual_minor_zero

theorem actual_centered
    (h : ∀ g i j,
      Commute (Receiving.aggregate s v g i*Receiving.inv (oldReference g))
      (Receiving.aggregate s v g j*Receiving.inv (oldReference g)))
    (i : RelativeAugmentedChart.Vars) :
    MvPowerSeries.constantCoeff (RelativeSourceSubstitution.a (actualPair h) i)=0 :=
  RelativeSourceSubstitution.a_centered (actualPair h) i

end Actual
end
end Brent.Paper2.Residual.RelativeActualPair
