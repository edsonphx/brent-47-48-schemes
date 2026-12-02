import Brent.Paper2.Nonlinear.Agent86UltimateClosureQuadratic

/-! Agent 70: actual fixed-source quadratic obstructions have no
off-diagonal parity blocks. This is a source identity, not an inference
from modular evaluations. The degree-four bound is used with five
exact field evaluations solely after the physical parity proof. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent106QuadraticObstruction
open PhysicalSource ActualNumerators ActualDonorCancellation ActualDonorDivision
open ActualOddRulingDegree ActualAffineInverse CubicBalance SourceAffineBinding
open Agent86UltimateClosure
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

private def oddSupport (A : M8 (K:=F)) : Prop :=
  ∀ i j : Fin 8, i.val/4=j.val/4 → A i j=0

private theorem odd_add {A B : M8 (K:=F)}
    (ha : oddSupport A) (hb : oddSupport B) : oddSupport (A+B) := by
  intro i j h
  simp [Matrix.add_apply,ha i j h,hb i j h]

private theorem odd_sub {A B : M8 (K:=F)}
    (ha : oddSupport A) (hb : oddSupport B) : oddSupport (A-B) := by
  intro i j h
  simp [Matrix.sub_apply,ha i j h,hb i j h]

private theorem odd_smul (c : F) {A : M8 (K:=F)}
    (ha : oddSupport A) : oddSupport (c • A) := by
  intro i j h
  simp [Matrix.smul_apply,ha i j h]

private theorem even_odd {A B : M8 (K:=F)}
    (ha : even A) (hb : oddSupport B) : oddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val/4=k.val/4
  · rw [hb k j (hk.symm.trans hij),mul_zero]
  · rw [ha i k hk,zero_mul]

private theorem odd_even {A B : M8 (K:=F)}
    (ha : oddSupport A) (hb : even B) : oddSupport (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k.val/4=j.val/4
  · rw [ha i k (hij.trans hk.symm),zero_mul]
  · rw [hb k j hk,mul_zero]

private theorem odd_odd {A B : M8 (K:=F)}
    (ha : oddSupport A) (hb : oddSupport B) : even (A*B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i.val/4=k.val/4
  · rw [ha i k hk,zero_mul]
  · have hi := i.isLt
    have hj := j.isLt
    have hkl := k.isLt
    have hkj : k.val/4=j.val/4 := by omega
    rw [hb k j hkj,mul_zero]

private theorem donor_odd (b : Base F) (h : Fin 4) (hh : 2≤h.val) :
    oddSupport (D b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hh' := h.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [D,graded,hp]

private theorem receiver_odd (b : Base F) (h : Fin 4) (hh : 2≤h.val) :
    oddSupport (R b h) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hh' := h.isLt
  have hp : (i.val/4+j.val/4)%2≠h.val/2 := by omega
  simp [R,graded,hp]

private theorem mix_odd (b : GraphBase F) (M : M2 (K:=F)) (h : Fin 2) :
    oddSupport (fullMix b M h) := by
  unfold fullMix
  exact odd_add (odd_smul _ (donor_odd _ 2 (by decide)))
    (odd_smul _ (donor_odd _ 3 (by decide)))

private theorem slice_odd (b : GraphBase F) (h : Fin 2) :
    oddSupport (R b.physical (oddIndex h)) := by
  apply receiver_odd
  fin_cases h <;> decide

private theorem numerator_odd (b : GraphBase F) (p x : F) (h : Fin 2) :
    oddSupport (rulingF b p x h) := by
  have h0 := Lrow_even b 0 (by decide)
  have h1 := Lrow_even b 1 (by decide)
  have ha : oddSupport (Ba b h) := mix_odd _ _ _
  have hc : oddSupport (Bc b h) := mix_odd _ _ _
  unfold rulingF
  exact odd_add (odd_add
    (odd_smul _ (even_odd (even_add h0 (even_smul _ h1)) (slice_odd b h)))
    (even_odd h0 (odd_sub (odd_smul _ ha) (odd_smul _ hc))))
    (even_odd h1 (odd_sub (odd_smul _ hc) (odd_smul _ ha)))

private theorem gslice_odd (b : GraphBase F) (x : F) (h : Fin 2) :
    oddSupport (Gslice b x h) :=
  even_odd (L_even b x) (slice_odd b h)

/-- All physical K2 values are parity-even, with no open-chart
or denominator-regularity hypothesis. -/
theorem actual_K2_even (b : GraphBase F) (p x : F) : even (K2 b p x) := by
  have hf (h : Fin 2) := numerator_odd b p x h
  have hs (h : Fin 2) := gslice_odd b x h
  have hz := padj_even (PhysicalReference.weightedZ b)
  have hg := padj_even (Gfull b x)
  unfold K2
  exact even_add
    (even_sub (odd_odd (odd_even (hf 0) hg) (hf 1))
      (odd_odd (odd_even (hf 1) hg) (hf 0)))
    (even_smul _ (even_sub (even_sub
      (even_add (odd_odd (odd_even (hf 0) hz) (hs 1))
        (odd_odd (odd_even (hs 0) hz) (hf 1)))
      (odd_odd (odd_even (hf 1) hz) (hs 0)))
      (odd_odd (odd_even (hs 1) hz) (hf 0))))

/-- Exact Vandermonde recovery in characteristic zero, with the
proved degree bound. Only identically zero physical entries are used. -/
private theorem quartic_coeffs_zero (f : Polynomial F) (hd : f.natDegree≤4)
    (hz : ∀ x : F, f.eval x=0) :
    f.coeff 0=0 ∧ f.coeff 1=0 ∧ f.coeff 2=0 ∧
      f.coeff 3=0 ∧ f.coeff 4=0 := by
  have h0 := hz 0
  have h1 := hz 1
  have hm1 := hz (-1)
  have h2 := hz 2
  have hm2 := hz (-2)
  rw [eval4_eq f hd] at h0 h1 hm1 h2 hm2
  norm_num [eval4] at h0 h1 hm1 h2 hm2
  refine ⟨h0,?_,?_,?_,?_⟩
  · linear_combination (8*h1-8*hm1-h2+hm2)/12
  · linear_combination (16*h1+16*hm1-h2-hm2-30*h0)/24
  · linear_combination (h2-hm2-2*h1+2*hm1)/12
  · linear_combination (h2+hm2-4*h1-4*hm1+6*h0)/24

/-- The actual five coefficient matrices have no off-diagonal
parity entries. No sampled modular value is used. -/
theorem actual_off_coeffs (b : GraphBase F) (p : F) (i j : Fin 8)
    (hij : i.val/4≠j.val/4) :
    (k2Poly b p i j).coeff 0=0 ∧ (k2Poly b p i j).coeff 1=0 ∧
    (k2Poly b p i j).coeff 2=0 ∧ (k2Poly b p i j).coeff 3=0 ∧
    (k2Poly b p i j).coeff 4=0 := by
  apply quartic_coeffs_zero _ (degree_k2 b p i j)
  intro x
  have h : (k2Poly b p i j).eval x=K2 b p x i j :=
    congrFun (congrFun (eval_k2Poly b p x) i) j
  rw [h]
  exact actual_K2_even b p x i j hij

/-- Half of the original 128 scalar obstruction entries vanish
unconditionally by physical parity, in the actual source. -/
theorem fixed0_off_zero (b : GraphBase F) (p : F) : even (fixed0 b p) := by
  intro i j hij
  obtain ⟨h0,h1,h2,h3,h4⟩ := actual_off_coeffs b p i j hij
  simp [fixed0,obstruction0,h0,h1,h2,h3,h4]

theorem fixed1_off_zero (b : GraphBase F) (p : F) : even (fixed1 b p) := by
  intro i j hij
  obtain ⟨h0,h1,h2,h3,h4⟩ := actual_off_coeffs b p i j hij
  simp [fixed1,obstruction1,h0,h1,h2,h3,h4]

end
end Brent.Paper2.Nonlinear.Receiving.Agent106QuadraticObstruction
