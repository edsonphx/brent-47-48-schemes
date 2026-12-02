import Brent.Paper2.Residual.ActualDonorWordSpan
import Brent.Paper2.Nonlinear.NormalizedPairing

/-! The one homogeneous word-span transport used by the physical
targets. It applies the actual parity-preserving slice change
and cancels the common reference; no generic rank premise is
inferred from the marked point. -/
namespace Brent.Paper2.Residual.ActualTargetWordAlgebra
open scoped BigOperators
open Nonlinear
open RelativeSourceSubstitution (K ctx)
open RationalAnchor (I)
open ActualGroupReferences (M)
noncomputable section

def span3 (B : Fin 3 → M K) : Submodule K (M K) where
  carrier := {A | ∃ c : Fin 3 → K,A=∑ i,c i • B i}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro A D ⟨a,ha⟩ ⟨d,hd⟩
    refine ⟨a+d,?_⟩
    rw [ha,hd]
    simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  smul_mem' := by
    rintro t A ⟨c,hc⟩
    refine ⟨fun i => t*c i,?_⟩
    rw [hc,Finset.smul_sum]
    simp [smul_smul]

theorem mem_basis (B : Fin 3 → M K) (i : Fin 3) : B i∈span3 B := by
  refine ⟨fun j => if j=i then 1 else 0,?_⟩
  simp [ite_smul]

/-- The actual four operators commute, and the six homogeneous
quadratic words have explicit three-term linear combinations. -/
structure Good (Q : Fin 4 → M K) : Prop where
  comm : ∀ i j, Commute (Q i) (Q j)
  words : ∃ B : Fin 3 → M K, ∀ i j, i.val/2=j.val/2 → Q i*Q j∈span3 B

def standard (a b c : M K) : Fin 4 → M K := ![1,a,b,c]

theorem of_words (a b c : M K) (B : Fin 3 → M K)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hI : (1 : M K)∈span3 B) (ha : a∈span3 B)
    (haa : a*a∈span3 B) (hbb : b*b∈span3 B)
    (hbcw : b*c∈span3 B) (hcc : c*c∈span3 B) :
    Good (standard a b c) := by
  refine ⟨?_,⟨B,?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact Commute.refl _ | exact Commute.one_left _
            | exact Commute.one_right _ | exact hab | exact hab.symm
            | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;>
      simp only [standard,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.head_cons,Matrix.head_fin_const,one_mul,mul_one] <;>
      first | exact hI | exact ha | exact haa | exact hbb
            | exact hbcw | exact hcc | rw [← hbc.eq]; exact hbcw

theorem commute_linear (Q : Fin 4 → M K) (hq : ∀ i j,Commute (Q i) (Q j))
    (u v : Fin 4 → K) :
    Commute (∑ i,u i • Q i) (∑ i,v i • Q i) := by
  show (∑ i,u i • Q i)*(∑ j,v j • Q j)=_
  simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hq j i).eq]
  simp [smul_smul,mul_comm]

def mix (W : Matrix (Fin 4) (Fin 4) K) (Q : Fin 4 → M K) (k : Fin 4) :=
  ∑ i,W k i • Q i

theorem mixed_words (Q : Fin 4 → M K) (h : Good Q)
    (W : Matrix (Fin 4) (Fin 4) K)
    (hw : ∀ i j, i.val/2≠j.val/2 → W i j=0) :
    Good (mix W Q) := by
  obtain ⟨B,hB⟩ := h.words
  refine ⟨fun i j => commute_linear Q h.comm _ _,⟨B,?_⟩⟩
  intro i j hij
  unfold mix
  simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro l _
  by_cases hk : i.val/2=k.val/2
  · by_cases hl : j.val/2=l.val/2
    · exact (span3 B).smul_mem _ ((span3 B).smul_mem _ (hB k l (by omega)))
    · rw [hw j l hl,zero_smul,smul_zero]
      exact (span3 B).zero_mem
  · rw [hw i k hk,zero_smul]
    exact (span3 B).zero_mem

def norm (T : Fin 4 → M K) (i : Fin 4) := T i*Receiving.inv (T 0)

/-- Rebase using the physical raw reference. If T_i=S_i R and
T_0 is a unit then both common factors are units. Commuting
products are multiplied by the same S_0^{-2}. -/
theorem rebase (T Q : Fin 4 → M K) (W : Matrix (Fin 4) (Fin 4) K)
    (R : M K) (hQ : Good Q)
    (hw : ∀ i j,i.val/2≠j.val/2 → W i j=0)
    (hb : ∀ i,T i=mix W Q i*R) (hu : IsUnit (T 0)) :
    Good (norm T) := by
  let S := mix W Q
  have hS : Good S := mixed_words Q hQ W hw
  have ht : IsUnit (S 0*R) := by rw [← hb]; exact hu
  have hs : IsUnit (S 0) := isUnit_of_mul_isUnit_left ht
  have hr : IsUnit R := isUnit_of_mul_isUnit_right ht
  have ds : (S 0).det≠0 := ((Matrix.isUnit_iff_isUnit_det _).mp hs).ne_zero
  have dr : R.det≠0 := ((Matrix.isUnit_iff_isUnit_det _).mp hr).ne_zero
  have hI : Receiving.inv (T 0)=Receiving.inv R*Receiving.inv (S 0) := by
    apply Receiving.inv_of_right
    rw [hb 0]
    calc
      _ = S 0*(R*Receiving.inv R)*Receiving.inv (S 0) := by noncomm_ring
      _ = _ := by rw [Receiving.inv_right R dr,mul_one,Receiving.inv_right _ ds]
  let Z := Receiving.inv (S 0)
  have hn (i : Fin 4) : norm T i=S i*Z := by
    rw [norm,hb i,hI]
    change S i*R*(Receiving.inv R*Z)=_
    calc
      _ = S i*(R*Receiving.inv R)*Z := by noncomm_ring
      _ = _ := by rw [Receiving.inv_right _ dr,mul_one]
  have hz (i : Fin 4) : Commute (S i) Z :=
    Receiving.DonorCompatibility.commute_inverse _ _ ds (hS.comm i 0)
  obtain ⟨B,hB⟩ := hS.words
  refine ⟨?_,⟨fun i => B i*(Z*Z),?_⟩⟩
  · intro i j
    rw [hn i,hn j]
    show (S i*Z)*(S j*Z)=(S j*Z)*(S i*Z)
    rw [Spectral.TargetSpanRebase.normalize_products _ _ _ (hz j).symm,
      Spectral.TargetSpanRebase.normalize_products _ _ _ (hz i).symm,(hS.comm i j).eq]
  · intro i j hij
    rw [hn i,hn j,Spectral.TargetSpanRebase.normalize_products _ _ _ (hz j).symm]
    obtain ⟨c,hc⟩ := hB i j hij
    refine ⟨c,?_⟩
    rw [hc,Finset.sum_mul]
    simp only [Matrix.smul_mul]

theorem conjugate_transpose (Q : Fin 4 → M K) (hQ : Good Q)
    (O Oi : M K) (ho : O*Oi=1) :
    Good (fun i => Oi*(Q i).transpose*O) := by
  obtain ⟨B,hB⟩ := hQ.words
  refine ⟨fun i j => NormalizedPairing.conjugate_commute _ _ _ _ ho (hQ.comm i j),
    ⟨fun i => Oi*(B i).transpose*O,?_⟩⟩
  intro i j hij
  have hm : (Oi*(Q i).transpose*O)*(Oi*(Q j).transpose*O)=
      Oi*(Q j*Q i).transpose*O := by
    rw [Matrix.transpose_mul]
    calc
      _ = Oi*(Q i).transpose*(O*Oi)*(Q j).transpose*O := by noncomm_ring
      _ = _ := by rw [ho,mul_one]; noncomm_ring
  rw [hm]
  obtain ⟨c,hc⟩ := hB j i hij.symm
  refine ⟨c,?_⟩
  rw [hc]
  simp [Matrix.transpose_sum,Matrix.transpose_smul,Matrix.mul_sum,Finset.sum_mul,
    Matrix.mul_smul,Matrix.smul_mul]

end
end Brent.Paper2.Residual.ActualTargetWordAlgebra
