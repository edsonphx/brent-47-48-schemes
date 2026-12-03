import Brent.Paper2.Residual.CertifiedInverseSingular
import Brent.Paper2.Nonlinear.ReceivingMap
import Brent.Paper2.Nonlinear.CommutatorIdentities
import Mathlib.Tactic.FinCases

/-! Complementary donor compatibility in the actual root-free map.
The only remaining source condition in this theorem is the
commutativity of the normalized undeformed donor baseline, including
the four graph-shift differences. No commutativity of the unknown
nonlinear receiving slices is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorCompatibility

open PhysicalSource
variable {K : Type*} [Field K] [DecidableEq K]

abbrev M := M8 (K:=K)

theorem commute_smul (A B : M (K:=K)) (c : K) (h : Commute A B) :
    Commute A (c • B) := by
  show A*(c • B)=(c • B)*A
  rw [Matrix.mul_smul,Matrix.smul_mul,h.eq]

theorem commute_one (A : M (K:=K)) : Commute A 1 := by
  show A*1=1*A
  simp

theorem commute_zero (A : M (K:=K)) : Commute A 0 := by
  show A*0=0*A
  simp

theorem commute_inverse (A B : M (K:=K)) (hB : B.det≠0)
    (h : Commute A B) : Commute A (inv B) := by
  show A*inv B=inv B*A
  calc
    _ = (inv B*B)*A*inv B := by rw [inv_left _ hB,one_mul]
    _ = inv B*(B*A)*inv B := by noncomm_ring
    _ = inv B*(A*B)*inv B := by rw [h.eq]
    _ = inv B*A*(B*inv B) := by noncomm_ring
    _ = _ := by rw [inv_right _ hB,mul_one]

/-- The nonlinear rational multiplier centralizes every matrix
that centralizes the original normalized even donor operator. -/
theorem commute_L (s : Source K) (v : Input K) (A : M (K:=K))
    (hS : (S s v).det≠0) (hX : Commute A (X s.base)) :
    Commute A (L s v) := by
  have hQ : Commute A (Q s.base) := by
    rw [Q,cache_eq]
    exact ((hX.mul_right hX).sub_right
      (commute_smul A _ _ hX)).sub_right
      (commute_smul A 1 _ (commute_one A))
  have hS' : Commute A (S s v) := by
    rw [S,cache_eq]
    exact hQ.add_right (commute_smul A _ _
      ((commute_smul A 1 _ (commute_one A)).sub_right
        (commute_smul A _ _ hX)))
  rw [L,cache_eq]
  exact hQ.mul_right (commute_inverse A _ hS hS')

def normD (s : Source K) (h : Fin 4) : M (K:=K) :=
  D s.base.physical h*inv (D s.base.physical 1)

def normShift (s : Source K) (h : Fin 4) : M (K:=K) :=
  (shiftInPhysical s.base (gauge s.base) h-R s.base.physical h)*
    inv (D s.base.physical 1)

def baseline (s : Source K) (h : Fin 8) : M (K:=K) :=
  if h.val<4 then normD s (Fin.ofNat 4 h.val)
  else normShift s (Fin.ofNat 4 h.val)

def mixNorm (s : Source K) (v : Input K) (h : Fin 4) : M (K:=K) :=
  let w := oddMix s v
  if h=0 then v.a • normD s 0+mn s v • normD s 1
  else if h=1 then v.b • normD s 0-v.a • normD s 1
  else if h=2 then (qo s v)⁻¹ • (w 1 • normD s 2+w 2 • normD s 3)
  else (qo s v)⁻¹ • (w 3 • normD s 2-w 1 • normD s 3)

theorem norm_receiving (s : Source K) (v : Input K) (h : Fin 4) :
    receiving s v h*inv (D s.base.physical 1)=
      R s.base.physical h*inv (D s.base.physical 1)+L s v*mixNorm s v h := by
  fin_cases h <;>
    simp [receiving,mixNorm,normD,cache_eq,Matrix.add_mul,Matrix.sub_mul,
      Matrix.mul_add,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,mul_assoc]

theorem commute_mixNorm (s : Source K) (v : Input K) (h : Fin 4)
    (A : M (K:=K)) (hD : ∀ k : Fin 4, Commute A (normD s k)) :
    Commute A (mixNorm s v h) := by
  fin_cases h
  · simpa [mixNorm] using
      (commute_smul A _ v.a (hD 0)).add_right
        (commute_smul A _ (mn s v) (hD 1))
  · simpa [mixNorm] using
      (commute_smul A _ v.b (hD 0)).sub_right
        (commute_smul A _ v.a (hD 1))
  · simpa [mixNorm] using commute_smul A _ (qo s v)⁻¹
      ((commute_smul A _ (oddMix s v 1) (hD 2)).add_right
        (commute_smul A _ (oddMix s v 2) (hD 3)))
  · simpa [mixNorm] using commute_smul A _ (qo s v)⁻¹
      ((commute_smul A _ (oddMix s v 3) (hD 2)).sub_right
        (commute_smul A _ (oddMix s v 1) (hD 3)))

def perturb (s : Source K) (v : Input K) (h : Fin 8) : M (K:=K) :=
  if h.val<4 then 0 else L s v*mixNorm s v (Fin.ofNat 4 h.val)

theorem norm_aggregate (s : Source K) (v : Input K) (h : Fin 8) :
    aggregate s v 1 h*inv (D s.base.physical 1)=
      baseline s h-perturb s v h := by
  by_cases hh : h.val<4
  · simp [aggregate,baseline,perturb,normD,hh]
  · simp only [aggregate,show (1 : Fin 2)≠0 by decide,if_false,hh,
      baseline,perturb,normShift,Matrix.sub_mul]
    rw [norm_receiving]
    abel

theorem baseline_donor (s : Source K) (h : Fin 4) :
    baseline s (Fin.castLE (by decide : 4≤8) h)=normD s h := by
  fin_cases h <;> rfl

theorem baseline_X (s : Source K) : baseline s 0=X s.base := by
  simp [baseline,normD,X,cache_eq]

/-- Compatibility of the actual complementary donor aggregate.
The source-only baseline condition is independent of u,a,b and eta.
It is the remaining graph-vertex/donor-algebra binding, not the
conclusion about the nonlinear family. -/
theorem complementary_commute (s : Source K) (v : Input K)
    (hS : (S s v).det≠0)
    (hB : ∀ i j : Fin 8, Commute (baseline s i) (baseline s j))
    (i j : Fin 8) :
    Commute (aggregate s v 1 i*inv (D s.base.physical 1))
      (aggregate s v 1 j*inv (D s.base.physical 1)) := by
  have hBL : ∀ i : Fin 8, Commute (baseline s i) (L s v) := by
    intro k
    apply commute_L s v _ hS
    rw [← baseline_X]
    exact hB k 0
  have hBM : ∀ i : Fin 8, ∀ h : Fin 4,
      Commute (baseline s i) (mixNorm s v h) := by
    intro k h
    apply commute_mixNorm
    intro d
    rw [← baseline_donor s d]
    exact hB k _
  have hLM : ∀ h : Fin 4, Commute (L s v) (mixNorm s v h) := by
    intro h
    apply commute_mixNorm
    intro d
    rw [← baseline_donor s d]
    exact (hBL _).symm
  have hMM : ∀ h k : Fin 4, Commute (mixNorm s v h) (mixNorm s v k) := by
    intro h k
    apply commute_mixNorm
    intro d
    rw [← baseline_donor s d]
    exact (hBM _ h).symm
  have hBP : ∀ i j : Fin 8, Commute (baseline s i) (perturb s v j) := by
    intro k l
    unfold perturb
    split
    · exact commute_zero _
    · exact (hBL k).mul_right (hBM k _)
  have hPP : ∀ i j : Fin 8, Commute (perturb s v i) (perturb s v j) := by
    intro k l
    unfold perturb
    split
    · exact (commute_zero _).symm
    · split
      · exact commute_zero _
      · have hr : Commute (L s v) (L s v) := rfl
        have h1 := hr.mul_right (hLM (Fin.ofNat 4 l.val))
        have h2 := (hLM (Fin.ofNat 4 k.val)).symm.mul_right
          (hMM (Fin.ofNat 4 k.val) (Fin.ofNat 4 l.val))
        exact (h1.symm.mul_right h2.symm).symm
  rw [norm_aggregate,norm_aggregate]
  have h1 := (hB i j).sub_right (hBP i j)
  have h2 := (hBP j i).symm.sub_right (hPP i j)
  exact (h1.symm.sub_right h2.symm).symm

/-- Commutation with the original total inverse needs no determinant
premise; its singular value is the proved zero matrix. -/
theorem commute_inverse_total (A B : M (K:=K)) (h : Commute A B) :
    Commute A (inv B) := by
  by_cases hB : B.det=0
  · have hi : inv B=0 := by
      rw [inv,cache_eq]
      exact Residual.InverseReplay.certified_eq_zero_of_det_eq_zero B hB
    rw [hi]
    exact commute_zero A
  · exact commute_inverse A B hB h

/-- The original rational multiplier has its total inverse value zero
on a singular receiving pencil. -/
theorem L_eq_zero_of_singular (s : Source K) (v : Input K)
    (hS : (S s v).det=0) : L s v=0 := by
  have hi : inv (S s v)=0 := by
    rw [inv,cache_eq]
    exact Residual.InverseReplay.certified_eq_zero_of_det_eq_zero (S s v) hS
  rw [L,cache_eq,hi,mul_zero]

/-- The total multiplier centralizes the original even operator's
commutant, including at a singular receiving pencil. -/
theorem commute_L_total (s : Source K) (v : Input K) (A : M (K:=K))
    (hX : Commute A (X s.base)) : Commute A (L s v) := by
  by_cases hS : (S s v).det=0
  · rw [L_eq_zero_of_singular s v hS]
    exact commute_zero A
  · exact commute_L s v A hS hX

/-- The source baseline is the only commutation premise for the
original complementary aggregate with its total multiplier. -/
theorem complementary_commute_total (s : Source K) (v : Input K)
    (hB : ∀ i j : Fin 8,Commute (baseline s i) (baseline s j))
    (i j : Fin 8) :
    Commute (aggregate s v 1 i*inv (D s.base.physical 1))
      (aggregate s v 1 j*inv (D s.base.physical 1)) := by
  by_cases hS : (S s v).det=0
  · have hL := L_eq_zero_of_singular s v hS
    have hp (k : Fin 8) : perturb s v k=0 := by
      simp [perturb,hL]
    rw [norm_aggregate,norm_aggregate,hp i,hp j,sub_zero,sub_zero]
    exact hB i j
  · exact complementary_commute s v hS hB i j

end Brent.Paper2.Nonlinear.Receiving.DonorCompatibility
