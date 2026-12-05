import Brent.Paper2.Nonlinear.NormalizedCrossJetMatrices

/-! Recover the physical receiving pencils from the fixed vertex frame.
The two frame inverses are the original even and odd graph matrices.
Every normalized cross equation is derived from the actual cross jet. -/
namespace Brent.Paper2.Nonlinear.Receiving.PhysicalCrossJetRecovery
open PhysicalSource FirstJetPath DiagonalClosure GraphClosure
open NormalizedCrossJetMatrices
open CrossRulingJet (constantHom)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def pairMix (M : M2 (K:=K)) (A : Fin 2 → Jet8 K) (h : Fin 2) : Jet8 K :=
  constantHom (M h 0) • A 0+constantHom (M h 1) • A 1

theorem pairMix_comp (M N : M2 (K:=K)) (A : Fin 2 → Jet8 K) (h : Fin 2) :
    pairMix M (pairMix N A) h=pairMix (M*N) A h := by
  simp only [pairMix,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul,
    smul_add,add_smul,smul_smul]
  abel

theorem pairMix_one (A : Fin 2 → Jet8 K) (h : Fin 2) : pairMix 1 A h=A h := by
  fin_cases h <;> simp [pairMix]

theorem pairMix_recover (M : M2 (K:=K)) (hM : M.det≠0)
    (A : Fin 2 → Jet8 K) (h : Fin 2) :
    pairMix (inv M) (pairMix M A) h=A h := by
  rw [pairMix_comp,inv_left _ hM,pairMix_one]

theorem pairMix_right (M : M2 (K:=K)) (A : Fin 2 → Jet8 K)
    (U : Jet8 K) (h : Fin 2) :
    pairMix M A h*U=pairMix M (fun k => A k*U) h := by
  simp [pairMix,Matrix.add_mul,Matrix.smul_mul]

private theorem commute_smul_pair (A B : Jet8 K) (a b : DualNumber K)
    (h : Commute A B) : Commute (a • A) (b • B) := by
  show (a • A)*(b • B)=(b • B)*(a • A)
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.eq,mul_comm]

theorem pairMix_commute (M N : M2 (K:=K)) (A B : Fin 2 → Jet8 K)
    (hc : ∀ i j, Commute (A i) (B j)) (h k : Fin 2) :
    Commute (pairMix M A h) (pairMix N B k) := by
  exact ((commute_smul_pair _ _ _ _ (hc 0 0)).add_right
      (commute_smul_pair _ _ _ _ (hc 0 1))).add_left
    ((commute_smul_pair _ _ _ _ (hc 1 0)).add_right
      (commute_smul_pair _ _ _ _ (hc 1 1)))

def physicalEven (b : GraphBase K) (h : Fin 2) : Jet8 K :=
  if h=0 then evenZero b else evenOne b

theorem vertexEven_pair (b : GraphBase K) (h : Fin 2) :
    vertexEven b h=pairMix ((gauge b).V*(gauge b).J) (physicalEven b) h := rfl

theorem vertexOdd_pair (b : GraphBase K) (h : Fin 2) :
    vertexOdd b h=pairMix ((gauge b).Vo*(gauge b).J) (physicalOddReceivingJet b) h := rfl

theorem physical_even_recover (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h : Fin 2) :
    physicalEven b h=pairMix (inv ((gauge b).V*(gauge b).J)) (vertexEven b) h := by
  simp_rw [vertexEven_pair]
  exact (pairMix_recover _ u.evenFrame _ h).symm

theorem physical_odd_recover (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (h : Fin 2) :
    physicalOddReceivingJet b h=
      pairMix (inv ((gauge b).Vo*(gauge b).J)) (vertexOdd b) h := by
  simp_rw [vertexOdd_pair]
  exact (pairMix_recover _ u.oddFrame _ h).symm

section Actual
open RankGraph GraphRankLocal (L) GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem actual_vertex_cross (h k : Fin 2) :
    Commute (vertexEven (physicalBase o) h*actualReferenceInverse o)
      (vertexOdd (physicalBase o) k*actualReferenceInverse o) := by
  fin_cases h
  · exact actual_normalized_cross o k
  · rw [actual_inverse_right]
    show 1*_= _*1
    simp

theorem actual_vertex_even_commute (h k : Fin 2) :
    Commute (vertexEven (physicalBase o) h*actualReferenceInverse o)
      (vertexEven (physicalBase o) k*actualReferenceInverse o) := by
  fin_cases h <;> fin_cases k
  · rfl
  · rw [actual_inverse_right]
    show _*1=1*_
    simp
  · rw [actual_inverse_right]
    show 1*_= _*1
    simp
  · rfl

/-- All four original physical even--odd normalized cross equations.
The fixed vertex frame has been inverted, not supplied as a new premise. -/
theorem actual_physical_cross (h k : Fin 2) :
    Commute (physicalEven (physicalBase o) h*actualReferenceInverse o)
      (physicalOddReceivingJet (physicalBase o) k*actualReferenceInverse o) := by
  rw [physical_even_recover _ (GraphAxis.physical_graph_open o),
    physical_odd_recover _ (GraphAxis.physical_graph_open o),pairMix_right,pairMix_right]
  exact pairMix_commute _ _ _ _ (actual_vertex_cross o) h k

theorem actual_physical_even_commute (h k : Fin 2) :
    Commute (physicalEven (physicalBase o) h*actualReferenceInverse o)
      (physicalEven (physicalBase o) k*actualReferenceInverse o) := by
  rw [physical_even_recover _ (GraphAxis.physical_graph_open o),
    physical_even_recover _ (GraphAxis.physical_graph_open o),pairMix_right,pairMix_right]
  exact pairMix_commute _ _ _ _ (actual_vertex_even_commute o) h k

def physicalPencil (x : DualNumber (L o)) : Jet8 (L o) :=
  evenZero (physicalBase o)+x • evenOne (physicalBase o)

/-- Arbitrary moving receiving pencils commute with every actual odd
jet after the same moving normalization. -/
theorem actual_pencil_cross (x : DualNumber (L o)) (h : Fin 2) :
    Commute (physicalPencil o x*actualReferenceInverse o)
      (physicalOddReceivingJet (physicalBase o) h*actualReferenceInverse o) := by
  rw [physicalPencil,Matrix.add_mul,Matrix.smul_mul]
  exact (actual_physical_cross o 0 h).add_left
    (by simpa only [one_smul] using
      commute_smul_pair _ _ x 1 (actual_physical_cross o 1 h))

theorem actual_pencils_commute (x y : DualNumber (L o)) :
    Commute (physicalPencil o x*actualReferenceInverse o)
      (physicalPencil o y*actualReferenceInverse o) := by
  rw [physicalPencil,physicalPencil,Matrix.add_mul,Matrix.add_mul,
    Matrix.smul_mul,Matrix.smul_mul]
  have h00 := actual_physical_even_commute o 0 0
  have h01 := actual_physical_even_commute o 0 1
  have h10 := actual_physical_even_commute o 1 0
  have h11 := actual_physical_even_commute o 1 1
  exact (h00.add_right (by simpa only [one_smul] using
      commute_smul_pair _ _ 1 y h01)).add_left
    ((by simpa only [one_smul] using commute_smul_pair _ _ x 1 h10).add_right
      (commute_smul_pair _ _ x y h11))

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.PhysicalCrossJetRecovery
