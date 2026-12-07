import Brent.Paper2.Nonlinear.GraphNormalizedVertexJets

/-! Undo the actual frozen even and odd vertex frames. The resulting
dual-number cross commutations concern the original physical receiving
jets and their moving even reference, for both odd slices. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphPhysicalJetCommutation
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open GraphNormalizedVertexJets (referenceInverseJet)
noncomputable section
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "RI" => referenceInverseJet o

private theorem commute_smul_both (A B : Jet8 (L o))
    (a c : DualNumber (L o)) (h : Commute A B) : Commute (a • A) (c • B) := by
  show (a • A)*(c • B)=(c • B)*(a • A)
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.eq,mul_comm]

private theorem commute_pair (A₀ A₁ B₀ B₁ : Jet8 (L o))
    (a₀ a₁ c₀ c₁ : DualNumber (L o))
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    Commute (a₀ • A₀+a₁ • A₁) (c₀ • B₀+c₁ • B₁) :=
  ((commute_smul_both o _ _ _ _ h₀₀).add_right
    (commute_smul_both o _ _ _ _ h₀₁)).add_left
    ((commute_smul_both o _ _ _ _ h₁₀).add_right
      (commute_smul_both o _ _ _ _ h₁₁))

/-- Inversion of a two-row scalar frame is valid for dual matrices
because its coefficients are transported by the constant ring map. -/
private theorem recover_pair (V : M2 (K:=L o)) (hV : V.det≠0)
    (A₀ A₁ : Jet8 (L o)) (i : Fin 2) :
    constantJet ((inv V) i 0) •
        (constantJet (V 0 0) • A₀+constantJet (V 0 1) • A₁)+
      constantJet ((inv V) i 1) •
        (constantJet (V 1 0) • A₀+constantJet (V 1 1) • A₁)=
      if i=0 then A₀ else A₁ := by
  have h := inv_left V hV
  have hc (j : Fin 2) :
      constantJet ((inv V) i 0)*constantJet (V 0 j)+
        constantJet ((inv V) i 1)*constantJet (V 1 j)=
      constantJet ((1 : M2 (K:=L o)) i j) := by
    change RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _+
      RulingPolynomialJets.constHom _*RulingPolynomialJets.constHom _=RulingPolynomialJets.constHom _
    rw [← map_mul,← map_mul,← map_add]
    congr 1
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using
      congrArg (fun M : M2 (K:=L o) => M i j) h
  calc
    _ = (constantJet ((inv V) i 0)*constantJet (V 0 0)+
          constantJet ((inv V) i 1)*constantJet (V 1 0)) • A₀+
        (constantJet ((inv V) i 0)*constantJet (V 0 1)+
          constantJet ((inv V) i 1)*constantJet (V 1 1)) • A₁ := by module
    _ = _ := by
      rw [hc,hc]
      fin_cases i
      · change (1 : DualNumber (L o)) • A₀+0 • A₁=A₀
        simp
      · change (0 : DualNumber (L o)) • A₀+1 • A₁=A₁
        simp

def physicalEven (h : Fin 2) : Jet8 (L o) := if h=0 then evenZero b else evenOne b
def evenFrame : M2 (K:=L o) := (gauge b).V*(gauge b).J
def oddFrame : M2 (K:=L o) := (gauge b).Vo*(gauge b).J

theorem even_recover (i : Fin 2) :
    constantJet ((inv (evenFrame o)) i 0) • vertexEven b 0+
      constantJet ((inv (evenFrame o)) i 1) • vertexEven b 1=physicalEven o i :=
  recover_pair o (evenFrame o) (GraphAxis.physical_graph_open o).evenFrame
    (evenZero b) (evenOne b) i

theorem odd_recover (h : Fin 2) :
    constantJet ((inv (oddFrame o)) h 0) • vertexOdd b 0+
      constantJet ((inv (oddFrame o)) h 1) • vertexOdd b 1=
      physicalOddReceivingJet b h := by
  have he := recover_pair o (oddFrame o) (GraphAxis.physical_graph_open o).oddFrame
    (physicalOddReceivingJet b 0) (physicalOddReceivingJet b 1) h
  fin_cases h <;> simpa [vertexOdd,oddFrame] using he

theorem vertex_even_even (i j : Fin 2) :
    Commute (vertexEven b i*RI) (vertexEven b j*RI) := by
  have h := (GraphNormalizedVertexJets.moving_reference_inverse_pair o).1
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · rw [h]
    exact Commute.one_right _
  · rw [h]
    exact Commute.one_left _
  · exact Commute.refl _

theorem vertex_even_odd (i h : Fin 2) :
    Commute (vertexEven b i*RI) (vertexOdd b h*RI) := by
  fin_cases i
  · exact GraphNormalizedVertexJets.vertex_cross_commute o h
  · rw [(GraphNormalizedVertexJets.moving_reference_inverse_pair o).1]
    exact Commute.one_left _

theorem physical_even_even (i j : Fin 2) :
    Commute (physicalEven o i*RI) (physicalEven o j*RI) := by
  rw [← even_recover o i,← even_recover o j]
  simp only [Matrix.add_mul,Matrix.smul_mul]
  exact commute_pair o _ _ _ _ _ _ _ _
    (vertex_even_even o 0 0) (vertex_even_even o 0 1)
    (vertex_even_even o 1 0) (vertex_even_even o 1 1)

/-- Both actual odd receiving jets commute with both actual even
receiving jets after the same moving-reference normalization. -/
theorem physical_even_odd (i h : Fin 2) :
    Commute (physicalEven o i*RI) (physicalOddReceivingJet b h*RI) := by
  rw [← even_recover o i,← odd_recover o h]
  simp only [Matrix.add_mul,Matrix.smul_mul]
  exact commute_pair o _ _ _ _ _ _ _ _
    (vertex_even_odd o 0 0) (vertex_even_odd o 0 1)
    (vertex_even_odd o 1 0) (vertex_even_odd o 1 1)

theorem vertex_odd_pair (h k : Fin 2) :
    Commute (vertexOdd b h * RI) (vertexOdd b k * RI) := by
  fin_cases h <;> fin_cases k
  · exact Commute.refl _
  · exact GraphNormalizedVertexJets.vertex_odd_commute o
  · exact (GraphNormalizedVertexJets.vertex_odd_commute o).symm
  · exact Commute.refl _

/-- The two original physical odd jets commute after the common
moving-reference normalization, before either chart is evaluated. -/
theorem physical_odd_pair (h k : Fin 2) :
    Commute (physicalOddReceivingJet b h * RI) (physicalOddReceivingJet b k * RI) := by
  rw [← odd_recover o h, ← odd_recover o k]
  simp only [Matrix.add_mul, Matrix.smul_mul]
  exact commute_pair o _ _ _ _ _ _ _ _
    (vertex_odd_pair o 0 0) (vertex_odd_pair o 0 1)
    (vertex_odd_pair o 1 0) (vertex_odd_pair o 1 1)

theorem scaled_odd_pair (a c : DualNumber (L o)) (h k : Fin 2) :
    Commute ((a • physicalOddReceivingJet b h) * RI)
      ((c • physicalOddReceivingJet b k) * RI) := by
  simp only [Matrix.smul_mul]
  exact commute_smul_both o _ _ a c (physical_odd_pair o h k)

theorem pencil_even_even (x y : DualNumber (L o)) :
    Commute ((evenZero b+x • evenOne b)*RI)
      ((evenZero b+y • evenOne b)*RI) := by
  simp only [Matrix.add_mul,Matrix.smul_mul]
  simpa only [one_smul] using commute_pair o
    (physicalEven o 0*RI) (physicalEven o 1*RI)
    (physicalEven o 0*RI) (physicalEven o 1*RI) 1 x 1 y
    (physical_even_even o 0 0) (physical_even_even o 0 1)
    (physical_even_even o 1 0) (physical_even_even o 1 1)

theorem pencil_even_odd (x z : DualNumber (L o)) (h : Fin 2) :
    Commute ((evenZero b+x • evenOne b)*RI)
      ((z • physicalOddReceivingJet b h)*RI) := by
  simp only [Matrix.add_mul,Matrix.smul_mul]
  have h0 := commute_smul_both o _ _ 1 z (physical_even_odd o 0 h)
  have h1 := commute_smul_both o _ _ x z (physical_even_odd o 1 h)
  simpa only [one_smul] using h0.add_left h1

end
end Brent.Paper2.Nonlinear.Receiving.GraphPhysicalJetCommutation
