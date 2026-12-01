import Brent.Paper2.Nonlinear.FirstJetPhysical

/-! The four scalar certificates are the diagonal entries of the
linearized odd commutator. This calculation retains both parity
blocks and an arbitrary derivative of the even normalizing slice.
In particular the two normalizer-derivative contributions cancel;
they are not set to zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetNormalizedDiagonal
open scoped BigOperators
open PhysicalSource GraphReflection CubicBalance
open FirstJetResolvent FirstJetSlots FirstJetCoefficient FirstJetPhysical
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Derivative in the original physical graph gauge, multiplied by
the common nonzero archive denominator D_trace. -/
def oddDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 :=
  ∑ k : Fin 2, (gauge b).Vo h k • fullStar b t (oddIndex k)+
    (Y b h k-ell b t/q0 b*(gauge b).Vo h k) •
      D b.physical (oddIndex k)

def difference (M : M8 (K:=K)) (i : Fin 4) : K :=
  blockAt M 0 1 i i-blockAt M 1 0 i i

theorem difference_oddDot (b : GraphBase K) (t : K) (h : Fin 2) (i : Fin 4) :
    difference (oddDot b t h) i=
      ∑ k : Fin 2, (gauge b).Vo h k*deltaW b.physical t (oddIndex k) i+
        (Y b h k-ell b t/q0 b*(gauge b).Vo h k)*
          deltaM b.physical (oddIndex k) i := by
  have hW (k : Fin 2) :
      blockAt (fullStar b t (oddIndex k)) 0 1=
        Wstar b.physical t (oddIndex k) ∧
      blockAt (fullStar b t (oddIndex k)) 1 0=
        -Wstar (flip b.physical) t (oddIndex k) := by
    fin_cases k <;> simp [fullStar_block,oddIndex]
  have hM (k : Fin 2) :
      blockAt (D b.physical (oddIndex k)) 0 1=
        donor b.physical (oddIndex k) ∧
      blockAt (D b.physical (oddIndex k)) 1 0=
        donor (flip b.physical) (oddIndex k) := by
    fin_cases k <;> simp [donor_blockAt,oddIndex]
  unfold difference oddDot
  simp only [Fin.sum_univ_two]
  -- Entrywise block extraction commutes with every addition and
  -- scalar multiplication; no multiplication of isolated upper blocks.
  simp only [blockAt,Matrix.submatrix_add,Matrix.submatrix_smul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  change
    (gauge b).Vo h 0*blockAt (fullStar b t (oddIndex 0)) 0 1 i i+
    (Y b h 0-ell b t/q0 b*(gauge b).Vo h 0)*
      blockAt (D b.physical (oddIndex 0)) 0 1 i i+
    ((gauge b).Vo h 1*blockAt (fullStar b t (oddIndex 1)) 0 1 i i+
    (Y b h 1-ell b t/q0 b*(gauge b).Vo h 1)*
      blockAt (D b.physical (oddIndex 1)) 0 1 i i)-
    ((gauge b).Vo h 0*blockAt (fullStar b t (oddIndex 0)) 1 0 i i+
    (Y b h 0-ell b t/q0 b*(gauge b).Vo h 0)*
      blockAt (D b.physical (oddIndex 0)) 1 0 i i+
    ((gauge b).Vo h 1*blockAt (fullStar b t (oddIndex 1)) 1 0 i i+
    (Y b h 1-ell b t/q0 b*(gauge b).Vo h 1)*
      blockAt (D b.physical (oddIndex 1)) 1 0 i i))=_
  rw [(hW 0).1,(hW 0).2,(hW 1).1,(hW 1).2,
    (hM 0).1,(hM 0).2,(hM 1).1,(hM 1).2]
  simp only [Matrix.neg_apply,deltaW,deltaM]
  ring

def normWeight (p : Base K) (h : Fin 2) (i : Fin 4) : K :=
  E p (oddIndex h) i/E p 1 i

/-- The two odd block differences in the certificate have exactly
the physical normalized diagonal weights. -/
theorem residual_binding (b : GraphBase K) (t : K) (i : Fin 4) :
    physicalResidual b t i=
      normWeight b.physical 1 i*difference (oddDot b t 0) i-
      normWeight b.physical 0 i*difference (oddDot b t 1) i := by
  rw [difference_oddDot,difference_oddDot]
  simp only [physicalResidual,Fin.sum_univ_two,normWeight,oddIndex,
    kPhysical,yPhysical]
  ring

def Ndiag (p : Base K) (h : Fin 2) : M4 :=
  Matrix.diagonal (normWeight p h)

def invDiag (p : Base K) : M4 :=
  Matrix.diagonal (fun i => (E p 1 i)⁻¹)

/-- Quotient rule for the normalized off-diagonal block.
Rdot is the derivative of the common even normalizer; g is the row
parity, so the normalizer derivative belongs to the opposite block. -/
def normalizedDot (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (h g : Fin 2) : M4 :=
  (blockAt (oddDot b t h) g (1-g)-
    Ndiag b.physical h*Rdot (1-g))*invDiag b.physical

/-- Leibniz derivative of the upper diagonal block of the odd
commutator. The base normalized odd blocks are paired diagonals. -/
def commutatorDot (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) : M4 :=
  normalizedDot b t Rdot 0 0*Ndiag b.physical 1+
    Ndiag b.physical 0*normalizedDot b t Rdot 1 1-
    normalizedDot b t Rdot 1 0*Ndiag b.physical 0-
    Ndiag b.physical 1*normalizedDot b t Rdot 0 1

theorem normalizedDot_diagonal (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (h g : Fin 2) (i : Fin 4) :
    normalizedDot b t Rdot h g i i=
      (blockAt (oddDot b t h) g (1-g) i i-
        normWeight b.physical h i*Rdot (1-g) i i)*(E b.physical 1 i)⁻¹ := by
  simp [normalizedDot,Ndiag,invDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.sub_apply]

/-- Exact normalization/Leibniz binding, including the arbitrary
reference derivative. Only the base diagonal E1 entry is divided. -/
theorem commutator_diagonal_binding (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (i : Fin 4) :
    commutatorDot b t Rdot i i=
      physicalResidual b t i*(E b.physical 1 i)⁻¹ := by
  rw [residual_binding]
  simp only [commutatorDot,Matrix.add_apply,Matrix.sub_apply,Ndiag,
    Matrix.mul_diagonal,Matrix.diagonal_mul,normalizedDot_diagonal]
  norm_num [difference]
  ring

theorem commutator_diagonal_zero (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (hm : traceM b.physical≠0) (hd : EtaDivisionData.etaDen b.physical≠0)
    (Rdot : Fin 2 → M4 (K:=K)) (i : Fin 4) :
    commutatorDot b t Rdot i i=0 := by
  rw [commutator_diagonal_binding,
    physical_first_jet b u t ht hs hr htd hc hm hd i,zero_mul]

end Brent.Paper2.Nonlinear.Receiving.FirstJetNormalizedDiagonal
