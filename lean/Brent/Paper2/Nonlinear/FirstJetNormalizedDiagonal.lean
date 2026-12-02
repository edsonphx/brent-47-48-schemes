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
def oddDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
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

def Ndiag (p : Base K) (h : Fin 2) : M4 (K:=K) :=
  Matrix.diagonal (normWeight p h)

def invDiag (p : Base K) : M4 (K:=K) :=
  Matrix.diagonal (fun i => (E p 1 i)⁻¹)

/-- Quotient rule for the normalized off-diagonal block.
Rdot is the derivative of the common even normalizer; g is the row
parity, so the normalizer derivative belongs to the opposite block. -/
def normalizedDot (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (h g : Fin 2) : M4 (K:=K) :=
  (blockAt (oddDot b t h) g (1-g)-
    Ndiag b.physical h*Rdot (1-g))*invDiag b.physical

/-- Leibniz derivative of the upper diagonal block of the odd
commutator. The base normalized odd blocks are paired diagonals. -/
def commutatorDot (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) : M4 (K:=K) :=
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


/-- The even normalized graph operator has the same diagonal in
both parity blocks. The two odd normalized graph operators exchange
the blocks with the paired weights Ndiag. -/
def evenWeight (p : Base K) (i : Fin 4) : K := E p 0 i/E p 1 i

def evenDiag (p : Base K) : M4 (K:=K) := Matrix.diagonal (evenWeight p)

/-- Keep both parity blocks of the derivative. The second block is
not a new independent diagonal certificate. -/
def commutatorDotAt (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (g : Fin 2) : M4 (K:=K) :=
  normalizedDot b t Rdot 0 g*Ndiag b.physical 1+
    Ndiag b.physical 0*normalizedDot b t Rdot 1 (1-g)-
    normalizedDot b t Rdot 1 g*Ndiag b.physical 0-
    Ndiag b.physical 1*normalizedDot b t Rdot 0 (1-g)

theorem commutatorDotAt_zeroBlock (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) :
    commutatorDotAt b t Rdot 0=commutatorDot b t Rdot := by
  rfl

/-- The lower diagonal is the negative of the upper diagonal,
purely by the paired weights and the Leibniz rule. This does
not require a separate sign convention for the first-jet archive. -/
theorem commutatorDotAt_diagonal_flip (b : GraphBase K) (t : K)
    (Rdot : Fin 2 → M4 (K:=K)) (i : Fin 4) :
    commutatorDotAt b t Rdot 1 i i= -commutatorDotAt b t Rdot 0 i i := by
  simp only [commutatorDotAt,Matrix.add_apply,Matrix.sub_apply,Ndiag,
    Matrix.mul_diagonal,Matrix.diagonal_mul]
  norm_num <;> ring

/-- The linearized cross equations in the original paired diagonal
graph frame. V is the derivative of the normalized even generator,
while Rdot is the (possibly nonzero) derivative of its normalizer. -/
def CrossJet (b : GraphBase K) (t : K)
    (Rdot V : Fin 2 → M4 (K:=K)) : Prop :=
  ∀ h g : Fin 2,
    evenDiag b.physical*normalizedDot b t Rdot h g-
      normalizedDot b t Rdot h g*evenDiag b.physical=
        Ndiag b.physical h*V (1-g)-V g*Ndiag b.physical h

/-- Linearized Jacobi identity for the two parity blocks. The
constant even operator a and the paired odd operators b,c commute.
The four cross derivatives force the odd--odd derivative into the
centralizer of a. No division, spectral theorem or rank is used. -/
theorem paired_derivative_centralizes {S : Type*} [Ring S]
    (a b c u v p q r s : S)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c)
    (hp : a*p-p*a=b*v-u*b)
    (hq : a*q-q*a=b*u-v*b)
    (hr : a*r-r*a=c*v-u*c)
    (hs : a*s-s*a=c*u-v*c) :
    Commute a (p*c+b*s-r*b-c*q) := by
  show a*(p*c+b*s-r*b-c*q)=(p*c+b*s-r*b-c*q)*a
  apply sub_eq_zero.mp
  calc
    _ = (a*p-p*a)*c+p*(a*c-c*a)+
        (a*b-b*a)*s+b*(a*s-s*a)-
        ((a*r-r*a)*b+r*(a*b-b*a))-
        ((a*c-c*a)*q+c*(a*q-q*a)) := by noncomm_ring
    _ = (b*v-u*b)*c+b*(c*u-v*c)-
        (c*v-u*c)*b-c*(b*u-v*b) := by
          rw [hp,hq,hr,hs,hab.eq,hac.eq]
          simp
    _ = u*(c*b-b*c)+(b*c-c*b)*u := by noncomm_ring
    _ = 0 := by simp only [hbc.eq,sub_self,mul_zero,zero_mul,add_zero]

theorem diagonal_commutes (a b : Fin 4 → K) :
    Commute (Matrix.diagonal a) (Matrix.diagonal b) := by
  show Matrix.diagonal a*Matrix.diagonal b=Matrix.diagonal b*Matrix.diagonal a
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_mul,Matrix.diagonal_apply,mul_comm]
  · simp [Matrix.diagonal_mul,Matrix.diagonal_apply,h]

theorem centralizes_even (b : GraphBase K) (t : K)
    (Rdot V : Fin 2 → M4 (K:=K)) (hx : CrossJet b t Rdot V)
    (g : Fin 2) :
    Commute (evenDiag b.physical) (commutatorDotAt b t Rdot g) := by
  have hg : (1-(1-g) : Fin 2)=g := by fin_cases g <;> decide
  have hq := hx 0 (1-g)
  have hs := hx 1 (1-g)
  rw [hg] at hq hs
  unfold commutatorDotAt
  exact paired_derivative_centralizes
    (evenDiag b.physical) (Ndiag b.physical 0) (Ndiag b.physical 1)
    (V g) (V (1-g))
    (normalizedDot b t Rdot 0 g) (normalizedDot b t Rdot 0 (1-g))
    (normalizedDot b t Rdot 1 g) (normalizedDot b t Rdot 1 (1-g))
    (diagonal_commutes _ _) (diagonal_commutes _ _) (diagonal_commutes _ _)
    (hx 0 g) hq (hx 1 g) hs

/-- A zero-diagonal element of the centralizer of a diagonal with
simple spectrum is zero, entrywise over the actual field. -/
theorem diagonal_centralizer_zero (a : Fin 4 → K) (M : M4)
    (ha : Function.Injective a) (hc : Commute (Matrix.diagonal a) M)
    (hz : ∀ i, M i i=0) : M=0 := by
  ext i j
  by_cases h : i=j
  · subst j
    exact hz i
  · have he := congrFun (congrFun hc.eq i) j
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at he
    have hp : (a i-a j)*M i j=0 := by linear_combination he
    exact (mul_eq_zero.mp hp).resolve_left
      (sub_ne_zero.mpr (fun h' => h (ha h')))

/-- All 32 entries of the two diagonal parity blocks now follow
from the four original scalar identities, provided the actual
linearized cross equations and simple spectrum are available.
In particular the scalar certificate alone is not used to assert
vanishing of an arbitrary off-diagonal matrix. -/
theorem full_odd_derivative (b : GraphBase K) (t : K)
    (Rdot V : Fin 2 → M4 (K:=K))
    (hx : CrossJet b t Rdot V)
    (hspec : Function.Injective (evenWeight b.physical))
    (hdiag : ∀ i, commutatorDot b t Rdot i i=0) :
    ∀ g, commutatorDotAt b t Rdot g=0 := by
  intro g
  apply diagonal_centralizer_zero (evenWeight b.physical) _
    hspec (centralizes_even b t Rdot V hx g)
  intro i
  fin_cases g
  · rw [commutatorDotAt_zeroBlock]
    exact hdiag i
  · rw [commutatorDotAt_diagonal_flip,commutatorDotAt_zeroBlock,hdiag,neg_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetNormalizedDiagonal
