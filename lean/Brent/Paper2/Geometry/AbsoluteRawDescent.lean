import Brent.Paper2.Geometry.AbsoluteGraphDescent
import Brent.Paper2.Nonlinear.CommonGaugeBinding
import Brent.Paper2.Nonlinear.OrderedFactorTheorem

/-! Raw-coordinate descent. The common sign conjugation separates into two diagonal mode changes.
In particular this is not a slice-dependent sign operation. -/
namespace Brent.Paper2.Geometry.AbsoluteRawDescent
open scoped BigOperators
open Nonlinear OriginalFrames OriginalTotal
open Residual RelativeFrame RelativeTransport

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def colPair (j : Fin 64) : Fin 8 × Fin 8 :=
  (Fin.ofNat 8 (j.val/8),Fin.ofNat 8 j.val)

def pairCol (ij : Fin 8 × Fin 8) : Fin 64 :=
  ⟨8*ij.1.val+ij.2.val,by have := ij.1.isLt; have := ij.2.isLt; omega⟩

theorem colPair_pairCol : ∀ ij : Fin 8 × Fin 8, colPair (pairCol ij)=ij := by decide
theorem pairCol_colPair : ∀ j : Fin 64, pairCol (colPair j)=j := by decide

def columnEquiv : Fin 64 ≃ Fin 8 × Fin 8 :=
  ⟨colPair,pairCol,pairCol_colPair,colPair_pairCol⟩

def leftScale (A T s r : K) (i : Fin 8) : K :=
  sign i / diagonalG A T s r i

def rightScale (A T s r c : K) (j : Fin 8) : K :=
  diagonalG A T s r j * diagonalC c j * sign j

def weight (A T s r c : K) (j : Fin 64) : K :=
  let ij := colPair j
  (diagonalG A T s r ij.2*diagonalC c ij.2)/
    diagonalG A T s r ij.1*sign ij.1*sign ij.2

theorem weight_pair (A T s r c : K) (i j : Fin 8) :
    weight A T s r c (pairCol (i,j)) =
      leftScale A T s r i * rightScale A T s r c j := by
  unfold weight
  rw [colPair_pairCol]
  unfold leftScale rightScale
  simp only [div_eq_mul_inv]
  ring

def ungauge (A T s r c : K) (F : Full (R:=K)) : Full (R:=K) :=
  F*Matrix.diagonal (weight A T s r c)

theorem ungauge_entry (A T s r c : K) (F : Full (R:=K)) (i : Fin 8) (j : Fin 64) :
    ungauge A T s r c F i j=F i j*weight A T s r c j := by
  simp [ungauge,Matrix.mul_diagonal]

def rightFrame (v : Moduli K) : Matrix (Fin 64) (Fin 64) K :=
  fun a b => frame1 v (colPair b).1 (colPair a).1*
    frame2 v (colPair b).2 (colPair a).2

def raw (A T s r c : K) (F : Full (R:=K)) : Full (R:=K) :=
  let v := graphModuli A T s r c
  frame0 v*ungauge A T s r c F*rightFrame v

def entries (A T s r c : K) (F : Fin 2 → Full (R:=K)) :
    AbsoluteAggregates.AggregateIndex → K :=
  fun p => raw A T s r c (F p.1) p.2.1 (pairCol (p.2.2.1,p.2.2.2))

theorem flatten_entries (A T s r c : K) (F : Fin 2 → Full (R:=K)) :
    AbsoluteAggregates.flatten (entries A T s r c F)=raw A T s r c (F 0) := by
  ext i j
  change raw A T s r c (F 0) i (pairCol (colPair j))=_
  rw [pairCol_colPair]

theorem label_binding : ∀ g j, OriginalFrames.groups g j=MarkedSpectral.orderedLabel g j := by decide

/-- The graph and its inverse are used as actual rational matrices.
This definition makes sense at all generic field points; the proof
that the inverse is valid is kept separate from its definition. -/
def undoField (b : Receiving.GraphBase K) (F : Full (R:=K)) : Full (R:=K) :=
  let N := Receiving.inv (lowerGraph b)*AbsoluteGraphDescent.secondHalf F
  stack (AbsoluteGraphDescent.firstHalf F+graphMatrix b*N) N

theorem undoField_unit (b : Receiving.GraphBase K) (B : (M (K:=K))ˣ)
    (hB : (B : M (K:=K))=lowerGraph b) (F : Full (R:=K)) :
    undoField b F=AbsoluteGraphDescent.undo (graphMatrix b) B F := by
  have hi : Receiving.inv (lowerGraph b)=(↑B⁻¹ : M (K:=K)) := by
    apply Receiving.inv_of_left
    rw [← hB,Units.inv_mul]
  simp [undoField,AbsoluteGraphDescent.undo,top,bottom,upperRight,lowerRight,hi,
    Matrix.mul_assoc]

def undoReceiver (b : Receiving.GraphBase K) (F : Full (R:=K)) : Full (R:=K) :=
  undoField b (AbsoluteGraphDescent.unchange F)

theorem undoReceiver_transport (β : Receiving.GraphBase K)
    (s : Receiving.Source K) (v : Receiving.Input K) (f : FrameData β s.base)
    (Bβ : (M (K:=K))ˣ) (hβ : (Bβ : M (K:=K))=lowerGraph β) (g : Fin 2) :
    undoReceiver β (transported β s v f g)=undoField s.base (full (Receiving.aggregate s v g)) := by
  rw [undoReceiver,undoField_unit β Bβ hβ,
    ← AbsoluteGraphDescent.physical,AbsoluteGraphDescent.physical_transport β s v f Bβ hβ,
    undoField_unit s.base f.movingUnit f.moving_eq]

/-- The compatible image is defined using the actual eta correction
and the actual cubic root from the source-families branch. The map
has five original section coordinates and every raw aggregate entry. -/
noncomputable def Bbase : Core.Base → RelativeSourceSubstitution.K :=
  let b := RelativeGraphSource.movingBase
  graphSectionBase b.A b.T b.s b.r b.c

noncomputable def Bphysical (g : Fin 2) : Full (R:=RelativeSourceSubstitution.K) :=
  undoField RelativeGraphSource.movingBase (full (Receiving.aggregate
    RelativeReceivingRoot.actualSource RelativeReceivingRoot.actualInput g))

noncomputable def Bentries : AbsoluteAggregates.AggregateIndex → RelativeSourceSubstitution.K :=
  let b := RelativeGraphSource.movingBase
  entries b.A b.T b.s b.r b.c Bphysical

noncomputable def Bmap : AbsoluteAggregates.P →ₐ[Rat] RelativeSourceSubstitution.K :=
  AbsoluteAggregates.evaluation Bbase Bentries

noncomputable def Bideal : Ideal AbsoluteAggregates.P := RingHom.ker Bmap.toRingHom

instance Bprime : Bideal.IsPrime := RingHom.ker_isPrime _

/-- Receiver support survives every raw coordinate transformation,
independently of the omitted residual equations. -/
theorem Bphysical_factor :
    Bphysical 0=stack (graphMatrix RelativeGraphSource.movingBase)
      (1 : M (K:=RelativeSourceSubstitution.K))*
        (Receiving.inv (lowerGraph RelativeGraphSource.movingBase)*
          lower (Receiving.aggregate RelativeReceivingRoot.actualSource
            RelativeReceivingRoot.actualInput 0)) := by
  unfold Bphysical undoField
  change stack
    (upper (Receiving.aggregate RelativeReceivingRoot.actualSource
      RelativeReceivingRoot.actualInput 0)+_)
    _=_
  rw [receiver_upper_zero,zero_add,← Matrix.one_mul
    (Receiving.inv (lowerGraph RelativeGraphSource.movingBase)*
      lower (Receiving.aggregate RelativeReceivingRoot.actualSource
        RelativeReceivingRoot.actualInput 0)),stack_mul]

theorem Bphysical_rank : (Bphysical 0).rank≤4 := by
  rw [Bphysical_factor]
  exact (Matrix.rank_mul_le_left _ _).trans (by
    simpa using Matrix.rank_le_card_width
      (stack (graphMatrix RelativeGraphSource.movingBase)
        (1 : M (K:=RelativeSourceSubstitution.K))))

theorem Braw_rank : (AbsoluteAggregates.flatten Bentries).rank≤4 := by
  unfold Bentries
  rw [flatten_entries]
  unfold raw ungauge
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans Bphysical_rank))

theorem Bminor_zero (i : Fin 5 → Fin 8) (j : Fin 5 → Fin 64) :
    Bmap (AbsoluteAggregates.fiveMinor i j)=0 := by
  rw [Bmap,AbsoluteAggregates.eval_fiveMinor]
  exact Census.Minors.det_submatrix_eq_zero _ i j (by
    have h := Braw_rank
    omega)

end Brent.Paper2.Geometry.AbsoluteRawDescent
