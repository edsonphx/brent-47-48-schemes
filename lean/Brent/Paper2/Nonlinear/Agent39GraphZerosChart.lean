import Brent.Paper2.Nonlinear.Agent39GraphZerosDiagonal
import Brent.Paper2.Nonlinear.Agent36GraphClosureEvenJet

/-! The physical graph diagonal is a zero of the actual cubic and
the actual cross/odd numerator evaluations. These statements concern
one point in each ordered graph chart, not coefficientwise vanishing. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
open PhysicalSource CubicBalance ActualCubic ActualCrossReduction
open FirstJetPath (diagonalInput diagonal_qo q0_ne)
open PhysicalReference (refR refU refJ0 refJ1 refS refB)
open ActualNumerators (oddIndex oddAffine affine odd_binding)
open Agent36GraphClosure
open Agent26CrossBoundary (cross_smul_middle cross_smul_last)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def coord (b : GraphBase K) (x : K) : K := b.A⁻¹*x

theorem diagonal_chart_even {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) :
    refR b l+coord b l • refU b l=pencil b l := by
  have hs : l+m= -cg b.physical := by simpa [diagonalInput] using o.sum
  have hp : l*m= -b.A := by simpa [diagonalInput] using o.prod
  rw [graph_U b o.graph.physical (donorRefUnit b o.graph.physical o.donor)
    l m hs hp o.gramL]
  symm
  simpa only [pencil,slice,coord,diagonalInput,zero_add] using
    graph_even_pencil (EtaArchive.actualSource b) 0 b.A⁻¹ l m o.Qunit hs hp

theorem diagonal_chart_odd_affine {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (h : Fin 2) :
    affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m h)
      (coord b l) (coord b m)=
      qo (EtaArchive.actualSource b) (diagonalInput b) • slice b (oddIndex h) := by
  have hq : qo (EtaArchive.actualSource b) (diagonalInput b)≠0 := by
    rw [diagonal_qo b o.graph]
    exact q0_ne b o.graph
  symm
  simpa only [coord,slice,diagonalInput,zero_add] using
    odd_binding (EtaArchive.actualSource b) (diagonalInput b) l m
      o.distinct o.sum o.prod hq h

theorem diagonal_chart_inverse {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b l).det≠0) :
    refJ0 b l+coord b l • refJ1 b l=
      AffineReferenceInverse.q (refS b l) (refB b l) (coord b l) • inv (pencil b l) := by
  have h := ActualAffineInverse.actual_left b o.graph.physical l (coord b l)
    (donorRefUnit b o.graph.physical o.donor)
    (ActualRulingRatio.cgDen_ne b o.graph) o.r o.refL o.gramL
  rw [diagonal_chart_even o] at h
  calc
    _ = inv (pencil b l)*(pencil b l*(refJ0 b l+coord b l • refJ1 b l)) := by
      rw [← mul_assoc,inv_left _ hx,one_mul]
    _ = _ := by rw [h,Matrix.mul_smul,mul_one]

theorem shift_blocks_equal (b : GraphBase K) (h : Fin 4) :
    block (OriginalTotal.shiftFromPhysical b.physical h) 0=
      block (OriginalTotal.shiftFromPhysical b.physical h) 1 := by
  ext i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [block,OriginalTotal.shiftFromPhysical,graded,diag,
      ActualDonorCompatibility.E_flip,Fin.ofNat]

theorem mix_blocks_equal (M : M2 (K:=K)) (f : Fin 4 → M8 (K:=K))
    (h : Fin 4) (hf : ∀ k, block (f k) 0=block (f k) 1) :
    block (mix2 M f h) 0=block (mix2 M f h) 1 := by
  simp only [mix2,Fin.sum_univ_two,block_add,block_smul]
  rw [hf _,hf _]

theorem slice_blocks_equal (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hQ : (Q b).det≠0) (h : Fin 4) :
    block (slice b h) 0=block (slice b h) 1 := by
  unfold slice
  rw [diagonal_eq_shift b u hQ h]
  simp only [shiftInPhysical,cache_eq]
  exact mix_blocks_equal _ _ _ (shift_blocks_equal b)

theorem pencil_blocks_equal (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hQ : (Q b).det≠0) (x : K) :
    block (pencil b x) 0=block (pencil b x) 1 := by
  simp only [pencil,block_add,block_smul]
  rw [slice_blocks_equal b u hQ 0,slice_blocks_equal b u hQ 1]

theorem diagonal_chart_cubic {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) :
    CubicReduction.eval (chartCoeff b l m) (coord b l) (coord b m)=0 := by
  have hc : chart b l m (coord b l) (coord b m)=pencil b m-pencil b l := by
    rw [← diagonal_chart_even o,← diagonal_chart_even o.swapped]
    simp only [chart,chartConstant,smul_neg]
    abel
  have hz : detDiff (chart b l m (coord b l) (coord b m))=0 := by
    rw [hc,detDiff,block_sub,block_sub,
      pencil_blocks_equal b o.graph o.Qunit m,pencil_blocks_equal b o.graph o.Qunit l,sub_self]
  rw [← chart_expansion (EtaArchive.actualSource b) (diagonalInput b) l m
    (coord b l) (coord b m) o.graph.physical o.donor o.intertwiner
    (S_factor _ _ _ _ o.sum o.prod) o.shiftL o.shiftR o.gramL o.gramR]
  exact hz

theorem cross_smul_first (H J N : M8 (K:=K)) (a : K) :
    CommutatorIdentities.cross (a • H) J N=a • CommutatorIdentities.cross H J N := by
  simp only [CommutatorIdentities.cross,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

theorem diagonal_raw_cross {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b l).det≠0) (h : Fin 2) :
    CommutatorIdentities.cross (refR b m+coord b m • refU b m)
      (refJ0 b l+coord b l • refJ1 b l)
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m h)
        (coord b l) (coord b m))=0 := by
  rw [diagonal_chart_even o.swapped,diagonal_chart_inverse o hx,
    diagonal_chart_odd_affine o h,cross_smul_middle,cross_smul_last,
    diagonal_cross b o.graph o.Qunit l m hx (oddIndex h)]
  simp

theorem diagonal_raw_odd {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b l).det≠0) :
    CommutatorIdentities.odd
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 0)
        (coord b l) (coord b m))
      (affine (oddAffine (EtaArchive.actualSource b) (diagonalInput b) l m 1)
        (coord b l) (coord b m))
      (refJ0 b l+coord b l • refJ1 b l)=0 := by
  rw [diagonal_chart_odd_affine o 0,diagonal_chart_odd_affine o 1,
    diagonal_chart_inverse o hx]
  change CommutatorIdentities.cross
    (qo (EtaArchive.actualSource b) (diagonalInput b) • slice b 2)
    (AffineReferenceInverse.q (refS b l) (refB b l) (coord b l) • inv (pencil b l))
    (qo (EtaArchive.actualSource b) (diagonalInput b) • slice b 3)=0
  rw [cross_smul_first,cross_smul_middle,cross_smul_last]
  change _ • (_ • (_ • CommutatorIdentities.odd (slice b 2) (slice b 3)
    (inv (pencil b l))))=0
  rw [diagonal_odd b o.graph o.Qunit l hx]
  simp

theorem diagonal_left_reduced {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m) (hx : (pencil b l).det≠0)
    (hq : (chartCoeff b l m).ccd≠0) (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h : Fin 2) :
    evalFive (leftMatrix b (diagonalInput b) l m h) (coord b l) (coord b m)=0 := by
  rw [← left_eval o hq hR hO h _ _ (diagonal_chart_cubic o)]
  exact diagonal_raw_cross o hx h

end
end Brent.Paper2.Nonlinear.Receiving.Agent39GraphZeros
