import Brent.Paper2.Nonlinear.Agent76FinalClosureLeftFour

/-! Agent 54: the actual index-six diagonal coefficient.
The infinity identity eliminates the mixed-cubic pivot entirely.
The pure donor/donor contribution to the resulting pure axis is
zero in characteristic zero, independently of CrossZeros.
The remaining receiver/mixed scalar is explicitly exposed, not
assumed to vanish. -/
namespace Brent.Paper2.Nonlinear.Agent90LeftScalar6Diag

open Receiving PhysicalSource
open Receiving.ActualNumerators Receiving.ActualOddInfinity
open Receiving.ActualCrossReduction Receiving.ActualOddRulingDegree
open Agent30OddRankSource (K base firstRoot secondRoot)
open Agent30OddRankActual (aLeft aRight)
open PhysicalReference (refJ1 refB)
noncomputable section
local instance : DecidableEq K := Classical.decEq _
set_option maxHeartbeats 0

def v := Agent34PhysicalUnits.orderedInput 0 0
def s := EtaArchive.actualSource base

/-- Exact physical infinity transport. Index 6 is cd²; index 5
is c³. The latter has no common-cubic subtraction because q.ccc=0. -/
theorem left_top_relation (i j : Fin 8) :
    aRight^2 * cubicAxis base v firstRoot secondRoot i j +
      aLeft^2 * Agent76FinalClosure.leftCoeff 6 i j = 0 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  let n := Agent29FinalRemainder.reduced base v firstRoot secondRoot 0 i j
  have hp : n.ccd=0 := CubicReduction.leading_zero _ _
    Agent34PhysicalUnits.actual_ccd_nonzero
  have hd : n.ddd=0 := Agent29FinalRemainder.left_pure o i j
  have hc : n.ccc=cubicAxis base v firstRoot secondRoot i j := by
    change (Agent29FinalRemainder.unreduced base v firstRoot secondRoot 0 i j).ccc -
      ((Agent29FinalRemainder.unreduced base v firstRoot secondRoot 0 i j).ccd /
        (ActualCubic.chartCoeff base firstRoot secondRoot).ccd) *
        (ActualCubic.chartCoeff base firstRoot secondRoot).ccc = _
    rw [(cubic_coeffs o).1,mul_zero,sub_zero] <;> rfl
  have h := (Agent29FinalOddRows.actual_infinity_both o i j).1
  change top n aRight (-aLeft)=0 at h
  rw [left_top_row n _ _ hp hd,hc] at h
  change aRight^2*cubicAxis base v firstRoot secondRoot i j +
    aLeft^2*n.cdd=0
  have hh : aRight*(aRight^2*cubicAxis base v firstRoot secondRoot i j +
      aLeft^2*n.cdd)=0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left (mix_nonzero o).2

def donorNormalized (h : Fin 2) : M8 (K:=K) :=
  leadingNorm s v firstRoot secondRoot 1 0 h

def donorPart (h : Fin 2) : M8 (K:=K) :=
  donorNormalized h * D base.physical 1

def recvPart (h : Fin 2) : M8 (K:=K) :=
  R base.physical (oddIndex h)

/-- The two summands of the actual pure left axis, with the original
mixing coefficients and the donor reference in the correct order. -/
theorem axis_split (h : Fin 2) :
    T base v firstRoot secondRoot h=aLeft • recvPart h+donorPart h := by
  have hP : combined s firstRoot secondRoot 1 0 =
      mixLeft s firstRoot secondRoot := by
    funext j
    simp [combined]
  have hd := Agent34PhysicalUnits.donor_reference 0
  change oddCoefficient s v (mixLeft s firstRoot secondRoot) h=_
  unfold oddCoefficient donorPart donorNormalized leadingNorm
  rw [hP,mul_assoc,donorMix_binding s _ h hd] <;> rfl

/-- Pure donor terms vanish at the actual left reference without
imposing the homogeneous mixing equation (which would be false
on the pure left direction). The normalized donor algebra alone
is sufficient. -/
theorem donor_only_cancels :
    donorPart 0*refJ1 base firstRoot*donorPart 1=
      donorPart 1*refJ1 base firstRoot*donorPart 0 := by
  let o := Agent34PhysicalUnits.actual_openChart 0 0
  let M := D base.physical 1
  let E := inv (resolventNorm base firstRoot)
  have hd := Agent34PhysicalUnits.donor_reference 0
  have hS := S_unit s v firstRoot secondRoot
    (S_factor s v firstRoot secondRoot o.sum o.prod) o.shiftL o.shiftR
  have hN := normalized_commutes s v o.graph.physical o.donor hS
    firstRoot secondRoot 1 0
  have hE (i : Fin 2) : Commute (donorNormalized i) E :=
    DonorCompatibility.commute_inverse _ _
      (resolventNorm_unit base firstRoot o.Qunit o.shiftL)
      (resolventNorm_commutes base firstRoot _ o.shiftL (hN.2 i))
  have hJ : M*refJ1 base firstRoot=refB base firstRoot • E :=
    leading_inverse base o.graph.physical firstRoot hd
      (ActualRulingRatio.cgDen_ne base o.graph) o.r o.refL o.gramL
      o.Qunit o.shiftL
  have hprod (i j : Fin 2) :
      donorPart i*refJ1 base firstRoot*donorPart j=
        refB base firstRoot • (donorNormalized i*E*donorNormalized j*M) := by
    change (donorNormalized i*M)*refJ1 base firstRoot*
      (donorNormalized j*M)=_
    rw [mul_assoc (donorNormalized i) M,hJ,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    noncomm_ring
  rw [hprod 0 1,hprod 1 0,
    CommutatorIdentities.donor_infinity _ _ _ _ hN.1 (hE 0) (hE 1)]

def receiverTerm : M8 (K:=K) :=
  recvPart 0*refJ1 base firstRoot*recvPart 1-
    recvPart 1*refJ1 base firstRoot*recvPart 0

def mixedTerm : M8 (K:=K) :=
  recvPart 0*refJ1 base firstRoot*donorPart 1+
    donorPart 0*refJ1 base firstRoot*recvPart 1-
    (recvPart 1*refJ1 base firstRoot*donorPart 0+
      donorPart 1*refJ1 base firstRoot*recvPart 0)

/-- Exact removal of the pure donor/donor matrix products, before
taking any coordinate. No sampled vanishing enters this step. -/
theorem cubic_axis_receiver_mixed :
    cubicAxis base v firstRoot secondRoot =
      aLeft^2 • receiverTerm+aLeft • mixedTerm := by
  unfold cubicAxis
  rw [axis_split 0,axis_split 1]
  simp only [receiverTerm,mixedTerm,pow_two,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_add,smul_sub]
  rw [donor_only_cancels]
  abel

/-- Pivot-free affine mixing identity for every actual left cd²
entry. All donor/donor contributions are already cancelled. -/
theorem left_six_receiver_mixed (i j : Fin 8) :
    aLeft*Agent76FinalClosure.leftCoeff 6 i j =
      -(aRight^2*(aLeft*receiverTerm i j+mixedTerm i j)) := by
  have h := left_top_relation i j
  rw [cubic_axis_receiver_mixed,Matrix.add_apply,
    Matrix.smul_apply,Matrix.smul_apply] at h
  simp only [smul_eq_mul] at h
  have hh : aLeft*(aLeft*Agent76FinalClosure.leftCoeff 6 i j+
      aRight^2*(aLeft*receiverTerm i j+mixedTerm i j))=0 := by
    linear_combination h
  have hz := (mul_eq_zero.mp hh).resolve_left
    (mix_nonzero (Agent34PhysicalUnits.actual_openChart 0 0)).1
  linear_combination hz

/-- The exact outstanding diagonal obligation, without an inverse
of the common cubic pivot or a pure donor commutator term. -/
theorem diagonal_iff :
    Agent76FinalClosure.leftCoeff 6 7 7=0 ↔
      aLeft*receiverTerm 7 7+mixedTerm 7 7=0 := by
  obtain ⟨ha,hb⟩ := mix_nonzero (Agent34PhysicalUnits.actual_openChart 0 0)
  have h := left_six_receiver_mixed 7 7
  constructor
  · intro hz
    rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left (pow_ne_zero 2 hb)
  · intro hz
    rw [hz,mul_zero,neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left ha

section AnchorObstruction
open Agent30OddRankSource (ctx anchor)
open ModularRegularAt
local instance : Fact (Nat.Prime 1013) := ⟨by decide⟩
set_option maxRecDepth 1000000

/-- The receiver-only diagonal is not a zero identity: the original
physical anchor gives 453 mod 1013. This is a nonvanishing witness,
not an inference of generic vanishing from modular samples. -/
theorem receiver_term_anchor :
    (R anchor.physical 2*refJ1 anchor OddRuling.ell*R anchor.physical 3-
      R anchor.physical 3*refJ1 anchor OddRuling.ell*R anchor.physical 2) 7 7 =
      (453 : OddRuling.F) := by
  have hR (h : Fin 4) : R anchor.physical h=OddRuling.R h :=
    Matrix.ext (Agent30OddRankReference.receiver_all_entries h)
  have hJ : refJ1 anchor OddRuling.ell=OddRuling.leftRef.j1 := by
    ext i j
    exact (Agent30OddRankReference.anchor_ref_entries 0 i j).2.2.2
  rw [hR 2,hR 3,hJ]
  decide

/-- Lift the actual receiver-only scalar through the existing common
local ring. This rules out separate receiver-only cancellation in
characteristic zero, regardless of the choice of proof architecture. -/
theorem receiver_term_diagonal_nonzero : receiverTerm 7 7≠0 := by
  have h2 := Agent30OddRankPhysical.receiver_regular () 2
  have h3 := Agent30OddRankPhysical.receiver_regular () 3
  have hJ := (Agent30OddRankReference.left_regular ()).j1
  have h := matrix_sub (ctx ())
    (matrix_mul (ctx ()) (matrix_mul (ctx ()) h2 hJ) h3)
    (matrix_mul (ctx ()) (matrix_mul (ctx ()) h3 hJ) h2) 7 7
  change At (ctx ()) (receiverTerm 7 7)
    ((R anchor.physical 2*refJ1 anchor OddRuling.ell*R anchor.physical 3-
      R anchor.physical 3*refJ1 anchor OddRuling.ell*R anchor.physical 2) 7 7) at h
  rw [receiver_term_anchor] at h
  obtain ⟨x,he,hm⟩ := h
  intro hz
  have hx : x=0 := (ctx ()).inj (by rw [he,hz,map_zero])
  have hn : (453 : OddRuling.F)≠0 := by decide
  exact hn (by rw [← hm,hx,map_zero])

end AnchorObstruction

end
end Brent.Paper2.Nonlinear.Agent90LeftScalar6Diag
