import Brent.Paper2.Nonlinear.Agent92CrossPoleWords
import Brent.Paper2.Nonlinear.Agent78GraphRemainderAdjugate

/-! Agent 106. Clear the four fixed-reference inverses and the
donor Q inverse in the homogeneous companion-pole equation.

This is an exact characteristic-zero numerator binding, not a zero
certificate. In particular the source A/C rows are the physical ones
from DonorDivisionBoundary, and no eta coefficient is fitted from
graph-root values. The remaining raw D(1) normalization is retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent142PoleClosure
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open ActualDonorDivision ActualMixedCubic SourceAlternating
open Agent35CrossComplement Agent69CommonPolynomial Agent78GraphRemainder
open Agent92CrossPole
open PhysicalReference (rulingRatio)
open SpectralCofactorSource (adj4 adj4_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- This denominator involves the fixed reference blocks only. -/
def referenceDen (d : AxisData K) : K :=
  d.Z.det*d.O.det*d.Zr.det*d.Or.det

def referencePole (d : AxisData K) (p n : K) : M4 :=
  p • first d d.A 1 d.Ar 1-first d 1 1 1 1+
    (d.ec*(1+p*n)) • c2 d

/-- No reference inverse occurs in this expression. In particular
the two terms of c2 carry different complementary determinants. -/
def referenceNumerator (d : AxisData K) (p n : K) : M4 :=
  d.rho •
    ((d.Zr.det*d.Or.det) • (adj4 d.Z*(p • d.A-1)*adj4 d.O*d.Y)-
      (d.Z.det*d.O.det) • (d.Y*adj4 d.Zr*(p • d.Ar-1)*adj4 d.Or))+
  (d.ec*(1+p*n)) •
    (-((d.Z.det*d.Zr.det*d.Or.det) •
        (d.O*d.A*adj4 d.O*d.Y))+
      (d.Z.det*d.O.det*d.Or.det) •
        (d.Y*adj4 d.Zr*d.Ar*d.Zr))

theorem referenceNumerator_exact (d : AxisData K) (p n : K)
    (hO : d.O.det≠0) (hZ : d.Z.det≠0)
    (hOr : d.Or.det≠0) (hZr : d.Zr.det≠0)
    (hiO : d.Oi=inv d.O) (hiZ : d.Zi=inv d.Z)
    (hiOr : d.Oir=inv d.Or) (hiZr : d.Zir=inv d.Zr)
    (ht : tr4 d.A=tr4 d.Ar) :
    referenceNumerator d p n=referenceDen d • referencePole d p n := by
  have ho : d.O*d.Oi=1 := by rw [hiO,inv_right _ hO]
  have hz : d.Zir*d.Zr=1 := by rw [hiZr,inv_left _ hZr]
  unfold referenceNumerator referenceDen referencePole
  rw [c2_eta_words d ht ho hz,
    adj4_inverse _ hZ,adj4_inverse _ hO,
    adj4_inverse _ hZr,adj4_inverse _ hOr,
    ← hiO,← hiZ,← hiOr,← hiZr]
  simp only [first,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_add,smul_sub,smul_smul,smul_neg,
    mul_one,one_mul]
  module

/-- The constant donor coefficient V0 cancels before any inverses
are cleared. Only the eta-linear slot is present. -/
theorem pole_split (d : AxisData K) (p n : K) :
    poleResidual d p n=referencePole d p n+
      (p • pair0 d d.V1-pair1 d d.V1) := by
  simp only [poleResidual,referencePole,b01,b11,smul_add]
  abel

def donorNumerator (b : GraphBase K) (h g k : Fin 2) : M4 :=
  let d := actualAxisData b h g k
  let V := adj4 (block (Q b) g)*v1Num b h g k
  rulingRatio b • pair0 d V-pair1 d V

/-- The pole donor numerator uses the exact boundary A/C rows.
It does not contain etaMatrix or inv(Q). -/
theorem donorNumerator_exact {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (hEta : EtaDivisionData.etaDen b.physical≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    donorNumerator b h g k=(block (Q b) g).det •
      (rulingRatio b • pair0 (actualAxisData b h g k)
        (actualAxisData b h g k).V1-
        pair1 (actualAxisData b h g k) (actualAxisData b h g k).V1) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hl : (Lrow b 1).det≠0 := by
    rw [Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  have hb := boundaryData_exact b o.graph hd hl o.r hEta o.Qunit h g k
  have hv := (boundaryV_adjugates b o.graph hd o.Qunit h g k hgk).2
  change (block (Q b) g).det • (boundaryData b h g k).V1=
    adj4 (block (Q b) g)*v1Num b h g k at hv
  rw [hb] at hv
  unfold donorNumerator
  dsimp only
  rw [← hv]
  simp only [pair0,pair1,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,smul_smul]
  module

def poleNumerator (b : GraphBase K) (h g k : Fin 2) : M4 :=
  let d := actualAxisData b h g k
  let p := rulingRatio b
  let n := -(cg b.physical+b.A*p)
  (block (Q b) g).det • referenceNumerator d p n+
    referenceDen d • donorNumerator b h g k

/-- The exact denominator-cleared pole on the physical source.
All adjugates here are four-dimensional, including the donor Q. -/
theorem poleNumerator_exact {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (hEta : EtaDivisionData.etaDen b.physical≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    poleNumerator b h g k=
      ((block (Q b) g).det*referenceDen (actualAxisData b h g k)) •
        actualPole b h g k := by
  let d := actualAxisData b h g k
  let p := rulingRatio b
  let n := -(cg b.physical+b.A*p)
  have hd := donorRefUnit b o.graph.physical o.donor
  have he := fixedK_even b hd hR hO
  have hu := fixedK_unit b hd o.Qunit hR hO
  obtain ⟨ht,_⟩ := physical_trace_second b o.graph.physical hd hR hO
  have ht' : tr4 d.A=tr4 d.Ar := by
    change tr4 (block (X b) g)=tr4 (block (X b) k)
    fin_cases g <;> fin_cases k
    · rfl
    · exact ht
    · exact ht.symm
    · rfl
  have href := referenceNumerator_exact d p n
    (block_det_ne _ (omega_even _) hO g)
    (block_det_ne _ he hu g)
    (block_det_ne _ (omega_even _) hO k)
    (block_det_ne _ he hu k)
    rfl rfl rfl rfl ht'
  change (block (Q b) g).det • referenceNumerator d p n+
    referenceDen d • donorNumerator b h g k=
    ((block (Q b) g).det*referenceDen d) • poleResidual d p n
  rw [href,donorNumerator_exact o hR hO hEta h g k hgk,
    pole_split]
  simp only [smul_add,smul_smul]
  module

/-- The cleared factor is a physical unit, not a generic
nonvanishing inferred from samples of the pole. -/
theorem poleNumerator_zero_iff {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (hEta : EtaDivisionData.etaDen b.physical≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    poleNumerator b h g k=0 ↔ actualPole b h g k=0 := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have he := fixedK_even b hd hR hO
  have hu := fixedK_unit b hd o.Qunit hR hO
  have hz : referenceDen (actualAxisData b h g k)≠0 := by
    change (block (fixedK b) g).det*(block (Om b.physical) g).det*
      (block (fixedK b) k).det*(block (Om b.physical) k).det≠0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (block_det_ne _ he hu g) (block_det_ne _ (omega_even _) hO g))
      (block_det_ne _ he hu k)) (block_det_ne _ (omega_even _) hO k)
  have hden := mul_ne_zero (block_det_ne _ (even_Q b hd) o.Qunit g) hz
  rw [poleNumerator_exact o hR hO hEta h g k hgk]
  constructor
  · intro hh
    ext i j
    have e := congrArg (fun M : M4 (K:=K) => M i j) hh
    change ((block (Q b) g).det*referenceDen (actualAxisData b h g k))*
      actualPole b h g k i j=0 at e
    exact (mul_eq_zero.mp e).resolve_left hden
  · intro hh
    rw [hh,smul_zero]

end
end Brent.Paper2.Nonlinear.Receiving.Agent142PoleClosure
