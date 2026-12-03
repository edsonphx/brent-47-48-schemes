import Brent.Paper2.Nonlinear.FinalBoundaryTransfer

/-! Unit transfer in the same finite boundary algebra. The affine
matrix determinant is evaluated at both archived roots; its quadratic
norm then proves nonvanishing over the characteristic-zero cover. -/
namespace Brent.Paper2.Nonlinear.Receiving.FinalBoundaryUnits
open PhysicalSource CubicBalance ActualCubic ActualNumerators
open ActualCrossReduction ActualOddInfinity
open FinalBoundary FinalBoundaryTransfer
open PhysicalReference (refR refU refJ0 refJ1)
open ModularRegularAt
open OddRuling (F)
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩
noncomputable section

variable {R K : Type*} [CommRing R] [Field K] [CharZero K] [DecidableEq K]
variable (C : Context R K F)

def affinePoly {S : Type*} [CommRing S] (A B : Matrix (Fin 8) (Fin 8) S) :
    Matrix (Fin 8) (Fin 8) (Polynomial S) :=
  fun i j => Polynomial.C (A i j)+Polynomial.C (B i j)*Polynomial.X

theorem affinePoly_eval {S L : Type*} [CommRing S] [CommRing L]
    (f : S →+* L) (A B : Matrix (Fin 8) (Fin 8) S) (z : L) :
    (affinePoly A B).map (Polynomial.eval₂RingHom f z)=A.map f+z • B.map f := by
  ext i j
  simp [affinePoly,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem affineDet_eval {S L : Type*} [CommRing S] [CommRing L]
    (f : S →+* L) (A B : Matrix (Fin 8) (Fin 8) S) (z : L) :
    (affinePoly A B).det.eval₂ f z=(A.map f+z • B.map f).det := by
  change (Polynomial.eval₂RingHom f z) (affinePoly A B).det=_
  rw [RingHom.map_det,RingHom.mapMatrix_apply,affinePoly_eval]

theorem affine_unit_at_root {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0)
    {A B : M8 (K:=K)} {A₀ B₀ : OddRuling.M 8}
    (hA : MatAt C A A₀) (hB : MatAt C B B₀)
    (hw : ∀ t : Fin 2, (A₀+(OddRuling.boundaryPoints t).1 • B₀).det≠0) :
    (A+c • B).det≠0 := by
  obtain ⟨hs,ht⟩ := normalized_regular C h
  obtain ⟨sr,hsj,hsm⟩ := hs
  obtain ⟨tr,htj,htm⟩ := ht
  obtain ⟨Ar,hAj,hAm⟩ := matrix_lift C hA
  obtain ⟨Br,hBj,hBm⟩ := matrix_lift C hB
  have hq := ne_of_at C (coefficients_regular C h).2.2 witness_q2_nonzero
  have hroot := actual_root o c d hq hl hz
  have hs' : (OddRuling.boundaryPoints 0).1+(OddRuling.boundaryPoints 1).1=
      -C.mark sr := by rw [hsm]; exact witness_sum
  have ht' : (OddRuling.boundaryPoints 0).1*(OddRuling.boundaryPoints 1).1=
      C.mark tr := by rw [htm]; exact witness_prod
  have hz' : c^2+C.emb sr*c+C.emb tr=0 := by rwa [hsj,htj]
  have htest (t : Fin 2) :
      (affinePoly Ar Br).det.eval₂ C.mark (OddRuling.boundaryPoints t).1≠0 := by
    rw [affineDet_eval,hAm,hBm]
    exact hw t
  have hn := BoundaryQuadraticRankTransfer.eval_nonzero_of_two_specializations
    C.emb C.mark C.inj sr tr (affinePoly Ar Br).det
    (OddRuling.boundaryPoints 0).1 (OddRuling.boundaryPoints 1).1
    hs' ht' (htest 0) (htest 1) c hz'
  rw [affineDet_eval,hAj,hBj] at hn
  exact hn

def leftJ (t : Fin 2) : OddRuling.M 8 :=
  OddRuling.leftRef.j0+(OddRuling.boundaryPoints t).1 • OddRuling.leftRef.j1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem leftJ_inverse : ∀ t : Fin 2, ∀ i j : Fin 8,
    (OddRuling.inv (OddRuling.cache (leftJ t))*leftJ t) i j=
      (1 : OddRuling.M 8) i j := by decide +kernel

theorem leftJ_nonzero (t : Fin 2) : (leftJ t).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (leftJ_inverse t))
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

theorem actual_leftJ_unit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0) :
    (refJ0 b l+c • refJ1 b l).det≠0 :=
  affine_unit_at_root C o h c d hl hz h.jl0 h.jl1 leftJ_nonzero

/-- Donor ratio at the same archived physical point, reconstructed
using the alternating pairing rather than unrelated donor samples. -/
def donorWitness (h : Fin 4) : OddRuling.M 8 :=
  OddRuling.cache ((OddRuling.Om*OddRuling.R h*
    OddRuling.inv (OddRuling.R 1)*OddRuling.inv OddRuling.Om).transpose)

def mixL (j : Fin 4) : F :=
  (OddRuling.mu*OddRuling.mix 0 j+OddRuling.mu^2*OddRuling.mix 1 j-OddRuling.mix 2 j)/(OddRuling.mu-OddRuling.ell)

def mixR (j : Fin 4) : F :=
  (-OddRuling.ell*OddRuling.mix 0 j-OddRuling.ell^2*OddRuling.mix 1 j+OddRuling.mix 2 j)/(OddRuling.mu-OddRuling.ell)

def donorA : OddRuling.M 8 :=
  (line0 OddRuling.em*mixR 3) • donorWitness 2-
    (line0 OddRuling.em*mixR 1) • donorWitness 3

def donorB : OddRuling.M 8 :=
  (mixL 3+line1 OddRuling.el OddRuling.em*mixR 3) • donorWitness 2-
    (mixL 1+line1 OddRuling.el OddRuling.em*mixR 1) • donorWitness 3

def donorAtRoot (t : Fin 2) : OddRuling.M 8 :=
  donorA+(OddRuling.boundaryPoints t).1 • donorB

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem donorAtRoot_inverse : ∀ t : Fin 2, ∀ i j : Fin 8,
    (OddRuling.inv (OddRuling.cache (donorAtRoot t))*donorAtRoot t) i j=
      (1 : OddRuling.M 8) i j := by decide +kernel

theorem donorAtRoot_nonzero (t : Fin 2) : (donorAtRoot t).det≠0 := by
  have h := congrArg Matrix.det (Matrix.ext (donorAtRoot_inverse t))
  rw [Matrix.det_mul,Matrix.det_one] at h
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

structure DonorAt (b : GraphBase K) (l m : K) : Prop where
  D2 : MatAt C (DonorCompatibility.normD (EtaArchive.actualSource b) 2) (donorWitness 2)
  D3 : MatAt C (DonorCompatibility.normD (EtaArchive.actualSource b) 3) (donorWitness 3)
  left1 : At C (mixLeft (EtaArchive.actualSource b) l m 1) (mixL 1)
  left3 : At C (mixLeft (EtaArchive.actualSource b) l m 3) (mixL 3)
  right1 : At C (mixRight (EtaArchive.actualSource b) l m 1) (mixR 1)
  right3 : At C (mixRight (EtaArchive.actualSource b) l m 3) (mixR 3)

theorem actual_donor_mix_unit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m)
    (hD : DonorAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0) :
    (donorMix (EtaArchive.actualSource b)
      (combined (EtaArchive.actualSource b) l m c d) 1).det≠0 := by
  let s := EtaArchive.actualSource b
  let a := mixLeft s l m 0
  let e := mixRight s l m 0
  let M := DonorCompatibility.normD s
  let A := (line0 e*mixRight s l m 3) • M 2-
    (line0 e*mixRight s l m 1) • M 3
  let B := (mixLeft s l m 3+line1 a e*mixRight s l m 3) • M 2-
    (mixLeft s l m 1+line1 a e*mixRight s l m 1) • M 3
  have he : e≠0 := (mix_nonzero o).2
  have hd : d=partner a e c := FiniteBoundaryCubic.boundary_coordinate _ _ _ _ he
    (by simpa [combined,a,e,mul_comm,add_assoc] using hl)
  have hline0 := ModularRegularAt.div C (ModularRegularAt.neg C
    (ModularRegularAt.one C)) h.e FiniteBoundaryCubic.witness_em_unit
  have hline1 := ModularRegularAt.div C (ModularRegularAt.neg C h.a)
    h.e FiniteBoundaryCubic.witness_em_unit
  have hA : MatAt C A donorA := matrix_sub C
    (matrix_smul C (ModularRegularAt.mul C hline0 hD.right3) hD.D2)
    (matrix_smul C (ModularRegularAt.mul C hline0 hD.right1) hD.D3)
  have hB : MatAt C B donorB := matrix_sub C
    (matrix_smul C (ModularRegularAt.add C hD.left3
      (ModularRegularAt.mul C hline1 hD.right3)) hD.D2)
    (matrix_smul C (ModularRegularAt.add C hD.left1
      (ModularRegularAt.mul C hline1 hD.right1)) hD.D3)
  have H := affine_unit_at_root C o h c d hl hz hA hB donorAtRoot_nonzero
  have hbind : donorMix s (combined s l m c d) 1=A+c • B := by
    rw [hd,partner_affine]
    simp only [donorMix,show (1 : Fin 2)≠0 by decide,if_false,combined]
    dsimp only [A,B,M]
    simp only [smul_sub,smul_smul,add_smul,sub_smul]
    module
  rw [hbind]
  exact H

theorem actual_odd1_unit {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : ReferenceAt C b l m)
    (hD : DonorAt C b l m) (c d : K)
    (hl : 1+combined (EtaArchive.actualSource b) l m c d 0=0)
    (hz : CubicReduction.eval (chartCoeff b l m) c d=0) :
    (affine (oddAffine (EtaArchive.actualSource b) v l m 1) c d).det≠0 := by
  let s := EtaArchive.actualSource b
  have hd := donorRefUnit b o.graph.physical o.donor
  have hS := S_unit s v l m (S_factor s v l m o.sum o.prod) o.shiftL o.shiftR
  have hI := congrArg Matrix.det (inv_right (S s v) hS)
  rw [Matrix.det_mul,Matrix.det_one] at hI
  have hInv : (inv (S s v)).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hI
    exact zero_ne_one hI
  have hL : (L s v).det≠0 := by
    rw [L,cache_eq,Matrix.det_mul]
    exact mul_ne_zero o.Qunit hInv
  rw [FiniteOddBoundary.finite_boundary_binding s v l m c d 1 hd hl,leadingNorm,
    Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hL
    (actual_donor_mix_unit C o h hD c d hl hz)) hd

end
end Brent.Paper2.Nonlinear.Receiving.FinalBoundaryUnits
