import Brent.Paper2.MatrixScalarMap
import Brent.Paper2.Spectral.FixedTransferFamily
import Brent.Paper2.Spectral.FormalGraphRecovery

/-! Functoriality of the moving target and graph frame. This is
needed to construct the frame first on the two-parameter target
ring, then to recover it on the off-shell transfer chart. -/
namespace Brent.Paper2.Spectral.MovingTargetFunctor
open scoped BigOperators
open MvPowerSeries
open FormalQuadricGraph
open FormalSpectralRoots (Roots)
open QuadricOperatorFamily (scalar scalarUnit)
open BlockCoefficientMap (BM)
open GraphTransport

variable {R R' : Type*} [CommRing R] [CommRing R']

theorem map_smul (f : R →+* R') (r : R) (A : Matrix (Fin 8) (Fin 8) R) :
    (r • A).map f=f r • A.map f := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

theorem map_scalar (f : R →+* R') (r : R) :
    (scalar (I:=Fin 8) r).map f=scalar (f r) := by
  rw [scalar,scalar,map_smul,Matrix.map_one]

theorem map_unit_scalar_inv (f : R →+* R') (u : Rˣ) :
    ((↑(scalarUnit (I:=Fin 8) u)⁻¹ : Matrix (Fin 8) (Fin 8) R).map f)=
      (↑(scalarUnit (I:=Fin 8) (Units.map f.toMonoidHom u))⁻¹ :
        Matrix (Fin 8) (Fin 8) R') := by
  rw [QuadricOperatorFamily.scalarUnit_inv,QuadricOperatorFamily.scalarUnit_inv,map_scalar]
  rfl

theorem map_unit_scalar (f : R →+* R') (u : Rˣ) :
    ((scalarUnit (I:=Fin 8) u : Matrix (Fin 8) (Fin 8) R).map f)=
      (scalarUnit (I:=Fin 8) (Units.map f.toMonoidHom u) :
        Matrix (Fin 8) (Fin 8) R') := map_scalar f _

section Formal
variable {σ τ K : Type*} [Field K] [CharZero K] [Algebra Rat K]
    [Fintype σ] [Fintype τ]

noncomputable def mapTarget (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (d : Target (σ:=σ) (K:=K)) : Target (σ:=τ) (K:=K) where
  a := d.a.map f
  b := d.b.map f
  c := d.c.map f
  gamma := d.gamma.map f
  alpha := f d.alpha
  delta := f d.delta
  eta := f d.eta
  chi := f d.chi
  k := Units.map f.toMonoidHom d.k
  ab := by
    show d.a.map f*d.b.map f=d.b.map f*d.a.map f
    rw [← Matrix.map_mul,← Matrix.map_mul,d.ab.eq]
  ac := by
    show d.a.map f*d.c.map f=d.c.map f*d.a.map f
    rw [← Matrix.map_mul,← Matrix.map_mul,d.ac.eq]
  bc := by
    show d.b.map f*d.c.map f=d.c.map f*d.b.map f
    rw [← Matrix.map_mul,← Matrix.map_mul,d.bc.eq]
  parity_a := by
    rw [← Matrix.map_mul,← Matrix.map_mul,d.parity_a]
  parity_b := by
    rw [← Matrix.map_mul,← Matrix.map_mul,← MatrixScalarMap.map_neg,d.parity_b]
  parity_c := by
    rw [← Matrix.map_mul,← Matrix.map_mul,← MatrixScalarMap.map_neg,d.parity_c]
  grading_square := by rw [← Matrix.map_mul,d.grading_square,Matrix.map_one]
  quadric := by
    have h := congrArg (fun A : N (σ:=σ) (K:=K) => A.map f) d.quadric
    simpa only [Matrix.map_add,Matrix.map_mul,Matrix.map_one,Matrix.map_zero,
      map_smul,map_mul,map_sub,map_ofNat,Units.coe_map] using h

noncomputable def mapRoots (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (d : Target (σ:=σ) (K:=K)) (r : Roots d.eta d.chi d.k) :
    Roots (mapTarget f d).eta (mapTarget f d).chi (mapTarget f d).k where
  eps := Units.map f.toMonoidHom r.eps
  lam := Units.map f.toMonoidHom r.lam
  mu := Units.map f.toMonoidHom r.mu
  eps_square := by
    change f (r.eps : P)*f (r.eps : P)= -f d.eta
    rw [← map_mul,r.eps_square,map_neg]
  lam_square := by
    change f (r.lam : P)*f (r.lam : P)=
      -f (↑d.k⁻¹ : P)*f d.chi
    rw [← map_mul,r.lam_square,map_mul,map_neg]
  mu_square := by
    change f (r.mu : P)*f (r.mu : P)= -f (d.k : P)
    rw [← map_mul,r.mu_square,map_neg]

theorem target_mark (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (hf : constantCoeff.comp f=constantCoeff)
    (g : Fin 9) (d : Target (σ:=σ) (K:=K))
    (hd : FormalQuadricMark.AtMark g d) :
    FormalQuadricMark.AtMark g (mapTarget f d) := by
  have h (x : P (σ:=σ) (K:=K)) : constantCoeff (f x)=constantCoeff x :=
    DFunLike.congr_fun hf x
  have hm (A : N (σ:=σ) (K:=K)) : (A.map f).map constantCoeff=A.map constantCoeff := by
    ext i j; exact h _
  exact ⟨(hm d.a).trans hd.a,(hm d.b).trans hd.b,(hm d.c).trans hd.c,
    (hm d.gamma).trans hd.gamma,(h d.alpha).trans hd.alpha,(h d.delta).trans hd.delta,
    (h d.eta).trans hd.eta,(h d.chi).trans hd.chi,(h (d.k : P)).trans hd.k⟩

theorem map_S (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (d : Target (σ:=σ) (K:=K)) (r : Roots d.eta d.chi d.k) :
    BlockCoefficientMap.map f (S d r)=S (mapTarget f d) (mapRoots f d r) := by
  unfold S QuadricOperatorFamily.S GraphOperators.S
  rw [BlockCoefficientMap.map_block,MatrixScalarMap.map_neg,Matrix.map_mul,
    map_unit_scalar_inv]
  simp only [QuadricOperatorFamily.um,QuadricOperatorFamily.up,Matrix.map_add,
    Matrix.map_sub,MatrixScalarMap.map_neg,map_scalar,map_smul]
  rfl

theorem map_J (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (d : Target (σ:=σ) (K:=K)) :
    BlockCoefficientMap.map f (J d)=J (mapTarget f d) := by
  unfold J QuadricOperatorFamily.J GraphOperators.J
  rw [BlockCoefficientMap.map_block,Matrix.map_zero,Matrix.map_zero,
    Matrix.map_mul,MatrixScalarMap.map_neg,map_unit_scalar]
  rfl

theorem map_projectors (f : P (σ:=σ) (K:=K) →+* P (σ:=τ) (K:=K))
    (hf : ∀ x : K, f (C x)=C x)
    (d : Target (σ:=σ) (K:=K)) (r : Roots d.eta d.chi d.k) (i : JointProjectors.Label) :
    BlockCoefficientMap.map f (projectors d r i)=
      projectors (mapTarget f d) (mapRoots f d r) i := by
  rw [projectors,FormalJointProjectors.map_projectors,map_S,map_J,
    show f FormalSpectralRoots.half=FormalSpectralRoots.half from hf (1/2)]
  rfl

end Formal

section Frame
variable {K σ τ : Type*} [Field K] [CharZero K]
variable (q : JointProjectors.Label → BM (Fin 8) K) (t : Matrix (Fin 8) (Fin 8) K)

theorem map_movingFrame
    (f : MvPowerSeries (σ ⊕ Fin 16) K →+* MvPowerSeries (τ ⊕ Fin 16) K)
    (hf : ∀ x : K, f (C x)=C x)
    (p : JointProjectors.Label → BM (Fin 8) (MvPowerSeries (σ ⊕ Fin 16) K)) :
    BlockCoefficientMap.map f (MovingGraphChart.movingFrame q t p)=
      MovingGraphChart.movingFrame q t (fun i => BlockCoefficientMap.map f (p i)) := by
  have hc (A : BM (Fin 8) K) :
      BlockCoefficientMap.map f (MovingGraphChart.constB (σ:=σ) A)=
        MovingGraphChart.constB (σ:=τ) A := by
    ext i j : 1
    ext a b
    exact hf _
  rw [MovingGraphChart.movingFrame,MovingGraphChart.movingFrame,
    BlockCoefficientMap.map_mul,hc]
  congr 1
  unfold ProjectorTransport.transport
  change (BlockCoefficientMap.hom f) (∑ i,p i*MovingGraphChart.constB (σ:=σ) (q i))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change BlockCoefficientMap.map f (p i)*
    BlockCoefficientMap.map f (MovingGraphChart.constB (σ:=σ) (q i))=_
  rw [hc]

end Frame

end Brent.Paper2.Spectral.MovingTargetFunctor
