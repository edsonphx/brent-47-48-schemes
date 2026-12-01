import Brent.Paper2.Geometry.AbsolutePencilCommutation
import Brent.Paper2.Geometry.AnchoredRecovery
import Brent.Paper2.Geometry.CoreAggregatePullback
import Brent.Paper2.Spectral.Marked.Recover0
import Brent.Paper2.Spectral.Marked.Recover1

/-! Recover all ordered rank-one factors over the single actual marked
root cover. The construction uses the eight diagonal coefficients of
each slice, not a numerical eigenvector or a rank-one tensor oracle. -/
namespace Brent.Paper2.Geometry.AbsoluteOrderedRecovery
open scoped BigOperators
open AbsoluteMarkedSpectra AbsoluteJointCover
open MarkedSpectral
open Core AbsoluteAggregates
noncomputable section
variable {hr : Residual.ActualPhysicalClosure.ReceivingCompatible}
variable (c : Cover hr)

def scalar : Rat →+* c.R := c.f.comp (algebraMap Rat A)

theorem scalar_mark (q : Rat) : c.residue (scalar c q)=q := by
  rw [scalar,RingHom.comp_apply,c.residue_base]
  exact (rho hr).commutes q

def S (g : Fin 2) (k : Fin 8) : M c.R := (slice g k).map c.f
def G (g : Fin 2) : M c.R := (generator g).map c.f
def V (g : Fin 2) : (M c.R)ˣ := (AbsoluteJointCover.reference_unit hr c g).unit

theorem V_val (g : Fin 2) : (V c g : M c.R)=(ref g).map c.f :=
  (AbsoluteJointCover.reference_unit hr c g).unit_spec

def markedV (g : Fin 2) : (M Rat)ˣ := if g=0 then refUnit0 else refUnit1

theorem V_mark (g : Fin 2) : (V c g : M c.R).map c.residue=(markedV g : M Rat) := by
  rw [V_val]
  have he : ((ref g).map c.f).map c.residue=(ref g).map (rho hr).toRingHom := by
    ext i j
    exact c.residue_base _
  rw [he,ref_mark hr]
  fin_cases g <;> rfl

theorem unit_inv_map {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (u : (M R)ˣ) (v : (M T)ˣ)
    (h : (u : M R).map f=(v : M T)) :
    (↑u⁻¹ : M R).map f=(↑v⁻¹ : M T) := by
  have hu : Units.map (RingHom.mapMatrix f).toMonoidHom u=v := by
    apply Units.ext
    exact h
  exact congrArg (fun z : (M T)ˣ => (↑z⁻¹ : M T)) hu

theorem Vinv_mark (g : Fin 2) :
    (↑(V c g)⁻¹ : M c.R).map c.residue=(↑(markedV g)⁻¹ : M Rat) :=
  unit_inv_map c.residue _ _ (V_mark c g)

theorem frameInv_mark (g : Fin 2) :
    (↑(c.frame g)⁻¹ : M c.R).map c.residue=(↑(eigenUnit g)⁻¹ : M Rat) :=
  unit_inv_map c.residue _ _ (c.frame_mark g)

theorem S_mark (g : Fin 2) (k : Fin 8) : (S c g k).map c.residue=markSlice g k := by
  rw [← slice_mark hr g k]
  ext i j
  exact c.residue_base _

/-- The adjugate polynomial identity descends to normalized slices in
the marked cover by cancellation of its actual unit determinant. -/
theorem normalized_commutes (g : Fin 2) (k : Fin 8) :
    Commute (G c g) (S c g k*(↑(V c g)⁻¹ : M c.R)) := by
  let d := ((ref g).map c.f).det
  let J := (↑(V c g)⁻¹ : M c.R)
  have hd : IsUnit d := Matrix.isUnit_iff_isUnit_det.mp (AbsoluteJointCover.reference_unit hr c g)
  have hJ : ((ref g).map c.f).adjugate=d • J := by
    calc
      _ = (((ref g).map c.f).adjugate*((ref g).map c.f))*J := by
        rw [mul_assoc,← V_val c g]
        simp [J]
      _ = _ := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
  have he := congrArg (fun H : M A => H.map c.f)
    (AbsolutePencilCommutation.raw_commutes hr g k).eq
  simp only [Matrix.map_mul,Matrix.adjugate_map,hJ,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul] at he
  have h : Commute ((num g).map c.f*J) (S c g k*J) := by
    show _*_= _*_
    ext i j
    apply (hd.mul hd).mul_left_cancel
    exact congrFun (congrFun he i) j
  have hG : G c g=scalar c ((refMark g).det⁻¹) •
      (d • ((num g).map c.f*J)) := by
    rw [G,generator,Matrix.map_smul,Matrix.map_mul,Matrix.adjugate_map,hJ,
      Matrix.mul_smul]
    rfl
  rw [hG]
  show _*_= _*_
  simp only [Matrix.smul_mul,Matrix.mul_smul,h.eq]

def D (g : Fin 2) (k : Fin 8) : M c.R :=
  (↑(c.frame g)⁻¹ : M c.R)*(S c g k*(↑(V c g)⁻¹ : M c.R))*
    (c.frame g : M c.R)
def coeffs (g : Fin 2) : M c.R := fun k s => D c g k s s
def rightBasis (g : Fin 2) : M c.R :=
  (↑(c.frame g)⁻¹ : M c.R)*(V c g : M c.R)

theorem S_factor (g : Fin 2) (k : Fin 8) :
    S c g k=(c.frame g : M c.R)*Matrix.diagonal (coeffs c g k)*rightBasis c g := by
  have h := Spectral.conjugate_diagonal (c.frame g) (G c g)
    (S c g k*(↑(V c g)⁻¹ : M c.R)) (c.roots g)
    (c.separated g) (c.diagonalize g) (normalized_commutes c g k)
  change D c g k=Matrix.diagonal (coeffs c g k) at h
  rw [← h]
  unfold D rightBasis
  symm
  calc
    _ = ((c.frame g : M c.R)*(↑(c.frame g)⁻¹ : M c.R))*S c g k*
        (↑(V c g)⁻¹ : M c.R)*
        ((c.frame g : M c.R)*(↑(c.frame g)⁻¹ : M c.R))*(V c g : M c.R) := by
          noncomm_ring
    _ = _ := by simp [mul_assoc]

def rawSlice (g : Fin 2) (k : Fin 8) : M c.R :=
  fun i j => c.f (entry g k i j)

def F0 : M c.R := frame0.map (scalar c)
def F1 : M c.R := frame1.map (scalar c)
def F2 : M c.R := frame2.map (scalar c)
def I0 : M c.R := frameInv0.map (scalar c)
def I1 : M c.R := frameInv1.map (scalar c)
def I2 : M c.R := frameInv2.map (scalar c)

theorem F0I0 : F0 c*I0 c=1 := by
  simpa only [F0,I0,Matrix.map_mul,Matrix.map_one] using
    congrArg (fun A : M Rat => A.map (scalar c)) frameUnit0.val_inv
theorem F1I1 : F1 c*I1 c=1 := by
  simpa only [F1,I1,Matrix.map_mul,Matrix.map_one] using
    congrArg (fun A : M Rat => A.map (scalar c)) frameUnit1.val_inv
theorem I2F2 : I2 c*F2 c=1 := by
  simpa only [F2,I2,Matrix.map_mul,Matrix.map_one] using
    congrArg (fun A : M Rat => A.map (scalar c)) frameUnit2.inv_val

theorem S_raw (g : Fin 2) (k : Fin 8) :
    S c g k=I1 c*(∑ l : Fin 8,I0 c k l • rawSlice c g l)*(I2 c).transpose := by
  simp only [S,slice,Matrix.map_mul,Matrix.map_sum,Matrix.map_smul,
    Matrix.map_apply,scalar,I0,I1,I2,rawSlice,Matrix.transpose_apply]
  rfl

theorem restored_slice (g : Fin 2) (l : Fin 8) :
    rawSlice c g l=∑ k : Fin 8,F0 c l k • (F1 c*S c g k*(F2 c).transpose) := by
  have ht : (I2 c).transpose*(F2 c).transpose=1 := by
    rw [← Matrix.transpose_mul]
    have hh : F2 c*I2 c=1 := by
      simpa only [F2,I2,Matrix.map_mul,Matrix.map_one] using
        congrArg (fun A : M Rat => A.map (scalar c)) frameUnit2.val_inv
    rw [hh,Matrix.transpose_one]
  have h (k : Fin 8) :
      F1 c*S c g k*(F2 c).transpose=∑ t : Fin 8,I0 c k t • rawSlice c g t := by
    rw [S_raw]
    calc
      _ = (F1 c*I1 c)*(∑ t : Fin 8,I0 c k t • rawSlice c g t)*
          ((I2 c).transpose*(F2 c).transpose) := by noncomm_ring
      _ = _ := by rw [F1I1,ht,one_mul,mul_one]
  simp only [h,smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hh (t : Fin 8) : (∑ k : Fin 8,F0 c l k*I0 c k t)=if l=t then 1 else 0 := by
    have he := congrFun (congrFun (F0I0 c) l) t
    simpa only [Matrix.mul_apply,Matrix.one_apply] using he
  simp [hh]

def rawFirst (g : Fin 2) : M c.R := F0 c*coeffs c g
def rawSecond (g : Fin 2) : M c.R := F1 c*(c.frame g : M c.R)
def rawThird (g : Fin 2) : M c.R := rightBasis c g*(F2 c).transpose

theorem raw_factor (g : Fin 2) (k : Fin 8) :
    rawSlice c g k=rawSecond c g*Matrix.diagonal (rawFirst c g k)*rawThird c g := by
  rw [restored_slice]
  simp only [S_factor,rawFirst,rawSecond,rawThird]
  have he (l : Fin 8) :
      F1 c*((c.frame g : M c.R)*Matrix.diagonal (coeffs c g l)*rightBasis c g)*
        (F2 c).transpose =
      (F1 c*(c.frame g : M c.R))*Matrix.diagonal (coeffs c g l)*
        (rightBasis c g*(F2 c).transpose) := by noncomm_ring
  simp only [he,← Matrix.smul_mul,← Matrix.mul_smul,
    ← Finset.sum_mul,← Matrix.mul_sum]
  congr 2
  ext i j
  by_cases hij : i=j
  · subst j
    simp [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  · simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hij,hij]

/-- The raw factors multiply to the actual ordered aggregate entry.
The next normalization only changes the individual scalings. -/
theorem raw_factor_entry (g : Fin 2) (k i j : Fin 8) :
    c.f (entry g k i j)=∑ s : Fin 8,
      rawFirst c g k s*rawSecond c g i s*rawThird c g s j := by
  change rawSlice c g k i j=_
  rw [raw_factor]
  exact Spectral.diagonal_factor_expansion (rawSecond c g) (rawThird c g)
    (rawFirst c g k) i j

end
end Brent.Paper2.Geometry.AbsoluteOrderedRecovery
