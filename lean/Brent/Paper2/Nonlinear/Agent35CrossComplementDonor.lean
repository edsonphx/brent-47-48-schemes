import Brent.Paper2.Nonlinear.Agent35CrossComplementGaugeAlgebra
import Brent.Paper2.Nonlinear.ActualOddInfinity

/-! Donor commutation in the actual fixed physical gauge and
the pure-axis cubic numerator. This is independent of the
remaining C195-E scalar complementary-edge coefficient identity. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource ActualDonorCancellation ActualDonorDivision ActualNumerators
open ActualOddInfinity ActualMixedCubic CubicBalance
open ActualCrossReduction Agent26CrossBoundary
open PhysicalReference (refR refU refJ0 refJ1 refB)
open DonorCompatibility (commute_smul commute_one commute_inverse normD)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem fullMix_norm_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0)
    (a : M2 (K:=K)) (h : Fin 2) :
    Commute (X b) (fullMix b a h*inv (D b.physical 1)) := by
  have h2 : Commute (X b) (D b.physical 2*inv (D b.physical 1)) := by
    simpa only [X,cache_eq] using DonorAlgebra.physical_commutes b.physical u hdelta 0 2
  have h3 : Commute (X b) (D b.physical 3*inv (D b.physical 1)) := by
    simpa only [X,cache_eq] using DonorAlgebra.physical_commutes b.physical u hdelta 0 3
  fin_cases h <;>
    simp only [fullMix,Matrix.add_mul,Matrix.smul_mul] <;>
    exact (commute_smul _ _ _ h2).add_right (commute_smul _ _ _ h3)

theorem fixedV_commute (b : GraphBase K) (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0) (y : K) (h : Fin 2) :
    Commute (X b) (fixedV b y h) := by
  have hE : Commute (X b) (E b h*inv (D b.physical 1)) :=
    fullMix_norm_commute b u hdelta _ h
  have hBa : Commute (X b) (Ba b h*inv (D b.physical 1)) :=
    fullMix_norm_commute b u hdelta _ h
  unfold fixedV V
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,mul_assoc]
  exact (((commute_smul _ _ _ hE).add_right hBa).add_right
    (commute_smul _ _ _ hE)).sub_right ((Commute.refl _).mul_right hE)

theorem fixedV_shift_inverse (b : GraphBase K) (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0)
    (x y : K) (h : Fin 2) (hx : (shift (X b) x).det≠0) :
    Commute (fixedV b y h) (inv (shift (X b) x)) := by
  apply commute_inverse _ _ hx
  exact ((fixedV_commute b u hdelta y h).symm).add_right
    (commute_smul _ _ _ (commute_one _))

theorem blockAt_left_even (A B : M8 (K:=K)) (ha : even A)
    (g k : Fin 2) :
    blockAt (A*B) g k=block A g*blockAt B g k := by
  change blockAt (A*B) g k=blockAt A g g*blockAt B g k
  rw [blockAt_mul]
  fin_cases g
  · rw [off_zero A ha 0 1 (by decide),zero_mul,add_zero]
  · rw [off_zero A ha 1 0 (by decide),zero_mul,zero_add]

theorem blockAt_right_even (A B : M8 (K:=K)) (hb : even B)
    (g k : Fin 2) :
    blockAt (A*B) g k=blockAt A g k*block B k := by
  change blockAt (A*B) g k=blockAt A g k*blockAt B k k
  rw [blockAt_mul]
  fin_cases k
  · rw [off_zero B hb 1 0 (by decide),mul_zero,add_zero]
  · rw [off_zero B hb 0 1 (by decide),mul_zero,zero_add]

theorem actual_mixV (b : GraphBase K) (h g k : Fin 2) (y : K) :
    mixV (actualAxisData b h g k) y=blockAt (fixedV b y h) g k := by
  change blockAt (fixedV b 0 h) g k +
    y • blockAt (E b h*inv (D b.physical 1)) g k =
      blockAt (fixedV b y h) g k
  rw [fixedV_affine b y h] <;> rfl

theorem actual_intertwiner {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h g k : Fin 2) :
    mixV (actualAxisData b h g k) m*
      inv (shiftedR (actualAxisData b h g k) l)=
      inv (shifted (actualAxisData b h g k) l)*
        mixV (actualAxisData b h g k) m := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have he := shift_even b hd l
  have hi := even_inv he o.shiftL
  have hh := congrArg (fun A : M8 (K:=K) => blockAt A g k)
    (fixedV_shift_inverse b o.graph.physical o.donor l m h o.shiftL).eq
  rw [blockAt_right_even _ _ hi,blockAt_left_even _ _ hi] at hh
  rw [actual_mixV]
  change blockAt (fixedV b m h) g k*
      inv (block (X b) k+l • (1 : M4 (K:=K)))=
      inv (block (X b) g+l • (1 : M4 (K:=K)))*
        blockAt (fixedV b m h) g k
  rw [← shifted_block,← shifted_block,block_inv _ he o.shiftL k,
    block_inv _ he o.shiftL g]
  exact hh

def oddDonorAxis (b : GraphBase K) (l m : K) (h : Fin 2) : M8 :=
  (m-l)⁻¹ • (Q b*inv (shift (X b) l)*V b m h)

theorem axisT_split {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2)
    (href : (ActualDonorDivision.Lrow b 1).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    axisT b v l m h =
      mixLeft (EtaArchive.actualSource b) l m 0 •
        R b.physical (oddIndex h)+oddDonorAxis b l m h := by
  unfold axisT oddCoefficient
  rw [← tf_fullMix]
  rw [left_cancellation b o.graph v l m h
    (donorRefUnit b o.graph.physical o.donor) href o.r he
    (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod) o.shiftL o.shiftR] <;> rfl

theorem oddDonorAxis_binding {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (h : Fin 2) :
    oddDonorAxis b l m h=(m-l)⁻¹ • (fixedV b m h*refU b l) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hV := fixedV_shift_inverse b o.graph.physical o.donor l m h o.shiftL
  have hVX := (fixedV_commute b o.graph.physical o.donor m h).symm
  have hQ : Commute (fixedV b m h) (Q b) := by
    rw [Q,cache_eq]
    exact ((hVX.mul_right hVX).sub_right
      (commute_smul _ _ _ hVX)).sub_right
      (commute_smul _ _ _ (commute_one _))
  have hE : fixedV b m h*D b.physical 1=V b m h := by
    rw [fixedV,mul_assoc,inv_left _ hd,mul_one]
  rw [oddDonorAxis,refU_binding b o.graph.physical hd l o.gramL o.shiftL]
  congr 1
  calc
    _ = Q b*inv (shift (X b) l)*(fixedV b m h*D b.physical 1) := by rw [hE]
    _ = Q b*(inv (shift (X b) l)*fixedV b m h)*D b.physical 1 := by noncomm_ring
    _ = _ := by rw [← hV.eq]; rw [← mul_assoc,← mul_assoc,← hQ.eq]; noncomm_ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
