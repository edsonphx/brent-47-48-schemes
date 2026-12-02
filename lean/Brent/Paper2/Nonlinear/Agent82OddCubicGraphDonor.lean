import Brent.Paper2.Nonlinear.Agent82OddCubicGraphRemainder
import Brent.Paper2.Nonlinear.ActualAffineInverse

/-! The donor-only part of the graph cubic odd commutator cancels in the
actual physical donor algebra. This does not assert cancellation of the
receiver-only or mixed pieces. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent82OddCubicGraph
open PhysicalSource PhysicalReference ActualAffineInverse
open ActualDonorCancellation ActualDonorDivision
open DonorCompatibility (commute_smul commute_one commute_inverse)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def donorMiddle (b : GraphBase K) (m : K) : M8 :=
  inv (D b.physical 1)*inv (shift (X b) m)

theorem graph_donor_middle (b : GraphBase K) (u : UnitOpen b.physical)
    (l m : K) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0)
    (hm : (shift (X b) m).det≠0)
    (hL : (Lfull b l).det≠0) :
    donorMiddle b m*refU b l=1 := by
  have hU : refU b l=shift (X b) m*D b.physical 1 := by
    rw [Agent36GraphClosure.graph_U b u hd l m hs hp hL,shift,
      Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,donor_zero b hd]
  rw [hU,donorMiddle]
  calc
    _ = inv (D b.physical 1)*
        (inv (shift (X b) m)*shift (X b) m)*D b.physical 1 := by noncomm_ring
    _ = _ := by rw [inv_left _ hm,mul_one,inv_left _ hd]

theorem graph_J1_donor (b : GraphBase K) (u : UnitOpen b.physical)
    (l m : K) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hd : (D b.physical 1).det≠0)
    (hm : (shift (X b) m).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0)
    (hR : (refR b l).det≠0) (hL : (Lfull b l).det≠0) :
    refJ1 b l=refB b l • donorMiddle b m := by
  have hAR : refA b l*refR b l=refU b l := by
    rw [refA,cache_eq,mul_assoc,reference_inverse_left b l hR,mul_one]
  have hmid : donorMiddle b m*(refA b l*refR b l)=1 := by
    rw [hAR]
    exact graph_donor_middle b u l m hs hp hd hm hL
  rw [refJ1,cache_eq]
  exact AffineReferenceInverse.J1_of_unit _ _ _ _ _ _
    (actual_quadratic b u l hd hc hr hR hL)
    (reference_inverse b l hR) hmid

/-- All four raw donor slices commute through the other-root resolvent.
This is a consequence of the exact normalized physical donor algebra. -/
theorem donor_middle_word (b : GraphBase K) (u : UnitOpen b.physical)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0) (m : K)
    (hm : (shift (X b) m).det≠0) (i j : Fin 4) :
    D b.physical i*donorMiddle b m*D b.physical j=
      D b.physical j*donorMiddle b m*D b.physical i := by
  let N (k : Fin 4) := D b.physical k*inv (D b.physical 1)
  let B := shift (X b) m
  have hX (k : Fin 4) : Commute (N k) (X b) := by
    simpa only [N,X,cache_eq] using
      DonorAlgebra.physical_commutes b.physical u hδ k 0
  have hN (k : Fin 4) : Commute (N k) (inv B) := by
    apply commute_inverse _ _ hm
    change Commute (N k) (shift (X b) m)
    rw [shift]
    exact (hX k).add_right (commute_smul _ _ m (commute_one _))
  have he (k : Fin 4) : D b.physical k=N k*D b.physical 1 := by
    unfold N
    rw [mul_assoc,inv_left _ hd,mul_one]
  calc
    _ = N i*inv B*N j*D b.physical 1 := by
      rw [he j]
      dsimp only [N,B,donorMiddle]
      noncomm_ring
    _ = inv B*(N i*N j)*D b.physical 1 := by
      rw [(hN i).eq]
      noncomm_ring
    _ = inv B*(N j*N i)*D b.physical 1 := by
      have h : N i*N j=N j*N i :=
        (DonorAlgebra.physical_commutes b.physical u hδ i j).eq
      rw [h]
    _ = N j*inv B*N i*D b.physical 1 := by
      rw [← (hN j).eq]
      noncomm_ring
    _ = _ := by
      rw [he i]
      dsimp only [N,B,donorMiddle]
      noncomm_ring

theorem graph_J1_donor_word (b : GraphBase K) (u : UnitOpen b.physical)
    (l m : K) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0)
    (hm : (shift (X b) m).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0)
    (hR : (refR b l).det≠0) (hL : (Lfull b l).det≠0)
    (i j : Fin 4) :
    D b.physical i*refJ1 b l*D b.physical j=
      D b.physical j*refJ1 b l*D b.physical i := by
  rw [graph_J1_donor b u l m hs hp hd hm hc hr hR hL]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  rw [donor_middle_word b u hδ hd m hm i j]

def frozenDonor (b : GraphBase K) (m : K) (h : Fin 2) : M8 :=
  m • Ba b h-Bc b h

theorem frozen_donor_cubic_zero (b : GraphBase K) (u : UnitOpen b.physical)
    (l m : K) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0)
    (hm : (shift (X b) m).det≠0)
    (hc : SourceAlternating.cgDen b.physical≠0)
    (hr : b.r≠0)
    (hR : (refR b l).det≠0) (hL : (Lfull b l).det≠0) :
    frozenDonor b m 0*refJ1 b l*frozenDonor b m 1-
      frozenDonor b m 1*refJ1 b l*frozenDonor b m 0=0 := by
  have h := graph_J1_donor_word b u l m hs hp hδ hd hm hc hr hR hL 3 2
  simp only [frozenDonor,Ba,Bc,fullMix,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_add,smul_sub,smul_smul,h]
  module

end
end Brent.Paper2.Nonlinear.Receiving.Agent82OddCubicGraph
