import Brent.Paper2.Nonlinear.RulingPolynomialJets
import Brent.Paper2.Nonlinear.AffineRulingJets
import Brent.Paper2.Nonlinear.MovingRulingRootJets

/-! Exact block Pfaffian adjugate transport along the moving root.
The adjugate is linear in alternating entries, even over dual numbers. -/
namespace Brent.Paper2.Nonlinear.Receiving.MovingPfaffianAdjugate
open PhysicalSource ActualOddRulingDegree ActualOddJetTransport
open FirstJetPath RulingPolynomialJets
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def blockAdj {R : Type*} [CommRing R] (a : Matrix (Fin 8) (Fin 8) R) :
    Matrix (Fin 8) (Fin 8) R :=
  fun i j => if i.val/4=j.val/4 then
    let k : Fin 4 → Fin 4 → R := fun u v =>
      a (Fin.ofNat 8 (4*(i.val/4)+u.val))
        (Fin.ofNat 8 (4*(i.val/4)+v.val))
    PfaffianAdjugate.adj (![k 0 1,k 0 2,k 0 3,k 1 2,k 1 3,k 2 3])
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else 0

theorem blockAdj_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : Matrix (Fin 8) (Fin 8) R) :
    (blockAdj a).map f=blockAdj (a.map f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockAdj,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Matrix.map_apply,Fin.ofNat]

theorem blockAdj_field (a : M8 (K:=K)) : blockAdj a=padj a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockAdj,padj,CubicBalance.block,SourceAlternating.entries,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,Fin.ofNat]

theorem padj_jet (a : PM (K:=K)) (x v : K) :
    matrixJet (padjPoly a) x v=blockAdj (matrixJet a x v) := by
  simp only [matrixJet_map]
  exact blockAdj_map (jetHom x v) a

theorem padj_product_jet (b : GraphBase K) (x v : K) :
    matrixJet (padjPoly (lPoly b*rPoly b)) x v=
      blockAdj (matrixJet (lPoly b) x v*matrixJet (rPoly b) x v) := by
  rw [padj_jet,matrixJet_mul]

theorem blockAdj_dj (a d : M8 (K:=K)) :
    blockAdj (dj a d)=dj (padj a) (padj d) := by
  rw [← blockAdj_field a,← blockAdj_field d]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply TrivSqZeroExt.ext <;>
    simp [blockAdj,dj,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Fin.ofNat]

theorem affine_jet (a d : M8 (K:=K)) (x v : K) :
    matrixJet (affinePoly a d) x v=dj (a+x • d) (v • d) := by
  unfold matrixJet
  rw [eval_affinePoly]
  congr 1
  ext i j
  simp [affinePoly,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Polynomial.derivative_add,Polynomial.derivative_mul]

theorem l_jet (b : GraphBase K) (x v : K) :
    matrixJet (lPoly b) x v=dj (ActualAffineInverse.Lfull b x)
      (v • ActualDonorDivision.Lrow b 1) := by
  rw [lPoly,affine_jet,← ActualAffineInverse.Lfull_affine]

theorem r_jet (b : GraphBase K) (x v : K) :
    matrixJet (rPoly b) x v=dj (PhysicalReference.refR b x)
      (v • R b.physical 1) := by
  rw [rPoly,affine_jet,PhysicalReference.refR,cache_eq]

theorem gs_jet (b : GraphBase K) (x v : K) (h : Fin 2) :
    matrixJet (gsPoly b h) x v=dj (Gslice b x h)
      ((v • ActualDonorDivision.Lrow b 1)*R b.physical (ActualNumerators.oddIndex h)) := by
  rw [gsPoly,matrixJet_mul,l_jet,matrixJet_const,dj_mul,mul_zero,zero_add,Gslice]

/-- Exact derivative of the actual Gram Pfaffian adjugate. -/
theorem gram_adjugate_jet (b : GraphBase K) (x v : K) :
    matrixJet (padjPoly (lPoly b*rPoly b)) x v=
      dj (padj (ActualAffineInverse.Lfull b x*PhysicalReference.refR b x))
        (padj (ActualAffineInverse.Lfull b x*(v • R b.physical 1)+
          (v • ActualDonorDivision.Lrow b 1)*PhysicalReference.refR b x)) := by
  rw [padj_product_jet,l_jet,r_jet,dj_mul,blockAdj_dj]

end
end Brent.Paper2.Nonlinear.Receiving.MovingPfaffianAdjugate
