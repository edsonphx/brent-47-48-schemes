import Brent.Paper2.Nonlinear.Agent60CrossRulingDetTransport

/-! Exact companion-root reduction in the square-zero ring. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
open PhysicalSource CubicBalance Agent26CrossBoundary Agent35CrossComplement
open FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def constantHom : K →+* DualNumber K where
  toFun := constantJet
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> simp [constantJet]
  map_mul' a b := by
    apply TrivSqZeroExt.ext <;>
      simp [constantJet,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,smul_eq_mul]

def dualBilinear (d : AxisData K) (x y : DualNumber K) :
    Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  dj (b00 d) 0+x • dj (b10 d) 0+y • dj (b01 d) 0+
    (x*y) • dj (b11 d) 0

def dualAdjQuadratic (d : AxisData K) (y : DualNumber K) :
    Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  dj (c0 d) 0+y • dj (c1 d) 0+y^2 • dj (c2 d) 0

/-- Exact coefficient expansion over dual numbers. -/
theorem dual_mobius (d : AxisData K) (p n x dx : K)
    (y : DualNumber K)
    (hy : (1+constantJet p*(⟨x,dx⟩ : DualNumber K))*y=
      constantJet n-⟨x,dx⟩)
    (hea : d.ea+p*d.ec=0) :
    commonJet d p n x dx=
      (1+constantJet p*(⟨x,dx⟩ : DualNumber K)) •
        (dualBilinear d ⟨x,dx⟩ y+
          (constantJet d.ec-(⟨x,dx⟩ : DualNumber K)*constantJet d.ea) •
            dualAdjQuadratic d y) := by
  let e : K →+* DualNumber K := constantHom
  let Xj : DualNumber K := ⟨x,dx⟩
  have hh : (1+e p*Xj)*y=e n-Xj := hy
  have hyy : (1+e p*Xj)^2*y^2=(e n-Xj)^2 := by
    rw [← hh]
    ring
  have hEa : e d.ea= -(e p*e d.ec) := by
    have h : d.ea= -(p*d.ec) := by linear_combination hea
    rw [h,map_neg,map_mul]
  ext i j
  change e (coeff0 d n i j)+Xj*e (coeff1 d p n i j)+
    Xj^2*e (coeff2 d p i j)=
    (1+e p*Xj)*(e (b00 d i j)+Xj*e (b10 d i j)+
      y*e (b01 d i j)+(Xj*y)*e (b11 d i j)+
      (e d.ec-Xj*e d.ea)*(e (c0 d i j)+y*e (c1 d i j)+
        y^2*e (c2 d i j)))
  simp only [coeff0,coeff1,coeff2,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,map_add,map_sub,map_mul,map_pow,map_ofNat,hEa]
  linear_combination
    -(e (b01 d i j)+Xj*e (b11 d i j)+e d.ec*(1+e p*Xj)*e (c1 d i j))*hh-
    e d.ec*e (c2 d i j)*hyy

theorem physical_common_mobius (b : GraphBase K) (h g : Fin 2) (l m : K)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      rulingRatio b*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0) :
    physicalCommonJet b h g l m=
      movingDen (rulingRatio b) l m •
        (dualBilinear (actualAxisData b h g (CrossPolynomialOperator.other g))
          (rootJet (rulingRatio b) l m) (rootJet (rulingRatio b) m l)+
          (constantJet (actualAxisData b h g (CrossPolynomialOperator.other g)).ec-
            rootJet (rulingRatio b) l m*
              constantJet (actualAxisData b h g (CrossPolynomialOperator.other g)).ea) •
            dualAdjQuadratic (actualAxisData b h g (CrossPolynomialOperator.other g))
              (rootJet (rulingRatio b) m l)) := by
  exact dual_mobius _ _ _ _ _ _
    (rootJet_mobius b (rulingRatio b) l m hne hs hp) hea

end
end Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
