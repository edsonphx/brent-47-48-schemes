import Brent.Paper2.Nonlinear.ParityFactors

/-! Compare the original section numerator/denominator with the
transformed parity factors. This is a cross-multiplied identity
over the full rational base, before any graph restriction. -/
namespace Brent.Paper2.Nonlinear.OriginalFrames
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def mode : Fin 3 → Brent.Mode := ![.u,.v,.w]

noncomputable def sectionEval (v : Moduli K) :
    MvPolynomial (Fin 5) Rat →+* K :=
  MvPolynomial.eval₂Hom (algebraMap Rat K) (sectionBase v)

theorem sectionEval_reduced (v : Moduli K) (u : UnitOpen v) :
    sectionEval v = MvPolynomial.eval₂Hom (algebraMap Rat K)
      (![n v/(d v*e v),v.a,v.b,v.c,-d v/(v.b*v.r^2)] : Fin 5 → K) := by
  unfold sectionEval
  rw [sectionBase_reduced v u]

def slot (g : Fin 2) (s : Fin 8) (m : Fin 3) (i : Fin 8) : Core.FactorSlot :=
  (groups g s,mode m,i)

theorem mode_index (m : Fin 3) : ActualCore.modeIndex (mode m)=m.val := by
  fin_cases m <;> rfl

end Brent.Paper2.Nonlinear.OriginalFrames
