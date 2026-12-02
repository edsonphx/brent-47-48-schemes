import Brent.Paper2.Ambient.NormalSlice
import Brent.Paper2.Ambient.QuotientTransfer

/-! Actual ambient proof interface. The projected residual coefficient
matrix must have a unit normal minor, and the restricted equations
must generate the core ideal. These are independent certificate
obligations. In particular no rank equality alone proves this result. -/
namespace Brent.Paper2.Ambient.Elimination
open Closure NormalSlice

variable {k σ ν ι κ : Type} [CommRing k] [Fintype σ] [Fintype ν]
  [DecidableEq ν] [Fintype ι] [Fintype κ]

theorem normal_in_residual_ideal
    (f : ι → S (k:=k) (σ:=σ) (ν:=ν))
    (P : Matrix ν ι (S (k:=k) (σ:=σ) (ν:=ν)))
    (D : Matrix ν ν (S (k:=k) (σ:=σ) (ν:=ν)))
    (hD : IsUnit D.det)
    (hproj : P.mulVec f=D.mulVec (normal (k:=k) (σ:=σ) (ν:=ν))) :
    RingHom.ker (restrict (k:=k) (σ:=σ) (ν:=ν)) ≤ equationsIdeal f := by
  rw [ker_restrict]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact normal_mem_of_projected_residual f normal P D hD hproj i

set_option maxHeartbeats 2000000 in
noncomputable def eliminatedQuotient
    (f : ι → S (k:=k) (σ:=σ) (ν:=ν))
    (c : κ → MvPowerSeries σ k)
    (P : Matrix ν ι (S (k:=k) (σ:=σ) (ν:=ν)))
    (D : Matrix ν ν (S (k:=k) (σ:=σ) (ν:=ν)))
    (hD : IsUnit D.det)
    (hproj : P.mulVec f=D.mulVec (normal (k:=k) (σ:=σ) (ν:=ν)))
    (hmap : (equationsIdeal f).map (restrict (k:=k) (σ:=σ) (ν:=ν))=equationsIdeal c) :
    (S (k:=k) (σ:=σ) (ν:=ν) ⧸ equationsIdeal f) ≃+*
      (MvPowerSeries σ k ⧸ equationsIdeal c) :=
  QuotientTransfer.quotientEquiv (restrict (k:=k) (σ:=σ) (ν:=ν)) _ _
    (restrict_surjective (k:=k) (σ:=σ) (ν:=ν))
    (normal_in_residual_ideal f P D hD hproj) hmap

end Brent.Paper2.Ambient.Elimination
