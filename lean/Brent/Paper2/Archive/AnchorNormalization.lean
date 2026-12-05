import Brent.Paper2.Archive.ActualOffshellTransport
import Brent.Paper2.Archive.Ambient.Differential

/-! The two unit anchors per term are restored after any transport.
The third rescaling is forced by the product-one condition.
The equality is exact in the coefficient ring, including nilpotents. -/
namespace Brent.Paper2.Archive.AnchorNormalization
open QRingTransportFactors QRingTransportFlow
open Brent.Paper2.Ambient QSeriesRational PowerSeries
open scoped BigOperators

variable {R : Type*} [CommRing R]
abbrev Tuple (R : Type*) := Fin 16 → Fin 3 → Fin 8 → R

def aggregate (z : Tuple R) (e : TransportCheck.Equation) : R :=
  ∑ s : Fin 16,z s 0 e.1*z s 1 e.2.1*z s 2 e.2.2

def rescale (z : Tuple R) (a b : Fin 16 → Rˣ) : Tuple R :=
  fun s m i => if m=0 then (a s : R)*z s m i
    else if m=1 then (b s : R)*z s m i
    else (↑(a s)⁻¹ : R)*(↑(b s)⁻¹ : R)*z s m i

theorem aggregate_rescale (z : Tuple R) (a b : Fin 16 → Rˣ)
    (e : TransportCheck.Equation) : aggregate (rescale z a b) e=aggregate z e := by
  unfold aggregate
  apply Finset.sum_congr rfl
  intro s _
  simp only [rescale,Fin.zero_ne_one,if_true,if_false,show (1 : Fin 3)≠0 by decide,
    show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide]
  calc
    _ = ((a s : R)*(↑(a s)⁻¹ : R))*((b s : R)*(↑(b s)⁻¹ : R))*
        (z s 0 e.1*z s 1 e.2.1*z s 2 e.2.2) := by ring
    _ = _ := by simp

noncomputable def multiplier (x y : R) (hx : IsUnit x) (hy : IsUnit y) : Rˣ :=
  hy.unit*hx.unit⁻¹

theorem multiplier_binding (x y : R) (hx : IsUnit x) (hy : IsUnit y) :
    (multiplier x y hx hy : R)*x=y := by
  rw [← hx.unit_spec,← hy.unit_spec]
  simp [multiplier,mul_assoc]

theorem normalize (z : Tuple R) (i j : Fin 16 → Fin 8)
    (v w : Fin 16 → R)
    (hz0 : ∀ s,IsUnit (z s 0 (i s))) (hz1 : ∀ s,IsUnit (z s 1 (j s)))
    (hv : ∀ s,IsUnit (v s)) (hw : ∀ s,IsUnit (w s)) :
    ∃ z' : Tuple R,
      (∀ s,z' s 0 (i s)=v s) ∧ (∀ s,z' s 1 (j s)=w s) ∧
      (∀ e,aggregate z' e=aggregate z e) := by
  let a := fun s => multiplier (z s 0 (i s)) (v s) (hz0 s) (hv s)
  let b := fun s => multiplier (z s 1 (j s)) (w s) (hz1 s) (hw s)
  refine ⟨rescale z a b,?_,?_,aggregate_rescale z a b⟩
  · intro s
    exact multiplier_binding _ _ _ _
  · intro s
    exact multiplier_binding _ _ _ _

end Brent.Paper2.Archive.AnchorNormalization
