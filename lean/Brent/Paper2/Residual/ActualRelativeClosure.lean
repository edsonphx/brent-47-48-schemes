import Brent.Paper2.Spectral.ActualRelativeMembership
import Brent.Paper2.Residual.Close84
import Brent.Paper2.Residual.RationalAnchorPhysical

/-! The actual rank-84 residual elimination in one local ring.
All marked coefficient matrices are the rational constructions
from the u=1 source, rather than supplied integer minors. The nine
all-orders spectral membership charts feed directly into the stack.
This is the relative-closure implication, with the formal charts
and physical pullback explicitly stated as its remaining inputs. -/
namespace Brent.Paper2.Residual.ActualRelativeClosure
open scoped BigOperators
open MvPowerSeries
open RationalAnchor
open Spectral.ActualRelativeMembership
open RelativeClosure MixedStack

def rowPair (i : Fin 576) : Fin 9 × Fin 64 :=
  (⟨i.val/64,by have h := i.isLt; omega⟩,Fin.ofNat 64 i.val)
def stackRows (i : Fin 84) : Fin 9 × Fin 64 :=
  rowPair (minorRows i)

theorem Q_entry (i : Fin 576) (j : Fin 84) :
    Q i j=Qgroup (rowPair i).1 (rowPair i).2 j := by
  simp [Q,rowPair,Array.getD,Fin.ofNat,Fin.isLt]

theorem minor_eq_stack :
    residualMinor=
      (stack (fun g => H g (group g)) markedL (fun _ => spectralRows)).submatrix stackRows id := by
  rw [residualMinor,Nonlinear.Receiving.cache_eq]
  ext i j
  change Q (minorRows i) j=_
  rw [Q_entry,group_residual_eq]
  rfl

variable {R : Type} [CommRing R] [IsDomain R]

/-- The marked stack itself is exactly the rational residual minor.
In particular the unit test no longer needs a separately supplied
integer lift of the whole local-ring coefficient matrix. -/
theorem stack_mark (mark : R →+* Rat)
    (Hr : Fin 9 → Matrix (Fin 64) (Fin 84) R)
    (Lr : Fin 9 → Matrix (Fin 64) (Fin 46) R)
    (hH : ∀ g, (Hr g).map mark=H g (group g))
    (hL : ∀ g, (Lr g).map mark=markedL g) :
    ((stack Hr Lr (fun _ => spectralRows)).submatrix stackRows id).map mark=
      residualMinor := by
  rw [minor_eq_stack]
  ext i j
  let g := (stackRows i).1
  let k := (stackRows i).2
  change mark ((Hr g-Lr g*(Hr g).submatrix spectralRows id) k j)=_
  have hm : (Hr g-Lr g*(Hr g).submatrix spectralRows id).map mark=
      H g (group g)-markedL g*(H g (group g)).submatrix spectralRows id := by
    rw [Matrix.map_sub,Matrix.map_mul,hH,hL]
    congr 1
    ext a b
    exact congrFun (congrFun (hH g) (spectralRows a)) b
  exact congrFun (congrFun hm k) j

theorem stack_unit (mark : R →+* Rat)
    (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (Hr : Fin 9 → Matrix (Fin 64) (Fin 84) R)
    (Lr : Fin 9 → Matrix (Fin 64) (Fin 46) R)
    (hH : ∀ g, (Hr g).map mark=H g (group g))
    (hL : ∀ g, (Lr g).map mark=markedL g) :
    IsUnit ((stack Hr Lr (fun _ => spectralRows)).submatrix stackRows id).det := by
  apply reflect
  rw [RingHom.map_det,RingHom.mapMatrix_apply,stack_mark mark Hr Lr hH hL]
  exact residual_minor_ne_zero.isUnit

/-- All 84 omissions vanish once the physical pullback is represented
in the same ring by the nine actual membership charts. No exact
membership or unit-minor hypothesis is supplied to this theorem:
both are derived from the formal charts and rational anchor. -/
theorem close {σ : Type} [Fintype σ] [DecidableEq σ]
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (h : R) (hh : h≠0)
    (g e : Fin 84 → R)
    (Hr : Fin 9 → Matrix (Fin 64) (Fin 84) R)
    (hH : ∀ a, (Hr a).map mark=H a (group a))
    (f : Fin 9 → Fin 64 → S σ)
    (φ : Fin 9 → S σ →+* R)
    (hmark : ∀ a, mark.comp (φ a)=constantCoeff)
    (B : Fin 9 → Matrix (Fin 46) (Fin 46) Rat)
    (hB : ∀ a, IsUnit (B a).det)
    (hzero : ∀ a i, Ambient.NormalSlice.restrict (f a i)=0)
    (hJac : ∀ a, Spectral.RelativeIdeal.normalJac (f a)=selectedJac a*B a)
    (hg : ∀ i, g i=h*e i)
    (hform : ∀ a i, φ a (f a i)=scaleFor h moving a*(Hr a).mulVec e i) :
    e=0 ∧ g=0 := by
  classical
  have hm := fun a => pullback a mark (φ a) (hmark a) (f a) (B a)
    (hB a) (hzero a) (hJac a)
  choose L hL hLmark using hm
  exact MixedStack.close h hh moving g e (fun a i => φ a (f a i))
    Hr L (fun _ => spectralRows) stackRows hg hform hL
    (stack_unit mark reflect Hr L hH hLmark)

/-- Divisibility of the 84 residuals can also be supplied in the
scheme-theoretic divisor quotient instead of choosing e by hand. -/
theorem close_divisor {σ : Type} [Fintype σ] [DecidableEq σ]
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (h : R) (hh : h≠0)
    (g : Fin 84 → R)
    (hz : ∀ i, Ideal.Quotient.mk (Ideal.span {h}) (g i)=0)
    (Hr : Fin 9 → Matrix (Fin 64) (Fin 84) R)
    (hH : ∀ a, (Hr a).map mark=H a (group a))
    (f : Fin 9 → Fin 64 → S σ)
    (φ : Fin 9 → S σ →+* R)
    (hmark : ∀ a, mark.comp (φ a)=constantCoeff)
    (B : Fin 9 → Matrix (Fin 46) (Fin 46) Rat)
    (hB : ∀ a, IsUnit (B a).det)
    (hzero : ∀ a i, Ambient.NormalSlice.restrict (f a i)=0)
    (hJac : ∀ a, Spectral.RelativeIdeal.normalJac (f a)=selectedJac a*B a)
    (hform : ∀ e : Fin 84 → R, (∀ i, g i=h*e i) →
      ∀ a i, φ a (f a i)=scaleFor h moving a*(Hr a).mulVec e i) :
    g=0 := by
  obtain ⟨e,he⟩ := factor_residuals h g hz
  exact (close mark reflect h hh g e Hr hH f φ hmark B hB hzero hJac he
    (hform e he)).2

end Brent.Paper2.Residual.ActualRelativeClosure
