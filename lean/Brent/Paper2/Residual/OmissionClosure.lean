import Brent.Paper2.Residual.UnitMinor

/-! Concrete sizes from the DPS48 relative spectral residual proof:
nine groups, 64 equations, 46 pivots and 84 shared omissions.
The bound is conditional on the actual coefficient and row bindings. -/
namespace Brent.Paper2.Residual.OmissionClosure
open RelativeClosure MixedStack

abbrev Groups := Fin 9
abbrev Equations := Fin 64
abbrev Pivots := Fin 46
abbrev Omissions := Fin 84
abbrev Rows := Groups × Equations

variable {R : Type*} [CommRing R] [IsDomain R]

theorem close_from_integer_minor
    (h : R) (hh : h≠0) (moving : Groups → Bool)
    (g e : Omissions → R) (f : Groups → Equations → R)
    (H : Groups → Matrix Equations Omissions R)
    (L : Groups → Matrix Equations Pivots R)
    (sel : Groups → Pivots → Equations) (rows : Omissions → Rows)
    (hg : ∀ i, g i=h*e i)
    (hform : ∀ a i, f a i=scaleFor h moving a*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i)
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (d : Rat) (Z : Matrix Omissions Omissions Int)
    (hcleared : Z.map (Int.castRingHom Rat)=
      d • ((stack H L sel).submatrix rows id).map mark)
    (hz : (Z.map (Int.castRingHom (ZMod 3943))).det≠0) :
    e=0 ∧ g=0 := by
  apply MixedStack.close h hh moving g e f H L sel rows hg hform hmem
  exact UnitMinor.unit_of_modular_minor _ mark reflect d Z hcleared hz

end Brent.Paper2.Residual.OmissionClosure
