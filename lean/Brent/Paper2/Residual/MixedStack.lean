import Brent.Paper2.RelativeClosure

/-! The physical pullback has two kinds of reference groups. Ordinary
groups have f=hHe; moving-donor groups already have f=He. One must
cancel the correct nonzero scalar in each group, not assume that h
divides every spectral equation. -/
namespace Brent.Paper2.Residual.MixedStack
open RelativeClosure

variable {R : Type*} [CommRing R] [IsDomain R]

def scaleFor {n : Nat} (h : R) (moving : Fin n → Bool) (a : Fin n) : R :=
  if moving a then 1 else h

theorem scaleFor_ne_zero {n : Nat} (h : R) (hh : h≠0)
    (moving : Fin n → Bool) (a : Fin n) : scaleFor h moving a≠0 := by
  unfold scaleFor
  split <;> simp_all

theorem stack_zero {n m r s : Nat}
    (h : R) (hh : h≠0) (moving : Fin n → Bool)
    (e : Fin r → R) (f : Fin n → Fin m → R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m)
    (hform : ∀ a i, f a i=scaleFor h moving a*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i) :
    (stack H L sel).mulVec e=0 := by
  funext ij
  have hz := Closure.divided_membership (scaleFor h moving ij.1)
    (scaleFor_ne_zero h hh moving ij.1) (f ij.1) e
    (H ij.1) (L ij.1) (sel ij.1) (hform ij.1) (hmem ij.1)
  simpa [stack,Matrix.mulVec,dotProduct] using congrFun hz ij.2

theorem close {n m r s : Nat}
    (h : R) (hh : h≠0) (moving : Fin n → Bool)
    (g e : Fin r → R) (f : Fin n → Fin m → R)
    (H : Fin n → Matrix (Fin m) (Fin r) R)
    (L : Fin n → Matrix (Fin m) (Fin s) R)
    (sel : Fin n → Fin s → Fin m) (rows : Fin r → Fin n × Fin m)
    (hg : ∀ i, g i=h*e i)
    (hform : ∀ a i, f a i=scaleFor h moving a*(H a).mulVec e i)
    (hmem : ∀ a i, f a i=(L a).mulVec (fun j => f a (sel a j)) i)
    (hu : IsUnit ((stack H L sel).submatrix rows id).det) :
    e=0 ∧ g=0 := by
  have hz := stack_zero h hh moving e f H L sel hform hmem
  have hs : ((stack H L sel).submatrix rows id).mulVec e=0 := by
    funext i
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun hz (rows i)
  have he := Closure.mulVec_zero_of_unit_det _ hu e hs
  refine ⟨he,?_⟩
  funext i
  simp [hg,he]

end Brent.Paper2.Residual.MixedStack
