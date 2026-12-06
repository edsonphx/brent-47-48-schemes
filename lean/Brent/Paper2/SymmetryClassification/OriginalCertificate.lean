import Brent.Paper2.SymmetryClassification.CatalogueTransport

/-! Literal binding of the original manuscript equivalence JSON (blob
cbd7fd577521491bbaee4668451b2f4f03bce0c5) to the checked accurate-catalogue gauge.
The original JSON works on the integral raw tables; rational_of_raw
then adjusts the output-layer normalization. -/
namespace Brent.Paper2.SymmetryClassification.OriginalCertificate
open Brent.Paper2.Early.Catalogue18

def originalG : Fin 3 → M :=
  ![!![1, -1, -1, -1; 1, -1, 1, 1; 1, 1, -1, 1; -1, -1, -1, 1],
    !![-1, -1, 1, 0; 1, -1, -1, 0; 1, -1, -1, -2; 1, 1, 1, 0],
    !![1, 1, -1, -1; -1, 1, -1, 1; -1, -1, -1, -1; 1, -1, -1, 1]]

def originalPerm : Fin 48 → Fin 48 :=
  ![0, 1, 2, 32, 3, 4, 5, 6, 33, 7, 8, 34, 9, 10, 35, 11, 36, 12, 37, 13, 14, 38, 15, 16, 39, 17, 18, 40, 19, 20, 21, 41, 22, 42, 43, 23, 24, 44, 25, 45, 26, 27, 28, 46, 29, 30, 31, 47]

def originalScale : Fin 48 → Fin 3 → Rat :=
  ![![-2, 2, (-1/4)],
    ![2, -1, (-1/2)],
    ![1, (-1/2), -2],
    ![2, 1, (1/2)],
    ![2, 2, (1/4)],
    ![-1, -2, (1/2)],
    ![1, (1/2), 2],
    ![-1, 2, (-1/2)],
    ![1, -2, (-1/2)],
    ![1, (-1/2), -2],
    ![1, 2, (1/2)],
    ![(-1/2), -2, 1],
    ![-1, (-1/2), 2],
    ![2, -1, (-1/2)],
    ![2, (-1/2), -1],
    ![1, 2, (1/2)],
    ![-2, -1, (1/2)],
    ![-1, -2, (1/2)],
    ![(-1/2), -2, 1],
    ![1, 2, (1/2)],
    ![2, -1, (-1/2)],
    ![(-1/2), 2, -1],
    ![1, (1/2), 2],
    ![2, -2, (-1/4)],
    ![-1, -2, (1/2)],
    ![-2, -2, (1/4)],
    ![-2, -1, (1/2)],
    ![-1, -2, (1/2)],
    ![2, -2, (-1/4)],
    ![-2, 1, (-1/2)],
    ![2, -1, (-1/2)],
    ![(-1/2), -2, 1],
    ![-2, -2, (1/4)],
    ![-2, -1, (1/2)],
    ![1, 2, (1/2)],
    ![-1, 2, (-1/2)],
    ![-1, (-1/2), 2],
    ![2, (1/2), 1],
    ![1, (-1/2), -2],
    ![-2, -1, (1/2)],
    ![-1, -2, (1/2)],
    ![-2, 1, (-1/2)],
    ![1, (-1/2), -2],
    ![2, (1/2), 1],
    ![2, 2, (1/4)],
    ![-2, -2, (1/4)],
    ![-2, -1, (1/2)],
    ![-2, (1/2), -1]]

theorem G_binding : originalG = accurate.G := by rfl
theorem perm_binding : originalPerm = accurate.perm := by rfl
theorem scale_binding : originalScale = accurate.scale := by rfl

/-- The literal original certificate, not a replacement with equal
invariants. All 2304 scalar equalities use the existing verified blocks. -/
theorem original_factor_equalities :
    ∀ s : Fin 48, ∀ m : Fin 3, ∀ i j : Fin 4,
      (originalScale s m • (originalG m * cycRaw dps48Table s (m+1))) i j =
        (cycRaw accurate.table (originalPerm s) m * originalG (m+1)) i j := by
  rw [G_binding,perm_binding,scale_binding]
  exact accurate.gauge_entries

theorem original_product_one :
    ∀ s : Fin 48, originalScale s 0 * originalScale s 1 * originalScale s 2 = 1 := by
  rw [scale_binding]
  intro s
  simpa using accurate.scale_product s

theorem original_rational_equivalence :
    RawEquivalent (ratCyc (cycRaw dps48Table) 16)
      (ratCyc (cycRaw accurate.table) 16) 1 1 :=
  equivalent_accurate

theorem original_marked_local_equivalence :
    ∃ hs : (normalized accurate.table 16).Solves,
      Nonempty (PointLocalRing (normalized accurate.table 16) hs ≃+*
        PointLocalRing (dps48 Rat) dps48_rat_solves) :=
  accurate_marked

end Brent.Paper2.SymmetryClassification.OriginalCertificate
