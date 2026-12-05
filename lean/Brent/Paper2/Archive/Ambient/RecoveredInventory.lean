import Brent.Paper2.Archive.Ambient.PublicationIncidenceRankTransport

/-! Literal inventories recovered independently from the authenticated
ambient-source archive, full-constraints.json and core-358-Q.json.
The exact archive extraction and rational coordinate comparisons are
recorded in verification/incidence_regeneration_receipt.json and
verification/ambient_source_binding_receipt.json.

full-constraints.json SHA-256:
2bb539729c71ec8c538014a1b6921d91db5872116e496b68bb34bb4efe36a01a
core-358-Q.json SHA-256:
9e153f7891fe5bf3f8e61b6b5fe2b7e1d6e08f7cf47150175f68901f2c4d4b19

These small definitional bindings reuse the existing exact incidence
and pivot certificates. The offline receipts are not proof premises. -/
namespace Brent.Paper2.Archive.AmbientChart.RecoveredInventory

open SparseRat TransportCheck
open scoped AmbientChart BigOperators

def originalPairs : Fin 3 → Fin 32 → Fin 8 × Fin 8 :=
  ![![(0,1),(0,3),(0,4),(0,7),(1,2),(1,3),(1,4),(1,5),
      (2,0),(2,4),(2,5),(2,7),(3,0),(3,2),(3,5),(3,6),
      (4,1),(4,2),(4,3),(4,6),(5,0),(5,1),(5,2),(5,4),
      (6,3),(6,5),(6,6),(6,7),(7,0),(7,1),(7,6),(7,7)],
    ![(0,1),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,7),
      (2,0),(2,4),(2,5),(2,7),(3,0),(3,2),(3,6),(3,7),
      (4,3),(4,5),(4,6),(4,7),(5,0),(5,1),(5,5),(5,6),
      (6,0),(6,1),(6,2),(6,4),(7,1),(7,2),(7,3),(7,6)],
    ![(0,1),(0,3),(0,4),(0,6),(1,2),(1,3),(1,6),(1,7),
      (2,0),(2,4),(2,6),(2,7),(3,0),(3,2),(3,5),(3,7),
      (4,3),(4,4),(4,5),(4,7),(5,1),(5,2),(5,3),(5,5),
      (6,0),(6,1),(6,2),(6,6),(7,0),(7,1),(7,4),(7,5)]]

def originalExteriorLabels : Fin 32 → Fin 48 :=
  ![0,1,2,4,5,6,7,9,10,12,13,15,17,19,20,22,23,25,26,28,29,30,
    32,35,36,38,40,41,42,44,45,46]

def originalCoreLabels : Fin 16 → Fin 48 :=
  ![3,8,11,14,16,18,21,24,27,31,33,34,37,39,43,47]

def originalLineIds : Fin 32 → Fin 6 → Fin 8 :=
  ![![0,0,0,0,0,0],![1,1,1,1,1,1],![2,2,2,2,2,2],![3,3,3,3,3,3],
    ![4,1,4,4,1,4],![5,2,5,5,2,5],![2,4,3,2,4,3],![6,5,1,6,5,1],
    ![5,1,3,5,1,3],![6,3,2,6,3,2],![7,6,2,7,6,2],![6,4,4,6,4,4],
    ![4,6,0,4,6,0],![5,6,6,5,6,6],![0,1,2,0,1,2],![4,3,5,4,3,5],
    ![1,3,6,1,3,6],![0,5,6,0,5,6],![3,7,7,3,7,7],![1,2,0,1,2,0],
    ![7,7,5,7,7,5],![1,4,7,1,4,7],![3,2,4,3,2,4],![2,7,6,2,7,6],
    ![4,5,7,4,5,7],![5,0,7,5,0,7],![6,7,0,6,7,0],![0,4,5,0,4,5],
    ![2,0,1,2,0,1],![7,0,4,7,0,4],![7,5,3,7,5,3],![3,6,1,3,6,1]]

def originalPivots : Fin 3 → Fin 8 → Fin 16 :=
  ![![15,3,8,10,11,2,1,7],![12,0,5,13,3,7,11,1],
    ![12,7,9,10,11,14,5,2]]

theorem originalPairs_eq : originalPairs = pairs := rfl
theorem originalExteriorLabels_eq : originalExteriorLabels = exteriorLabels := rfl
theorem originalCoreLabels_eq : originalCoreLabels = coreLabels := rfl
theorem originalLineIds_eq : originalLineIds = lineIds := rfl
theorem originalPivots_eq : originalPivots = pivots := rfl

/-- Every archived incidence holds generically, not merely at the mark. -/
theorem original_incidence (m : Fin 3) (i : Fin 32) :
    (∑ j : Fin 4, denote (line0 m (originalPairs m i).1 j) *
      denote (line1 m (originalPairs m i).2 j)) = 0 := by
  rw [originalPairs_eq]
  exact Publication.incidence_dot m i

theorem original_incidence_rational {K : Type*} [Field K]
    (E : P 6 →+* K) (m : Fin 3) (i : Fin 32) :
    (∑ j : Fin 4,
      Publication.lineVector E m (originalPairs m i).1 j *
      Publication.lineCovector E m (originalPairs m i).2 j) = 0 := by
  rw [originalPairs_eq]
  exact Publication.incidence_rational E m i

theorem original_pivot_identity (m : Fin 3) (i j : Fin 8) :
    denote (emb m (originalPivots m i) j) =
      if i=j then denote (embDen m) else 0 := by
  rw [originalPivots_eq]
  exact pivot_identity m i j

end Brent.Paper2.Archive.AmbientChart.RecoveredInventory
