import Brent.Paper2.BinaryOrbit.FastRankFingerprint

namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem term0 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 0 m) = cardTable .c5 0 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 0 m) = cardTable .c5 0 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term1 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 1 m) = cardTable .c5 1 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 1 m) = cardTable .c5 1 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term2 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 2 m) = cardTable .c5 2 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 2 m) = cardTable .c5 2 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term3 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 3 m) = cardTable .c5 3 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 3 m) = cardTable .c5 3 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term4 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 4 m) = cardTable .c5 4 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 4 m) = cardTable .c5 4 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term5 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 5 m) = cardTable .c5 5 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 5 m) = cardTable .c5 5 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term6 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 6 m) = cardTable .c5 6 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 6 m) = cardTable .c5 6 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term7 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 7 m) = cardTable .c5 7 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 7 m) = cardTable .c5 7 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term8 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 8 m) = cardTable .c5 8 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 8 m) = cardTable .c5 8 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term9 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 9 m) = cardTable .c5 9 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 9 m) = cardTable .c5 9 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term10 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 10 m) = cardTable .c5 10 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 10 m) = cardTable .c5 10 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term11 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 11 m) = cardTable .c5 11 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 11 m) = cardTable .c5 11 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term12 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 12 m) = cardTable .c5 12 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 12 m) = cardTable .c5 12 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term13 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 13 m) = cardTable .c5 13 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 13 m) = cardTable .c5 13 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term14 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 14 m) = cardTable .c5 14 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 14 m) = cardTable .c5 14 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term15 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 15 m) = cardTable .c5 15 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 15 m) = cardTable .c5 15 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term16 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 16 m) = cardTable .c5 16 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 16 m) = cardTable .c5 16 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term17 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 17 m) = cardTable .c5 17 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 17 m) = cardTable .c5 17 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term18 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 18 m) = cardTable .c5 18 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 18 m) = cardTable .c5 18 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term19 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 19 m) = cardTable .c5 19 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 19 m) = cardTable .c5 19 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term20 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 20 m) = cardTable .c5 20 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 20 m) = cardTable .c5 20 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term21 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 21 m) = cardTable .c5 21 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 21 m) = cardTable .c5 21 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term22 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 22 m) = cardTable .c5 22 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 22 m) = cardTable .c5 22 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term23 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 23 m) = cardTable .c5 23 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 23 m) = cardTable .c5 23 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term24 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 24 m) = cardTable .c5 24 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 24 m) = cardTable .c5 24 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term25 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 25 m) = cardTable .c5 25 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 25 m) = cardTable .c5 25 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term26 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 26 m) = cardTable .c5 26 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 26 m) = cardTable .c5 26 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term27 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 27 m) = cardTable .c5 27 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 27 m) = cardTable .c5 27 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term28 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 28 m) = cardTable .c5 28 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 28 m) = cardTable .c5 28 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term29 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 29 m) = cardTable .c5 29 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 29 m) = cardTable .c5 29 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term30 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 30 m) = cardTable .c5 30 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 30 m) = cardTable .c5 30 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term31 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 31 m) = cardTable .c5 31 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 31 m) = cardTable .c5 31 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term32 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 32 m) = cardTable .c5 32 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 32 m) = cardTable .c5 32 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term33 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 33 m) = cardTable .c5 33 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 33 m) = cardTable .c5 33 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term34 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 34 m) = cardTable .c5 34 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 34 m) = cardTable .c5 34 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term35 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 35 m) = cardTable .c5 35 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 35 m) = cardTable .c5 35 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term36 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 36 m) = cardTable .c5 36 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 36 m) = cardTable .c5 36 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term37 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 37 m) = cardTable .c5 37 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 37 m) = cardTable .c5 37 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term38 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 38 m) = cardTable .c5 38 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 38 m) = cardTable .c5 38 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term39 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 39 m) = cardTable .c5 39 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 39 m) = cardTable .c5 39 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term40 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 40 m) = cardTable .c5 40 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 40 m) = cardTable .c5 40 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term41 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 41 m) = cardTable .c5 41 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 41 m) = cardTable .c5 41 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term42 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 42 m) = cardTable .c5 42 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 42 m) = cardTable .c5 42 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term43 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 43 m) = cardTable .c5 43 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 43 m) = cardTable .c5 43 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term44 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 44 m) = cardTable .c5 44 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 44 m) = cardTable .c5 44 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term45 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 45 m) = cardTable .c5 45 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 45 m) = cardTable .c5 45 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

private theorem term46 : ∀ m : Fin 3,
    imageCard (cyclicFactor .c5 46 m) = cardTable .c5 46 m := by
  have h : ∀ m : Fin 3, fastImageCard (cyclicFactor .c5 46 m) = cardTable .c5 46 m := by
    decide +kernel
  intro m
  exact (fastImageCard_eq _).symm.trans (h m)

theorem cardTable_c5 (s : Term47) (m : Fin 3) :
    imageCard (cyclicFactor .c5 s m) = cardTable .c5 s m := by
  fin_cases s
  · exact term0 m
  · exact term1 m
  · exact term2 m
  · exact term3 m
  · exact term4 m
  · exact term5 m
  · exact term6 m
  · exact term7 m
  · exact term8 m
  · exact term9 m
  · exact term10 m
  · exact term11 m
  · exact term12 m
  · exact term13 m
  · exact term14 m
  · exact term15 m
  · exact term16 m
  · exact term17 m
  · exact term18 m
  · exact term19 m
  · exact term20 m
  · exact term21 m
  · exact term22 m
  · exact term23 m
  · exact term24 m
  · exact term25 m
  · exact term26 m
  · exact term27 m
  · exact term28 m
  · exact term29 m
  · exact term30 m
  · exact term31 m
  · exact term32 m
  · exact term33 m
  · exact term34 m
  · exact term35 m
  · exact term36 m
  · exact term37 m
  · exact term38 m
  · exact term39 m
  · exact term40 m
  · exact term41 m
  · exact term42 m
  · exact term43 m
  · exact term44 m
  · exact term45 m
  · exact term46 m

end Brent.Paper2.BinaryOrbit
