import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacTrace

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_256 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2048+i.val)) = true := by
  decide +kernel

theorem inverse_check_257 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2056+i.val)) = true := by
  decide +kernel

theorem inverse_check_258 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2064+i.val)) = true := by
  decide +kernel

theorem inverse_check_259 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2072+i.val)) = true := by
  decide +kernel

theorem inverse_check_260 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2080+i.val)) = true := by
  decide +kernel

theorem inverse_check_261 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2088+i.val)) = true := by
  decide +kernel

theorem inverse_check_262 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2096+i.val)) = true := by
  decide +kernel

theorem inverse_check_263 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2104+i.val)) = true := by
  decide +kernel

theorem inverse_check_264 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2112+i.val)) = true := by
  decide +kernel

theorem inverse_check_265 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2120+i.val)) = true := by
  decide +kernel

theorem inverse_check_266 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2128+i.val)) = true := by
  decide +kernel

theorem inverse_check_267 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2136+i.val)) = true := by
  decide +kernel

theorem inverse_check_268 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2144+i.val)) = true := by
  decide +kernel

theorem inverse_check_269 : ∀ i : Fin 8,
    RightInverse.checkRow 3 Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.jacOriginal witness
      (Fin.ofNat 2153 (2152+i.val)) = true := by
  decide +kernel

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.JacCert
