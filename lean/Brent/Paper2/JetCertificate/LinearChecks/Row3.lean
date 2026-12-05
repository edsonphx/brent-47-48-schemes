import Brent.Paper2.JetCertificate.LinearInput

namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dual_orbit_3 : ∀ j : Fin 141, dual 3 (orbitMod j) = 0 := by
  decide +kernel

theorem dual_transverse_3 : ∀ j : Fin 10,
    dual 3 (transverseMod j) = if 3 = j then 1 else 0 := by
  decide +kernel

theorem linear_3_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((0 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_3_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((1 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_3_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((2 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_3_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 3 (((3 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

end Brent.Paper2.JetCertificate
