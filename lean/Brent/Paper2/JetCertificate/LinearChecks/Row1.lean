import Brent.Paper2.JetCertificate.LinearInput

namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dual_orbit_1 : ∀ j : Fin 141, dual 1 (orbitMod j) = 0 := by
  decide +kernel

theorem dual_transverse_1 : ∀ j : Fin 10,
    dual 1 (transverseMod j) = if 1 = j then 1 else 0 := by
  decide +kernel

theorem linear_1_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((0 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_1_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((1 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_1_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((2 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_1_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 1 (((3 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

end Brent.Paper2.JetCertificate
