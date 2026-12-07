import Brent.Paper2.JetCertificate.LinearInput

namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dual_orbit_9 : ∀ j : Fin 141, dual 9 (orbitMod j) = 0 := by
  decide +kernel

theorem dual_transverse_9 : ∀ j : Fin 10,
    dual 9 (transverseMod j) = if 9 = j then 1 else 0 := by
  decide +kernel

theorem linear_9_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((0 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_9_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((1 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_9_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((2 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_9_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 9 (((3 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

end Brent.Paper2.JetCertificate
