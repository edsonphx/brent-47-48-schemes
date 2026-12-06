import Brent.Paper2.JetCertificate.LinearInput

namespace Brent.Paper2.JetCertificate
open Brent
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dual_orbit_7 : ∀ j : Fin 141, dual 7 (orbitMod j) = 0 := by
  decide +kernel

theorem dual_transverse_7 : ∀ j : Fin 10,
    dual 7 (transverseMod j) = if 7 = j then 1 else 0 := by
  decide +kernel

theorem linear_7_0 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((0 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_7_1 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((1 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_7_2 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((2 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

theorem linear_7_3 : ∀ a₂ : Vertex, ∀ b c : MatEntry,
    linearResidual 7 (((3 : Vertex),a₂),b,c) = 0 := by
  intro a₂
  fin_cases a₂ <;> decide +kernel

end Brent.Paper2.JetCertificate
