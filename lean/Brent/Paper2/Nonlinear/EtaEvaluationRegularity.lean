import Brent.Paper2.Nonlinear.EtaCorrectionData
import Brent.Paper2.Nonlinear.ModularRegularAtCore

/-! Functorial evaluation of the original encoded eta polynomials
through a common coefficient ring. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
open ModularRegularAt
open scoped BigOperators
noncomputable section

theorem eta_term_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : Nat} (x : Fin n → R) (s : String) :
    f (Receiving.EtaArchive.term x s) =
      Receiving.EtaArchive.term (fun i => f (x i)) s := by
  simp only [Receiving.EtaArchive.term,map_mul,map_intCast,map_prod,map_pow]

theorem eta_eval_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {n : Nat} (x : Fin n → R) (s : String) :
    f (Receiving.EtaArchive.eval x s) =
      Receiving.EtaArchive.eval (fun i => f (x i)) s := by
  unfold Receiving.EtaArchive.eval
  generalize s.splitOn "." = L
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,map_add,eta_term_map,ih]

theorem eta_eval_regular {R F L : Type*} [CommRing R] [Field F] [Field L]
    (C : Context R F L) {n : Nat} {x : Fin n → F} {y : Fin n → L}
    (h : ∀ i, At C (x i) (y i)) (s : String) :
    At C (Receiving.EtaArchive.eval x s) (Receiving.EtaArchive.eval y s) := by
  let a : Fin n → R := fun i => ModularRegularAt.lift C (h i)
  have he : (fun i => C.emb (a i)) = x :=
    funext (fun i => lift_emb C (h i))
  have hm : (fun i => C.mark (a i)) = y :=
    funext (fun i => lift_mark C (h i))
  exact ⟨Receiving.EtaArchive.eval a s,
    by rw [eta_eval_map,he],by rw [eta_eval_map,hm]⟩

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnits
