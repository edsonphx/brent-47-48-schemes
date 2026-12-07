import Brent.Paper2.Data
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The explicit Gamma47-B -> C5 certificate from verification/gamma-equivalence.json.
All matrices are in cyclic coordinates, so mode 2 is the transpose
of the direct output factor. Each check is at most one summand. -/
namespace Brent.Paper2.BinaryScheme
abbrev M2 := Matrix Vertex Vertex (ZMod 2)

def cyclicFactor (p : BinaryPoint) (s : Term47) (m : Fin 3) : M2 :=
  fun i j => if m = 0 then (binary p).u s (i,j)
    else if m = 1 then (binary p).v s (i,j) else (binary p).w s (j,i)

def gammaG (m : Fin 3) : M2 :=
  if m = 0 then !![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  else if m = 1 then !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  else !![1, 1, 1, 0; 0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1]

def gammaGi (m : Fin 3) : M2 :=
  if m = 0 then !![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  else if m = 1 then !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  else !![1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 0, 1, 1, 1]

theorem gamma_right (m : Fin 3) : gammaG m * gammaGi m = 1 := by
  fin_cases m <;> decide +kernel

theorem gamma_left (m : Fin 3) : gammaGi m * gammaG m = 1 := by
  fin_cases m <;> decide +kernel

def gammaPerm : Term47 → Term47 :=
  fun s => (#[30, 18, 39, 11, 10, 31, 1, 37, 26, 36, 19, 24, 21, 16, 23, 17, 25, 20, 22, 8, 38, 33, 5, 41, 15, 4, 35, 42, 27, 34, 0, 45, 43, 12, 44, 28, 46, 7, 3, 2, 13, 29, 14, 6, 40, 32, 9] : Array Term47).getD s.val 0

theorem gamma_perm_injective : Function.Injective gammaPerm := by
  decide +kernel

/-! Each summand has its own kernel checkpoint. No matrix identity
or coordinate is omitted; the public theorem dispatches to all 47. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_0 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (0 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (0 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_1 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (1 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (1 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_2 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (2 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (2 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_3 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (3 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (3 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_4 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (4 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (4 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_5 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (5 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (5 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_6 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (6 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (6 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_7 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (7 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (7 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_8 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (8 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (8 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_9 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (9 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (9 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_10 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (10 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (10 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_11 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (11 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (11 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_12 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (12 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (12 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_13 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (13 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (13 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_14 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (14 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (14 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_15 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (15 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (15 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_16 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (16 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (16 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_17 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (17 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (17 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_18 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (18 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (18 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_19 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (19 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (19 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_20 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (20 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (20 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_21 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (21 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (21 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_22 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (22 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (22 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_23 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (23 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (23 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_24 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (24 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (24 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_25 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (25 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (25 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_26 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (26 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (26 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_27 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (27 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (27 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_28 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (28 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (28 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_29 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (29 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (29 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_30 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (30 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (30 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_31 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (31 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (31 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_32 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (32 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (32 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_33 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (33 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (33 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_34 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (34 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (34 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_35 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (35 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (35 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_36 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (36 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (36 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_37 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (37 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (37 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_38 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (38 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (38 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_39 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (39 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (39 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_40 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (40 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (40 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_41 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (41 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (41 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_42 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (42 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (42 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_43 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (43 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (43 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_44 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (44 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (44 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_45 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (45 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (45 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem gamma_cross_46 (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B (46 : Term47) (m+2) =
      cyclicFactor .c5 (gammaPerm (46 : Term47)) m * gammaG (m+1) := by
  fin_cases m <;> decide +kernel

theorem gamma_cross (s : Term47) (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B s (m+2) =
      cyclicFactor .c5 (gammaPerm s) m * gammaG (m+1) := by
  fin_cases s
  · exact gamma_cross_0 m
  · exact gamma_cross_1 m
  · exact gamma_cross_2 m
  · exact gamma_cross_3 m
  · exact gamma_cross_4 m
  · exact gamma_cross_5 m
  · exact gamma_cross_6 m
  · exact gamma_cross_7 m
  · exact gamma_cross_8 m
  · exact gamma_cross_9 m
  · exact gamma_cross_10 m
  · exact gamma_cross_11 m
  · exact gamma_cross_12 m
  · exact gamma_cross_13 m
  · exact gamma_cross_14 m
  · exact gamma_cross_15 m
  · exact gamma_cross_16 m
  · exact gamma_cross_17 m
  · exact gamma_cross_18 m
  · exact gamma_cross_19 m
  · exact gamma_cross_20 m
  · exact gamma_cross_21 m
  · exact gamma_cross_22 m
  · exact gamma_cross_23 m
  · exact gamma_cross_24 m
  · exact gamma_cross_25 m
  · exact gamma_cross_26 m
  · exact gamma_cross_27 m
  · exact gamma_cross_28 m
  · exact gamma_cross_29 m
  · exact gamma_cross_30 m
  · exact gamma_cross_31 m
  · exact gamma_cross_32 m
  · exact gamma_cross_33 m
  · exact gamma_cross_34 m
  · exact gamma_cross_35 m
  · exact gamma_cross_36 m
  · exact gamma_cross_37 m
  · exact gamma_cross_38 m
  · exact gamma_cross_39 m
  · exact gamma_cross_40 m
  · exact gamma_cross_41 m
  · exact gamma_cross_42 m
  · exact gamma_cross_43 m
  · exact gamma_cross_44 m
  · exact gamma_cross_45 m
  · exact gamma_cross_46 m

/-- The actual action formula, with the prescribed rotation by two,
not an equivalence inferred from matching rank fingerprints. -/
theorem gamma_equivalent_c5 :
    ∃ (G : Fin 3 → M2ˣ) (σ : Equiv.Perm Term47),
      ∀ s m, cyclicFactor .c5 (σ s) m =
        (G m : M2) * cyclicFactor .gamma47B s (m+2) * ↑(G (m+1))⁻¹ := by
  let G : Fin 3 → M2ˣ := fun m => ⟨gammaG m,gammaGi m,gamma_right m,gamma_left m⟩
  let σ : Equiv.Perm Term47 :=
    Equiv.ofBijective gammaPerm ⟨gamma_perm_injective,
      Finite.injective_iff_surjective.mp gamma_perm_injective⟩
  refine ⟨G,σ,?_⟩
  intro s m
  change cyclicFactor .c5 (gammaPerm s) m =
    gammaG m * cyclicFactor .gamma47B s (m+2) * gammaGi (m+1)
  rw [gamma_cross, Matrix.mul_assoc, gamma_right, Matrix.mul_one]

end Brent.Paper2.BinaryScheme
