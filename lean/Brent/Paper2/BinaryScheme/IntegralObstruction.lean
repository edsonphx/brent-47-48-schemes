import Brent.Paper2.BinaryScheme.BinaryGeometry
import Brent.BinaryScheme.Universal
import Mathlib.Tactic.LinearCombination

/-! The Appendix obstruction in arbitrary coefficient rings, including
residue field extensions. It uses only the existing augmented-image
certificate and exact cubic expansion. No elimination is replayed here.

If an exact solution agrees with the integer representative modulo an
ideal I inside the residue ideal, then 2 belongs to I^2. In particular
2 belongs to the square of the maximal ideal of the actual integral
marked local ring. This alone is not the arbitrary-ramification theorem. -/
namespace Brent.Paper2.BinaryScheme
open scoped BigOperators

abbrev V47 := Variable Vertex Term47
abbrev E47 := EquationIndex Vertex

private def intWeight (ell : (E47 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (e : E47) : Int := (ell (Pi.single e 1)).val

private theorem intWeight_cast
    (ell : (E47 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (e : E47) :
    (intWeight ell e : ZMod 2) = ell (Pi.single e 1) := by
  simp [intWeight, ZMod.natCast_zmod_val]

private theorem weighted_eval
    (ell : (E47 → ZMod 2) →ₗ[ZMod 2] ZMod 2) (v : E47 → Int) :
    ((∑ e, intWeight ell e * v e : Int) : ZMod 2) =
      ell (fun e => (v e : ZMod 2)) := by
  classical
  have hvec : (∑ e : E47, (v e : ZMod 2) •
      (Pi.single e 1 : E47 → ZMod 2)) = fun e => (v e : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      mul_ite, Finset.sum_ite_eq']
  rw [← hvec, map_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Int.cast_mul, intWeight_cast, map_smul, smul_eq_mul, mul_comm]

/-- Integer lifts of the normalized dual functional. Every weighted
Jacobian coefficient is even, and the weighted half-residual is odd. -/
theorem integral_witness (p : BinaryPoint) :
    ∃ (w : E47 → Int) (k : V47 → Int),
      (∀ x, (∑ e, w e * (binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2) =
        2 * k x) ∧
      ((∑ e, w e * halfResidual p e : Int) : ZMod 2) = 1 := by
  classical
  obtain ⟨ell,hJ,hF⟩ := binary_cokernel_functional p
  have hzero (x : V47) :
      ((∑ e, intWeight ell e * (binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : Int) :
        ZMod 2) = 0 := by
    rw [weighted_eval]
    simpa only [binary, jacobianColumn_cast] using hJ x
  have hd (x : V47) : ∃ a : Int,
      (∑ e, intWeight ell e * (binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2) =
        2 * a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hzero x)
  choose k hk using hd
  refine ⟨intWeight ell,k,hk,?_⟩
  rw [weighted_eval]
  exact hF

section Residue
variable {R K : Type*} [CommRing R] [Field K]
variable (p : BinaryPoint) (rho : R →+* K) (f : ZMod 2 →+* K)

private def pIntR : Decomposition R Vertex Term47 :=
  (binaryInt p).map (Int.castRingHom R)

private def delta (d : Decomposition R Vertex Term47) :
    Decomposition R Vertex Term47 :=
  ⟨fun s a => d.u s a - (pIntR (R:=R) p).u s a,
   fun s a => d.v s a - (pIntR (R:=R) p).v s a,
   fun s a => d.w s a - (pIntR (R:=R) p).w s a⟩

private theorem delta_coordinates (d : Decomposition R Vertex Term47) (x : V47) :
    (delta p d).coordinates x = d.coordinates x - ((binaryInt p).coordinates x : R) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

/-- Weighted exact cubic expansion with a unit constant coefficient.
The hypothesis on I is a genuine coefficientwise congruence, not an
assumed first-order lift. The conclusion works for any residue extension. -/
theorem two_mem_ideal_sq
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)
    (I : Ideal R) (hI : I ≤ RingHom.ker rho)
    (d : Decomposition R Vertex Term47) (hd : d.Solves)
    (hnear : ∀ x : V47, d.coordinates x - ((binaryInt p).coordinates x : R) ∈ I) :
    (2 : R) ∈ I ^ 2 := by
  classical
  obtain ⟨w,k,hk,hodd⟩ := integral_witness p
  let q : Decomposition R Vertex Term47 := pIntR p
  let v : Decomposition R Vertex Term47 := delta p d
  have hv (x : V47) : v.coordinates x ∈ I := by
    rw [show v.coordinates x = _ from delta_coordinates p d x]
    exact hnear x
  have hu (s : Term47) (a : MatEntry) : v.u s a ∈ I := hv (s,.u,a)
  have hvv (s : Term47) (a : MatEntry) : v.v s a ∈ I := hv (s,.v,a)
  have hw (s : Term47) (a : MatEntry) : v.w s a ∈ I := hv (s,.w,a)
  have hline : q.line v 1 = d := by
    apply Decomposition.eq_of_components <;> funext s a <;>
      simp [q,v,delta,Decomposition.line]
  have hmul {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a*b ∈ I^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  have hrow (e : E47) :
      (2 : R) * (halfResidual p e : R) +
        (∑ x : V47, ((binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : R) *
          v.coordinates x) ∈ I^2 := by
    obtain ⟨a,b,c⟩ := e
    have hQ : q.quadraticEntry v a b c ∈ I^2 := by
      simp only [Decomposition.quadraticEntry]
      refine Ideal.sum_mem _ fun s _ => ?_
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact Ideal.mul_mem_right _ _ (hmul (hu s a) (hvv s b))
      · rw [mul_right_comm]
        exact Ideal.mul_mem_right _ _ (hmul (hu s a) (hw s c))
      · rw [mul_assoc]
        exact Ideal.mul_mem_left _ _ (hmul (hvv s b) (hw s c))
    have hC : v.entry a b c ∈ I^2 := by
      simp only [Decomposition.entry]
      exact Ideal.sum_mem _ fun s _ =>
        Ideal.mul_mem_right _ _ (hmul (hu s a) (hvv s b))
    have hres : q.entry a b c - matrixMultiplicationEntry R a b c =
        (2 : R) * (halfResidual p (a,b,c) : R) := by
      have hh := congrArg (Int.castRingHom R) (residual_twice p (a,b,c))
      change ((residualInt p (a,b,c) : Int) : R) =
        ((2 * halfResidual p (a,b,c) : Int) : R) at hh
      unfold residualInt at hh
      push_cast at hh
      rw [show ((matrixMultiplicationEntry Int a b c : Int) : R) =
          matrixMultiplicationEntry R a b c by
        unfold matrixMultiplicationEntry
        split_ifs <;> simp] at hh
      rw [show q.entry a b c = ((binaryInt p).entry a b c : R) from
        Decomposition.entry_map _ _ _ _ _]
      exact hh
    have he := Decomposition.entry_line q v 1 a b c
    rw [hline,hd a b c] at he
    simp only [one_pow,one_mul] at he
    have hl : (2 : R) * (halfResidual p (a,b,c) : R) +
        q.jacobianEntry v a b c = -(q.quadraticEntry v a b c + v.entry a b c) := by
      rw [← hres]
      linear_combination -he
    rw [Decomposition.jacobianEntry_eq_sum] at hl
    have hcast (x : V47) : q.jacobianColumn x a b c =
        ((binaryInt p).jacobianColumn x a b c : R) :=
      jacobianColumn_cast (binaryInt p) x (a,b,c)
    simp_rw [hcast, mul_comm (v.coordinates _)] at hl
    rw [hl]
    exact Ideal.neg_mem _ (Ideal.add_mem _ hQ hC)
  let c : Int := ∑ e, w e * halfResidual p e
  let u : R := (c : R) + ∑ x : V47, (k x : R) * v.coordinates x
  have hsum : (∑ e : E47, (w e : R) *
      ((2 : R) * (halfResidual p e : R) +
        ∑ x : V47, ((binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : R) *
          v.coordinates x)) ∈ I^2 :=
    Ideal.sum_mem _ fun e _ => Ideal.mul_mem_left _ _ (hrow e)
  have hcollect : (∑ e : E47, (w e : R) *
      ((2 : R) * (halfResidual p e : R) +
        ∑ x : V47, ((binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : R) *
          v.coordinates x)) = (2 : R) * u := by
    unfold u c
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      have hc := congrArg (fun z : Int => (z : R)) (hk x)
      push_cast at hc
      calc
        (∑ e : E47, (w e : R) *
            (((binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : R) *
              v.coordinates x)) =
            (∑ e : E47, (w e : R) *
              ((binaryInt p).jacobianColumn x e.1 e.2.1 e.2.2 : R)) *
              v.coordinates x := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro e _
                ring
        _ = _ := by rw [hc]; ring
  rw [hcollect] at hsum
  have hcast (z : Int) : rho (z : R) = f (z : ZMod 2) := by simp
  have hcu : rho (c : R) = 1 := by rw [hcast, show (c : ZMod 2) = 1 from hodd, map_one]
  have hz (x : V47) : rho (v.coordinates x) = 0 := hI (hv x)
  have hru : rho u = 1 := by
    simp [u, hcu, map_sum, map_mul, hz]
  obtain ⟨g,hg⟩ := hunit u (by rw [hru]; exact one_ne_zero)
  rw [← hg] at hsum
  have hh := Ideal.mul_mem_left (I^2) (↑g⁻¹ : R) hsum
  have he : (↑g⁻¹ : R) * ((2 : R) * (↑g : R)) = 2 := by
    calc
      _ = (2 : R) * ((↑g⁻¹ : R) * (↑g : R)) := by ring
      _ = _ := by simp
  rwa [he] at hh

/-- The first cotangent obstruction, including nontrivial residue-field
extensions. Arbitrarily ramified lifts need not violate this condition. -/
theorem two_mem_residue_sq
    (hunit : ∀ a : R, rho a ≠ 0 → IsUnit a)
    (d : Decomposition R Vertex Term47) (hd : d.Solves)
    (hm : d.map rho = binaryOver f p) :
    (2 : R) ∈ (RingHom.ker rho)^2 := by
  apply two_mem_ideal_sq p rho f hunit _ le_rfl d hd
  intro x
  apply RingHom.mem_ker.mpr
  rw [map_sub, map_intCast, sub_eq_zero]
  have h := congrArg (fun e : Decomposition K Vertex Term47 => e.coordinates x) hm
  rcases x with ⟨s,m,a⟩
  cases m <;> simpa [Decomposition.coordinates, Decomposition.map, binaryOver, binary] using h

end Residue
end Brent.Paper2.BinaryScheme
