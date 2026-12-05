import Brent.Paper2.Archive.Ambient.ResidualSound

/-! Forward lifting of arbitrary solutions of the normalized core
equations, over a commutative ring with unit chart denominators.
The lifted factors satisfy the full scaled Brent tensor equations,
not just their projected equations or their linearizations. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback TransportCheck
open scoped AmbientChart BigOperators

variable {R : Type*} [CommRing R]

def coreAggregate (z : Fin 16 → Fin 3 → Fin 8 → R) (e : Equation) : R :=
  ∑ q : Fin 16,z q 0 e.1*z q 1 e.2.1*z q 2 e.2.2

def mappedCore (v : Fin 3 → Fin 16 → Fin 8 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R)
    (q : Fin 16) (m : Fin 3) (i : Fin 16) : R :=
  ∑ a : Fin 8,v m i a*z q m a

theorem core_contraction (v : Fin 3 → Fin 16 → Fin 8 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R) (i j k : Fin 16) :
    (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8,
        v 0 i a*v 1 j b*v 2 k c*coreAggregate z (a,b,c))=
      ∑ q : Fin 16,mappedCore v z q 0 i*mappedCore v z q 1 j*
        mappedCore v z q 2 k := by
  unfold coreAggregate mappedCore
  simp only [Finset.mul_sum,Finset.sum_mul]
  -- The expansion orders are a,b,c,q on the left and q,c,b,a on
  -- the right. Move q across the three inner sums explicitly before
  -- reversing the three coordinate indices; never guess a sum_comm match.
  let f (q : Fin 16) (a b c : Fin 8) : R :=
    v 0 i a * v 1 j b * v 2 k c * (z q 0 a * z q 1 b * z q 2 c)
  change (∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, ∑ q : Fin 16, f q a b c) = _
  calc
    _ = ∑ a : Fin 8, ∑ b : Fin 8, ∑ q : Fin 16, ∑ c : Fin 8, f q a b c := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      exact Finset.sum_comm
    _ = ∑ a : Fin 8, ∑ q : Fin 16, ∑ b : Fin 8, ∑ c : Fin 8, f q a b c := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact Finset.sum_comm
    _ = ∑ q : Fin 16, ∑ a : Fin 8, ∑ b : Fin 8, ∑ c : Fin 8, f q a b c := by
      exact Finset.sum_comm
    _ = ∑ q : Fin 16, ∑ a : Fin 8, ∑ c : Fin 8, ∑ b : Fin 8, f q a b c := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact Finset.sum_comm
    _ = ∑ q : Fin 16, ∑ c : Fin 8, ∑ a : Fin 8, ∑ b : Fin 8, f q a b c := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      exact Finset.sum_comm
    _ = ∑ q : Fin 16, ∑ c : Fin 8, ∑ b : Fin 8, ∑ a : Fin 8, f q a b c := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      refine Finset.sum_congr rfl (fun c _ => ?_)
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only [f]
      ring

theorem forward_lift (E : P 6 →+* R)
    (v : Fin 3 → Fin 16 → Fin 8 → R)
    (o : Fin 32 → Fin 3 → Fin 16 → R)
    (z : Fin 16 → Fin 3 → Fin 8 → R)
    (hv : ∀ m i a,E (denote (embDen m))*v m i a=E (denote (emb m i a)))
    (hu : ∀ m,IsUnit (E (denote (embDen m))))
    (ho : ∀ q m i,E (denote (outDen m))*o q m i=E (denote (outer q m i)))
    (hou : ∀ m,IsUnit (E (denote (outDen m))))
    (hc : ∀ e,E (denote (ActualTransport.actual.tensorDen e))*coreAggregate z e=
      E (denote (ActualTransport.actual.tensorNum e)))
    (hcu : ∀ e,IsUnit (E (denote (ActualTransport.actual.tensorDen e))))
    (i j k : Fin 16) :
    (∑ q : Fin 32,o q 0 i*o q 1 j*o q 2 k)+
      (∑ q : Fin 16,mappedCore v z q 0 i*mappedCore v z q 1 j*
        mappedCore v z q 2 k)=E (denote (tensorEntry i j k)) := by
  let D := E (denote denominator)
  have hD : D=E (denote (outDen 0))*E (denote (outDen 1))*E (denote (outDen 2)) := by
    simp [D,denominator]
  have hunit : IsUnit D := by
    rw [hD]
    exact ((hou 0).mul (hou 1)).mul (hou 2)
  have hr := full_residual E v (coreAggregate z) hv hu hc hcu i j k
  rw [core_contraction] at hr
  have hout :
      E (denote (normal (sumFin fun q : Fin 32 =>
        outer q 0 i*outer q 1 j*outer q 2 k))) =
      D*∑ q : Fin 32,o q 0 i*o q 1 j*o q 2 k := by
    simp only [denote_normal,denote_sumFin,denote_mulP,map_sum,map_mul,
      ← ho,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [hD]
    ring
  have hh :
      D*E (denote (tensorEntry i j k))-
        D*(∑ q : Fin 32,o q 0 i*o q 1 j*o q 2 k)=
      D*∑ q : Fin 16,mappedCore v z q 0 i*mappedCore v z q 1 j*
        mappedCore v z q 2 k := by
    simpa only [residual,denote_sub,denote_mulP,map_sub,map_mul,hout,D] using hr
  apply cancel_unit hunit
  rw [mul_add]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hh).symm

end Brent.Paper2.Archive.AmbientChart
