import Brent.Paper2.BinaryScheme.IntegralLocalRing
import Brent.BinaryScheme.SmallKernelRegularity

/-! Conditional only on the actual special-fiber reduction map and its
kernel. The weighted integral obstruction supplies the small-kernel
hypothesis. Establishing the reduction and proving 2 = 0 remain separate
obligations; this theorem does not assume or assert either conclusion. -/
namespace Brent.Paper2.BinaryScheme
open Brent.Paper2.Orbit IsLocalRing

theorem integral_regular_of_specialization
    (p : BinaryPoint)
    (f : IntegralBinaryLocalRing p →+* BinaryLocalRing p)
    (hf : Function.Surjective f)
    (hk : RingHom.ker f = Ideal.span {(2 : IntegralBinaryLocalRing p)}) :
    IsRegularLocalRing (IntegralBinaryLocalRing p) := by
  letI : IsRegularLocalRing (BinaryLocalRing p) := binary_regular p
  apply Brent.BinaryScheme.regular_of_small_kernel f hf
  rw [hk, Ideal.span_singleton_le_iff_mem]
  exact integral_two_mem_maximal_sq p

end Brent.Paper2.BinaryScheme
