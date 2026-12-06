import Brent.Paper2.Rank.InverseCertificates.DPS48

/-! Rank lower bound of the original integral DPS48 Jacobian.  This is
the only modular rank fact needed for the characteristic-zero upper bound. -/
namespace Brent.Paper2

theorem dps48_scaled_jacobian_rank_mod3_lower :
    2153 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range
      (fun x : Variable Vertex Term48 => fun e : EquationIndex Vertex =>
        (dps48Int.map (Int.castRingHom (ZMod 3))).jacobianColumn x e.1 e.2.1 e.2.2))) :=
  rank_ge_of_sparse_trace dps48Int Rank.InverseCertificates.DPS48.rank_lower

end Brent.Paper2
