import Brent.Paper2.DPS48Closure
import Brent.Paper2.Geometry.AbsoluteCommonCover
import Brent.Paper2.Geometry.MovingCoreDimensionTransfer

/-! Upper bounds for the very rings used in the marked chain argument.
No new rank calculation, generic smoothness hypothesis, or assumption
that an ambient power series ring bounds an affine subalgebra is used. -/

namespace Brent.Paper2.Geometry.AbsoluteCommonCover
open AbsoluteMarkedSpectra LocalSpectralRecovery AffinePrimeImage
open OrderedEtaleCover
noncomputable section
variable (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)
/-- The constructed common ordered cover preserves the dimension of
the actual transverse marked localization, not just its lower bound. -/
theorem exists_cover_exact_dimension :
    ∃ c : Cover hr, ringKrullDim c.R =
      ringKrullDim (Localization.AtPrime (mark (rho hr))) := by
  classical
  obtain ⟨t0,B0,hB0,hD0,h9⟩ := exists_ordered_cover hr 0
  let f0 := localBaseAlg t0
  let m0 := localMarkAlg t0.residue
  let G1 := (generator 1).map f0.toRingHom
  have hG1 : G1.map m0.toRingHom=(generator 1).map (rho hr).toRingHom := by
    ext i j
    exact base_mark t0 _
  have hd1 : (↑(eigenUnit 1)⁻¹ : M Rat)*G1.map m0.toRingHom*
      (eigenUnit 1 : M Rat)=Matrix.diagonal (mu 1) := by
    rw [hG1]
    exact diagonal_mark hr 1
  obtain ⟨t1,B1,hB1,hD1⟩ := exists_matrix_cover m0 8 G1 (eigenUnit 1)
    (mu 1) (roots_distinct 1) hd1
  let f1 := localBaseAlg t1
  let m1 := localMarkAlg t1.residue
  let liftM := RingHom.mapMatrix f1.toRingHom
  let C0 := Units.map liftM.toMonoidHom B0
  have hm : m1.comp f1=m0 := mark_localBase t1
  have hd : (9 : WithBot ℕ∞)≤ringKrullDim (Local t1) := by
    rw [Local,t1.dim_eq,local_mark_dimension m0]
    exact h9
  refine ⟨{
    R := Local t1
    ring := inferInstance
    alg := inferInstance
    f := f1.comp f0
    markR := m1
    marked := by rw [← AlgHom.comp_assoc,hm]; exact mark_localBase t0
    reflect := unit_of_residue t1.residue
    strict := ?_
    dim := hd
    roots := fun g => if g=0 then f1 ∘ LocalSpectralRecovery.roots t0 else LocalSpectralRecovery.roots t1
    basis := fun g => if g=0 then C0 else B1
    roots_mark := ?_
    basis_mark := ?_
    diag := ?_ }, ?_⟩
  · intro p q hpq
    rw [show (f1.comp f0).toRingHom=f1.toRingHom.comp f0.toRingHom from rfl,
      PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
    exact strict_base_comap t0 (strict_base_comap t1 hpq)
  · intro g i
    fin_cases g
    · change m1 (f1 (LocalSpectralRecovery.roots t0 i))=mu 0 i
      rw [show m1 (f1 (LocalSpectralRecovery.roots t0 i))=m0 (LocalSpectralRecovery.roots t0 i)
        from DFunLike.congr_fun hm _]
      exact root_mark t0 i
    · exact root_mark t1 i
  · intro g
    fin_cases g
    · ext i j
      change m1 (f1 ((B0 : M (Local t0)) i j))=_
      rw [show m1 (f1 ((B0 : M (Local t0)) i j))=m0 ((B0 : M (Local t0)) i j)
        from DFunLike.congr_fun hm _]
      exact congrFun (congrFun hB0 i) j
    · exact hB1
  · intro g
    fin_cases g
    · have h := congrArg (fun X : M (Local t0) => X.map f1.toRingHom) hD0
      simpa [C0,liftM,Matrix.map_mul,Matrix.map_map,Matrix.map_diagonal,
        Function.comp_def,localBaseAlg] using h
    · exact hD1
  · change ringKrullDim (Local t1) =
      ringKrullDim (Localization.AtPrime (mark (rho hr)))
    calc
      ringKrullDim (Local t1) =
          ringKrullDim (Localization.AtPrime (mark m0)) := t1.dim_eq
      _ = ringKrullDim (Local t0) := local_mark_dimension m0
      _ = _ := t0.dim_eq

end
end Brent.Paper2.Geometry.AbsoluteCommonCover

namespace Brent.Paper2.Geometry.ActualCoreDimension
open Core Brent.Formal
noncomputable section

/-- The catalogue surjection supplies the upper bound on exactly the
completion in which the 151-step chain was constructed. -/
theorem completed_upper : ringKrullDim Completed ≤ 151 :=
  (ringKrullDim_le_of_surjective MovingCoreSlice.catalogueToCompletion
    MovingCoreSlice.catalogue_surjective).trans
      (CatalogueFormalComparison.dimension_le.trans
        Brent.Paper2.dps48_localDimension_le_151)

theorem completed_exact : ringKrullDim Completed = 151 :=
  le_antisymm completed_upper
    (completed_dimension Brent.Paper2.dps48_receiving_compatible)

/-- The extension argument works for any chain in the actual marked
core, not only a chain of length nine. -/
theorem extend_any_chain (l : LTSeries (PrimeSpectrum ActualCore.MarkedRing)) :
    (↑(l.length+142) : WithBot ℕ∞) ≤ ringKrullDim Completed := by
  let m := RingHom.ker rawMark
  letI : m.IsPrime := RingHom.ker_isPrime _
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso ActualCore.MarkedRing m
  let g : PrimeSpectrum ActualCore.MarkedRing → PrimeSpectrum Raw :=
    fun p => (e p).val
  have hg : StrictMono g := fun _ _ h => e.strictMono h
  let l' := l.map (extend ∘ g) (extend_strict.comp hg)
  have hlt : l'.last < freeChain.head := by
    rw [freeChain_head]
    change extend (g l.last) < freePrime 1
    apply extend_below_free
    exact (e l.last).property
  let c := l'.append freeChain hlt
  have hlen : c.length = l.length+142 := by
    simp [c,l',freeChain,RelSeries.append_length]
  have hl : c.last.asIdeal = RingHom.ker mark := by
    rw [c,RelSeries.last_append,freeChain_last,freePrime_last]
  have h := PolynomialAdicTransfer.lift_marked_chain presentation mark
    adic_le_mark c hl
  rwa [hlen] at h

theorem marked_core_upper : ringKrullDim ActualCore.MarkedRing ≤ 9 := by
  apply (ENat.WithBot.lt_add_one_iff (m := 9)).mp
  change Order.krullDim (PrimeSpectrum ActualCore.MarkedRing) < (10 : ℕ)
  apply Order.krullDim_lt_coe_iff.mpr
  intro l
  have h := (extend_any_chain l).trans completed_upper
  have hn : l.length+142 ≤ 151 := by exact_mod_cast h
  omega

theorem marked_core_exact : ringKrullDim ActualCore.MarkedRing = 9 :=
  le_antisymm marked_core_upper
    (AbsoluteCoreRecovery.core_dimension_of_receiving
      Brent.Paper2.dps48_receiving_compatible)

end
end Brent.Paper2.Geometry.ActualCoreDimension

namespace Brent.Paper2.Geometry.AbsoluteImageDimension
open AbsoluteMarkedSpectra
noncomputable section

/-- The common cover has the dimension of the original marked image.
Strict contraction through the recovered factors compares that same
cover to the marked core. -/
theorem transverse_upper (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ringKrullDim (AffinePrimeImage.LocalImage AbsoluteAggregates.point
      AbsoluteTransverseImage.Cideal (transverse_at_original_mark hr)) ≤ 9 := by
  obtain ⟨c,hc⟩ := AbsoluteCommonCover.exists_cover_exact_dimension hr
  let d := AbsoluteJointCover.ofCommonCover hr c
  have h := Order.krullDim_le_of_strictMono _
    (AbsoluteCoreRecovery.strict_pull d
      (AbsoluteCoreRecovery.actual_totalIdentity hr))
  have h' : ringKrullDim c.R ≤ ringKrullDim ActualCore.MarkedRing := h
  rw [hc] at h'
  exact h'.trans ActualCoreDimension.marked_core_upper

theorem transverse_exact (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ringKrullDim (AffinePrimeImage.LocalImage AbsoluteAggregates.point
      AbsoluteTransverseImage.Cideal (transverse_at_original_mark hr)) = 9 :=
  le_antisymm (transverse_upper hr) (transverse_dimension hr)

theorem compatible_upper (hr : Residual.ActualPhysicalClosure.ReceivingCompatible) :
    ringKrullDim B ≤ 8 := by
  by_contra! h
  have h9 : (9 : WithBot ℕ∞) ≤ ringKrullDim B :=
    (ENat.WithBot.add_one_le_iff (n := 8)).mpr h
  have h10 := AffinePrimeImage.local_image_dimension_succ
    AbsoluteAggregates.point AbsoluteTransverseImage.Cideal
    AbsoluteRawDescent.Bideal (strict_absolute hr)
    AbsoluteComponentBoundary.compatible_at_original_mark 9 h9
  have hh := h10.trans (transverse_upper hr)
  norm_num at hh

theorem compatible_exact : ringKrullDim B = 8 :=
  le_antisymm (compatible_upper Brent.Paper2.dps48_receiving_compatible)
    compatible_dimension

theorem actual_transverse_exact :
    ringKrullDim (AffinePrimeImage.LocalImage AbsoluteAggregates.point
      AbsoluteTransverseImage.Cideal
      (transverse_at_original_mark Brent.Paper2.dps48_receiving_compatible)) = 9 :=
  transverse_exact Brent.Paper2.dps48_receiving_compatible

end
end Brent.Paper2.Geometry.AbsoluteImageDimension
