import Brent.Paper2.RestrictedDimensions.Saturation.Substitution

/-! Equality of the full orbit/surface image and its normalized chart.
The parameter spaces are open charts of the actual invertible
matrices, product-one scalings and original rational surface.
The full chart has 146 independent coordinates before normalization. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily MvPolynomial
open scoped BigOperators
noncomputable section

variable (K : Type) [Field K] [CharZero K]

def normToFullValues : Fin 143 → Germ K 146 :=
  normalizedValues K (normalizedChartAction K fullSlot)
    (param K 146 144) (param K 146 145)

theorem normToFull_residue : ∀ j, residue K 146 (normToFullValues K j) = 0 := by
  apply normalizedValues_residue K
  · exact normalizedChart_matrix_residue K fullSlot
  · intro s m
    exact congrArg (fun u : Kˣ => (u : K)) (normalizedChart_scale_residue K fullSlot s m)
  · simp
  · simp

def normToFull : Germ K 143 →+* Germ K 146 :=
  substitute K (normToFullValues K) (normToFull_residue K)

theorem normToFull_family (c : Fin 4) (t : K) (ht : t ≠ 0) :
    (normalizedFamily K c t ht).map (normToFull K) = fullFamily K c t ht := by
  let A := normalizedChartAction K fullSlot
  have hslots : ∀ g, (normSlot g).elim 0 (normToFullValues K) = readSlot A g :=
    normalizedValues_slots K A _ _
      (normalizedAction_matrix _ _) (normalizedAction_scale _ _)
  have hT : normToFullValues K tIndex = param K 146 144 :=
    normalizedValues_t K A _ _
  have hH : normToFullValues K hIndex = param K 146 145 :=
    normalizedValues_h K A _ _
  have he := substitute_chartFamily K normSlot tIndex hIndex c t ht
    (normToFullValues K) (normToFull_residue K) A hslots 144 145 hT hH
  change (normalizedFamily K c t ht).map (normToFull K) =
    action (chartSurface K c t ht 144 145) A.matrix A.scale at he
  rw [he]
  exact normalizedAction_preserves (chartAction K fullSlot) _ _

def fullToNormValues : Fin 146 → Germ K 143 :=
  fullValues K (chartAction K normSlot) (param K 143 tIndex) (param K 143 hIndex)

theorem fullToNorm_residue : ∀ j, residue K 143 (fullToNormValues K j) = 0 := by
  apply fullValues_residue K
  · exact chartMatrix_residue K normSlot
  · intro s m
    exact congrArg (fun u : Kˣ => (u : K)) (chartAction_scale_residue K normSlot s m)
  · simp
  · simp

def fullToNorm : Germ K 146 →+* Germ K 143 :=
  substitute K (fullToNormValues K) (fullToNorm_residue K)

theorem fullToNorm_family (c : Fin 4) (t : K) (ht : t ≠ 0) :
    (fullFamily K c t ht).map (fullToNorm K) = normalizedFamily K c t ht := by
  let A := chartAction K normSlot
  have hslots : ∀ g, (fullSlot g).elim 0 (fullToNormValues K) = readSlot A g :=
    fullValues_slots K A _ _
  have hT : fullToNormValues K 144 = param K 143 tIndex := by
    simp [fullToNormValues,fullValues]
  have hH : fullToNormValues K 145 = param K 143 hIndex := by
    simp [fullToNormValues,fullValues]
  exact substitute_chartFamily K fullSlot 144 145 c t ht
    (fullToNormValues K) (fullToNorm_residue K) A hslots tIndex hIndex hT hH

abbrev AmbientPolynomial := MvPolynomial V K

def imagePull {n : Nat} (p : Dec (Germ K n)) :
    AmbientPolynomial K →ₐ[K] Germ K n := MvPolynomial.aeval p.coordinates

theorem imagePull_map {n m : Nat} (p : Dec (Germ K n))
    (f : Germ K n →+* Germ K m)
    (hf : ∀ a : K, f (algebraMap K (Germ K n) a) = algebraMap K (Germ K m) a) :
    f.comp (imagePull K p).toRingHom = (imagePull K (p.map f)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [imagePull] using hf a
  · intro x
    rcases x with ⟨s,m,a⟩
    cases m <;> simp [imagePull,Decomposition.coordinates,Decomposition.map]

def fullPull (c : Fin 4) (t : K) (ht : t ≠ 0) :
    AmbientPolynomial K →ₐ[K] Germ K 146 := imagePull K (fullFamily K c t ht)

def normalizedPull (c : Fin 4) (t : K) (ht : t ≠ 0) :
    AmbientPolynomial K →ₐ[K] Germ K 143 := imagePull K (normalizedFamily K c t ht)

theorem fullPull_factor (c : Fin 4) (t : K) (ht : t ≠ 0) :
    (normToFull K).comp (normalizedPull K c t ht).toRingHom =
      (fullPull K c t ht).toRingHom := by
  unfold normalizedPull fullPull
  rw [imagePull_map K _ _ (fun a => substitute_const K _ _ a),normToFull_family]

theorem normalizedPull_factor (c : Fin 4) (t : K) (ht : t ≠ 0) :
    (fullToNorm K).comp (fullPull K c t ht).toRingHom =
      (normalizedPull K c t ht).toRingHom := by
  unfold fullPull normalizedPull
  rw [imagePull_map K _ _ (fun a => substitute_const K _ _ a),fullToNorm_family]

theorem image_kernel_eq (c : Fin 4) (t : K) (ht : t ≠ 0) :
    RingHom.ker (fullPull K c t ht).toRingHom =
      RingHom.ker (normalizedPull K c t ht).toRingHom := by
  ext p
  simp only [RingHom.mem_ker]
  constructor
  · intro hp
    rw [← normalizedPull_factor K c t ht,RingHom.comp_apply,hp,map_zero]
  · intro hp
    rw [← fullPull_factor K c t ht,RingHom.comp_apply,hp,map_zero]

/-- The actual prime ideal of the generic orbit-saturated surface is
the kernel of the full group/surface rational coordinate map. The
origin germ contains the generic point of this irreducible parameter
chart; passing to its fraction field preserves this kernel. -/
abbrev SaturationRing (c : Fin 4) (t : K) (ht : t ≠ 0) :=
  ImageRing (fullPull K c t ht)

abbrev SaturationLocal (c : Fin 4) (t : K) (ht : t ≠ 0) :=
  ImageLocal (fullPull K c t ht)

theorem fullPull_generic_kernel (c : Fin 4) (t : K) (ht : t ≠ 0) :
    RingHom.ker ((algebraMap (Germ K 146) (FractionRing (Germ K 146))).comp
      (fullPull K c t ht).toRingHom) =
      RingHom.ker (fullPull K c t ht).toRingHom := by
  ext p
  simp only [RingHom.mem_ker,RingHom.comp_apply]
  constructor
  · intro h
    exact IsFractionRing.injective (Germ K 146) (FractionRing (Germ K 146))
      (by simpa only [map_zero] using h)
  · intro h
    rw [h,map_zero]

theorem brentIdeal_le_image_kernel (c : Fin 4) (t : K) (ht : t ≠ 0) :
    brentIdeal K (Fin 4) (Fin 48) ≤ RingHom.ker (fullPull K c t ht).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨a,b,z⟩,rfl⟩
  exact GermFamily.pullPoly_equation (fullFamily K c t ht)
    (chartFamily_solves K fullSlot 144 145 c t ht) a b z

theorem saturation_upper (c : Fin 4) (t : K) (ht : t ≠ 0) :
    ringKrullDim (SaturationRing K c t ht) ≤ 143 := by
  change ringKrullDim (AmbientPolynomial K ⧸
    RingHom.ker (fullPull K c t ht).toRingHom) ≤ 143
  rw [image_kernel_eq K c t ht]
  exact image_dimension_upper (normalizedPull K c t ht)

theorem saturation_local_global (c : Fin 4) (t : K) (ht : t ≠ 0) :
    ringKrullDim (SaturationLocal K c t ht) = ringKrullDim (SaturationRing K c t ht) :=
  image_local_global (fullPull K c t ht)

end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.image_kernel_eq
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.fullPull_generic_kernel
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.brentIdeal_le_image_kernel
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.saturation_upper
