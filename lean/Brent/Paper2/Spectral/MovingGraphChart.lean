import Brent.Paper2.Spectral.BlockCoefficientMap

/-! Transport the marked graph and its sixteen formal directions
along any moving complete joint projector family with the prescribed
constant coefficients. Invertibility of the transport and the graph
denominator are proved, not imposed as additional hypotheses. -/
namespace Brent.Paper2.Spectral.MovingGraphChart
open scoped BigOperators
open MvPowerSeries GraphTransport
open IntertwinerFormalCoordinates
open BlockCoefficientMap (BM map hom map_top map_bottom map_block
  matrix_unit_of_mark unit_of_identity_mark const_mark)
open ProjectorTransport (transport intertwines transport_self move_invariant)
open MarkedGraphSplit (upper lower)

variable {K I L σ : Type*} [Field K] [CharZero K]
  [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

abbrev PS (σ K : Type*) := R σ K
abbrev M (I K : Type*) := Matrix I I K

variable (q : L → BM I K) (t : M I K)
abbrev A := upper q t
abbrev D := lower q t

noncomputable def constB (P : BM I K) : BM I (PS σ K) :=
  map (MvPowerSeries.C : K →+* PS σ K) P

noncomputable def movingFrame (p : L → BM I (PS σ K)) : BM I (PS σ K) :=
  transport p (fun i => constB (σ:=σ) (q i)) *
    constB (σ:=σ) (MarkedGraphSplit.frame q t)

theorem transport_mark (p : L → BM I (PS σ K))
    (hp : ∀ l, map constantCoeff (p l)=q l)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1) :
    map constantCoeff (transport p (fun i => constB (σ:=σ) (q i)))=1 := by
  change hom constantCoeff (transport p (fun i => constB (σ:=σ) (q i)))=1
  simp only [transport,map_sum,map_mul]
  have h (l : L) : hom constantCoeff (p l)=q l := hp l
  have h' (l : L) : hom constantCoeff (constB (σ:=σ) (q l))=q l :=
    const_mark (q l)
  simp_rw [h,h']
  exact transport_self q (fun i => by simpa using ho i i) hc

theorem frame_mark (p : L → BM I (PS σ K))
    (hp : ∀ l, map constantCoeff (p l)=q l)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1) :
    map constantCoeff (movingFrame q t p)=MarkedGraphSplit.frame q t := by
  rw [movingFrame,BlockCoefficientMap.map_mul,transport_mark q p hp ho hc,
    constB,const_mark,one_mul]

theorem frame_unit (p : L → BM I (PS σ K))
    (hp : ∀ l, map constantCoeff (p l)=q l)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1) :
    IsUnit (movingFrame q t p) := by
  have hW := unit_of_identity_mark _ (transport_mark q p hp ho hc)
  have hF : IsUnit (MarkedGraphSplit.frame q t) :=
    ⟨⟨_,MarkedGraphSplit.inverse q t,MarkedGraphSplit.frame_inverse q t,
      MarkedGraphSplit.inverse_frame q t⟩,rfl⟩
  exact hW.mul (hF.map (hom (MvPowerSeries.C : K →+* PS σ K)))

theorem frame_relation (p : L → BM I (PS σ K))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1) (hi : ∀ l, invariant (q l) t) (l : L) :
    p l*movingFrame q t p=movingFrame q t p*
      diag ((A q t l).map (MvPowerSeries.C : K →+* PS σ K))
        ((D q t l).map MvPowerSeries.C) := by
  let f := hom (MvPowerSeries.C : K →+* PS σ K)
  let q' : L → BM I (PS σ K) := fun i => f (q i)
  have hq' : ∀ i j, q' i*q' j=if i=j then q' i else 0 := by
    intro i j
    change f (q i)*f (q j)=_
    rw [← map_mul,ho]
    split <;> simp [q']
  have h := intertwines p q' hp hq' l
  have hf := congrArg f (MarkedGraphSplit.frame_intertwines q t ho hc hi l)
  rw [map_mul,map_mul] at hf
  change q' l*constB (σ:=σ) (MarkedGraphSplit.frame q t)=
    constB (σ:=σ) (MarkedGraphSplit.frame q t)*
      map (MvPowerSeries.C : K →+* PS σ K) (diag (A q t l) (D q t l)) at hf
  rw [diag,map_block] at hf
  change p l*(transport p q'*constB (σ:=σ) (MarkedGraphSplit.frame q t))=_
  rw [← mul_assoc,h,mul_assoc,hf,← mul_assoc]
  rfl

theorem top_unit (p : L → BM I (PS σ K))
    (hp : ∀ l, map constantCoeff (p l)=q l)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1)
    (b : Module.Basis (Fin 16) K (E (A q t) (D q t))) :
    IsUnit (top (movingFrame q t p) (family (σ:=σ) (A q t) (D q t) b)) := by
  apply matrix_unit_of_mark
  rw [map_top,frame_mark q t p hp ho hc,family_mark,
    MarkedGraphSplit.frame_zero_top]
  exact isUnit_one

/-- Exact all-orders chart with the recovered sixteen coordinates.
The moving projectors themselves are the only varying spectral
input; the graph and both chart inverses are constructed here. -/
theorem exists_chart (p : L → BM I (PS σ K))
    (hp : ∀ i j, p i*p j=if i=j then p i else 0)
    (hmark : ∀ l, map constantCoeff (p l)=q l)
    (ho : ∀ i j, q i*q j=if i=j then q i else 0)
    (hc : ∑ l, q l=1) (hi : ∀ l, invariant (q l) t)
    (b : Module.Basis (Fin 16) K (E (A q t) (D q t))) :
    ∃ T : M I (PS σ K), ∃ Q : BM I (PS σ K),
      ∃ u : (M I (PS σ K))ˣ,
      T.map constantCoeff=t ∧
      (∀ l, invariant (p l) T) ∧
      top Q T=(↑u⁻¹ : M I (PS σ K)) ∧
      (∀ i, recover (A q t) (D q t) b (transform Q T u⁻¹) i=X (Sum.inr i)) := by
  let x := family (σ:=σ) (A q t) (D q t) b
  let W := movingFrame q t p
  obtain ⟨w,hw⟩ := frame_unit q t p hmark ho hc
  obtain ⟨u,hu⟩ := top_unit q t p hmark ho hc b
  have hu' : top W x=(u : M I (PS σ K)) := hu.symm
  let T := transform W x u
  let Q : BM I (PS σ K) := ↑w⁻¹
  have hQ : Q*W=1 := by change (↑w⁻¹ : BM I (PS σ K))*W=1; rw [← hw,Units.inv_mul]
  have hW := frame_mark q t p hmark ho hc
  have hx := family_mark (σ:=σ) (A q t) (D q t) b
  have htop : (top W x).map constantCoeff=1 := by
    rw [map_top,hW,hx,MarkedGraphSplit.frame_zero_top]
  have hbottom : (bottom W x).map constantCoeff=t := by
    rw [map_bottom,hW,hx,MarkedGraphSplit.frame_zero_bottom]
  have hT : T.map constantCoeff=t := by
    have h := congrArg (fun m : M I (PS σ K) => m.map constantCoeff)
      (transform_mul W x u hu')
    rw [Matrix.map_mul,htop,hbottom,mul_one] at h
    exact h
  obtain ⟨ha,hd⟩ := MarkedGraphSplit.diagonal_orthogonal q t ho hi
  obtain ⟨_,hD⟩ := MarkedGraphSplit.diagonal_complete q t hc hi
  have hproj : LinearMap.IsProj (E (A q t) (D q t)) (F (A q t) (D q t)) :=
    (LinearMap.isProj_range_iff_isIdempotentElem _).mpr
      (IntertwinerDimension.projection_idempotent _ _ ha hd hD)
  refine ⟨T,Q,u,hT,?_,(inverse_chart W Q x u hu' hQ).1,?_⟩
  · intro l
    apply move_invariant (p l) _ W x u hu' (frame_relation q t p hp ho hc hi l)
    simpa [invariant,top,bottom,diag,block] using
      family_intertwines (σ:=σ) (A q t) (D q t) b ha hd l
  · intro i
    rw [show transform Q T u⁻¹=x from inverse_chart_recover W Q x u hu' hQ]
    exact recover_family (A q t) (D q t) b hproj i

end Brent.Paper2.Spectral.MovingGraphChart
