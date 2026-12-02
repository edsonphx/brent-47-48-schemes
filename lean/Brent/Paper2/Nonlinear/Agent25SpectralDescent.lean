import Brent.Paper2.Nonlinear.Agent25SpectralDet

/-! Characteristic-polynomial equality for the actual cross
operator. No non-zero-divisor hypothesis on the cubic quotient
is used: the middle coefficient defect is computed before
quotienting, then all four coefficients are transported. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent25SpectralDescent
open PhysicalSource ActualCubic ActualCrossReduction
open ActualCrossQuotient ActualCrossSpectralRows Agent25SpectralDet
open Agent25SpectralComplement Agent25SpectralTrace
open CrossProjectorBinding
open PhysicalReference (refR refU refJ0 refJ1)
open scoped BigOperators
variable {K A B : Type*} [Field K] [CharZero K] [DecidableEq K]
  [CommRing A] [CommRing B]

local notation "blk" => CrossPolynomialOperator.block

theorem mapH (f : K →+* A) (e : A →+* B) (b : GraphBase K) (x : K) (t : A) :
    (referenceH f b x t).map e=referenceH (e.comp f) b x (e t) := by
  ext i j
  simp [referenceH,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]

theorem mapJ (f : K →+* A) (e : A →+* B) (b : GraphBase K) (x : K) (t : A) :
    (referenceJ f b x t).map e=referenceJ (e.comp f) b x (e t) := by
  ext i j
  simp [referenceJ,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]

theorem mapDet (e : A →+* B) (M : Matrix (Fin 4) (Fin 4) A) :
    e M.det=(M.map e).det := by
  simpa only [SmallDet.det4_eq] using CrossPolynomialOperator.map_det4 e M

def detGap (M : Mat8 A) : A := (blk M 0).det-(blk M 1).det

theorem mapGap (e : A →+* B) (M : Mat8 A) :
    e (detGap M)=detGap (M.map e) := by
  unfold detGap
  rw [map_sub,mapDet,mapDet,CrossPolynomialOperator.map_block,
    CrossPolynomialOperator.map_block]

theorem mapC1 (e : A →+* B) (M : Matrix (Fin 4) (Fin 4) A) :
    e (SmallDet.c1 M)=SmallDet.c1 (M.map e) := by
  simp [SmallDet.c1,SmallDet.det3,Matrix.submatrix_apply,Matrix.map_apply]

theorem mapC2 (e : A →+* B) (M : Matrix (Fin 4) (Fin 4) A) :
    e (SmallDet.c2 M)=SmallDet.c2 (M.map e) := by
  simp [SmallDet.c2,SmallDet.principal2,Matrix.map_apply]

theorem mapC3 (e : A →+* B) (M : Matrix (Fin 4) (Fin 4) A) :
    e (SmallDet.c3 M)=SmallDet.c3 (M.map e) := by
  simp [SmallDet.c3,Matrix.map_apply]

/-- Polynomial equality in the two independent chart coordinates.
The existing exact field identity holds at EVERY field assignment;
the infinite-field polynomial extensionality theorem (not a finite
or modular sample) therefore supplies its full polynomial lift. -/
theorem free_cubic {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) :
    detGap (referenceH (MvPolynomial.C : K →+* Free K) b m (MvPolynomial.X 1)-
      referenceH (MvPolynomial.C : K →+* Free K) b l (MvPolynomial.X 0))=
      cubicPoly K (chartCoeff b l m) := by
  apply MvPolynomial.funext
  intro a
  let e : Free K →+* K := MvPolynomial.eval a
  change e _=e _
  have he : e.comp MvPolynomial.C=RingHom.id K := by
    ext x
    simp [e]
  rw [mapGap,Matrix.map_sub,mapH,mapH,he]
  have h := chart_expansion (EtaArchive.actualSource b) v l m (a 0) (a 1)
    o.graph.physical o.donor o.intertwiner
    (S_factor (EtaArchive.actualSource b) v l m o.sum o.prod)
    o.shiftL o.shiftR o.gramL o.gramR
  have hchart : referenceH (RingHom.id K) b m (a 1)-
      referenceH (RingHom.id K) b l (a 0)=chart b l m (a 0) (a 1) := by
    unfold referenceH chart chartConstant
    simp only [Matrix.map_id,smul_neg]
    abel
  have hx (i : Fin 2) : e (MvPolynomial.X i)=a i := by simp [e]
  rw [hx,hx,hchart]
  change detDiff (chart b l m (a 0) (a 1))=e _
  rw [h]
  simp [e,cubicPoly,CubicReduction.eval,CubicReduction.mapCoeff]

/-- In the free ring, c3, c1 and the constant coefficient agree;
the difference of c2 is exactly the determinant defect times a
mapped field constant. Both root orders use this same argument. -/
theorem free_coefficients {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) (i j : Fin 2) :
    let f : K →+* Free K := MvPolynomial.C
    let c := MvPolynomial.X i
    let d := MvPolynomial.X j
    let H := referenceH f b l c
    let M := referenceH f b m d
    let J := referenceJ f b l c
    let T := M*J
    (blk T 0).det=(blk T 1).det ∧
    SmallDet.c3 (blk T 0)=SmallDet.c3 (blk T 1) ∧
    SmallDet.c1 (blk T 0)=SmallDet.c1 (blk T 1) ∧
    SmallDet.c2 (blk T 0)-SmallDet.c2 (blk T 1)=
      f ((CubicBalance.block (refR b l) 0).det⁻¹)*detGap (M-H) := by
  dsimp only
  let f : K →+* Free K := MvPolynomial.C
  let c := MvPolynomial.X i
  let d := MvPolynomial.X j
  let H := referenceH f b l c
  let M := referenceH f b m d
  let J := referenceJ f b l c
  let I := referenceJ f b m d
  let T := M*J
  let U := H*I
  let q := referenceQ f b l c
  let r := referenceQ f b m d
  let e := f ((CubicBalance.block (refR b l) 0).det⁻¹)
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hH := referenceH_even f b o.graph.physical l c hd o.gramL
  have hM := referenceH_even f b o.graph.physical m d hd o.gramR
  have hJ := referenceJ_even f b o.graph.physical l c hd o.refL o.gramL
  obtain ⟨hl,hl'⟩ := reference_lift f b o.graph.physical l c hd hc o.r o.refL o.gramL
  obtain ⟨hm,hm'⟩ := reference_lift f b o.graph.physical m d hd hc o.r o.refR o.gramR
  change H*J=q • (1 : Mat8 (Free K)) at hl
  change J*H=q • (1 : Mat8 (Free K)) at hl'
  change M*I=r • (1 : Mat8 (Free K)) at hm
  have hprod : T*U=(q*r) • (1 : Mat8 (Free K)) := by
    change (M*J)*(H*I)=_
    calc
      _ = M*(J*H)*I := by noncomm_ring
      _ = _ := by rw [hl',Matrix.mul_smul,mul_one,Matrix.smul_mul,hm,smul_smul]
  have hT := even8_mul hM hJ
  have hp (g : Fin 2) := block_inverse T U (q*r) hT hprod g
  have hJD (g : Fin 2) : (blk J g).det=e*q^2 :=
    free_inverse_det b o.graph.physical l hd hc o.r o.refL o.gramL i g
  have hMD := ActualSpectralReferenceDet.reference_det_equal f b o.graph.physical
    m d hd hc o.r o.refR o.gramR
  have hTD : (blk T 0).det=(blk T 1).det := by
    change (blk (M*J) 0).det=(blk (M*J) 1).det
    rw [show blk (M*J) 0=blk M 0*blk J 0 from blockAt8_left M J hM 0 0,
      show blk (M*J) 1=blk M 1*blk J 1 from blockAt8_left M J hM 1 1,
      Matrix.det_mul,Matrix.det_mul,hJD 0,hJD 1,hMD]
  obtain ⟨ht,hu⟩ := normalized_traces f o hO c d
  change Matrix.trace (blk T 0)-Matrix.trace (blk T 1)=0 at ht
  change Matrix.trace (blk U 0)-Matrix.trace (blk U 1)=0 at hu
  obtain ⟨h3,h1⟩ := outer_coefficients (blk T 0) (blk T 1) (blk U 0) (blk U 1)
    (q*r) (mul_ne_zero (free_q_ne b l i) (free_q_ne b m j))
    (hp 0) (hp 1) hTD (sub_eq_zero.mp ht) (sub_eq_zero.mp hu)
  have hmiddle := middle_defect (blk H 0) (blk H 1) (blk M 0) (blk M 1)
    (blk J 0) (blk J 1) q e (free_q_ne b l i)
    (block_inverse H J q hH hl 0) (block_inverse H J q hH hl 1)
    (hJD 0) (hJD 1)
    (by simpa only [show blk T 0=blk M 0*blk J 0 from blockAt8_left M J hM 0 0,
      show blk T 1=blk M 1*blk J 1 from blockAt8_left M J hM 1 1] using hTD)
    (by simpa only [show blk T 0=blk M 0*blk J 0 from blockAt8_left M J hM 0 0,
      show blk T 1=blk M 1*blk J 1 from blockAt8_left M J hM 1 1] using h3)
    (by simpa only [show blk T 0=blk M 0*blk J 0 from blockAt8_left M J hM 0 0,
      show blk T 1=blk M 1*blk J 1 from blockAt8_left M J hM 1 1] using h1)
  refine ⟨hTD,h3,h1,?_⟩
  change SmallDet.c2 (blk T 0)-SmallDet.c2 (blk T 1)=e*detGap (M-H)
  rw [show blk T 0=blk M 0*blk J 0 from blockAt8_left M J hM 0 0,
    show blk T 1=blk M 1*blk J 1 from blockAt8_left M J hM 1 1]
  exact hmiddle

/-- Evaluation into an arbitrary commutative ring, rather than
localization of the cubic coordinate ring. -/
theorem mapped_cubic (f : K →+* A) {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (c d : A) :
    detGap (referenceH f b m d-referenceH f b l c)=
      CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d := by
  let e := MvPolynomial.eval₂Hom f (![c,d] : Fin 2 → A)
  have he : e.comp MvPolynomial.C=f := by ext x; simp [e]
  have h := congrArg e (free_cubic o)
  rw [mapGap,Matrix.map_sub,mapH,mapH,he] at h
  simpa [e,cubicPoly,CubicReduction.eval,CubicReduction.mapCoeff] using h

theorem charpoly_of_cubic_det (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) (c d : A)
    (hz : detGap (referenceH f b m d-referenceH f b l c)=0) :
    (blk (referenceH f b m d*referenceJ f b l c) 0).charpoly=
    (blk (referenceH f b m d*referenceJ f b l c) 1).charpoly := by
  let e := MvPolynomial.eval₂Hom f (![c,d] : Fin 2 → A)
  have he : e.comp MvPolynomial.C=f := by ext x; simp [e]
  obtain ⟨h0,h3,h1,h2⟩ := free_coefficients o hO 0 1
  dsimp only at h0 h3 h1 h2
  have k0 := congrArg e h0
  have k3 := congrArg e h3
  have k1 := congrArg e h1
  have k2 := congrArg e h2
  rw [mapDet,mapDet,CrossPolynomialOperator.map_block,CrossPolynomialOperator.map_block,
    Matrix.map_mul,Matrix.map_mul,mapH,mapJ,mapH,mapJ,he] at k0
  rw [mapC3,mapC3,CrossPolynomialOperator.map_block,CrossPolynomialOperator.map_block,
    Matrix.map_mul,Matrix.map_mul,mapH,mapJ,mapH,mapJ,he] at k3
  rw [mapC1,mapC1,CrossPolynomialOperator.map_block,CrossPolynomialOperator.map_block,
    Matrix.map_mul,Matrix.map_mul,mapH,mapJ,mapH,mapJ,he] at k1
  rw [map_sub,mapC2,mapC2,CrossPolynomialOperator.map_block,CrossPolynomialOperator.map_block,
    Matrix.map_mul,Matrix.map_mul,mapH,mapJ,mapH,mapJ,
    map_mul,mapGap,Matrix.map_sub,mapH,mapH,he] at k2
  simp only [e,MvPolynomial.eval₂Hom_X,Matrix.cons_val_zero,Matrix.cons_val_one] at k0 k3 k1 k2
  rw [hz,mul_zero] at k2
  rw [SmallDet.charpoly_formula,SmallDet.charpoly_formula,SmallDet.det4_eq,
    SmallDet.det4_eq,k0,k3,k1,sub_eq_zero.mp k2]

theorem charpoly_on_cubic (f : K →+* A)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m) (hO : (Om b.physical).det≠0) (c d : A)
    (hz : CubicReduction.eval (CubicReduction.mapCoeff f (chartCoeff b l m)) c d=0) :
    (blk (referenceH f b m d*referenceJ f b l c) 0).charpoly=
      (blk (referenceH f b m d*referenceJ f b l c) 1).charpoly ∧
    (blk (referenceH f b l c*referenceJ f b m d) 0).charpoly=
      (blk (referenceH f b l c*referenceJ f b m d) 1).charpoly := by
  have h := mapped_cubic f o c d
  rw [hz] at h
  refine ⟨charpoly_of_cubic_det f o hO c d h,?_⟩
  apply charpoly_of_cubic_det f o.swapped hO d c
  have hn : referenceH f b l c-referenceH f b m d=
      -(referenceH f b m d-referenceH f b l c) := by abel
  rw [hn]
  unfold detGap at h ⊢
  change (-(blk (referenceH f b m d-referenceH f b l c) 0)).det-
    (-(blk (referenceH f b m d-referenceH f b l c) 1)).det=0
  simpa [Matrix.det_neg] using h

end Brent.Paper2.Nonlinear.Receiving.Agent25SpectralDescent
