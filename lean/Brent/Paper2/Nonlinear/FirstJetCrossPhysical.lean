import Brent.Paper2.Nonlinear.FirstJetCrossPolynomial

/-! Physical binding of every C195 first-order cross entry. The
polynomial certificate is transferred through the actual donor
gauge, weighted resolvent, trace selector and odd correction.
The rational mark is not used for a zero test. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPhysical
open scoped BigOperators
open PhysicalSource SourceAlternating SourceAffineBinding GraphReflection
open CubicBalance DonorDivisionWords DonorDivisionPolynomial
open FirstJetSlots FirstJetCoefficient FirstJetPhysical
open FirstJetCrossPolynomial FirstJetNormalizedDiagonal
open FirstJetResolvent (Wstar Wnumer fullStar fullStar_block
  donor_blockAt scale_ne)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def colGauge (p : Base K) (i j : Fin 4) : K :=
  DonorPolynomial.rowScale p i*DonorPolynomial.colScale p j/donDen p

theorem wd_ne (p : Base K) (u : UnitOpen p) (hr : p.r≠0)
    (htd : ratioD p≠0) : wd p≠0 :=
  mul_ne_zero (scale_ne p u hr) htd

theorem tm_ne (p : Base K) (u : UnitOpen p) (hs : p.s≠0)
    (hr : p.r≠0) (hm : traceM p≠0) : tm p≠0 := by
  simp [tm,hs,hr,u.z1,hm]

theorem traceD_ne (p : Base K) (u : UnitOpen p) (hs : p.s≠0)
    (hr : p.r≠0) (htd : ratioD p≠0) (hm : traceM p≠0) :
    traceD p≠0 := by
  unfold traceD
  exact mul_ne_zero (mul_ne_zero u.A (wd_ne p u hr htd)) (tm_ne p u hs hr hm)

theorem scalarClear_ne (b : GraphBase K) (u : GraphOpen b)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hm : traceM b.physical≠0) :
    scalarClear b.physical≠0 := by
  simp [scalarClear,u.physical.A,u.physical.z1,u.refl,u.oddScalar,
    wd_ne _ u.physical hr htd,tm_ne _ u.physical hs hr hm]

theorem traceSelector (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0) :
    ell b t=traceN b.physical/traceD b.physical := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero_of_traceCommon _ u.physical hc
  let p := b.physical
  have hD := ellDen_nonzero p u.physical htd hm
  have hL : ellDen p*ell b t=Ltotal p := by
    rw [ell_binding b u t ht hs hr htd hc]
    field_simp [hD]
  apply (eq_div_iff (traceD_ne p u.physical hs hr htd hm)).mpr
  apply mul_left_cancel₀ (show (12 : K)≠0 by norm_num)
  calc
    _ = (12*traceD p)*ell b t := by ring
    _ = (p.s*p.r^2*ellDen p)*ell b t := by rw [traceD_binding]
    _ = p.s*p.r^2*Ltotal p := by rw [mul_assoc,hL]
    _ = _ := (traceN_binding p).symm

/-- Every donor block entry uses the common gauge, including the
minus sign of the lower donor denominator. -/
theorem donor_red (p : Base K) (u : UnitOpen p)
    (h : Fin 4) (g k : Fin 2) (i j : Fin 4)
    (hgrade : (g.val+k.val)%2=h.val/2) :
    blockAt (D p h) g k i j=colGauge p i j*mRed p h g i j := by
  rw [donor_blockAt,if_pos hgrade]
  fin_cases g
  · have hM := DonorPolynomial.reduced_binding p u h i j
    simp only [mRed,baseOf,signOf,if_pos rfl,one_mul,colGauge,donDen]
    field_simp [DonorPolynomial.denominator_ne p u]
    linear_combination -hM
  · have hM := DonorPolynomial.reduced_binding (flip p) u.flip h i j
    rw [DonorPolynomial.rowScale_flip,DonorPolynomial.colScale_flip,
      DonorPolynomial.denominator_flip] at hM
    simp only [mRed,baseOf,signOf,show (1 : Fin 2)≠0 by decide,
      if_false,neg_mul,one_mul,colGauge,donDen]
    field_simp [DonorPolynomial.denominator_ne p u]
    linear_combination hM

theorem Wstar_entry (p : Base K) (t : K) (h i j : Fin 4) :
    Wstar p t h i j=
      (cgDen p/(donDen p*scale p))*
        DonorPolynomial.rowScale p i*DonorPolynomial.colScale p j*
        Wnumer p t h i j := by
  simp [Wstar,don,col,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem Wnumer_entry (p : Base K) (t : K)
    (ht : ratioD p*t=ratioN p) (htd : ratioD p≠0) (h i j : Fin 4) :
    Wnumer p t h i j=Wclear p h i j/ratioD p := by
  have hW := congrFun (congrFun (Wclear_binding p t ht h) i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hW
  exact (eq_div_iff htd).mpr (by simpa only [mul_comm] using hW)

/-- The same reduced gauge recovers the entire weighted resolvent,
not only its diagonal entries. -/
theorem W_red (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hr : b.physical.r≠0) (htd : ratioD b.physical≠0)
    (h : Fin 4) (g k : Fin 2) (i j : Fin 4)
    (hgrade : (g.val+k.val)%2=h.val/2) :
    blockAt (fullStar b t h) g k i j=
      colGauge b.physical i j*(cgDen b.physical/wd b.physical)*
        wRed b.physical h g i j := by
  let p := b.physical
  have hd := donDen_ne p u.physical
  have hsc := scale_ne p u.physical hr
  have ht' : ratioD (flip p)*t=ratioN (flip p) := by
    simpa only [ratioD_flip,ratioN_flip] using ht
  have htd' : ratioD (flip p)≠0 := by simpa only [ratioD_flip] using htd
  have hcg : cgDen (flip p)=cgDen p := rfl
  rw [fullStar_block,if_pos hgrade]
  fin_cases g
  · simp only [if_pos rfl,wRed,baseOf,signOf,one_mul]
    rw [Wstar_entry,Wnumer_entry p t ht htd]
    unfold colGauge wd
    field_simp [hd,hsc,htd] <;> ring
  · simp only [show (1 : Fin 2)≠0 by decide,if_false,wRed,baseOf,signOf,
      Matrix.neg_apply,neg_mul,one_mul]
    rw [Wstar_entry,Wnumer_entry (flip p) t ht' htd',
      donDen_flip,scale_flip,ratioD_flip,hcg,
      DonorPolynomial.rowScale_flip,DonorPolynomial.colScale_flip]
    unfold colGauge wd
    field_simp [hd,hsc,htd] <;> ring

/-- Scalar extraction of the original even transformed jet. -/
theorem even_entry (b : GraphBase K) (t : K) (h g : Fin 2) (i j : Fin 4) :
    blockAt (FirstJetTrace.scaledEvenDot b t h) g g i j=
      ∑ k : Fin 2, (gauge b).V h k*
        blockAt (fullStar b t (evenIndex k)) g g i j+
        ((if k=1 then EtaDivisionData.etaDen b.physical/b.A else 0)*
          (gauge b).V h k-ell b t*(gauge b).V h k)*
          blockAt (D b.physical (evenIndex k)) g g i j := by
  simp [FirstJetTrace.scaledEvenDot,evenIndex,blockAt,Matrix.sum_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem odd_entry (b : GraphBase K) (t : K) (h g : Fin 2) (i j : Fin 4) :
    blockAt (oddDot b t h) g (1-g) i j=
      ∑ k : Fin 2, (gauge b).Vo h k*
        blockAt (fullStar b t (oddIndex k)) g (1-g) i j+
        (Y b h k-ell b t/q0 b*(gauge b).Vo h k)*
          blockAt (D b.physical (oddIndex k)) g (1-g) i j := by
  simp [oddDot,blockAt,Matrix.sum_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

/-- The even polynomial is precisely the physical even entry
multiplied by the common clearing scalar. -/
theorem even_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (h g : Fin 2) (i j : Fin 4) :
    scalarClear b.physical*blockAt (FirstJetTrace.scaledEvenDot b t h) g g i j=
      colGauge b.physical i j*evenClear b.physical h g i j := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero_of_traceCommon _ u.physical hc
  let p := b.physical
  have hgrade (k : Fin 2) : (g.val+g.val)%2=(evenIndex k).val/2 := by
    fin_cases g <;> fin_cases k <;> decide
  have hW (k : Fin 2) := W_red b u t ht hr htd (evenIndex k) g g i j (hgrade k)
  have hM (k : Fin 2) := donor_red p u.physical (evenIndex k) g g i j (hgrade k)
  rw [even_entry]
  simp_rw [hW,hM,gaugeV_binding b u,traceSelector b u t ht hs hr htd hc]
  simp only [Matrix.smul_apply,smul_eq_mul,evenClear,Fin.sum_univ_two,
    if_pos rfl,show (0 : Fin 2)≠1 by decide,if_false]
  unfold scalarClear traceD
  have hw := wd_ne p u.physical hr htd
  have hm' := tm_ne p u.physical hs hr hm
  field_simp [u.physical.A,u.physical.z1,u.refl,u.oddScalar,hw,hm'] <;> ring

/-- Odd scalar clearing includes the actual trace and eta correction.
In particular no odd--odd vanishing is used in the cross check. -/
theorem odd_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (h g : Fin 2) (i j : Fin 4) :
    scalarClear b.physical*blockAt (oddDot b t h) g (1-g) i j=
      colGauge b.physical i j*oddClear b.physical h g i j := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero_of_traceCommon _ u.physical hc
  let p := b.physical
  have hgrade (k : Fin 2) : (g.val+(1-g).val)%2=(oddIndex k).val/2 := by
    fin_cases g <;> fin_cases k <;> decide
  have hW (k : Fin 2) := W_red b u t ht hr htd (oddIndex k) g (1-g) i j (hgrade k)
  have hM (k : Fin 2) := donor_red p u.physical (oddIndex k) g (1-g) i j (hgrade k)
  rw [odd_entry]
  simp_rw [hW,hM,gaugeVo_binding b u,Y_binding b u he,q0_binding b u,
    traceSelector b u t ht hs hr htd hc]
  simp only [Matrix.smul_apply,smul_eq_mul,oddClear,etaPart,Fin.sum_univ_two]
  unfold scalarClear traceD
  have hw := wd_ne p u.physical hr htd
  have hm' := tm_ne p u.physical hs hr hm
  field_simp [u.physical.A,u.physical.z1,u.refl,u.oddScalar,hw,hm'] <;> ring

def evenValue (b : GraphBase K) (t : K) (h g : Fin 2) (i j : Fin 4) : K :=
  blockAt (FirstJetTrace.scaledEvenDot b t h) g g i j

def oddValue (b : GraphBase K) (t : K) (h g : Fin 2) (i j : Fin 4) : K :=
  blockAt (oddDot b t h) g (1-g) i j

def residual (b : GraphBase K) (t : K) (h g : Fin 2) (i j : Fin 4) : K :=
  (evenWeight b.physical i-evenWeight b.physical j)*oddValue b t h g i j+
  normWeight b.physical h j*(evenValue b t 0 g i j-
    evenWeight b.physical i*evenValue b t 1 g i j)-
  normWeight b.physical h i*(evenValue b t 0 (1-g) i j-
    evenWeight b.physical j*evenValue b t 1 (1-g) i j)

/-- Exact equality between the cleared polynomial and the original
physical cross entry, with all denominator factors accounted for. -/
theorem residual_binding (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (h g : Fin 2) (i j : Fin 4) :
    scalarClear b.physical*(graphEntry b.physical 1 i*graphEntry b.physical 1 j)*
      residual b t h g i j=
      colGauge b.physical i j*crossPolynomial b.physical h g i j := by
  let p := b.physical
  have hi := graphEntry1_nonzero p i hc
  have hj := graphEntry1_nonzero p j hc
  have hE (k e : Fin 2) :
      scalarClear p*evenValue b t k e i j=colGauge p i j*evenClear p k e i j :=
    even_binding b u t ht hs hr htd hc k e i j
  have hO : scalarClear p*oddValue b t h g i j=colGauge p i j*oddClear p h g i j :=
    odd_binding b u t ht hs hr htd hc he h g i j
  calc
    _ = (graphEntry p 0 i*graphEntry p 1 j-
          graphEntry p 0 j*graphEntry p 1 i)*(scalarClear p*oddValue b t h g i j)+
        graphEntry p (oddIndex h) j*
          (graphEntry p 1 i*(scalarClear p*evenValue b t 0 g i j)-
            graphEntry p 0 i*(scalarClear p*evenValue b t 1 g i j))-
        graphEntry p (oddIndex h) i*
          (graphEntry p 1 j*(scalarClear p*evenValue b t 0 (1-g) i j)-
            graphEntry p 0 j*(scalarClear p*evenValue b t 1 (1-g) i j)) := by
          unfold residual evenWeight normWeight
          rw [entry_ratio p u.physical 0 i hi,entry_ratio p u.physical 0 j hj,
            entry_ratio p u.physical (oddIndex h) i hi,
            entry_ratio p u.physical (oddIndex h) j hj]
          field_simp [hi,hj] <;> ring
    _ = _ := by
      simp only [hO,hE]
      unfold crossPolynomial
      ring

theorem residual_zero (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (h g : Fin 2) (i j : Fin 4) :
    residual b t h g i j=0 := by
  have hm : traceM b.physical≠0 :=
    FirstJetTraceFactors.traceM_nonzero_of_traceCommon _ u.physical hc
  have hres := residual_binding b u t ht hs hr htd hc he h g i j
  rw [cross_zero,mul_zero] at hres
  exact (mul_eq_zero.mp hres).resolve_left
    (mul_ne_zero (scalarClear_ne b u hs hr htd hm)
      (mul_ne_zero (graphEntry1_nonzero _ i hc) (graphEntry1_nonzero _ j hc)))

def referenceDot (b : GraphBase K) (t : K) (g : Fin 2) : M4 (K:=K) :=
  blockAt (FirstJetTrace.scaledEvenDot b t 1) g g

def evenNormDot (b : GraphBase K) (t : K) (g : Fin 2) : M4 (K:=K) :=
  (blockAt (FirstJetTrace.scaledEvenDot b t 0) g g-
    evenDiag b.physical*referenceDot b t g)*invDiag b.physical

theorem normalizedDot_entry (b : GraphBase K) (t : K)
    (h g : Fin 2) (i j : Fin 4) :
    normalizedDot b t (referenceDot b t) h g i j=
      (oddValue b t h g i j-
        normWeight b.physical h i*evenValue b t 1 (1-g) i j)*
        (E b.physical 1 j)⁻¹ := by
  simp [normalizedDot,Ndiag,invDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.sub_apply,referenceDot,oddValue,evenValue]

theorem evenNormDot_entry (b : GraphBase K) (t : K) (g : Fin 2) (i j : Fin 4) :
    evenNormDot b t g i j=
      (evenValue b t 0 g i j-evenWeight b.physical i*evenValue b t 1 g i j)*
        (E b.physical 1 j)⁻¹ := by
  simp [evenNormDot,evenDiag,invDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.sub_apply,referenceDot,evenValue]

/-- C195's full linearized cross condition in the precise normalized
matrix form required by the odd--odd first-jet theorem. -/
theorem cross_jet (b : GraphBase K) (u : GraphOpen b) (t : K)
    (ht : ratioD b.physical*t=ratioN b.physical)
    (hs : b.physical.s≠0) (hr : b.physical.r≠0)
    (htd : ratioD b.physical≠0) (hc : traceCommon b.physical≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) :
    CrossJet b t (referenceDot b t) (evenNormDot b t) := by
  unfold CrossJet
  intro h g
  ext i j
  have hres := residual_zero b u t ht hs hr htd hc he h g i j
  simp only [Matrix.sub_apply,evenDiag,Ndiag,Matrix.diagonal_mul,Matrix.mul_diagonal,
    normalizedDot_entry,evenNormDot_entry]
  unfold residual at hres
  linear_combination (E b.physical 1 j)⁻¹*hres

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossPhysical
