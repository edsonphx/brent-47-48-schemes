import Brent.Paper2.Nonlinear.Agent49CrossRigidityClosure
import Brent.Paper2.Nonlinear.Agent38ComplementBindingClosed

/-! C195-G: exact determinant-normalized ruling jet reduction.
The two physical dual bindings remain explicit. In particular the
field-valued complementary-minor theorem is not applied to dual numbers.
The graph values of the common polynomial suffice to remove the
clearing-factor derivative, without assuming the entire constant vector
vanishes. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
open PhysicalSource CubicBalance SourceAffineBinding Agent26CrossBoundary Agent35CrossComplement
open Agent49CrossRigidity FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio refR)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def axisBlock (b : GraphBase K) (p l m : K) (h g s : Fin 2) :
    Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  fun i j => physicalAxisJet b p l m h s
    (Fin.ofNat 8 (4*g.val+i.val))
    (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+j.val))

def tangent (a : Matrix (Fin 4) (Fin 4) (DualNumber K)) : M4 (K:=K) :=
  fun i j => (a i j).snd

def constantPart (a : Matrix (Fin 4) (Fin 4) (DualNumber K)) : M4 (K:=K) :=
  fun i j => (a i j).fst

def movingDet (b : GraphBase K) (p x y : K) (g : Fin 2) : DualNumber K :=
  SmallDet.det4 (CrossPolynomialOperator.block (movingR b x (rootDot p x y)) g)

theorem movingDet_fst (b : GraphBase K) (p x y : K) (g : Fin 2) :
    (movingDet b p x y g).fst =
      SmallDet.det4 (CrossPolynomialOperator.block (refR b x) g) := by
  change jetFst (movingDet b p x y g)=_
  rw [movingDet,CrossPolynomialOperator.map_det4,
    CrossPolynomialOperator.map_block,movingR_fst]

def movingDen (p x y : K) : DualNumber K :=
  1+constantJet p*rootJet p x y

theorem movingDen_fst (p x y : K) : (movingDen p x y).fst=1+p*x := by
  simp [movingDen,constantJet,rootJet,TrivSqZeroExt.fst_mul]

def physicalCommonJet (b : GraphBase K) (h g : Fin 2) (x y : K) :=
  commonJet (actualAxisData b h g (CrossPolynomialOperator.other g))
    (rulingRatio b) (-(cg b.physical+b.A*rulingRatio b))
    x (rootDot (rulingRatio b) x y)

theorem physicalCommonJet_fst (b : GraphBase K) (h g : Fin 2)
    (x y : K) (i j : Fin 4) :
    (physicalCommonJet b h g x y i j).fst =
      (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom x) i j := by
  unfold physicalCommonJet
  rw [commonJet_exact]
  rfl

/-- Derive the exact tangent of a weighted axis from its dual binding.
The derivative of the clearing scalar is present in dj_smul until its
coefficient is proved zero from the graph value and nonzero constant. -/
theorem weighted_axis_tangent
    (F a : Matrix (Fin 4) (Fin 4) (DualNumber K))
    (O G C : M4 (K:=K)) (r D W : K) (f : DualNumber K)
    (hD : D≠0) (hW : W≠0) (hf : f.fst=D*W)
    (hF : constantPart F=0) (hFd : tangent F= -D • C)
    (hb : constantJet r • F=f • (dj O 0*a*dj G 0)) :
    W • (O*tangent a*G)= -r • C := by
  have ha : a=dj (constantPart a) (tangent a) := by
    ext i j
    apply TrivSqZeroExt.ext <;> rfl
  have hF' : F=dj 0 (-D • C) := by
    ext i j
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun hF i) j
    · exact congrFun (congrFun hFd i) j
  rw [ha,hF',dj_mul,dj_mul] at hb
  simp only [zero_mul,mul_zero,add_zero,zero_add] at hb
  have hsplit : f • dj (O*constantPart a*G) (O*tangent a*G)=
      dj (f.fst • (O*constantPart a*G))
        (f.fst • (O*tangent a*G)+f.snd • (O*constantPart a*G)) := by
    cases f
    exact dj_smul _ _ _ _
  rw [hsplit] at hb
  have hl : constantJet r • dj (0 : M4 (K:=K)) (-D • C)=
      dj 0 (r • (-D • C)) := by
    rw [constantJet,dj_smul]
    simp
  rw [hl] at hb
  have hz : O*constantPart a*G=0 := by
    ext i j
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
      (M i j).fst) hb
    change 0=f.fst*(O*constantPart a*G) i j at he
    rw [hf] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hD hW)
  -- Entrywise cancellation is legitimate in K, not in the dual ring.
  ext i j
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) (DualNumber K) =>
    (M i j).snd) hb
  -- Expose the scalar product rule before rewriting the constant matrix.
  -- This retains f.snd until hz has actually been established.
  change (r • (-D • C)) i j =
    (f.fst • (O*tangent a*G)+f.snd • (O*constantPart a*G)) i j at he
  rw [hz,hf] at he
  simp only [smul_zero,add_zero,Matrix.smul_apply,smul_eq_mul,neg_mul] at he ⊢
  apply mul_left_cancel₀ hD
  linear_combination -he

/-- The two ruling denominators are consequences of the single
Möbius determinant and the graph Vieta identities. No additional
root-dependent nonvanishing certificate is needed. -/
theorem ruling_denominators_of_mobius (p s A l m : K)
    (hs : l+m= -s) (hp : l*m= -A)
    (hu : p*s+A*p^2-1≠0) :
    1+p*l≠0 ∧ 1+p*m≠0 := by
  have he : (1+p*l)*(1+p*m)= -(p*s+A*p^2-1) := by
    linear_combination p*hs+p^2*hp
  have hn : (1+p*l)*(1+p*m)≠0 := by
    rw [he]
    exact neg_ne_zero.mpr hu
  exact ⟨fun h => hn (by rw [h,zero_mul]),
    fun h => hn (by rw [h,mul_zero])⟩

/-- The actual common quadratic and both exact determinant-weighted
dual identities imply the archived ruling row group. No assumption of
weighted derivative proportionality is used. -/
theorem ruling_rows_of_dual_binding
    (b : GraphBase K) (l m : K) (h g : Fin 2)
    (hne : l≠m) (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hDl : 1+rulingRatio b*l≠0) (hDm : 1+rulingRatio b*m≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hRl : (refR b l).det≠0) (hRm : (refR b m).det≠0)
    (hRel : even (refR b l)) (hRem : even (refR b m))
    (h0 : (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom l)=0)
    (h1 : (actualCommonPoly b h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom m)=0)
    (hL : constantJet (block (R b.physical 1) g).det •
      physicalCommonJet b h g l m =
      (movingDen (rulingRatio b) l m * movingDet b (rulingRatio b) l m g) •
        (dj (block (Om b.physical) g) 0 *
          axisBlock b (rulingRatio b) l m h g 0 *
          dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0))
    (hM : constantJet (block (R b.physical 1) g).det •
      physicalCommonJet b h g m l =
      (movingDen (rulingRatio b) m l * movingDet b (rulingRatio b) m l g) •
        (dj (block (Om b.physical) g) 0 *
          axisBlock b (rulingRatio b) l m h g 1 *
          dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0)) :
    ∀ c d : K, ∀ i : Fin 16,
      (∑ j, CrossPolynomialOperator.row
        (CrossPolynomialOperator.physicalData b l m) g c d (rulingIndex i) j *
          actualDerivativeVector b (rulingRatio b) l m h g j)=0 := by
  let p := rulingRatio b
  let k := CrossPolynomialOperator.other g
  let O := block (Om b.physical) g
  let G := block (fixedGauge b) k
  let C := leading b h g k
  let r := (block (R b.physical 1) g).det
  let WL := SmallDet.det4 (CrossPolynomialOperator.block (refR b l) g)
  let WM := SmallDet.det4 (CrossPolynomialOperator.block (refR b m) g)
  have hWL : WL≠0 := by
    change SmallDet.det4 (CrossPolynomialOperator.block (refR b l) g)≠0
    rw [SmallDet.det4_eq]
    exact block_det_ne _ hRel hRl g
  have hWM : WM≠0 := by
    change SmallDet.det4 (CrossPolynomialOperator.block (refR b m) g)≠0
    rw [SmallDet.det4_eq]
    exact block_det_ne _ hRem hRm g
  have hfl : constantPart (physicalCommonJet b h g l m)=0 := by
    ext i j
    change (physicalCommonJet b h g l m i j).fst=0
    rw [physicalCommonJet_fst,h0]
    rfl
  have hfm : constantPart (physicalCommonJet b h g m l)=0 := by
    ext i j
    change (physicalCommonJet b h g m l i j).fst=0
    rw [physicalCommonJet_fst,h1]
    rfl
  have htl : tangent (physicalCommonJet b h g l m)= -(1+p*l) • C := by
    ext i j
    exact actual_jet_factor b h g k l m hne hs hp h0 h1 i j
  have htm : tangent (physicalCommonJet b h g m l)= -(1+p*m) • C := by
    ext i j
    exact actual_jet_factor b h g k m l hne.symm
      (by simpa [add_comm] using hs) (by simpa [mul_comm] using hp) h1 h0 i j
  have hsl : (movingDen p l m * movingDet b p l m g).fst=(1+p*l)*WL := by
    rw [TrivSqZeroExt.fst_mul,movingDen_fst,movingDet_fst]
  have hsm : (movingDen p m l * movingDet b p m l g).fst=(1+p*m)*WM := by
    rw [TrivSqZeroExt.fst_mul,movingDen_fst,movingDet_fst]
  have hl := weighted_axis_tangent (physicalCommonJet b h g l m)
    (axisBlock b p l m h g 0) O G C r (1+p*l) WL _ hDl hWL hsl hfl htl hL
  have hm := weighted_axis_tangent (physicalCommonJet b h g m l)
    (axisBlock b p l m h g 1) O G C r (1+p*m) WM _ hDm hWM hsm hfm htm hM
  have hOu : O.det≠0 := block_det_ne _ (omega_even _) hO g
  have hGu : G.det≠0 := block_det_ne _ (gauge_even b hR hO)
    (fixedGauge_unit b hR hO) k
  have hh := congrArg (fun T : M4 (K:=K) => inv O*T*inv G)
    (hl.trans hm.symm)
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hh
  have hc (T : M4 (K:=K)) : inv O*(O*T*G)*inv G=T := by
    calc
      _ = (inv O*O)*T*(G*inv G) := by noncomm_ring
      _ = T := by rw [inv_left _ hOu,inv_right _ hGu,one_mul,mul_one]
  simp only [hc] at hh
  intro c d i
  simp_rw [actual_ruling_row]
  unfold actualDerivativeVector
  rw [ruling_row_action]
  apply sub_eq_zero.mpr
  have he := congrFun (congrFun hh (Fin.ofNat 4 (i.val/4)))
    (Fin.ofNat 4 (i.val%4))
  fin_cases i <;> exact he

end
end Brent.Paper2.Nonlinear.Receiving.Agent60CrossRulingJet
