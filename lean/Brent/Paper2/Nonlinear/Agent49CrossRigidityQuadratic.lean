import Brent.Paper2.Nonlinear.Agent35CrossComplementJet
import Brent.Paper2.Nonlinear.Agent38ComplementBindingClosed

/-! Exact C195-G rigidity. A graph quadratic has two distinct roots;
one additional first-order zero along a nonstationary moving root
already kills the fixed quadratic numerator. No irreducibility of
the graph quadratic or evaluation at the generic root is required. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
open PhysicalSource Agent35CrossComplement Agent26CrossBoundary
open ActualDonorCancellation FirstJetPath
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Fixed coefficient, not a quotient chosen in the graph extension. -/
def leading (b : GraphBase K) (h g k : Fin 2) : M4 :=
  coeff2 (actualAxisData b h g k) (rulingRatio b)

theorem quadratic_coefficients (a d c l m s A : K)
    (hne : l ≠ m) (hs : l+m= -s) (hp : l*m= -A)
    (hl : a+l*d+l^2*c=0) (hm : a+m*d+m^2*c=0) :
    d=s*c ∧ a= -A*c := by
  have h : (l-m)*(d+(l+m)*c)=0 := by
    linear_combination hl-hm
  have h1 : d+(l+m)*c=0 :=
    (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hd : d=s*c := by linear_combination h1-c*hs
  refine ⟨hd,?_⟩
  linear_combination hl-l*(hd)-l*c*hs+c*hp

/-- The scalar multiplier is literally the coefficient of X² in
the fixed physical polynomial, including the case of zero degree. -/
theorem actual_factor (b : GraphBase K) (h g k : Fin 2)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hl : (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0)
    (hm : (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=0)
    (i j : Fin 4) :
    actualCommonPoly b h g k i j =
      graphPoly b * Polynomial.C (leading b h g k i j) := by
  let d := actualAxisData b h g k
  let p := rulingRatio b
  let n := -(cg b.physical+b.A*p)
  have e (x : K) (hx : (actualCommonPoly b h g k).map
      (Polynomial.evalRingHom x)=0) :
      coeff0 d n i j+x*coeff1 d p n i j+x^2*coeff2 d p i j=0 := by
    have hh := congrFun (congrFun hx i) j
    change ((commonPoly d p n).map (Polynomial.evalRingHom x)) i j=0 at hh
    rw [commonPoly_eval] at hh
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using hh
  obtain ⟨hd,ha⟩ := quadratic_coefficients
    (coeff0 d n i j) (coeff1 d p n i j) (coeff2 d p i j)
    l m (cg b.physical) b.A hne hs hp (e l hl) (e m hm)
  change Polynomial.C (coeff0 d n i j)+
    Polynomial.C (coeff1 d p n i j)*Polynomial.X+
    Polynomial.C (coeff2 d p i j)*Polynomial.X^2=_
  rw [ha,hd]
  change _ = graphPoly b*Polynomial.C (coeff2 d p i j)
  simp only [graphPoly,map_mul,map_neg]
  ring

theorem actual_jet_factor (b : GraphBase K) (h g k : Fin 2)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A)
    (hl : (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0)
    (hm : (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=0)
    (i j : Fin 4) :
    (commonJet (actualAxisData b h g k) (rulingRatio b)
      (-(cg b.physical+b.A*rulingRatio b)) l
      (rootDot (rulingRatio b) l m) i j).snd =
      -(1+rulingRatio b*l)*leading b h g k i j := by
  rw [commonJet_exact]
  exact graph_factor_derivative b _ _ _ _ _
    (actual_factor b h g k l m hne hs hp hl hm i j) hne hs

/-- A single nonstationary first jet suffices, after both graph
values are zero. The other jet is needed for the rank operator,
not for the final degree-two rigidity implication. -/
theorem actual_zero_of_left_jet (b : GraphBase K) (h g k : Fin 2)
    (l m : K) (hne : l≠m) (hs : l+m= -cg b.physical)
    (hp : l*m= -b.A) (hD : 1+rulingRatio b*l≠0)
    (hl : (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=0)
    (hm : (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=0)
    (hj : ∀ i j, (commonJet (actualAxisData b h g k) (rulingRatio b)
      (-(cg b.physical+b.A*rulingRatio b)) l
      (rootDot (rulingRatio b) l m) i j).snd=0) :
    actualCommonPoly b h g k=0 := by
  ext i j
  have ht := actual_jet_factor b h g k l m hne hs hp hl hm i j
  rw [hj i j] at ht
  have hz := (mul_eq_zero.mp ht.symm).resolve_left (neg_ne_zero.mpr hD)
  rw [actual_factor b h g k l m hne hs hp hl hm i j,hz]
  simp

/-- The exact packed rank output supplies the pure-axis tangent
entries at columns (0,0,i) and (1,1,i), not an evaluated path. -/
theorem axis_tangent_of_rank (b : GraphBase K) (p l m : K)
    (h g : Fin 2)
    (hz : actualDerivativeVector b p l m h g=0) (i : Fin 16) :
    physicalAxisDot b p l m h 0
      (Fin.ofNat 8 (4*g.val+i.val/4))
      (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))=0 ∧
    physicalAxisDot b p l m h 1
      (Fin.ofNat 8 (4*g.val+i.val/4))
      (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4))=0 := by
  obtain ⟨hl,hm⟩ := physicalAxisDot_entries b p l m h g i
  have h0 := congrFun hz (column 0 0 i)
  have h1 := congrFun hz (column 1 1 i)
  simp only [actualDerivativeVector,pack_column,Pi.zero_apply] at h0 h1
  exact ⟨hl.symm.trans h0,hm.symm.trans h1⟩

/-- Exact coefficient descent through an injective field extension.
The multiplier is in F because it is coeff₂(f); no irreducibility
or Galois descent premise is involved. -/
theorem fixed_field_factor {F G : Type*} [Field F] [Field G]
    (e : F →+* G) (a d c s A : F) (l m : G)
    (hne : l≠m) (hs : l+m= -e s) (hp : l*m= -e A)
    (hl : e a+l*e d+l^2*e c=0)
    (hm : e a+m*e d+m^2*e c=0) :
    (Polynomial.C a+Polynomial.C d*Polynomial.X+
      Polynomial.C c*Polynomial.X^2 : Polynomial F)=
      (Polynomial.X^2+Polynomial.C s*Polynomial.X-Polynomial.C A)*
        Polynomial.C c := by
  obtain ⟨hd,ha⟩ := quadratic_coefficients (K:=G)
    (e a) (e d) (e c) l m (e s) (e A) hne hs hp hl hm
  have hd' : d=s*c := e.injective (by simpa only [map_mul] using hd)
  have ha' : a= -A*c := e.injective (by simpa only [map_neg,map_mul] using ha)
  rw [hd',ha']
  simp only [map_mul,map_neg]
  ring

end
end Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
