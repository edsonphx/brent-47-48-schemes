import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.AffineReferenceInverse

/-! Actual C191 affine inverse, assembled from the two four-by-four
alternating products. The scalar trace and quadratic coefficient are
identified with the existing PhysicalReference definitions. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualAffineInverse
open PhysicalSource SourceAlternating CubicBalance SourceAffineBinding
open PhysicalReference
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem star_pf (k : Fin 6 → K) :
    SkewProduct.pf (PfaffianAdjugate.star k)=SkewProduct.pf k := by
  simp [SkewProduct.pf,PfaffianAdjugate.star] <;> ring

theorem star_mixed (G Z : M4 (K:=K)) :
    SkewProduct.s (entries Z) (PfaffianAdjugate.star (entries G))=mixed G Z := by
  simp [SkewProduct.s,PfaffianAdjugate.star,entries,mixed,Fin.sum_univ_succ] <;> ring

theorem block_left_inv (M : M8 (K:=K)) (he : even M)
    (hd : M.det≠0) (g : Fin 2) :
    block (inv M) g*block M g=1 := by
  rw [← block_mul _ _ (even_inv he hd),inv_left _ hd,block_one]

theorem block_right_inv (M : M8 (K:=K)) (he : even M)
    (hd : M.det≠0) (g : Fin 2) :
    block M g*block (inv M) g=1 := by
  rw [← block_mul _ _ he,inv_right _ hd,block_one]

def Lfull (b : GraphBase K) (x : K) : M8 :=
  (refR b x).transpose*Om b.physical

theorem L_even (b : GraphBase K) (x : K) : even (Lfull b x) :=
  even_mul (even_transpose (reference_even b x)) (omega_even _)

theorem A_even (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) : even (refA b x) := by
  rw [refA,cache_eq,refU,cache_eq,cache_eq,refJ0]
  exact even_mul (even_mul (even_inv (L_even b x) hL) (Z_even b u hd))
    (even_inv (reference_even b x) hR)

theorem pfG_ne (b : GraphBase K) (x : K)
    (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) (g : Fin 2) :
    pf (block (Gfull b x) g)≠0 := by
  have hG : (Gfull b x).det≠0 := by
    change (Lfull b x*refR b x).det≠0
    rw [Matrix.det_mul]
    exact mul_ne_zero hL hR
  have h := congrArg Matrix.det (block_right_inv (Gfull b x) (G_even b x) hG g)
  rw [Matrix.det_mul,Matrix.det_one] at h
  have hs : (block (Gfull b x) g).transpose= -block (Gfull b x) g := by
    rw [← block_transpose,G_skew]
    rfl
  have hdet : (block (Gfull b x) g).det=
      pf (block (Gfull b x) g)*pf (block (Gfull b x) g) := by
    let M := block (Gfull b x) g
    change M.det=pf M*pf M
    rw [← SmallDet.det4_eq]
    have e := SkewProduct.pfaffian_square (entries M)
    rwa [← skew_of_transpose M hs] at e
  rw [hdet] at h
  intro hz
  simp [hz] at h

/-- Four-dimensional reduction of the actual normalized reference,
with conjugacy proved by matrix multiplication, not by eigenvalues. -/
theorem actual_block (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (g : Fin 2) :
    let A := block (refA b x) g
    let G := block (Gfull b x) g
    let Z := block (weightedZ b) g
    A*A=(mixed G Z/pf G) • A-(pf Z/pf G) • (1 : M4) ∧
      Matrix.trace A=2*(mixed G Z/pf G) := by
  dsimp only
  let A := block (refA b x) g
  let G := block (Gfull b x) g
  let Z := block (weightedZ b) g
  let L := block (Lfull b x) g
  let Li := block (inv (Lfull b x)) g
  let R := block (refR b x) g
  let Ri := block (refJ0 b x) g
  let U := block (refU b x) g
  have hG : G=L*R := block_mul _ _ (L_even b x) g
  have hU : L*U=Z := by
    have h := congrArg (fun M : M8 => block M g) (reference_pairing b x hL)
    change block (Lfull b x*refU b x) g=Z at h
    rwa [block_mul _ _ (L_even b x)] at h
  have hRi : R*Ri=1 := block_right_inv _ (reference_even b x) hR g
  have hRi' : Ri*R=1 := block_left_inv _ (reference_even b x) hR g
  have hLi : L*Li=1 := block_right_inv _ (L_even b x) hL g
  have hLi' : Li*L=1 := block_left_inv _ (L_even b x) hL g
  have hA : A=U*Ri := by
    dsimp [A,refA]
    rw [cache_eq,block_mul]
    rw [refU,cache_eq,cache_eq]
    exact even_mul (even_inv (L_even b x) hL) (Z_even b u hd)
  have hGs : G.transpose= -G := by
    dsimp [G]
    rw [← block_transpose,G_skew]
    rfl
  have hZs : Z.transpose= -Z := Z_block_skew b u hd hc hr g
  have hp : pf G≠0 := pfG_ne b x hR hL g
  let J := PfaffianAdjugate.adj (entries G)
  let B := (pf G)⁻¹ • J
  have hBG : B*G=1 := by
    dsimp [B,J]
    have hh := PfaffianAdjugate.right (entries G)
    rw [← skew_of_transpose G hGs] at hh
    change PfaffianAdjugate.adj (entries G)*G=pf G • (1 : M4) at hh
    rw [Matrix.smul_mul,hh,smul_smul,inv_mul_cancel₀ hp,one_smul]
  have hBL : B*L=Ri := by
    calc
      _ = (B*L)*(R*Ri) := by rw [hRi,mul_one]
      _ = (B*G)*Ri := by rw [hG]; noncomm_ring
      _ = _ := by rw [hBG,one_mul]
  let C := Z*B
  have hLA : L*A=C*L := by
    rw [hA]
    calc
      _ = (L*U)*Ri := by noncomm_ring
      _ = Z*Ri := by rw [hU]
      _ = _ := by rw [← hBL]; dsimp [C]; noncomm_ring
  have hAC : A=Li*C*L := by
    calc
      _ = (Li*L)*A := by rw [hLi',one_mul]
      _ = Li*(L*A) := by noncomm_ring
      _ = _ := by rw [hLA]; noncomm_ring
  let T := SkewProduct.C (entries Z) (PfaffianAdjugate.star (entries G))
  have hC : C=(pf G)⁻¹ • T := by
    dsimp [C,B,J,T,SkewProduct.C,PfaffianAdjugate.adj]
    rw [Matrix.mul_smul,← skew_of_transpose Z hZs]
  have hT : T*T=mixed G Z • T-(pf Z*pf G) • (1 : M4) := by
    dsimp [T]
    rw [SkewProduct.square_rewrite,star_mixed,SkewProduct.p,star_pf]
    rfl
  have hCt : Matrix.trace C=2*(mixed G Z/pf G) := by
    rw [hC,Matrix.trace_smul]
    dsimp [T]
    rw [SkewProduct.trace_identity,star_mixed]
    simp [smul_eq_mul,div_eq_mul_inv]
    ring
  have hCq : C*C=(mixed G Z/pf G) • C-(pf Z/pf G) • (1 : M4) := by
    rw [hC,Matrix.smul_mul,Matrix.mul_smul,hT]
    simp only [smul_sub,smul_smul]
    have h1 : (pf G)⁻¹*((pf G)⁻¹*mixed G Z)=
        (mixed G Z/pf G)*(pf G)⁻¹ := by ring
    have h2 : (pf G)⁻¹*((pf G)⁻¹*(pf Z*pf G))=pf Z/pf G := by
      field_simp [hp] <;> ring
    rw [h1,h2]
  constructor
  · change A*A=(mixed G Z/pf G) • A-(pf Z/pf G) • (1 : M4)
    rw [hAC]
    calc
      _ = Li*(C*(L*Li)*C)*L := by noncomm_ring
      _ = Li*(C*C)*L := by rw [hLi,mul_one]
      _ = _ := by
        rw [hCq]
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
          Matrix.mul_one, hLi']
        rw [mul_assoc Li C L]
        rfl
  · change Matrix.trace A=_
    rw [hAC,Matrix.trace_mul_comm,show L*(Li*C)=C by rw [← mul_assoc,hLi,one_mul]]
    exact hCt

theorem actual_quadratic (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    refA b x*refA b x=refS b x • refA b x-refB b x • (1 : M8) := by
  let G := block (Gfull b x) 0
  let Z := block (weightedZ b) 0
  let S := mixed G Z/pf G
  let P := pf Z/pf G
  have h0 := actual_block b u x hd hc hr hR hL 0
  have h1 := actual_block b u x hd hc hr hR hL 1
  rw [← pfG_common b u x,← pfZ_common b u hd hc hr,
      ← mixed_common b u hd hc hr x] at h1
  have hS : refS b x=S := by
    change Matrix.trace (block (refA b x) 0)/2=S
    rw [h0.2]
    change 2*S/2=S
    ring
  have hB : refB b x=P := by
    unfold refB
    rw [hS]
    have h := congrArg (fun M : M4 => M 0 0) h0.1
    change (block (refA b x) 0*block (refA b x) 0) 0 0=
      (S • block (refA b x) 0-P • (1 : M4)) 0 0 at h
    rw [← block_mul _ _ (A_even b u x hd hR hL) 0] at h
    simp [block,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at h ⊢
    linear_combination -h
  rw [hS,hB]
  have he := A_even b u x hd hR hL
  have hb (g : Fin 2) :
      block (refA b x*refA b x) g=block (S • refA b x-P • (1 : M8)) g := by
    rw [block_mul _ _ he,block_sub,block_smul,block_smul,block_one]
    fin_cases g
    · exact h0.1
    · exact h1.1
  have hl := even_mul he he
  have hr' := even_sub (even_smul S he) (even_smul P even_one)
  ext i j
  by_cases hij : i.val/4=j.val/4
  · have a := congrArg (fun M : M4 => M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)) (hb 0)
    have d := congrArg (fun M : M4 => M (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)) (hb 1)
    fin_cases i <;> fin_cases j <;> norm_num [block,Fin.ofNat] at hij a d ⊢ <;> first | exact a | exact d
  · rw [hl i j hij,hr' i j hij]

theorem actual_left (b : GraphBase K) (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    (refR b x+c • refU b x)*(refJ0 b x+c • refJ1 b x)=
      AffineReferenceInverse.q (refS b x) (refB b x) c • (1 : M8) := by
  have hAR : refA b x*refR b x=refU b x := by
    rw [refA,cache_eq,mul_assoc,reference_inverse_left b x hR,mul_one]
  have hH : AffineReferenceInverse.H (refA b x) (refR b x) c=
      refR b x+c • refU b x := by
    rw [AffineReferenceInverse.H,Matrix.add_mul,one_mul,Matrix.smul_mul,hAR]
  have hJ : AffineReferenceInverse.J (refA b x) (refJ0 b x) (refS b x) c=
      refJ0 b x+c • refJ1 b x := by
    simp only [AffineReferenceInverse.J,refJ1,cache_eq,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,add_smul,one_smul]
    module
  rw [← hH,← hJ]
  exact AffineReferenceInverse.left _ _ _ _ _ _
    (actual_quadratic b u x hd hc hr hR hL) (reference_inverse b x hR)

theorem actual_right (b : GraphBase K) (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0) :
    (refJ0 b x+c • refJ1 b x)*(refR b x+c • refU b x)=
      AffineReferenceInverse.q (refS b x) (refB b x) c • (1 : M8) := by
  have hAR : refA b x*refR b x=refU b x := by
    rw [refA,cache_eq,mul_assoc,reference_inverse_left b x hR,mul_one]
  have hH : AffineReferenceInverse.H (refA b x) (refR b x) c=
      refR b x+c • refU b x := by
    rw [AffineReferenceInverse.H,Matrix.add_mul,one_mul,Matrix.smul_mul,hAR]
  have hJ : AffineReferenceInverse.J (refA b x) (refJ0 b x) (refS b x) c=
      refJ0 b x+c • refJ1 b x := by
    simp only [AffineReferenceInverse.J,refJ1,cache_eq,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,add_smul,one_smul]
    module
  rw [← hH,← hJ]
  exact AffineReferenceInverse.right _ _ _ _ _ _
    (actual_quadratic b u x hd hc hr hR hL) (reference_inverse_left b x hR)

theorem actual_inverse (b : GraphBase K) (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) (hL : (Lfull b x).det≠0)
    (hq : AffineReferenceInverse.q (refS b x) (refB b x) c≠0) :
    inv (refR b x+c • refU b x)=
      (AffineReferenceInverse.q (refS b x) (refB b x) c)⁻¹ •
        (refJ0 b x+c • refJ1 b x) := by
  apply inv_of_right
  rw [Matrix.mul_smul,actual_left b u x c hd hc hr hR hL,
    smul_smul,inv_mul_cancel₀ hq,one_smul]

end Brent.Paper2.Nonlinear.Receiving.ActualAffineInverse
