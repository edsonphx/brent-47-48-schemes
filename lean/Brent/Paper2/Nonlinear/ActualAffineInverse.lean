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

def Lfull (b : GraphBase K) (x : K) : M8 (K:=K) :=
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
    rw [← block_transpose,G_skew] <;> rfl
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
    rw [← block_transpose,G_skew] <;> rfl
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
    rw [SkewProduct.square_rewrite,star_mixed,SkewProduct.p,star_pf] <;> rfl
  have hCt : Matrix.trace C=2*(mixed G Z/pf G) := by
    rw [hC,Matrix.trace_smul]
    dsimp [T]
    rw [SkewProduct.trace_identity,star_mixed]
    simp [smul_eq_mul,div_eq_mul_inv] <;> ring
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
          <;> rfl
  · change Matrix.trace A=_
    rw [hAC,Matrix.trace_mul_comm,show L*(Li*C)=C by rw [← mul_assoc,hLi,one_mul]]
    exact hCt

/-- The physical trace coefficient is exactly the trace of its even block. -/
theorem refS_trace (b : GraphBase K) (x : K) :
    refS b x=Matrix.trace (block (refA b x) 0)/2 := by
  simp only [refS, Matrix.trace, Matrix.diag, block, Fin.val_zero,
    Nat.mul_zero, Nat.zero_add]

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
  dsimp only at h0 h1
  rw [← pfG_common b u x,← pfZ_common b u hd hc hr,
      ← mixed_common b u hd hc hr x] at h1
  have hS : refS b x=S := by
    rw [refS_trace, h0.2]
    change 2*S/2=S
    ring
  have hB : refB b x=P := by
    unfold refB
    rw [hS]
    have hq0 : block (refA b x) 0*block (refA b x) 0=
        S • block (refA b x) 0-P • (1 : M4) := h0.1
    have h := congrArg (fun M : M4 => M 0 0) hq0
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
  exact even_eq_of_blocks _ _ (even_mul he he)
    (even_sub (even_smul S he) (even_smul P even_one)) hb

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
    simp only [AffineReferenceInverse.J,refJ1,cache_eq,Matrix.mul_sub,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,add_smul,one_smul]
    abel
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
    simp only [AffineReferenceInverse.J,refJ1,cache_eq,Matrix.mul_sub,Matrix.mul_add,
      Matrix.mul_smul,Matrix.mul_one,smul_sub,smul_smul,add_smul,one_smul]
    abel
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


/-- The mixed coefficient of the Pfaffian inverse identity. This
is a full alternating-matrix identity, before any specialization. -/
theorem pfAdj_mixed (G Z : M4 (K:=K))
    (hG : G.transpose= -G) (hZ : Z.transpose= -Z) :
    G*PfaffianAdjugate.adj (entries Z)+
      Z*PfaffianAdjugate.adj (entries G)=mixed G Z • (1 : M4) := by
  have h := PfaffianAdjugate.pencil_inverse (entries G) (entries Z) (1 : K)
  rw [← skew_of_transpose G hG,← skew_of_transpose Z hZ] at h
  simp only [one_smul] at h
  have hpf : SkewProduct.pf (fun i => entries G i+1*entries Z i)=
      pf G+mixed G Z+pf Z := by
    simp [SkewProduct.pf,pf,entries,mixed]
    ring
  rw [hpf] at h
  have hg := PfaffianAdjugate.left (entries G)
  have hz := PfaffianAdjugate.left (entries Z)
  rw [← skew_of_transpose G hG] at hg
  rw [← skew_of_transpose Z hZ] at hz
  calc
    _ = (G+Z)*(PfaffianAdjugate.adj (entries G)+
        PfaffianAdjugate.adj (entries Z))-
        G*PfaffianAdjugate.adj (entries G)-
        Z*PfaffianAdjugate.adj (entries Z) := by noncomm_ring
    _ = _ := by
      rw [h,hg,hz]
      change (pf G+mixed G Z+pf Z) • (1 : M4)-
        pf G • (1 : M4)-pf Z • (1 : M4)=_
      module

/-- Exact Pfaffian numerator of the constant affine inverse
coefficient, in either actual parity block. -/
theorem pfAdj_J0 (b : GraphBase K) (x : K)
    (hR : (refR b x).det≠0) (g : Fin 2) :
    pf (block (Gfull b x) g) • block (refJ0 b x) g=
      PfaffianAdjugate.adj (entries (block (Gfull b x) g))*
        block (Lfull b x) g := by
  let G := block (Gfull b x) g
  let L := block (Lfull b x) g
  let R := block (refR b x) g
  let Ri := block (refJ0 b x) g
  have hG : G=L*R := block_mul _ _ (L_even b x) g
  have hR' : R*Ri=1 := block_right_inv _ (reference_even b x) hR g
  have hs : G.transpose= -G := by
    dsimp [G]
    rw [← block_transpose,G_skew] <;> rfl
  have ha := PfaffianAdjugate.right (entries G)
  rw [← skew_of_transpose G hs] at ha
  change PfaffianAdjugate.adj (entries G)*G=pf G • (1 : M4) at ha
  change pf G • Ri=PfaffianAdjugate.adj (entries G)*L
  calc
    _ = (PfaffianAdjugate.adj (entries G)*G)*Ri := by
      rw [ha,Matrix.smul_mul,one_mul]
    _ = (PfaffianAdjugate.adj (entries G)*L)*(R*Ri) := by
      rw [hG]
      noncomm_ring
    _ = _ := by rw [hR',mul_one]

/-- The scalar coefficient in the affine inverse is the normalized
mixed Pfaffian in either actual parity block. -/
theorem refS_pf_block (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (g : Fin 2) :
    refS b x=mixed (block (Gfull b x) g) (block (weightedZ b) g)/
      pf (block (Gfull b x) g) := by
  have h0 := (actual_block b u x hd hc hr hR hL 0).2
  have h : refS b x=mixed (block (Gfull b x) 0)
      (block (weightedZ b) 0)/pf (block (Gfull b x) 0) := by
    rw [refS_trace, h0]
    ring
  have hg : g = 0 ∨ g = 1 := by omega
  rcases hg with rfl | rfl
  · exact h
  · rw [← pfG_common b u x,← mixed_common b u hd hc hr x]
    exact h

/-- Exact Pfaffian numerator of the linear affine inverse
coefficient. Unlike division by U, this proof requires no extra
unit condition on the weighted alternating matrix Z. -/
theorem pfAdj_J1 (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (g : Fin 2) :
    pf (block (Gfull b x) g) • block (refJ1 b x) g=
      PfaffianAdjugate.adj (entries (block (weightedZ b) g))*
        block (Lfull b x) g := by
  let G := block (Gfull b x) g
  let Z := block (weightedZ b) g
  let L := block (Lfull b x) g
  let R := block (refR b x) g
  let Ri := block (refJ0 b x) g
  let U := block (refU b x) g
  let A := block (refA b x) g
  let J := block (refJ1 b x) g
  let Li := block (inv (Lfull b x)) g
  have hG : G=L*R := block_mul _ _ (L_even b x) g
  have hU : L*U=Z := by
    have h := congrArg (fun M : M8 => block M g) (reference_pairing b x hL)
    change block (Lfull b x*refU b x) g=Z at h
    rwa [block_mul _ _ (L_even b x)] at h
  have hRi : R*Ri=1 := block_right_inv _ (reference_even b x) hR g
  have hRi' : Ri*R=1 := block_left_inv _ (reference_even b x) hR g
  have hLi : Li*L=1 := block_left_inv _ (L_even b x) hL g
  have hA : A=U*Ri := by
    dsimp [A,refA]
    rw [cache_eq,block_mul]
    rw [refU,cache_eq,cache_eq]
    exact even_mul (even_inv (L_even b x) hL) (Z_even b u hd)
  have hJ : J=Ri*(refS b x • (1 : M4)-A) := by
    have hJe : even (refJ0 b x) := even_inv (reference_even b x) hR
    dsimp [J,refJ1]
    rw [cache_eq,block_mul _ _ hJe,block_sub,block_smul,block_one] <;> rfl
  have hGs : G.transpose= -G := by
    dsimp [G]
    rw [← block_transpose,G_skew] <;> rfl
  have hZs : Z.transpose= -Z := Z_block_skew b u hd hc hr g
  have h0 : pf G • Ri=PfaffianAdjugate.adj (entries G)*L :=
    pfAdj_J0 b x hR g
  have hS : pf G*refS b x=mixed G Z := by
    rw [refS_pf_block b u x hd hc hr hR hL g]
    change pf G*(mixed G Z/pf G)=mixed G Z
    have hp : pf G≠0 := pfG_ne b x hR hL g
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp]
  have hleft : G*(pf G • J)=
      (mixed G Z) • L-Z*(PfaffianAdjugate.adj (entries G)*L) := by
    calc
      _ = pf G • (L*(R*Ri)*(refS b x • (1 : M4)-A)) := by
        rw [hG,hJ,Matrix.mul_smul]
        simp only [mul_assoc]
      _ = pf G • (refS b x • L-Z*Ri) := by
        rw [hRi,mul_one,Matrix.mul_sub,Matrix.mul_smul,mul_one,hA,
          ← mul_assoc,hU]
      _ = _ := by
        rw [smul_sub,smul_smul,hS,← Matrix.mul_smul,h0]
  have heq : G*(pf G • J)=G*(PfaffianAdjugate.adj (entries Z)*L) := by
    rw [hleft,← mul_assoc Z,← mul_assoc G]
    have h := congrArg (fun M : M4 => M*L) (pfAdj_mixed G Z hGs hZs)
    dsimp only at h
    rw [Matrix.add_mul,Matrix.smul_mul,one_mul] at h
    exact (eq_sub_of_add_eq h).symm
  have hGI : (Ri*Li)*G=1 := by
    rw [hG]
    calc
      _ = Ri*(Li*L)*R := by noncomm_ring
      _ = _ := by rw [hLi,mul_one,hRi']
  have h := congrArg (fun M : M4 => (Ri*Li)*M) heq
  simpa only [← mul_assoc,hGI,one_mul] using h

/-- C195-I inverse formula with the original physical gauge on the
right, including both constant and linear coefficients. -/
theorem pfAdj_affine (b : GraphBase K) (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hL : (Lfull b x).det≠0) (g : Fin 2) :
    pf (block (Gfull b x) g) • block (refJ0 b x+c • refJ1 b x) g=
      (PfaffianAdjugate.adj (entries (block (Gfull b x) g))+
        c • PfaffianAdjugate.adj (entries (block (weightedZ b) g)))*
          block (Lfull b x) g := by
  rw [block_add,block_smul,smul_add,smul_comm (pf (block (Gfull b x) g)) c,
    pfAdj_J0 b x hR g,pfAdj_J1 b u x hd hc hr hR hL g,
    Matrix.add_mul,Matrix.smul_mul]

/-- On the original physical open, regularity of the reference pencil
alone implies regularity of its alternating pairing. -/
theorem actual_quadratic_of_reference_unit (b : GraphBase K)
    (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) :
    refA b x*refA b x=refS b x • refA b x-refB b x • (1 : M8) :=
  actual_quadratic b u x hd hc hr hR
    (reference_pairing_unit b u hr x hR)

theorem actual_inverse_of_reference_unit (b : GraphBase K)
    (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0)
    (hq : AffineReferenceInverse.q (refS b x) (refB b x) c≠0) :
    inv (refR b x+c • refU b x)=
      (AffineReferenceInverse.q (refS b x) (refB b x) c)⁻¹ •
        (refJ0 b x+c • refJ1 b x) :=
  actual_inverse b u x c hd hc hr hR
    (reference_pairing_unit b u hr x hR) hq

/-- Both affine numerator products are certified without an additional
pairing determinant assumption. This statement also holds at q = 0;
only taking the inverse itself requires q ≠ 0. -/
theorem actual_products_of_reference_unit (b : GraphBase K)
    (u : UnitOpen b.physical) (x c : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (refR b x).det≠0) :
    (refR b x+c • refU b x)*(refJ0 b x+c • refJ1 b x)=
      AffineReferenceInverse.q (refS b x) (refB b x) c • (1 : M8) ∧
    (refJ0 b x+c • refJ1 b x)*(refR b x+c • refU b x)=
      AffineReferenceInverse.q (refS b x) (refB b x) c • (1 : M8) := by
  have hL : (Lfull b x).det≠0 := reference_pairing_unit b u hr x hR
  exact ⟨actual_left b u x c hd hc hr hR hL,
    actual_right b u x c hd hc hr hR hL⟩

end Brent.Paper2.Nonlinear.Receiving.ActualAffineInverse
