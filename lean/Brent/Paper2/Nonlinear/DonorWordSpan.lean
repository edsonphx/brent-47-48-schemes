import Brent.Paper2.Nonlinear.DonorAlgebra

/-! Three actual homogeneous donor determinants. The columns are
the cleared columns of the cyclic-vector test in the residual
closure audit: P1 e2, P0 e2, P0 adj(P1) P0 e2, and P_h adj(P1')
P_k' e2. Unlike an anchor rank computation, these identities are
polynomial identities in the six independent physical variables.

The existing DonorPolynomial reduced matrices and adjugate words
are used without a new fitted donor model. -/
namespace Brent.Paper2.Nonlinear.DonorWordSpan
open scoped BigOperators
open PhysicalSource DonorPolynomial
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]

def col2 (M : M4 (K:=K)) : Fin 4 → K := fun i => M i 2

def columns (p q x y : Fin 4 → K) : M4 :=
  fun i j => ![p i,q i,x i,y i] j

def p (b : Base K) := col2 (P b 1)
def q (b : Base K) := col2 (P b 0)
def x (b : Base K) := col2 (word b 0 0)
def y (b : Base K) (h k : Fin 4) := col2 (word b h k)

def cleared (b : Base K) (h k : Fin 4) : M4 :=
  columns (p b) (q b) (x b) (y b h k)

-- The first two coordinates of the reference column vanish
-- identically. This reduces the determinant expansion before
-- polynomial normalization.
theorem p0 (b : Base K) : p b 0=0 := by
  simp [p,col2,P,smallH,smallH1]
theorem p1 (b : Base K) : p b 1=0 := by
  simp [p,col2,P,smallH,smallH1]

theorem projected_det (p q x y : Fin 4 → K)
    (h0 : p 0=0) (h1 : p 1=0) :
    (columns p q x y).det =
      (q 0*(p 3*x 2-p 2*x 3)-x 0*(p 3*q 2-p 2*q 3))*y 1
      -(q 1*(p 3*x 2-p 2*x 3)-x 1*(p 3*q 2-p 2*q 3))*y 0
      -(q 0*x 1-q 1*x 0)*(p 3*y 2-p 2*y 3) := by
  rw [← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,columns,h0,h1,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

-- For each of the three words, normalize the exact characteristic-zero
-- polynomial. The tactic operates on the polynomial expression, not
-- on a finite collection of numerical evaluations.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared22 (b : Base K) : (cleared b 2 2).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared23 (b : Base K) : (cleared b 2 3).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared33 (b : Base K) : (cleared b 3 3).det=0 := by
  rw [cleared,projected_det _ _ _ _ (p0 b) (p1 b)]
  simp [p,q,x,y,col2,word,next,P,rowWeight,smallH,smallH0,smallH1,
    graphPoly,flip,flipT,G,G0,k,f,W,L,adj4,SmallDet.det4,SmallDet.det3,
    Matrix.mul_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem cleared_odd (b : Base K) (h k : Fin 4)
    (hh : 2≤h.val) (hk : 2≤k.val) : (cleared b h k).det=0 := by
  fin_cases h <;> fin_cases k <;> try omega
  · exact cleared22 b
  · exact cleared23 b
  · have he := word23 b
    simpa [cleared,y,he] using cleared23 b
  · exact cleared33 b

section Cyclic
variable [DecidableEq K]

open DonorAlgebra (P8 J8 delta)

def N (b : Base K) (h : Fin 4) : M8 := P8 b h*J8 b

theorem N_commute (b : Base K) (h k : Fin 4) : Commute (N b h) (N b k) := by
  show (P8 b h*J8 b)*(P8 b k*J8 b)=(P8 b k*J8 b)*(P8 b h*J8 b)
  rw [← mul_assoc,← mul_assoc,DonorAlgebra.word_full b h k]

def lift4 (v : Fin 4 → K) : Fin 8 → K :=
  fun i => if i.val<4 then v (Fin.ofNat 4 i.val) else 0

def v (b : Base K) : Fin 8 → K := lift4 (p b)
def vq (b : Base K) : Fin 8 → K := lift4 (q b)
def vx (b : Base K) : Fin 8 → K := lift4 (x b)
def vz (b : Base K) : Fin 8 → K := (N b 0).mulVec (vx b)

def cyclic4 (b : Base K) : M4 :=
  columns (p b) (q b) (x b) (fun i => vz b (Fin.castLE (by decide : 4≤8) i))

def cyclic8 (b : Base K) : M8 :=
  fun i j =>
    let w : Fin 4 → Fin 8 → K := ![v b,vq b,vx b,vz b]
    if j.val<4 then w (Fin.ofNat 4 j.val) i
    else ((N b 2).mulVec (w (Fin.ofNat 4 j.val))) i

theorem reference_col (b : Base K) :
    v b=fun i => P8 b 1 i 2 := by
  funext i
  fin_cases i <;> rfl

theorem first_col (b : Base K) :
    vq b=fun i => P8 b 0 i 2 := by
  funext i
  fin_cases i <;> rfl

theorem raw_col (b : Base K) (h k : Fin 4)
    (hp : h.val/2=k.val/2) :
    lift4 (col2 (word b h k))=
      fun i => (N b h*P8 b k) i 2 := by
  funext i
  fin_cases h <;> fin_cases k <;> fin_cases i <;>
    norm_num [lift4,col2,N,P8,J8,graded,word,next,flip_twice,
      Matrix.mul_apply,Fin.sum_univ_succ,Fin.ofNat] at hp ⊢

theorem N_v (b : Base K) : (N b 0).mulVec (v b)=delta b • vq b := by
  rw [reference_col,first_col]
  have h : J8 b*P8 b 1=delta b • (1 : M8) := by
    have he := DonorAlgebra.adj_right b
    by_cases hd : delta b=0
    · -- The two blocks are ordinary adjugates even when singular.
      ext i j
      have h₀ := Matrix.adjugate_mul (P b 1)
      have h₁ := Matrix.adjugate_mul (P (flip b) 1)
      rw [← adj4_eq] at h₀ h₁
      rw [← det_equal b] at h₁
      fin_cases i <;> fin_cases j <;>
        norm_num [J8,P8,graded,Matrix.mul_apply,Matrix.smul_apply,
          Matrix.one_apply,delta,Fin.sum_univ_succ,Fin.ofNat] at h₀ h₁ ⊢ <;>
        first | exact congrFun (congrFun h₀ _) _ | exact congrFun (congrFun h₁ _) _ | rfl
    · have hi := DonorAlgebra.invP_right b hd
      have hi' : DonorAlgebra.invP b*P8 b 1=1 := by
        exact Matrix.mul_eq_one_comm.mp hi
      unfold DonorAlgebra.invP at hi'
      rw [Matrix.smul_mul] at hi'
      have hh := congrArg (fun A : M8 => delta b • A) hi'
      simpa [smul_smul,mul_inv_cancel₀ hd] using hh
  funext i
  change (N b 0*P8 b 1) i 2=_
  rw [N,mul_assoc,h,Matrix.mul_smul,Matrix.mul_one]
  rfl

theorem N_vq (b : Base K) : (N b 0).mulVec (vq b)=vx b := by
  rw [first_col]
  funext i
  change (N b 0*P8 b 0) i 2=_
  exact (congrFun (raw_col b 0 0 rfl) i).symm

theorem N_product_v (b : Base K) (h k : Fin 4) (hp : h.val/2=k.val/2)
    (hd : delta b≠0) :
    (N b h*N b k).mulVec (v b)=delta b • lift4 (y b h k) := by
  have hleft : J8 b*P8 b 1=delta b • (1 : M8) := by
    have hi := DonorAlgebra.invP_right b hd
    have hi' : DonorAlgebra.invP b*P8 b 1=1 := Matrix.mul_eq_one_comm.mp hi
    unfold DonorAlgebra.invP at hi'
    rw [Matrix.smul_mul] at hi'
    have hh := congrArg (fun A : M8 => delta b • A) hi'
    simpa [smul_smul,mul_inv_cancel₀ hd] using hh
  rw [reference_col, y,raw_col b h k hp]
  funext i
  change ((N b h*N b k)*P8 b 1) i 2=_
  have he : (N b h*N b k)*P8 b 1=delta b • (N b h*P8 b k) := by
    rw [N,mul_assoc,mul_assoc,hleft,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul]
  rw [he]
  rfl

/-- Cramer's rule in the actual cyclic four-column matrix. The
zero determinant proves the fourth coefficient is zero, not that
a finite collection of samples has rank three. -/
theorem three_coeff (b : Base K) (h k : Fin 4)
    (hu : IsUnit (cyclic4 b)) (hz : (cleared b h k).det=0) :
    ∃ c : Fin 3 → K, y b h k=
      fun i => c 0*p b i+c 1*q b i+c 2*x b i := by
  let C := cyclic4 b
  let w := (↑hu.unit⁻¹ : M4).mulVec (y b h k)
  have hC : C*(↑hu.unit⁻¹ : M4)=1 := by rw [← hu.unit_spec,Units.mul_inv]
  have hw : C.mulVec w=y b h k := by
    rw [w,Matrix.mulVec_mulVec,hC,Matrix.one_mulVec]
  let E : M4 := fun i j => if j=3 then w i else if i=j then 1 else 0
  have hE : E.det=w 3 := by
    rw [← SmallDet.det4_eq]
    simp [E,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  have hm : C*E=cleared b h k := by
    ext i j
    fin_cases j
    · simp [C,cyclic4,columns,cleared,E,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [C,cyclic4,columns,cleared,E,Matrix.mul_apply,Fin.sum_univ_succ]
    · simp [C,cyclic4,columns,cleared,E,Matrix.mul_apply,Fin.sum_univ_succ]
    · exact congrFun hw i
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul,hE,hz] at hd
  have hdet : C.det≠0 := (Matrix.isUnit_iff_isUnit_det.mp hu).ne_zero
  have h3 : w 3=0 := (mul_eq_zero.mp hd).resolve_left hdet
  refine ⟨fun i => w (Fin.castLE (by decide : 3≤4) i),?_⟩
  funext i
  have he := congrFun hw i
  simp [C,cyclic4,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,h3] at he
  simpa [mul_comm] using he.symm

theorem commute_mulVec_zero (A B : M8) (w : Fin 8 → K)
    (hc : Commute A B) (hz : A.mulVec w=0) :
    A.mulVec (B.mulVec w)=0 := by
  rw [Matrix.mulVec_mulVec,hc.eq,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]

theorem annihilate_cyclic (b : Base K) (hd : delta b≠0) (hu : IsUnit (cyclic8 b))
    (A : M8) (ha : Commute A (N b 0)) (hb : Commute A (N b 2))
    (hv : A.mulVec (v b)=0) : A=0 := by
  have hq : A.mulVec (vq b)=0 := by
    have h := commute_mulVec_zero A (N b 0) (v b) ha hv
    rw [N_v,Matrix.mulVec_smul] at h
    funext i
    have he := congrFun h i
    exact (mul_eq_zero.mp he).resolve_left hd
  have hx : A.mulVec (vx b)=0 := by
    rw [← N_vq]
    exact commute_mulVec_zero A _ _ ha hq
  have hz : A.mulVec (vz b)=0 :=
    commute_mulVec_zero A _ _ ha hx
  have h : A*cyclic8 b=0 := by
    ext i j
    fin_cases j
    · exact congrFun hv i
    · exact congrFun hq i
    · exact congrFun hx i
    · exact congrFun hz i
    · exact congrFun (commute_mulVec_zero A _ _ hb hv) i
    · exact congrFun (commute_mulVec_zero A _ _ hb hq) i
    · exact congrFun (commute_mulVec_zero A _ _ hb hx) i
    · exact congrFun (commute_mulVec_zero A _ _ hb hz) i
  have hi : cyclic8 b*(↑hu.unit⁻¹ : M8)=1 := by rw [← hu.unit_spec,Units.mul_inv]
  have he := congrArg (fun T : M8 => T*(↑hu.unit⁻¹ : M8)) h
  simpa only [mul_assoc,hi,mul_one,zero_mul] using he

/-- The three cleared determinant identities imply full eight by
eight word membership, by commuting propagation in the actual
cyclic basis. No generic upper-rank premise is used. -/
theorem odd_word_span (b : Base K) (hd : delta b≠0)
    (h4 : IsUnit (cyclic4 b)) (h8 : IsUnit (cyclic8 b))
    (h k : Fin 4) (hh : 2≤h.val) (hk : 2≤k.val) :
    ∃ c : Fin 3 → K,
      N b h*N b k=c 0 • (1 : M8)+c 1 • N b 0+c 2 • (N b 0*N b 0) := by
  obtain ⟨c,hc⟩ := three_coeff b h k h4 (cleared_odd b h k hh hk)
  let B := c 0*delta b • (1 : M8)+c 1 • N b 0+c 2 • (N b 0*N b 0)
  let A := N b h*N b k-B
  have hB (j : Fin 4) : Commute B (N b j) := by
    unfold B
    apply Commute.add_left
    · apply Commute.add_left
      · exact (Commute.one_left _).smul_left _
      · exact (N_commute b 0 j).smul_left _
    · exact ((N_commute b 0 j).mul_left (N_commute b 0 j)).smul_left _
  have hA (j : Fin 4) : Commute A (N b j) :=
    ((N_commute b h j).mul_left (N_commute b k j)).sub_left (hB j)
  have hv : A.mulVec (v b)=0 := by
    unfold A B
    rw [Matrix.sub_mulVec,N_product_v b h k (by omega) hd]
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec,N_v b,Matrix.mulVec_smul,N_vq]
    funext i
    have he := congrFun hc (Fin.ofNat 4 i.val)
    by_cases hi : i.val<4
    · simp [v,vq,vx,lift4,hi,he]
      ring
    · simp [v,vq,vx,lift4,hi]
  have hz := annihilate_cyclic b hd h8 A (hA 0) (hA 2) hv
  refine ⟨![c 0*delta b,c 1,c 2],?_⟩
  exact sub_eq_zero.mp hz

end Cyclic

end Brent.Paper2.Nonlinear.DonorWordSpan
