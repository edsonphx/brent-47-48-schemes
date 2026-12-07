import Brent.Paper2.Nonlinear.ActualBoundaryCorrection
import Brent.Paper2.Nonlinear.ActualDonorCompatibility
import Brent.Paper2.Nonlinear.EvenBoundaryDet
import Brent.Paper2.Nonlinear.ActualCubic

/-! The rational zero section of the actual receiving cubic.
The even input is the actual inverse vertex displacement.
The odd displacement is the same boundaryRow appearing in the
receiving map, not an independently prescribed odd tensor. -/
namespace Brent.Paper2.Nonlinear.Receiving.ZeroSection
open scoped BigOperators
open PhysicalSource GraphReflection ActualDonorCompatibility
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenCorrection (b : GraphBase K) : M2 (K:=K) :=
  inv ((gauge b).V*(gauge b).J)*(1-(gauge b).V)

def input (b : GraphBase K) : Input K :=
  ⟨0,evenCorrection b 0 0,evenCorrection b 1 0⟩

def evenMatrix (s : Source K) (v : Input K) : M2 (K:=K) :=
  !![v.a,mn s v;v.b,-v.a]
def oddMatrix (s : Source K) (v : Input K) : M2 (K:=K) :=
  !![oddMix s v 1,oddMix s v 2;oddMix s v 3,-oddMix s v 1]

theorem even_displacement (b : GraphBase K) (h : GraphOpen b) :
    (gauge b).V*(gauge b).J*evenCorrection b=1-(gauge b).V := by
  rw [evenCorrection,← Matrix.mul_assoc,inv_right _ h.evenFrame,one_mul]

theorem B_shape (b : GraphBase K) (h : GraphOpen b) :
    (gauge b).B=evenB b.A (cg b.physical) ((gauge b).B 1 0) ((gauge b).B 1 1) := by
  have hq : ActualGraph.q b.A b.T≠0 := pow_ne_zero _ h.plus
  have hY : det (graphY b.A b.T b.z b.y b.c)≠0 := by
    rw [det_eq]; exact h.evenGraph
  have hy : b.y≠0 := by
    rw [physical_y b h]
    exact div_ne_zero (mul_ne_zero h.physical.wz (pow_ne_zero _ h.plus))
      (mul_ne_zero (mul_ne_zero (by norm_num) h.physical.A) h.physical.T)
  exact gauge_B_shape b
    (gauge_B_cross b h.physical.T h.physical.A1 hq hY)
    (gauge_B_diagonal b h.physical.T h.physical.A1 hq h.minus h.Tp
      h.physical.z2 hy h.physical.w h.physical.wz h.g1 hY)

theorem vertex_inverse (b : GraphBase K) (ha : b.A≠0) :
    vertexJinv b.A*(gauge b).J=1 := by
  rw [J_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vertexJinv,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,ha]

theorem evenCorrection_eq (b : GraphBase K) (h : GraphOpen b) :
    evenCorrection b=zeroAe b.A (cg b.physical) ((gauge b).B 1 0)
      ((gauge b).B 1 1) (gauge b).av (gauge b).bv := by
  let g := gauge b
  have hV : g.V=reflectedV b.A (cg b.physical) (g.B 1 0) (g.B 1 1) g.av g.bv := by
    change cache ((1+g.av) • (1 : M2)+g.bv • g.B)=_
    rw [cache_eq,B_shape b h]
    rfl
  have hv : g.V.det≠0 := by
    intro hz
    apply h.evenFrame
    rw [Matrix.det_mul,hz,zero_mul]
  have hi : inv (g.V*g.J)=vertexJinv b.A*inv g.V := by
    apply inv_of_left
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (inv g.V),inv_left _ hv,
      one_mul,vertex_inverse b h.physical.A]
  unfold evenCorrection zeroAe
  change inv (g.V*g.J)*(1-g.V)=_
  rw [← hV,hi,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,inv_left _ hv,
    inv2 _ (by rwa [det_eq])]
  rfl

theorem even_plane (b : GraphBase K) (h : GraphOpen b) :
    let M := evenCorrection b
    M 0 0+M 1 1=0 ∧ cg b.physical*M 0 0+M 0 1+b.A*M 1 0=0 := by
  rw [evenCorrection_eq b h]
  exact zero_plane _ _ _ _ _ _ h.physical.A

theorem evenMatrix_eq (s : Source K) (h : GraphOpen s.base) :
    evenMatrix s (input s.base)=evenCorrection s.base := by
  obtain ⟨ht,hm⟩ := even_plane s.base h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [evenMatrix,input,mn] <;> linarith

/-- Evaluation of the exact boundary-row operator on an arbitrary
even displacement image. It is linear in Y with base fixed. -/
def rowImage (b : GraphBase K) (Y : M2 (K:=K)) : Fin 4 → K :=
  let g := gauge b
  let beta := Y 0 1/g.B 0 1
  let alpha := Y 0 0-beta*g.B 0 0
  let ell := (2*alpha+b.z*g.h*beta/(b.z+1))/g.lv
  let N := (alpha+g.h*beta) • (1 : M2)-((b.z+1)*beta) • g.Bo
  let Ao := cache (inv (g.Vo*g.J)*(g.lv⁻¹ • adj N-ell • g.Vo))
  ![ell,Ao 0 0,Ao 0 1,Ao 1 0]

theorem rowImage_linear (b : GraphBase K) (a d : K) (Y Z : M2) (j : Fin 4) :
    rowImage b (a • Y+d • Z) j=a*rowImage b Y j+d*rowImage b Z j := by
  fin_cases j <;>
    simp [rowImage,cache_eq,adj,Matrix.mul_apply,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply,Fin.sum_univ_two,smul_eq_mul,
      div_eq_mul_inv] <;> ring

theorem basis_even (b : GraphBase K) (h : GraphOpen b) :
    evenCorrection b=(input b).a • boundaryVector b 0+
      (input b).b • boundaryVector b 2 := by
  obtain ⟨ht,hm⟩ := even_plane b h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [input,boundaryVector,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] <;> linarith

theorem oddMix_image (s : Source K) (h : GraphOpen s.base) (j : Fin 4) :
    oddMix s (input s.base) j=rowImage s.base (1-(gauge s.base).V) j := by
  rw [oddMix_exact]
  simp only [input,zero_mul,zero_add,add_zero]
  unfold boundaryMix
  have h0 : boundaryRow s.base (gauge s.base) 0 j=
      rowImage s.base ((gauge s.base).V*(gauge s.base).J*boundaryVector s.base 0) j := by
    rfl
  have h1 : boundaryRow s.base (gauge s.base) 1 j=0 := rfl
  have h2 : boundaryRow s.base (gauge s.base) 2 j=
      rowImage s.base ((gauge s.base).V*(gauge s.base).J*boundaryVector s.base 2) j := by
    rfl
  rw [h0,h1,h2,mul_zero,add_zero,← rowImage_linear,← Matrix.mul_smul,
    ← Matrix.mul_smul,← Matrix.mul_add,← basis_even s.base h]
  exact congrArg (fun M => rowImage s.base M j) (even_displacement s.base h)

theorem Bo_cross (b : GraphBase K) (h : GraphOpen b) :
    (gauge b).Bo 0 1=b.A*(gauge b).Bo 1 0 := by
  rw [gaugeBo_binding b h]
  simp [ON,Matrix.smul_apply,smul_eq_mul]
  ring

def Nvertex (b : GraphBase K) : M2 (K:=K) :=
  let g := gauge b
  (1+g.av+g.h*g.bv) • (1 : M2)-((b.z+1)*g.bv) • g.Bo

theorem Vo_eq (b : GraphBase K) :
    (gauge b).Vo=(gauge b).lv⁻¹ • adj (Nvertex b) := by
  change cache ((gauge b).lv⁻¹ • adj (cache (Nvertex b)))=_
  rw [cache_eq,cache_eq]

theorem lv_ne (b : GraphBase K) (h : GraphOpen b) : (gauge b).lv≠0 := by
  rw [gauge_lv b h]
  exact div_ne_zero h.oddScalar (mul_ne_zero h.refl h.physical.z1)

theorem rowImage_boundary (b : GraphBase K) (h : GraphOpen b)
    (hB : (gauge b).B 0 1≠0) :
    rowImage b (1-(gauge b).V)=
      ![(gauge b).lv⁻¹-1,
        (inv ((gauge b).Vo*(gauge b).J)*((gauge b).lv⁻¹ • (1-(gauge b).Vo))) 0 0,
        (inv ((gauge b).Vo*(gauge b).J)*((gauge b).lv⁻¹ • (1-(gauge b).Vo))) 0 1,
        (inv ((gauge b).Vo*(gauge b).J)*((gauge b).lv⁻¹ • (1-(gauge b).Vo))) 1 0] := by
  let g := gauge b
  have hv : g.V=(1+g.av) • (1 : M2)+g.bv • g.B := by
    change cache _=_
    exact cache_eq _
  have hbeta : (1-g.V) 0 1/g.B 0 1= -g.bv := by
    rw [hv]
    simp [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply]
    field_simp [hB] <;> ring
  have halpha : (1-g.V) 0 0-(-g.bv)*g.B 0 0= -g.av := by
    rw [hv]
    simp [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply] <;> ring
  have hl : (2*(-g.av)+b.z*g.h*(-g.bv)/(b.z+1))/g.lv=g.lv⁻¹-1 := by
    have he := zero_odd_scalar b.z g.h g.av g.bv (lv_ne b h)
    change g.lv=1+2*g.av+b.z*g.h*g.bv/(b.z+1) at *
    linarith
  have hN : (-g.av+g.h*(-g.bv)) • (1 : M2)-
      ((b.z+1)*(-g.bv)) • g.Bo=1-Nvertex b := by
    ext i j
    simp [Nvertex,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,g]
    ring
  unfold rowImage
  dsimp only
  rw [hbeta,halpha,hl,hN,Vo_eq b,zero_odd_vertex (Nvertex b) g.lv (lv_ne b h),
    ← Vo_eq b,cache_eq]

theorem odd_displacement_trace (b : GraphBase K) (h : GraphOpen b) :
    let g := gauge b
    let M := inv (g.Vo*g.J)*(g.lv⁻¹ • (1-g.Vo))
    M 0 0+M 1 1=0 := by
  let g := gauge b
  have hv : g.Vo.det≠0 := by
    intro hz
    apply h.oddFrame
    rw [Matrix.det_mul,hz,zero_mul]
  have hi : inv (g.Vo*g.J)=vertexJinv b.A*inv g.Vo := by
    apply inv_of_left
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (inv g.Vo),inv_left _ hv,
      one_mul,vertex_inverse b h.physical.A]
  have hc : g.Vo 0 1=b.A*g.Vo 1 0 := by
    rw [Vo_eq b]
    simp [Nvertex,adj,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,
      smul_eq_mul,Bo_cross b h]
    ring
  change (inv (g.Vo*g.J)*(g.lv⁻¹ • (1-g.Vo))) 0 0+
    (inv (g.Vo*g.J)*(g.lv⁻¹ • (1-g.Vo))) 1 1=0
  rw [hi,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc,Matrix.mul_sub,
    Matrix.mul_one,inv_left _ hv,inv2 _ (by rwa [det_eq])]
  simp [vertexJinv,adj,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,hc]
  field_simp [h.physical.A] <;> ring

theorem oddMatrix_eq (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) :
    oddMatrix s (input s.base)=
      inv ((gauge s.base).Vo*(gauge s.base).J)*
        ((gauge s.base).lv⁻¹ • (1-(gauge s.base).Vo)) := by
  have ht := odd_displacement_trace s.base h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [oddMatrix,oddMix_image s h,rowImage_boundary s.base h hB] <;>
    linarith

theorem qo_eq (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) :
    qo s (input s.base)=(gauge s.base).lv⁻¹ := by
  simp [qo,oddMix_image s h,rowImage_boundary s.base h hB]

theorem odd_displacement (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) :
    (gauge s.base).Vo*(gauge s.base).J*oddMatrix s (input s.base)=
      qo s (input s.base) • (1-(gauge s.base).Vo) := by
  rw [oddMatrix_eq s h hB,← Matrix.mul_assoc,inv_right _ h.oddFrame,
    one_mul,qo_eq s h hB]

/-- The four receiving slices at this actual rational input, after
the inverse vertex frame is removed, are exactly the original H. -/
theorem receiving_eq (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) (hQ : (Q s.base).det≠0) (k : Fin 4) :
    mix2 (Vpair s.base k*(gauge s.base).J) (receiving s (input s.base)) k=
      OriginalTotal.upper s.base.physical k := by
  let b := s.base
  let v := input b
  let D' := D b.physical
  let R' := R b.physical
  let V := Vpair b k
  let W := V*(gauge b).J
  let M := if k.val<2 then evenMatrix s v else (qo s v)⁻¹ • oddMatrix s v
  have hqo : qo s v≠0 := by rw [qo_eq s h hB]; exact inv_ne_zero (lv_ne b h)
  have hm : W*M=1-V := by
    dsimp [W,V,Vpair,M]
    split
    · rw [evenMatrix_eq s h,even_displacement b h]
    · rw [Matrix.mul_smul,odd_displacement s h hB,smul_smul,
        inv_mul_cancel₀ hqo,one_smul]
  have hrec (j : Fin 4) (hj : j.val/2=k.val/2) :
      receiving s v j=R' j+mix2 M D' j := by
    have hL : L s v=1 := boundary_L s _ _ hQ
    have he : (j.val<2)=(k.val<2) := by apply propext; omega
    fin_cases j <;>
      simp [receiving,hL,cache_eq,M,← he,R',D',mix2,evenMatrix,oddMatrix,
        Matrix.sum_apply,Matrix.smul_apply,Fin.sum_univ_two,Fin.ofNat,
        smul_add,smul_smul] <;> abel
  have hre : mix2 W (receiving s v) k=
      mix2 W R' k+mix2 W (fun j => mix2 M D' j) k := by
    unfold mix2
    simp only [← Finset.sum_add_distrib,← smul_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [hrec]
    have hj := j.isLt
    have hk := k.isLt
    simp [Fin.ofNat]
    omega
  have hvertex := vertex_binding b h k
  have hex : mix2 W (fun j => R' j+extra b j) k=
      mix2 W R' k-mix2 V D' k := by
    ext i j
    fin_cases k <;>
      simp [W,V,Vpair,mix2,extra,J_eq,D',R',Matrix.mul_apply,
        Matrix.sum_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
        Fin.sum_univ_two,Fin.ofNat,smul_eq_mul] <;>
      field_simp [h.physical.A] <;> ring
  rw [hex] at hvertex
  rw [hre,mix2_comp,hm]
  have hmix : mix2 (1-V) D' k=D' k-mix2 V D' k := by
    unfold mix2
    simp [Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,← mix2]
    exact congrArg (fun M => M-mix2 V D' k) (mix2_one D' k)
  rw [hmix]
  have ht : D' k+OriginalTotal.shiftFromPhysical b.physical k=
      OriginalTotal.upper b.physical k := by
    ext i j
    unfold D' D OriginalTotal.shiftFromPhysical OriginalTotal.upper
    simp [graded,donor,Matrix.add_apply]
  rw [← ht,← hvertex]
  abel

/-- In the even grade, invert the actual vertex frame before taking
the block determinants; both blocks have the same pencil coefficients. -/
theorem even_receiving (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) (hQ : (Q s.base).det≠0)
    (j : Fin 4) (hj : j.val<2) :
    receiving s (input s.base) j=
      mix2 (inv ((gauge s.base).V*(gauge s.base).J))
        (OriginalTotal.upper s.base.physical) j := by
  let W := (gauge s.base).V*(gauge s.base).J
  have he (k : Fin 4) (hk : k.val<2) :
      mix2 W (receiving s (input s.base)) k=OriginalTotal.upper s.base.physical k := by
    simpa [W,Vpair,hk] using receiving_eq s h hB hQ k
  symm
  calc
    _ = mix2 (inv W) (fun k => mix2 W (receiving s (input s.base)) k) j := by
      unfold mix2
      apply Finset.sum_congr rfl
      intro i _
      rw [← he]
      have hi := i.isLt
      simp [Fin.ofNat]
      omega
    _ = _ := by rw [mix2_comp,inv_left _ h.evenFrame,mix2_one]

theorem even_H_pencil (b : Base K) (a d : K) (ha : a≠0) :
    (block (a • OriginalTotal.upper b 0+d • OriginalTotal.upper b 1) 0).det=
      (block (a • OriginalTotal.upper b 0+d • OriginalTotal.upper b 1) 1).det := by
  have he (g : Fin 2) :
      block (a • OriginalTotal.upper b 0+d • OriginalTotal.upper b 1) g=
        a • H (if g=0 then b else flip b) 0+d • H (if g=0 then b else flip b) 1 := by
    ext i j; fin_cases g <;> fin_cases i <;> fin_cases j <;>
      simp [block,OriginalTotal.upper,graded,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,Fin.ofNat]
  rw [he,he]
  simp only [if_pos rfl,show (1:Fin 2)≠0 by decide,if_false]
  have h₁ : a • H b 0+d • H b 1=a • (H b 0+(d/a) • H b 1) := by
    rw [smul_add,smul_smul]
    congr 1
    field_simp [ha]
  have h₂ : a • H (flip b) 0+d • H (flip b) 1=
      a • (H (flip b) 0+(d/a) • H (flip b) 1) := by
    rw [smul_add,smul_smul]
    congr 1
    field_simp [ha]
  rw [h₁,h₂,Matrix.det_smul,Matrix.det_smul,H_even_det]

theorem receiving_balanced (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) (hQ : (Q s.base).det≠0)
    (ha : inv ((gauge s.base).V*(gauge s.base).J) 1 0≠0) :
    CubicBalance.balanced (receiving s (input s.base) 1) := by
  rw [even_receiving s h hB hQ 1 (by decide)]
  let W := inv ((gauge s.base).V*(gauge s.base).J)
  have he : mix2 W (OriginalTotal.upper s.base.physical) 1=
      W 1 0 • OriginalTotal.upper s.base.physical 0+
      W 1 1 • OriginalTotal.upper s.base.physical 1 := by
    simp [mix2,Fin.sum_univ_two,Fin.ofNat,W]
  rw [he]
  exact even_H_pencil _ _ _ ha

theorem cubic_zero (s : Source K) (h : GraphOpen s.base)
    (hB : (gauge s.base).B 0 1≠0) (hQ : (Q s.base).det≠0)
    (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hN : (CubicBalance.blockAt (CubicBalance.intertwiner s.base) 0 1).det≠0)
    (ha : inv ((gauge s.base).V*(gauge s.base).J) 1 0≠0) :
    cubic s (input s.base)=0 := by
  have hS : (S s (input s.base)).det≠0 := by
    simpa [S,input,cache_eq] using hQ
  rw [ActualCubic.cubic_binding s (input s.base) h.physical hδ hN hS,
    ActualCubic.detDiff_zero _ (receiving_balanced s h hB hQ ha),mul_zero]


end
end Brent.Paper2.Nonlinear.Receiving.ZeroSection
