import Brent.Paper2.Nonlinear.SourceAlternating
import Brent.Paper2.Nonlinear.EvenBlockAlgebra
import Brent.Paper2.Nonlinear.SourceResolvent

/-! Descent of the exact polynomial alternating pencil to the
physical reference. All inverses here are avoided in the source
coefficient comparisons; only the original explicit denominators
are inverted in the binding lemmas. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAffineBinding
open PhysicalSource SourceAlternating CubicBalance
open PhysicalReference (refR weightedZ)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def col (b : Base K) : M4 (K:=K) := Matrix.diagonal (DonorPolynomial.colScale b)
def rec (b : Base K) : M4 (K:=K) := Matrix.diagonal (SourceEvenDet.recvRow b)
def don (b : Base K) : M4 (K:=K) := Matrix.diagonal (DonorPolynomial.rowScale b)
def recDen (b : Base K) : K := b.A*SourceEvenDet.recvDen b
def donDen (b : Base K) : K := DonorPolynomial.denominator b
def gScale (b : Base K) : K := rrFactor b/(recDen b)^2
def zWeight (b : Base K) : K := rdFactor b/(recDen b*donDen b*cgDen b)

theorem col_transpose (b : Base K) : (col b).transpose=col b := by
  simp [col,Matrix.diagonal_transpose]
theorem rec_transpose (b : Base K) : (rec b).transpose=rec b := by
  simp [rec,Matrix.diagonal_transpose]

theorem recDen_ne (b : Base K) (u : UnitOpen b) : recDen b≠0 :=
  mul_ne_zero u.A (SourceEvenDet.recvDen_ne b u)
theorem donDen_ne (b : Base K) (u : UnitOpen b) : donDen b≠0 :=
  DonorPolynomial.denominator_ne b u

theorem recDen_flip (b : Base K) : recDen (flip b)= -recDen b := by
  simp only [recDen, SourceEvenDet.recvDen_flip, mul_neg]
  rfl
theorem donDen_flip (b : Base K) : donDen (flip b)= -donDen b :=
  DonorPolynomial.denominator_flip b
theorem col_flip (b : Base K) : col (flip b)=col b := rfl
theorem gScale_flip (b : Base K) : gScale (flip b)=gScale b := by
  rw [gScale,gScale,recDen_flip]
  have he : rrFactor (flip b)=rrFactor b := rfl
  rw [he,neg_pow]; norm_num
theorem zWeight_flip (b : Base K) : zWeight (flip b)=zWeight b := by
  rw [zWeight,zWeight,recDen_flip,donDen_flip,neg_mul_neg]
  rfl

theorem rec0 (b : Base K) (u : UnitOpen b) :
    receiver b 0=(recDen b)⁻¹ • (rec b*p0 b*col b) := by
  have h : receiver b 0=SourceEvenDet.recvRaw b 1 := by
    simp [receiver,pair,SourceEvenDet.recvRaw]
  rw [h,SourceEvenDet.recv_factor b u 1]
  simp only [recDen,rec,p0,col,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  field_simp [u.A,SourceEvenDet.recvDen_ne b u]

theorem rec1 (b : Base K) (u : UnitOpen b) :
    receiver b 1=(recDen b)⁻¹ • (rec b*p1 b*col b) := by
  have h : receiver b 1=(-b.A⁻¹) • SourceEvenDet.recvRaw b 0 := by
    simp [receiver,pair,SourceEvenDet.recvRaw]
  rw [h,SourceEvenDet.recv_factor b u 0]
  simp only [recDen,rec,p1,col,Matrix.mul_neg,Matrix.neg_mul,smul_neg,
    smul_smul,← neg_smul]
  congr 1
  field_simp [u.A,SourceEvenDet.recvDen_ne b u]

theorem raw_pencil (b : Base K) (u : UnitOpen b) (x : K) :
    receiver b 0+x • receiver b 1=
      (recDen b)⁻¹ • (rec b*pencil b x*col b) := by
  rw [rec0 b u,rec1 b u]
  unfold pencil
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,smul_add,smul_smul]
  module

theorem raw_gram (b : Base K) (u : UnitOpen b) (x : K) :
    gram (receiver b 0+x • receiver b 1) (omega b)
        (receiver b 0+x • receiver b 1)=
      gScale b • (col b*gNumer b x*col b) := by
  rw [raw_pencil b u x]
  unfold gram
  simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,
    rec_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have he : (col b*((pencil b x).transpose*rec b))*omega b*
      (rec b*pencil b x*col b)=
      col b*((pencil b x).transpose*(rec b*omega b*rec b)*
        pencil b x)*col b := by noncomm_ring
  rw [he]
  change _ = _
  rw [show rec b*omega b*rec b=rrFactor b • rr b from rr_binding b]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,gNumer,gram,gScale,
    div_eq_mul_inv,pow_two,mul_inv_rev]
  module

def rawZ (b : Base K) : M4 (K:=K) :=
  gram (receiver b 0) (omega b) (donor b 0)-
    cg b • gram (receiver b 0) (omega b) (donor b 1)-
    b.A • gram (receiver b 1) (omega b) (donor b 1)

theorem raw_cross (b : Base K) (u : UnitOpen b) (h : Fin 4)
    (i : Fin 2) :
    gram (receiver b (Fin.castLE (by decide : 2≤4) i)) (omega b) (donor b h)=
      (rdFactor b/(recDen b*donDen b)) •
        (col b*gram (if i=0 then p0 b else p1 b) (rd b)
          (DonorPolynomial.P b h)*col b) := by
  have he (a p : M4) :
      gram ((recDen b)⁻¹ • (rec b*a*col b)) (omega b)
        ((donDen b)⁻¹ • (don b*p*col b))=
      (rdFactor b/(recDen b*donDen b)) • (col b*gram a (rd b) p*col b) := by
    unfold gram
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,
      rec_transpose,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have hh : (col b*(a.transpose*rec b))*omega b*(don b*p*col b)=
        col b*(a.transpose*(rec b*omega b*don b)*p)*col b := by noncomm_ring
    rw [hh,show rec b*omega b*don b=rdFactor b • rd b from rd_binding b]
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,div_eq_mul_inv,mul_inv_rev]
    module
  rw [SourceEvenDet.donor_factor b u h]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [show (Fin.castLE (by decide : 2≤4) (0 : Fin 2))=0 by rfl,rec0 b u]
    exact he _ _
  · rw [show (Fin.castLE (by decide : 2≤4) (1 : Fin 2))=1 by rfl,rec1 b u]
    exact he _ _

theorem raw_z_binding (b : Base K) (u : UnitOpen b) (hc : cgDen b≠0) :
    rawZ b=zWeight b • (col b*zNumer b*col b) := by
  unfold rawZ zWeight zNumer
  rw [show cg b=cgNum b/cgDen b from rfl]
  have h00 := raw_cross b u 0 0
  have h01 := raw_cross b u 1 0
  have h11 := raw_cross b u 1 1
  have hz : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = 0 := rfl
  have ho : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = 1 := rfl
  simp only [hz, ho, ite_true, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false] at h00 h01 h11
  rw [h00,h01,h11]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,smul_sub]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [recDen_ne b u,donDen_ne b u,hc] <;> ring

theorem block_transpose (A : M8 (K:=K)) (g : Fin 2) :
    block A.transpose g=(block A g).transpose := rfl

theorem even_transpose {A : M8 (K:=K)} (hA : even A) : even A.transpose := by
  intro i j h
  exact hA j i (Ne.symm h)

theorem omega_even (b : Base K) : even (Om b) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hg : (i.val/4+j.val/4)%2≠0 := by omega
  simp [Om,graded,hg]

theorem omega_block (b : Base K) :
    block (Om b) 0=omega b ∧ block (Om b) 1=omega (flip b) := by
  constructor <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> rfl

/-- Two even matrices are determined by their two physical diagonal blocks. -/
theorem even_eq_of_blocks (A B : M8 (K:=K)) (hA : even A) (hB : even B)
    (h : ∀ g : Fin 2, block A g=block B g) : A=B := by
  ext i j
  by_cases hij : i.val/4=j.val/4
  · have a := congrArg (fun M : M4 => M (Fin.ofNat 4 i.val)
        (Fin.ofNat 4 j.val)) (h 0)
    have d := congrArg (fun M : M4 => M (Fin.ofNat 4 i.val)
        (Fin.ofNat 4 j.val)) (h 1)
    fin_cases i <;> fin_cases j <;>
      norm_num [block,Fin.ofNat] at * <;> first | exact a | exact d
  · rw [hA i j hij,hB i j hij]

/-- The full physical alternating pairing is a unit on the original
source open with r nonzero. Both parity blocks use the exact
Pfaffian certificate in PairingOpen, not a marked evaluation. -/
theorem omega_full_unit (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    (Om b).det≠0 := by
  let B : M8 := graded b 0 (fun p _ => inv (omega p))
  have hB : even B := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hg : (i.val/4+j.val/4)%2≠0 := by omega
    simp [B,graded,hg]
  have hb : block B 0=inv (omega b) ∧
      block B 1=inv (omega (flip b)) := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl
  have h : Om b*B=1 := by
    apply even_eq_of_blocks _ _ (even_mul (omega_even b) hB) even_one
    intro g
    rw [block_mul _ _ (omega_even b),block_one]
    have hg : g = 0 ∨ g = 1 := by omega
    rcases hg with rfl | rfl
    · rw [(omega_block b).1,hb.1]
      exact inv_right _ (omega_unit b u hr)
    · rw [(omega_block b).2,hb.2]
      exact inv_right _ (omega_unit (flip b) u.flip (neg_ne_zero.mpr hr))
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact zero_ne_one hd

/-- The pairing determinant is a consequence of reference regularity,
not a separate physical hypothesis. -/
theorem reference_pairing_unit (b : GraphBase K) (u : UnitOpen b.physical)
    (hr : b.physical.r≠0) (x : K) (hR : (refR b x).det≠0) :
    ((refR b x).transpose*Om b.physical).det≠0 := by
  rw [Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero hR (omega_full_unit b.physical u hr)

theorem reference_even (b : GraphBase K) (x : K) : even (refR b x) := by
  rw [PhysicalReference.refR,cache_eq]
  exact even_add (receiver_even _ 0 (by decide))
    (even_smul x (receiver_even _ 1 (by decide)))

def Gfull (b : GraphBase K) (x : K) : M8 (K:=K) :=
  (refR b x).transpose*Om b.physical*refR b x

theorem G_even (b : GraphBase K) (x : K) : even (Gfull b x) :=
  even_mul (even_mul (even_transpose (reference_even b x)) (omega_even _))
    (reference_even b x)

theorem G_skew (b : GraphBase K) (x : K) :
    (Gfull b x).transpose= -Gfull b x := by
  simp only [Gfull,Matrix.transpose_mul,Matrix.transpose_transpose,
    PhysicalReference.omega_skew,Matrix.mul_neg,Matrix.neg_mul]
  noncomm_ring

theorem G_blocks (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    block (Gfull b x) 0=
        gScale b.physical • (col b.physical*gNumer b.physical x*col b.physical) ∧
    block (Gfull b x) 1=
        gScale (flip b.physical) •
          (col (flip b.physical)*gNumer (flip b.physical) x*col (flip b.physical)) := by
  have he (g : Fin 2) :
      block (Gfull b x) g=gram (block (refR b x) g)
        (block (Om b.physical) g) (block (refR b x) g) := by
    unfold Gfull gram
    rw [block_mul _ _ (even_mul (even_transpose (reference_even b x)) (omega_even _)),
      block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  constructor
  · rw [he,(omega_block b.physical).1,PhysicalReference.refR,cache_eq,
      block_add,block_smul,(block_receiver b.physical 0 (by decide)).1,
      (block_receiver b.physical 1 (by decide)).1]
    exact raw_gram b.physical u x
  · rw [he,(omega_block b.physical).2,PhysicalReference.refR,cache_eq,
      block_add,block_smul,(block_receiver b.physical 0 (by decide)).2,
      (block_receiver b.physical 1 (by decide)).2]
    exact raw_gram (flip b.physical) u.flip x

/-- The actual weighted Z has no inverse after the alternating
pairing and the donor reference relation have been used. -/
theorem weightedZ_clear (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) :
    weightedZ b=
      (R b.physical 0).transpose*Om b.physical*D b.physical 0-
      cg b.physical • ((R b.physical 0).transpose*Om b.physical*D b.physical 1)-
      b.A • ((R b.physical 1).transpose*Om b.physical*D b.physical 1) := by
  have h := PhysicalReference.reference_linear b u hd 0
  simp only [PhysicalReference.refR,cache_eq,zero_smul,add_zero,shift] at h
  have h0 := donor_zero b hd
  rw [weightedZ,cache_eq,Q,cache_eq]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]
  rw [show (R b.physical 1).transpose*Om b.physical*(X b*X b)*D b.physical 1=
      (R b.physical 0).transpose*Om b.physical*D b.physical 0 by
        calc
          _ = ((R b.physical 1).transpose*Om b.physical*X b)*(X b*D b.physical 1) := by noncomm_ring
          _ = _ := by rw [← h,h0]]
  rw [← h]

theorem Z_even (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) : even (weightedZ b) := by
  rw [weightedZ_clear b u hd]
  have e (h k : Fin 4) (hh : h.val<2) (hk : k.val<2) :
      even ((R b.physical h).transpose*Om b.physical*D b.physical k) :=
    even_mul (even_mul (even_transpose (receiver_even _ _ hh)) (omega_even _))
      (donor_even _ _ hk)
  exact even_sub (even_sub (e 0 0 (by decide) (by decide))
    (even_smul _ (e 0 1 (by decide) (by decide))))
    (even_smul _ (e 1 1 (by decide) (by decide)))

theorem Z_blocks (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) :
    block (weightedZ b) 0=
      zWeight b.physical • (col b.physical*zNumer b.physical*col b.physical) ∧
    block (weightedZ b) 1=
      zWeight (flip b.physical) •
        (col (flip b.physical)*zNumer (flip b.physical)*col (flip b.physical)) := by
  have e (h k : Fin 4) (hh : h.val<2) (g : Fin 2) :
      block ((R b.physical h).transpose*Om b.physical*D b.physical k) g=
        gram (block (R b.physical h) g) (block (Om b.physical) g)
          (block (D b.physical k) g) := by
    unfold gram
    rw [block_mul _ _ (even_mul (even_transpose (receiver_even _ _ hh)) (omega_even _)),
      block_mul _ _ (even_transpose (receiver_even _ _ hh)),block_transpose]
  rw [weightedZ_clear b u hd]
  constructor
  · rw [block_sub,block_sub,block_smul,block_smul,
      e 0 0 (by decide),e 0 1 (by decide),e 1 1 (by decide),
      (omega_block b.physical).1,(block_receiver b.physical 0 (by decide)).1,
      (block_receiver b.physical 1 (by decide)).1,
      (block_donor b.physical 0 (by decide)).1,(block_donor b.physical 1 (by decide)).1]
    exact raw_z_binding b.physical u hc
  · rw [block_sub,block_sub,block_smul,block_smul,
      e 0 0 (by decide),e 0 1 (by decide),e 1 1 (by decide),
      (omega_block b.physical).2,(block_receiver b.physical 0 (by decide)).2,
      (block_receiver b.physical 1 (by decide)).2,
      (block_donor b.physical 0 (by decide)).2,(block_donor b.physical 1 (by decide)).2]
    exact raw_z_binding (flip b.physical) u.flip hc

theorem pf_col (b : Base K) (M : M4) :
    pf (col b*M*col b)=
      (∏ i : Fin 4,DonorPolynomial.colScale b i)*pf M := by
  simp [pf,entries,SkewProduct.pf,col,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Fin.prod_univ_succ] <;> ring

theorem mixed_col (b : Base K) (M N : M4) :
    mixed (col b*M*col b) (col b*N*col b)=
      (∏ i : Fin 4,DonorPolynomial.colScale b i)*mixed M N := by
  simp [mixed,col,Matrix.diagonal_mul,Matrix.mul_diagonal,Fin.prod_univ_succ] <;> ring

theorem pfG_common (b : GraphBase K) (u : UnitOpen b.physical) (x : K) :
    pf (block (Gfull b x) 0)=pf (block (Gfull b x) 1) := by
  obtain ⟨h0,h1⟩ := G_blocks b u x
  rw [h0,h1,pf_smul,pf_smul,pf_col,pf_col,gScale_flip,
    DonorPolynomial.colScale_flip,g_pf_flip]

theorem pfZ_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) :
    pf (block (weightedZ b) 0)=pf (block (weightedZ b) 1) := by
  obtain ⟨h0,h1⟩ := Z_blocks b u hd hc
  rw [h0,h1,pf_smul,pf_smul,pf_col,pf_col,zWeight_flip,
    DonorPolynomial.colScale_flip,z_pf_flip b.physical hr]

theorem mixed_common (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (x : K) :
    mixed (block (Gfull b x) 0) (block (weightedZ b) 0)=
      mixed (block (Gfull b x) 1) (block (weightedZ b) 1) := by
  obtain ⟨g0,g1⟩ := G_blocks b u x
  obtain ⟨z0,z1⟩ := Z_blocks b u hd hc
  rw [g0,g1,z0,z1,mixed_smul,mixed_smul,mixed_col,mixed_col,
    gScale_flip,zWeight_flip,DonorPolynomial.colScale_flip,gz_mixed_flip _ hr x]

theorem Z_block_skew (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (g : Fin 2) :
    (block (weightedZ b) g).transpose= -block (weightedZ b) g := by
  have h (p : Base K) (hr : p.r≠0) :
      (zWeight p • (col p*zNumer p*col p)).transpose=
        -(zWeight p • (col p*zNumer p*col p)) := by
    rw [z_factor p hr]
    have hs : (tiny p).transpose= -tiny p := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tiny,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply]
    simp only [Matrix.transpose_smul,Matrix.transpose_mul,col_transpose,hs,
      Matrix.mul_neg,Matrix.neg_mul,smul_neg]
    noncomm_ring
  obtain ⟨h0,h1⟩ := Z_blocks b u hd hc
  have hg : g = 0 ∨ g = 1 := by omega
  rcases hg with rfl | rfl
  · rw [h0]; exact h _ hr
  · rw [h1]; exact h _ (neg_ne_zero.mpr hr)

end Brent.Paper2.Nonlinear.Receiving.SourceAffineBinding
