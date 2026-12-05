import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.RulingDeterminant

/-! C194/C195 resolvent, in the compact row/column polynomial gauge.
The archived Wstar includes D (the four-slot square root) and a
common scalar/right column gauge. Here we retain D and undo the
common right gauge, then use the exact alternating weighted Z
factorization already proved for the actual donor. No inverse
coefficients or interpolation data are asserted as independent inputs.

The archive's coordinate order is (s,r,A,T,z,w,m); its D has zero
m-degree and is exactly the 332-term EtaDivisionData polynomial. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent
open PhysicalSource SourceAlternating SourceAffineBinding
open DonorDivisionWords DonorDivisionPolynomial
open DonorDivisionActualCoefficients DonorDivisionDescent
open CubicBalance ActualDonorDivision GraphReflection
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The original integer square root, with its original sign and
content. This also identifies the denominator in the archived eta
slots and in the archived Wstar with the compact quartic certificate. -/
theorem archive_D (p : Base K) :
    EtaDivisionData.etaDen p=RulingDeterminant.sourceSquareRoot p := by
  simp [EtaDivisionData.etaDen,EtaDivisionData.denomDataP,
    EtaDivisionData.denomDataTerms,EtaDivisionData.value,
    RulingDeterminant.sourceSquareRoot,RulingDeterminant.pp,
    RulingDeterminant.qq,RulingDeterminant.pqPlus,
    RulingDeterminant.pqMinus,RulingDeterminant.wSquare,
    RulingDeterminant.j5,RulingDeterminant.j6,
    RulingDeterminant.j12,RulingDeterminant.j13,k,Fin.prod_univ_succ]
  ring

def Wdirection (p : Base K) (t : K) : M4 (K:=K) :=
  (p.w+p.z) • L1Red p-(t*p.A*p.w) • L0Red p

def Wnumer (p : Base K) (t : K) (h : Fin 4) : M4 (K:=K) :=
  JRed p*Wdirection p t*DonorPolynomial.P p h

/-- The archived scaled W, after undoing chi*g_H*e*C (not D).
This version uses the reduced gauge and only scalar denominators. -/
def Wstar (p : Base K) (t : K) (h : Fin 4) : M4 (K:=K) :=
  (cgDen p/(donDen p*scale p)) • (don p*Wnumer p t h*col p)

theorem srUnit_ne (p : Base K) (u : UnitOpen p) : srUnit p≠0 :=
  mul_ne_zero u.sr u.sr1

theorem scale_ne (p : Base K) (u : UnitOpen p) (hr : p.r≠0) :
    scale p≠0 := by
  simp [scale,u.A,u.T,hr,u.z,u.z2,u.w,u.wz,u.G]

theorem Wdirection_binding (p : Base K) (t : K) :
    (p1 p).transpose*rd p-t • ((p0 p).transpose*rd p)=
      srUnit p • Wdirection p t := by
  rw [L0_binding,L1_binding]
  simp only [Wdirection,smul_sub,smul_smul]
  congr 1 <;> ring

/-- The tiny Pfaffian numerator cancels the actual inverse of the
donor reference, with the exact source denominator retained. -/
theorem tiny_J (p : Base K) (u : UnitOpen p)
    (B : M4) (hB : B*donor p 1=1) :
    (srUnit p*(p.z+1)) •
      (tiny p*((col p*B*don p)*JRed p))=
        (donDen p*pf (tiny p)) • (1 : M4) := by
  let N := col p*B*don p
  have hN : N*DonorPolynomial.P p 1=donDen p • (1 : M4) :=
    normalized_left p u B hB
  calc
    _ = tiny p*(N*((srUnit p*(p.z+1)) • JRed p)) := by
      simp only [Matrix.mul_smul]
    _ = tiny p*(N*(DonorPolynomial.P p 1*tinyAdj p)) := by
      rw [J_binding]
    _ = tiny p*((N*DonorPolynomial.P p 1)*tinyAdj p) := by
      rw [mul_assoc]
    _ = _ := by
      rw [hN,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
        tiny_inverse_numerator_right,smul_smul]

theorem tiny_J_unscaled (p : Base K) (u : UnitOpen p)
    (B : M4) (hB : B*donor p 1=1) :
    tiny p*((col p*B*don p)*JRed p)=
      (donDen p*pf (tiny p)/(srUnit p*(p.z+1))) • (1 : M4) := by
  have h := tiny_J p u B hB
  have hn := mul_ne_zero (srUnit_ne p u) u.z1
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at he ⊢
  field_simp [hn]
  linear_combination he

/-- Physical weighted resolvent relation. This is C194 eq. (6)
in the alternating gauge; it uses the already certified J, L0,
L1, and square factor rather than the archived 128 Z quotients. -/
theorem weighted_Wstar (p : Base K) (u : UnitOpen p)
    (hr : p.r≠0) (hc : cgDen p≠0)
    (B : M4) (hB : B*donor p 1=1) (t : K) (h : Fin 4) :
    rawZ p*B*Wstar p t h=
      EtaDivisionData.etaDen p •
        (gram (receiver p 1) (omega p) (donor p h)-
          t • gram (receiver p 0) (omega p) (donor p h)) := by
  let N := col p*B*don p
  let U := Wdirection p t*DonorPolynomial.P p h
  have hs := scale_ne p u hr
  have he := srUnit_ne p u
  have hd := donDen_ne p u
  have hz : zScale p*pf (tiny p)=
      EtaDivisionData.etaDen p*(srUnit p*srUnit p*(p.z+1))*scale p := by
    rw [zScale_binding p hr]
    have h := scale_relation p
    linear_combination EtaDivisionData.etaDen p*h
  have hj := tiny_J_unscaled p u B hB
  have h0 := raw_cross p u h 0
  have h1 := raw_cross p u h 1
  simp only [Fin.isValue,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false] at h0 h1
  have hright :
      gram (receiver p 1) (omega p) (donor p h)-
        t • gram (receiver p 0) (omega p) (donor p h)=
        (rdFactor p/(recDen p*donDen p)*srUnit p) • (col p*U*col p) := by
    rw [h1,h0]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,smul_sub]
    have hD := Wdirection_binding p t
    have hU :
        ((p1 p).transpose*rd p*DonorPolynomial.P p h-
          t • ((p0 p).transpose*rd p*DonorPolynomial.P p h))=
          srUnit p • U := by
      rw [← Matrix.smul_mul,← Matrix.sub_mul,hD,Matrix.smul_mul]
      rfl
    change _=_
    calc
      _ = (rdFactor p/(recDen p*donDen p)) •
          (col p*(((p1 p).transpose*rd p*DonorPolynomial.P p h)-
            t • ((p0 p).transpose*rd p*DonorPolynomial.P p h))*col p) := by
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
          Matrix.smul_mul,smul_smul,smul_sub]
        module
      _ = _ := by
        rw [hU]
        simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [hright,raw_z_binding p u hc,z_factor p hr,Wstar]
  have hleft :
      (col p*tiny p*col p)*B*(don p*Wnumer p t h*col p)=
        col p*((tiny p*(N*JRed p))*U)*col p := by
    dsimp [N,U,Wnumer]
    noncomm_ring
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [hleft,hj,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  congr 1
  unfold zWeight
  have hscalar :
      rdFactor p/(recDen p*donDen p*cgDen p)*zScale p*
        (cgDen p/(donDen p*scale p))*
        (donDen p*pf (tiny p)/(srUnit p*(p.z+1))) =
        EtaDivisionData.etaDen p*(rdFactor p/(recDen p*donDen p)*srUnit p) := by
    calc
      _ = rdFactor p/(recDen p*donDen p*scale p*srUnit p*(p.z+1))*
          (zScale p*pf (tiny p)) := by
        field_simp [recDen_ne p u,hd,hc,hs,he,u.z1]
        ring
      _ = _ := by
        rw [hz]
        field_simp [recDen_ne p u,hd,hs,he,u.z1]
        ring
  convert hscalar using 1 <;> ring

def fullStar (b : GraphBase K) (t : K) (h : Fin 4) : M8 (K:=K) :=
  fun i j => if (i.val/4+j.val/4)%2=h.val/2 then
    (if i.val<4 then Wstar b.physical t h else -Wstar (flip b.physical) t h)
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else 0

theorem fullStar_block (b : GraphBase K) (t : K) (h : Fin 4)
    (g k : Fin 2) :
    blockAt (fullStar b t h) g k=
      if (g.val+k.val)%2=h.val/2 then
        if g=0 then Wstar b.physical t h else -Wstar (flip b.physical) t h
      else 0 := by
  ext i j
  fin_cases g <;> fin_cases k <;> fin_cases h <;>
    fin_cases i <;> fin_cases j <;> rfl

theorem donor_blockAt (p : Base K) (h : Fin 4) (g k : Fin 2) :
    blockAt (D p h) g k=
      if (g.val+k.val)%2=h.val/2 then
        donor (if g=0 then p else flip p) h else 0 := by
  ext i j
  fin_cases g <;> fin_cases k <;> fin_cases h <;>
    fin_cases i <;> fin_cases j <;> rfl

theorem weighted_fullStar (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (t : K) (h : Fin 4) :
    PhysicalReference.weightedZ b*inv (D b.physical 1)*fullStar b t h=
      EtaDivisionData.etaDen b.physical •
        ((Lrow b 1-t • Lrow b 0)*D b.physical h) := by
  have hc : cgDen b.physical≠0 := by
    rw [← neg_neg (cgDen b.physical),← xN_cgDen]
    exact neg_ne_zero.mpr (DonorDivisionBoundary.xN_ne b u)
  have hi := even_inv (donor_even b.physical 1 (by decide)) hd
  have hz := Z_even b u.physical hd
  have h0 := ActualAffineInverse.block_left_inv (D b.physical 1)
    (donor_even b.physical 1 (by decide)) hd 0
  have h1 := ActualAffineInverse.block_left_inv (D b.physical 1)
    (donor_even b.physical 1 (by decide)) hd 1
  rw [(block_donor b.physical 1 (by decide)).1] at h0
  rw [(block_donor b.physical 1 (by decide)).2] at h1
  have w0 := weighted_Wstar b.physical u.physical hr hc
    (block (inv (D b.physical 1)) 0) h0 t h
  have w1 := weighted_Wstar (flip b.physical) u.physical.flip
    (by simpa [PhysicalSource.flip] using hr) (by simpa [cgDen,PhysicalSource.flip] using hc)
    (block (inv (D b.physical 1)) 1) h1 t h
  have hl := even_sub (Lrow_even b 1 (by decide))
    (even_smul t (Lrow_even b 0 (by decide)))
  rw [Matrix.sub_mul,Matrix.smul_mul,smul_sub]
  apply full_eq_of_blocks
  intro g k
  rw [blockAt_even_mul _ _ (even_mul hz hi),block_mul _ _ hz]
  simp only [blockAt,Matrix.submatrix_sub,Matrix.submatrix_smul]
  change block (PhysicalReference.weightedZ b) g*block (inv (D b.physical 1)) g*
      blockAt (fullStar b t h) g k =
      EtaDivisionData.etaDen b.physical •
        (blockAt (Lrow b 1*D b.physical h) g k)-
      EtaDivisionData.etaDen b.physical •
        (t • blockAt (Lrow b 0*D b.physical h) g k)
  rw [blockAt_even_mul _ _ (Lrow_even b 1 (by decide)),
    blockAt_even_mul _ _ (Lrow_even b 0 (by decide)),
    weightedZ_block_raw b u hd hc,Lrow_block b 1 (by decide),
    Lrow_block b 0 (by decide),fullStar_block,donor_blockAt]
  by_cases e : (g.val+k.val)%2=h.val/2
  · simp only [if_pos e]
    fin_cases g
    · simpa [gram,Matrix.mul_sub,Matrix.mul_smul,smul_sub] using w0
    · rw [etaDen_flip] at w1
      simpa [gram,Matrix.mul_neg,neg_smul,smul_sub,Matrix.mul_sub,
        Matrix.mul_smul] using congrArg Neg.neg w1
  · simp [e]

/-- Actual full-field resolvent, including the lower parity sign
and the D factor. The only hypotheses are the source denominator
and reference units; no receiving commutation is used. -/
theorem fullStar_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (Lrow b 1).det≠0) (hq : (Q b).det≠0)
    (t : K) (h : Fin 4) :
    fullStar b t h=EtaDivisionData.etaDen b.physical •
      ((inv (Q b)) * ((1 : M8)-t • X b)*D b.physical h) := by
  have hW := weighted_fullStar b u hd hr t h
  have hL : Lrow b 0=Lrow b 1*X b := by
    simpa only [Lrow,PhysicalReference.refR,cache_eq,zero_smul,add_zero,shift]
      using PhysicalReference.reference_linear b u.physical hd 0
  have hZ : PhysicalReference.weightedZ b*inv (D b.physical 1)=Lrow b 1*Q b := by
    unfold PhysicalReference.weightedZ
    rw [cache_eq]
    change (Lrow b 1*Q b*D b.physical 1)*inv (D b.physical 1)=_
    rw [mul_assoc,inv_right _ hd,mul_one]
  rw [hZ,hL] at hW
  have hR : (Lrow b 1-t • (Lrow b 1*X b))=
      Lrow b 1*((1 : M8)-t • X b) := by
    simp [Matrix.mul_sub,Matrix.mul_smul]
  rw [hR] at hW
  have hh := congrArg (fun M : M8 => inv (Lrow b 1)*M) hW
  have hh' : Q b*fullStar b t h=
      EtaDivisionData.etaDen b.physical • (((1 : M8)-t • X b)*D b.physical h) := by
    simpa only [← mul_assoc,Matrix.mul_smul,inv_left _ hl,one_mul] using hh
  have e := congrArg (fun M : M8 => inv (Q b)*M) hh'
  simpa only [← mul_assoc,Matrix.mul_smul,inv_left _ hq,one_mul] using e

end Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent
