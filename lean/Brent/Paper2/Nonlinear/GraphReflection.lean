import Brent.Paper2.Nonlinear.GraphMatrixIdentities
import Brent.Paper2.Nonlinear.DonorAlgebra

/-! Exact reflected graph binding. The two inverse graph matrices have
compact polynomial numerators in the physical coordinates. All sixteen
reflection entries are identities in A,T,z,w after denominator clearing,
not identities deduced from the marked point. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphReflection
open PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def denB (p : Base K) : K := (p.A+p.T)^2*p.w*(p.w+p.z)
def BN (p : Base K) : M2 :=
  !![-PhysicalSource.L p*(p.w+p.z),
      -p.A*(p.A-p.T)*(p.T+1)*(p.z+2)*p.w*(p.w+p.z);
      -(p.A-p.T)*(p.T+1)*(p.z+2)*p.w*(p.w+p.z),
      -p.A*((p.T+1)^2*p.w*(p.z+2)-4*p.T)*p.w]
def ON (p : Base K) : M2 :=
  !![-(PhysicalSource.L p+4*p.A*p.T*p.w*(p.z+2))*(p.w+p.z),
      p.A*(p.T-1)*(p.z+2)*(p.A+p.T)*p.w*(p.w+p.z);
      (p.T-1)*(p.z+2)*(p.A+p.T)*p.w*(p.w+p.z),
      -p.A*((p.T-1)^2*p.w*(p.z+2)-4*p.T*(p.z+1)^2)*p.w]
def hn (p : Base K) : K := tr (BN p)
def dn (p : Base K) : K := det (BN p)
def F (p : Base K) : K := 4*dn p*(p.z+1)^2-hn p*hn p*p.z*(p.z+2)
def VN (p : Base K) : M2 :=
  (F p-2*dn p*(p.z+1)*(p.z+2)) • (1 : M2)+
    (hn p*p.z*(p.z+2)) • BN p
def NN (p : Base K) : M2 :=
  ((p.z+1)*(F p-2*dn p*(p.z+1)*(p.z+2)+hn p*hn p*p.z*(p.z+2))) • (1 : M2)-
    (hn p*p.z*(p.z+2)) • ON p
def lvN (p : Base K) : K :=
  (p.z+1)*(F p-4*dn p*(p.z+1)*(p.z+2))+p.z^2*hn p*hn p*(p.z+2)

def graphC (p : Base K) : K :=
  -p.w*(p.A+1)*k p*(p.w+p.z)*(p.z+2)/(p.z*G p)
def physicalY (p : Base K) : M2 :=
  !![(p.A-p.T)*(p.z*graphC p+p.w)/(2*p.T),
      -(p.T+1)*k p*p.w/(2*p.T*(p.A+1));
      (p.T+1)*(p.z*graphC p+p.w+p.z)/(2*p.T),
      (p.A-p.T)*k p*(p.w+p.z)/(2*p.A*p.T*(p.A+1))]
def had (p : Base K) (M : M2) : M2 :=
  fun i j => M i j*MarkedGraph.had p.A p.T i j

/-- All extra restrictions are explicit denominator or reference-unit
conditions on the source, independent of the nonlinear coordinates. -/
structure GraphOpen (b : GraphBase K) : Prop where
  physical : UnitOpen b.physical
  plus : b.A+b.T≠0
  minus : b.A-b.T≠0
  Tp : b.T+1≠0
  g1 : ActualGraph.g1 b.A b.T b.z b.y≠0
  evenGraph : (graphY b.A b.T b.z b.y b.c).det≠0
  oddGraph : (had b.physical (graphY b.A b.T b.z b.y b.c)).det≠0
  refl : F b.physical≠0
  oddScalar : lvN b.physical≠0
  evenFrame : ((gauge b).V*(gauge b).J).det≠0
  oddFrame : ((gauge b).Vo*(gauge b).J).det≠0

theorem denB_ne (p : Base K) (u : UnitOpen p) (hp : p.A+p.T≠0) :
    denB p≠0 := by
  unfold denB
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) u.w) u.wz

theorem physical_y (b : GraphBase K) (u : GraphOpen b) :
    b.y=(b.physical.w+b.z)*(b.A+b.T)^2/(4*b.A*b.T) := by
  have ha : b.A≠0 := u.physical.A
  have ht : b.T≠0 := u.physical.T
  simp [GraphBase.physical,OriginalTotal.physicalBase]
  field_simp [ha,ht,u.plus] <;> ring

theorem physical_c (b : GraphBase K) (u : GraphOpen b) :
    b.c=graphC b.physical := by
  have h := ActualGraph.graph_relation b.A b.T b.z b.y u.g1
  have hg : ActualGraph.g1 b.A b.T b.z b.y≠0 := u.g1
  have hz : b.z≠0 := u.physical.z
  have hG : G b.physical≠0 := u.physical.G
  have h1 : ActualGraph.g1 b.A b.T b.z b.y=
      -(b.A+b.T)^4*b.z*G b.physical/b.A := by
    have ha : b.A≠0 := u.physical.A
    have ht : b.T≠0 := u.physical.T
    rw [physical_y b u]
    simp [ActualGraph.g1,ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,G,G0,k]
    field_simp [ha,ht] <;> ring
  have h0 : ActualGraph.g0 b.A b.T b.z b.y=
      -(b.A+b.T)^4*(b.A+1)*k b.physical*b.physical.w*
        (b.physical.w+b.z)*(b.z+2)/b.A := by
    have ha : b.A≠0 := u.physical.A
    have ht : b.T≠0 := u.physical.T
    rw [physical_y b u]
    simp [ActualGraph.g0,ActualGraph.q,ActualGraph.κbase,k]
    field_simp [ha,ht] <;> ring
  have ha : b.A≠0 := u.physical.A
  change -ActualGraph.g0 b.A b.T b.z b.y/ActualGraph.g1 b.A b.T b.z b.y=_
  rw [h0,h1]
  unfold graphC
  field_simp [ha,hz,hG,u.plus] <;> ring

theorem physicalY_binding (b : GraphBase K) (u : GraphOpen b) :
    graphY b.A b.T b.z b.y b.c=physicalY b.physical := by
  have ha : b.A≠0 := u.physical.A
  have ht : b.T≠0 := u.physical.T
  have ha1 : b.A+1≠0 := u.physical.A1
  rw [physical_y b u,physical_c b u]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphY,physicalY,MarkedGraph.rawP,MarkedGraph.rawQ,ActualGraph.q,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,k] <;>
    field_simp [ha,ht,ha1,u.plus] <;> ring

/-- The exact even numerator is a left solution of the original
reference equation B*Y=Q. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem BN_binding (p : Base K) (u : UnitOpen p) (hp : p.A+p.T≠0) :
    (denB p)⁻¹ • BN p * physicalY p=MarkedGraph.rawQ p.A p.T := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denB,BN,physicalY,graphC,MarkedGraph.rawQ,ActualGraph.q,
      Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_two,
      PhysicalSource.L,G,G0,k] <;>
    field_simp [u.A,u.T,u.A1,u.w,u.wz,u.z,u.G,hp] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem ON_binding (p : Base K) (u : UnitOpen p)
    (hp : p.A+p.T≠0) (hm : p.A-p.T≠0) (ht : p.T+1≠0) :
    (denB p*(p.z+1)^2)⁻¹ • ON p * had p (physicalY p)=
      had p (MarkedGraph.rawQ p.A p.T) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denB,ON,physicalY,graphC,had,MarkedGraph.had,MarkedGraph.rawQ,
      ActualGraph.q,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
      Fin.sum_univ_two,PhysicalSource.L,G,G0,k] <;>
    field_simp [u.A,u.T,u.A1,u.w,u.wz,u.z,u.z1,u.G,hp,hm,ht] <;> ring

theorem gaugeB_binding (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).B=(denB b.physical)⁻¹ • BN b.physical := by
  let Y := graphY b.A b.T b.z b.y b.c
  have he := BN_binding b.physical u.physical u.plus
  rw [← physicalY_binding b u] at he
  change cache (MarkedGraph.rawQ b.A b.T*inv (cache Y))=_
  rw [cache_eq,cache_eq,← he,mul_assoc,inv_right _ u.evenGraph,mul_one]

theorem gaugeBo_binding (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).Bo=(denB b.physical*(b.z+1)^2)⁻¹ • ON b.physical := by
  let Y := graphY b.A b.T b.z b.y b.c
  have he := ON_binding b.physical u.physical u.plus u.minus u.Tp
  rw [← physicalY_binding b u] at he
  change cache (had b.physical (MarkedGraph.rawQ b.A b.T) *
    inv (had b.physical (cache Y)))=_
  rw [cache_eq,cache_eq,← he,mul_assoc,inv_right _ u.oddGraph,mul_one]

theorem gauge_h (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).h=hn b.physical/denB b.physical := by
  change tr (gauge b).B=_
  rw [gaugeB_binding b u]
  simp [tr,hn,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem gauge_d (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).d=dn b.physical/(denB b.physical)^2 := by
  change det (gauge b).B=_
  rw [gaugeB_binding b u]
  simp [det,dn,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_pow]
  ring

theorem gauge_reflDen (b : GraphBase K) (u : GraphOpen b) :
    4*(gauge b).d*(b.z+1)^2-(gauge b).h*(gauge b).h*b.z*(b.z+2)=
      F b.physical/(denB b.physical)^2 := by
  rw [gauge_h b u,gauge_d b u]
  have hd := denB_ne b.physical u.physical u.plus
  unfold F
  field_simp [hd] <;> ring

theorem gauge_av (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).av= -2*dn b.physical*(b.z+1)*(b.z+2)/F b.physical := by
  change -2*(gauge b).d*(b.z+1)*(b.z+2)/
    (4*(gauge b).d*(b.z+1)^2-(gauge b).h*(gauge b).h*b.z*(b.z+2))=_
  rw [gauge_reflDen b u,gauge_d b u]
  field_simp [denB_ne b.physical u.physical u.plus,u.refl] <;> ring

theorem gauge_bv (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).bv=hn b.physical*b.z*(b.z+2)*denB b.physical/F b.physical := by
  change (gauge b).h*b.z*(b.z+2)/
    (4*(gauge b).d*(b.z+1)^2-(gauge b).h*(gauge b).h*b.z*(b.z+2))=_
  rw [gauge_reflDen b u,gauge_h b u]
  field_simp [denB_ne b.physical u.physical u.plus,u.refl] <;> ring

theorem gauge_lv (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).lv=lvN b.physical/(F b.physical*(b.z+1)) := by
  change 1+2*(gauge b).av+b.z*(gauge b).h*(gauge b).bv/(b.z+1)=_
  rw [gauge_av b u,gauge_h b u,gauge_bv b u]
  have hz : b.z+1≠0 := u.physical.z1
  unfold lvN
  field_simp [denB_ne b.physical u.physical u.plus,u.refl,hz] <;> ring

theorem gaugeV_binding (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).V=(F b.physical)⁻¹ • VN b.physical := by
  change cache ((1+(gauge b).av) • (1 : M2)+(gauge b).bv • (gauge b).B)=_
  rw [cache_eq,gauge_av b u,gauge_bv b u,gaugeB_binding b u]
  ext i j
  simp [VN,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [denB_ne b.physical u.physical u.plus,u.refl] <;> ring

theorem gaugeVo_binding (b : GraphBase K) (u : GraphOpen b) :
    (gauge b).Vo=(lvN b.physical)⁻¹ • adj (NN b.physical) := by
  change cache ((gauge b).lv⁻¹ • adj (cache ((1+(gauge b).av+
    (gauge b).h*(gauge b).bv) • (1 : M2)-
    ((b.z+1)*(gauge b).bv) • (gauge b).Bo)))=_
  rw [cache_eq,cache_eq,gauge_lv b u,gauge_av b u,gauge_h b u,
    gauge_bv b u,gaugeBo_binding b u]
  have hz : b.z+1≠0 := u.physical.z1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NN,adj,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;>
    field_simp [denB_ne b.physical u.physical u.plus,u.refl,u.oddScalar,hz] <;> ring

def Epair (p : Base K) (e : Fin 2) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => E p (Fin.ofNat 4 (2*e.val+i.val)) j
def EprimePair (p : Base K) (e : Fin 2) : Matrix (Fin 2) (Fin 4) K :=
  fun i j => Eprime p (Fin.ofNat 4 (2*e.val+i.val)) j

/-- All eight even reflection entries, cleared in the original
physical coordinate polynomials. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem even_reflection (p : Base K) (u : UnitOpen p) :
    VN p*(Epair p 0-EprimePair p 0)=F p • Epair p 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VN,F,hn,dn,BN,tr,det,Epair,EprimePair,E,Eprime,Eraw,pair,
      reflectScale,columnSign,Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat,
      PhysicalSource.L,G,G0,k,f,W] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;> ring

/-- All eight odd reflection entries, including the corrected Eraw(3,3).
The integer coefficient identity does not invoke any modular rank. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem odd_reflection (p : Base K) (u : UnitOpen p) :
    adj (NN p)*(Epair p 1-EprimePair p 1)=lvN p • Epair p 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NN,lvN,F,hn,dn,BN,ON,tr,det,adj,Epair,EprimePair,E,Eprime,Eraw,pair,
      reflectScale,columnSign,Matrix.mul_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul,Fin.ofNat,PhysicalSource.L,G,G0,k,f,W] <;>
    field_simp [u.A,u.T,u.A1,u.k,u.w,u.wz,u.z,u.z1,u.z2,u.G] <;> ring

theorem actual_reflection (b : GraphBase K) (u : GraphOpen b) (e : Fin 2) :
    (if e=0 then (gauge b).V else (gauge b).Vo) *
      (Epair b.physical e-EprimePair b.physical e)=Epair b.physical e := by
  fin_cases e
  · simp only [Fin.isValue,if_pos rfl]
    rw [gaugeV_binding b u,Matrix.smul_mul,even_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.refl,one_smul]
  · simp only [show (1 : Fin 2)≠0 by decide,if_false]
    rw [gaugeVo_binding b u,Matrix.smul_mul,odd_reflection _ u.physical,
      smul_smul,inv_mul_cancel₀ u.oddScalar,one_smul]

end Brent.Paper2.Nonlinear.Receiving.GraphReflection
