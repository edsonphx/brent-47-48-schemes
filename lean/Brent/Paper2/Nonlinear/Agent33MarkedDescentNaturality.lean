import Brent.Paper2.Nonlinear.Agent33MarkedDescentIndependence
import Brent.Paper2.Nonlinear.ActualCrossReduction

/-! Naturality of the physical rational definitions under field
embeddings. In particular the checked inverse is natural even at a
singular matrix (its checked branch cannot succeed there). -/
namespace Brent.Paper2.Nonlinear.Agent33MarkedDescentNaturality
open Receiving
open scoped BigOperators
noncomputable section
variable {F G : Type*} [Field F] [Field G] [DecidableEq F] [DecidableEq G]
variable (f : F →+* G)

@[simp] theorem entry_map {I J : Type*} (A : Matrix I J F) (i : I) (j : J) :
    (A.map f) i j=f (A i j) := rfl

@[simp] theorem smul_map {I J : Type*} (c : F) (A : Matrix I J F) :
    (c • A).map f=f c • A.map f := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul]

@[simp] theorem transpose_map {I J : Type*} (A : Matrix I J F) :
    A.transpose.map f=(A.map f).transpose := rfl

@[simp] theorem cache_map {n m : Nat} (A : Matrix (Fin n) (Fin m) F) :
    (cache A).map f=cache (A.map f) := by rw [cache_eq,cache_eq]

theorem inv_singular {n : Nat} (A : Matrix (Fin n) (Fin n) F)
    (h : A.det=0) : inv A=0 := by
  rw [inv,cache_eq]
  unfold Residual.InverseReplay.certified
  split
  · rename_i hb
    have he : Residual.InverseReplay.cachedInverse A*A=1 := Matrix.ext hb
    have hd := congrArg Matrix.det he
    rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
    exact (zero_ne_one hd).elim
  · simp [Residual.InverseReplay.adjInverse,h]

@[simp] theorem inv_map {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    (inv A).map f=inv (A.map f) := by
  by_cases h : A.det=0
  · have h' : (A.map f).det=0 := by
      -- map_det at the pinned mathlib revision returns f.mapMatrix A.
      -- Use definitional equality, not a reverse rewrite of mapMatrix_apply.
      change (f.mapMatrix A).det=0
      rw [← RingHom.map_det,h,map_zero]
    rw [inv_singular A h,inv_singular _ h',Matrix.map_zero]
  · symm
    apply inv_of_left
    rw [← Matrix.map_mul,inv_left A h,Matrix.map_one]

@[simp] theorem matrix2_map (a b c d : F) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) F).map f=
      !![f a,f b;f c,f d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def mapGraph (b : GraphBase F) : GraphBase G :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.y⟩

def mapPhysical (b : PhysicalSource.Base F) : PhysicalSource.Base G :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.w⟩

@[simp] theorem physical_map (b : GraphBase F) :
    mapPhysical f b.physical=(mapGraph f b).physical := by
  simp [mapPhysical,mapGraph,GraphBase.physical,OriginalTotal.physicalBase]

@[simp] theorem cg_map (b : PhysicalSource.Base F) :
    f (PhysicalSource.cg b)=PhysicalSource.cg (mapPhysical f b) := by
  simp [PhysicalSource.cg,mapPhysical]

@[simp] theorem cgraph_map (b : GraphBase F) :
    f b.c=(mapGraph f b).c := by
  simp [mapGraph,GraphBase.c,ActualGraph.cgraph,ActualGraph.g0,ActualGraph.g1,
    ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil]

open PhysicalSource in
@[simp] theorem flip_map (b : Base F) :
    mapPhysical f (flip b)=flip (mapPhysical f b) := by simp [mapPhysical,flip]

open PhysicalSource in
@[simp] theorem flipT_map (b : Base F) :
    mapPhysical f (flipT b)=flipT (mapPhysical f b) := by simp [mapPhysical,flipT]

open PhysicalSource in
@[simp] theorem H0_map (b : Base F) :
    (H0 b).map f=H0 (mapPhysical f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H0,mapPhysical]

open PhysicalSource in
@[simp] theorem H1_map (b : Base F) :
    (H1 b).map f=H1 (mapPhysical f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H1,mapPhysical]

open PhysicalSource in
@[simp] theorem Hpoly_map (b : Base F) (h : Fin 4) :
    (Hpoly b h).map f=Hpoly (mapPhysical f b) h := by
  fin_cases h <;> simp [Hpoly]
  all_goals
    ext i j
    simp [oddSign,columnSign] <;>
      split <;> simp_all

open PhysicalSource in
@[simp] theorem H_map (b : Base F) (h : Fin 4) :
    (H b h).map f=H (mapPhysical f b) h := by
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A i j) (Hpoly_map f b h)
  simp only [entry_map] at he
  simp [H,he,sourceDen,k,mapPhysical]

open PhysicalSource in
@[simp] theorem Eraw_map (b : Base F) :
    (Eraw b).map f=Eraw (mapPhysical f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Eraw,mapPhysical,k,G,G0,PhysicalSource.f,W,PhysicalSource.L]

open PhysicalSource in
@[simp] theorem E_map (b : Base F) (h j : Fin 4) :
    f (E b h j)=E (mapPhysical f b) h j := by
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A h j) (Eraw_map f b)
  simp only [entry_map] at he
  by_cases hh : h.val<2 <;> by_cases hj : j.val<2 <;>
    simp [E,he,columnSign,hh,hj]

open PhysicalSource in
@[simp] theorem Eprime_map (b : Base F) (h j : Fin 4) :
    f (Eprime b h j)=Eprime (mapPhysical f b) h j := by
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A (pair h) (pair j))
    (Eraw_map f b)
  simp only [entry_map] at he
  fin_cases j <;> by_cases hh : h.val%2=0 <;> by_cases hk : h.val<2 <;>
    simp [Eprime,reflectScale,mapPhysical,k,he,hh,hk]

open PhysicalSource in
@[simp] theorem donor_map (b : Base F) (h : Fin 4) :
    (donor b h).map f=donor (mapPhysical f b) h := by
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A i j) (H_map f b h)
  simp only [entry_map] at he
  by_cases hij : i=j <;> simp [donor,diag,Matrix.sub_apply,he,hij]

open PhysicalSource in
@[simp] theorem receiver_map (b : Base F) (h : Fin 4) :
    (receiver b h).map f=receiver (mapPhysical f b) h := by
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A i j) (H_map f b (pair h))
  simp only [entry_map] at he
  by_cases hh : h.val%2=0 <;> by_cases hij : i=j <;>
    simp [receiver,diag,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,he,hij,hh,mapPhysical]

open PhysicalSource in
@[simp] theorem omega_map (b : Base F) :
    (omega b).map f=omega (mapPhysical f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [omega,mapPhysical]

open PhysicalSource in
theorem graded_map (b : Base F) (h : Fin 4)
    (B : Base F → Fin 4 → M4 (K:=F)) (C : Base G → Fin 4 → M4 (K:=G))
    (hBC : ∀ a k, (B a k).map f=C (mapPhysical f a) k) :
    (graded b h B).map f=graded (mapPhysical f b) h C := by
  ext i j
  by_cases hg : (i.val/4+j.val/4)%2=h.val/2
  · by_cases hi : i.val<4
    · simpa [graded,hg,hi] using congrArg
        (fun A : Matrix (Fin 4) (Fin 4) G => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
        (hBC b h)
    · simpa [graded,hg,hi] using congrArg
        (fun A : Matrix (Fin 4) (Fin 4) G => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
        (hBC (flip b) h)
  · simp [graded,hg]

open PhysicalSource in
@[simp] theorem R_map (b : Base F) (h : Fin 4) :
    (R b h).map f=R (mapPhysical f b) h :=
  graded_map f b h receiver receiver (receiver_map f)

open PhysicalSource in
@[simp] theorem D_map (b : Base F) (h : Fin 4) :
    (D b h).map f=D (mapPhysical f b) h :=
  graded_map f b h donor donor (donor_map f)

open PhysicalSource in
@[simp] theorem Om_map (b : Base F) :
    (Om b).map f=Om (mapPhysical f b) :=
  graded_map f b 0 (fun a _ => omega a) (fun a _ => omega a) (fun a _ => omega_map f a)

@[simp] theorem X_map (b : GraphBase F) :
    (X b).map f=X (mapGraph f b) := by
  simp [X,Matrix.map_mul]

@[simp] theorem Q_map (b : GraphBase F) :
    (Q b).map f=Q (mapGraph f b) := by
  simp [Q,Matrix.map_mul,Matrix.map_sub,Matrix.map_one,mapGraph]

@[simp] theorem rawP_map (A T c : F) :
    (MarkedGraph.rawP A T c).map f=MarkedGraph.rawP (f A) (f T) (f c) := by
  simp [MarkedGraph.rawP]
@[simp] theorem rawQ_map (A T : F) :
    (MarkedGraph.rawQ A T).map f=MarkedGraph.rawQ (f A) (f T) := by
  simp [MarkedGraph.rawQ,ActualGraph.q]
@[simp] theorem had_map (A T : F) :
    (MarkedGraph.had A T).map f=MarkedGraph.had (f A) (f T) := by
  simp [MarkedGraph.had]

@[simp] theorem hadamard_map {I J : Type*} (A B : Matrix I J F) :
    (fun i j => A i j*B i j : Matrix I J F).map f=
      (fun i j => (A.map f) i j*(B.map f) i j : Matrix I J G) := by
  ext i j
  exact map_mul f _ _

@[simp] theorem tr_map (A : M2 (K:=F)) : f (tr A)=tr (A.map f) := by
  simp [tr]
@[simp] theorem det_map (A : M2 (K:=F)) : f (det A)=det (A.map f) := by
  simp [det]
@[simp] theorem adj_map (A : M2 (K:=F)) : (adj A).map f=adj (A.map f) := by
  simp [adj]

def mapGauge (a : Gauge F) : Gauge G :=
  ⟨a.B.map f,a.Bo.map f,a.V.map f,a.Vo.map f,a.J.map f,a.tg.map f,
    f a.h,f a.d,f a.av,f a.bv,f a.lv⟩

set_option maxHeartbeats 0 in
theorem gauge_map (b : GraphBase F) :
    mapGauge f (gauge b)=gauge (mapGraph f b) := by
  simp [mapGauge,gauge,mapGraph,Matrix.map_mul,Matrix.map_add,Matrix.map_sub,
    Matrix.map_one]

@[simp] theorem powers_map (a c : F) (n : Nat) :
    (f (powers a c n).1,f (powers a c n).2)=powers (f a) (f c) n := by
  induction n with
  | zero => simp [powers]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only [Prod.fst,Prod.snd] at h1 h2
    simp [powers,h1,h2]

theorem coeff_map (A : Matrix (Fin 4) (Fin 4) F) (i : Fin 5) :
    f (SmallDet.coeff A i.val)=SmallDet.coeff (A.map f) i.val := by
  simp only [SmallDet.coeff_eq]
  rw [← Polynomial.coeff_map,Matrix.charpoly_map]

theorem block_map (A : Matrix (Fin 8) (Fin 8) F) (g : Fin 2) :
    (block A g).map f=block (A.map f) g := rfl

theorem quartic_map (b : GraphBase F) (j : Fin 2) :
    f (quarticRemainder b j)=quarticRemainder (mapGraph f b) j := by
  unfold quarticRemainder
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h1 := congrArg Prod.fst (powers_map f b.A (PhysicalSource.cg b.physical) i.val)
  have h2 := congrArg Prod.snd (powers_map f b.A (PhysicalSource.cg b.physical) i.val)
  simp only [Prod.fst,Prod.snd] at h1 h2
  by_cases hj : j=0 <;>
    simp [hj,coeff_map,Matrix.map_neg,block_map,X_map,physical_map,mapGraph,h1,h2]

theorem ruling_map (b : GraphBase F) (g : Gauge F) (j : Fin 2) :
    f (ruling b g j)=ruling (mapGraph f b) (mapGauge f g) j := by
  simp [ruling,mapGauge,mapGraph,Matrix.mulVec,dotProduct,map_sum,
    quartic_map,← entry_map f]

theorem actual_ruling_map (b : GraphBase F) (j : Fin 2) :
    f (ruling b (gauge b) j)=ruling (mapGraph f b) (gauge (mapGraph f b)) j := by
  rw [ruling_map,gauge_map]

theorem ratio_map (b : GraphBase F) :
    f (PhysicalReference.rulingRatio b)=PhysicalReference.rulingRatio (mapGraph f b) := by
  simp [PhysicalReference.rulingRatio,actual_ruling_map]

end
end Brent.Paper2.Nonlinear.Agent33MarkedDescentNaturality
