import Brent.Paper2.Nonlinear.PhysicalReferenceMap
import Brent.Paper2.MatrixScalarMap

/-! Naturality of the physical rational definitions under field
embeddings. In particular the checked inverse is natural even at a
singular matrix (its checked branch cannot succeed there). -/
namespace Brent.Paper2.Nonlinear.MarkedDescentNaturality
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
  dsimp only [Residual.InverseReplay.certified]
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
    rw [inv_singular A h,inv_singular _ h',Matrix.map_zero f (map_zero f)]
  · simpa only [inv,cache_eq] using Residual.InverseReplay.map_certified f A h

@[simp] theorem matrix2_map (a b c d : F) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) F).map f=
      !![f a,f b;f c,f d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem matrix4_map
    (a00 a01 a02 a03 a10 a11 a12 a13
      a20 a21 a22 a23 a30 a31 a32 a33 : F) :
    (!![a00,a01,a02,a03; a10,a11,a12,a13;
        a20,a21,a22,a23; a30,a31,a32,a33] :
      Matrix (Fin 4) (Fin 4) F).map f =
      !![f a00,f a01,f a02,f a03; f a10,f a11,f a12,f a13;
         f a20,f a21,f a22,f a23; f a30,f a31,f a32,f a33] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def mapGraph (b : GraphBase F) : GraphBase G :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.y⟩

def mapPhysical (b : PhysicalSource.Base F) : PhysicalSource.Base G :=
  ⟨f b.A,f b.T,f b.s,f b.r,f b.z,f b.w⟩

@[simp] theorem physical_map (b : GraphBase F) :
    mapPhysical f b.physical=(mapGraph f b).physical := by
  simp [mapPhysical,mapGraph,GraphBase.physical,OriginalTotal.physicalBase,map_ofNat]

@[simp] theorem cg_map (b : PhysicalSource.Base F) :
    f (PhysicalSource.cg b)=PhysicalSource.cg (mapPhysical f b) := by
  simp [PhysicalSource.cg,mapPhysical,map_ofNat]

@[simp] theorem cgraph_map (b : GraphBase F) :
    f b.c=(mapGraph f b).c := by
  simp [mapGraph,GraphBase.c,ActualGraph.cgraph,ActualGraph.g0,ActualGraph.g1,
    ActualGraph.q,ActualGraph.κbase,ActualGraph.pencil,map_ofNat]

open PhysicalSource in
@[simp] theorem flip_map (b : Base F) :
    mapPhysical f (flip b)=flip (mapPhysical f b) := by
  simp [mapPhysical,PhysicalSource.flip]

open PhysicalSource in
@[simp] theorem flipT_map (b : Base F) :
    mapPhysical f (flipT b)=flipT (mapPhysical f b) := by simp [mapPhysical,flipT]

open PhysicalSource in
set_option maxHeartbeats 1000000 in
@[simp] theorem H0_map (b : Base F) :
    (H0 b).map f=H0 (mapPhysical f b) := by
  dsimp only [H0, mapPhysical]
  rw [matrix4_map]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_div₀,
    map_ofNat, map_zero, map_one]

open PhysicalSource in
set_option maxHeartbeats 1000000 in
@[simp] theorem H1_map (b : Base F) :
    (H1 b).map f=H1 (mapPhysical f b) := by
  dsimp only [H1, mapPhysical]
  rw [matrix4_map]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_div₀,
    map_ofNat, map_zero, map_one]

open PhysicalSource in
@[simp] theorem Hpoly_map (b : Base F) (h : Fin 4) :
    (Hpoly b h).map f=Hpoly (mapPhysical f b) h := by
  have h0 (a : Base F) (i j : Fin 4) :
      f (H0 a i j) = H0 (mapPhysical f a) i j :=
    congrFun (congrFun (H0_map f a) i) j
  have h1 (a : Base F) (i j : Fin 4) :
      f (H1 a i j) = H1 (mapPhysical f a) i j :=
    congrFun (congrFun (H1_map f a) i) j
  have hs (i j : Fin 4) : f (oddSign (K:=F) i j) = oddSign (K:=G) i j := by
    by_cases hi : i.val < 3 <;> by_cases hj : j = 3 <;>
      simp only [oddSign,hi,hj,ite_true,ite_false,map_mul,map_neg,map_one]
  have hc (j : Fin 4) : f (columnSign (K:=F) j) = columnSign (K:=G) j := by
    by_cases hj : j.val < 2 <;>
      simp only [columnSign,hj,ite_true,ite_false,map_neg,map_one]
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h21 : (2 : Fin 4) ≠ 1 := by decide
  ext i j
  by_cases hz : h = 0 <;> by_cases ho : h = 1 <;> by_cases ht : h = 2 <;>
    simp only [Matrix.map_apply,Hpoly,hz,ho,ht,h10,h20,h21,ite_true,ite_false,
      map_mul,hs,hc,h0,h1,flipT_map]

open PhysicalSource in
@[simp] theorem H_map (b : Base F) (h : Fin 4) :
    (H b h).map f=H (mapPhysical f b) h := by
  ext i j
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) G => A i j) (Hpoly_map f b h)
  simp only [entry_map] at he
  simp [H,he,sourceDen,k,mapPhysical]

open PhysicalSource in
set_option maxHeartbeats 1000000 in
@[simp] theorem Eraw_map (b : Base F) :
    (Eraw b).map f=Eraw (mapPhysical f b) := by
  have hG : f (PhysicalSource.G b) = PhysicalSource.G (mapPhysical f b) := by
    simp [PhysicalSource.G,G0,k,mapPhysical,map_ofNat]
  have hf : f (PhysicalSource.f b) = PhysicalSource.f (mapPhysical f b) := by
    simp [PhysicalSource.f,mapPhysical,map_ofNat]
  have hW : f (W b) = W (mapPhysical f b) := by
    simp [W,mapPhysical,map_ofNat]
  have hL : f (PhysicalSource.L b) = PhysicalSource.L (mapPhysical f b) := by
    simp [PhysicalSource.L,mapPhysical,map_ofNat]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Eraw,mapPhysical,hG,hf,hW,hL,map_ofNat]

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
  have he (i j : Fin 4) : f (Eraw b i j) = Eraw (mapPhysical f b) i j :=
    congrFun (congrFun (Eraw_map f b) i) j
  fin_cases j <;> by_cases hh : h.val%2=0 <;> by_cases hk : h.val<2 <;>
    simp [Eprime,reflectScale,mapPhysical,k,he,hh,hk,map_ofNat]

open PhysicalSource in
@[simp] theorem donor_map (b : Base F) (h : Fin 4) :
    (donor b h).map f=donor (mapPhysical f b) h := by
  ext i j
  have he (i j : Fin 4) : f (H b h i j) = H (mapPhysical f b) h i j :=
    congrFun (congrFun (H_map f b h) i) j
  by_cases hij : i=j <;> simp [donor,diag,Matrix.sub_apply,he,hij]

open PhysicalSource in
@[simp] theorem receiver_map (b : Base F) (h : Fin 4) :
    (receiver b h).map f=receiver (mapPhysical f b) h := by
  ext i j
  have he (i j : Fin 4) :
      f (H b (pair h) i j) = H (mapPhysical f b) (pair h) i j :=
    congrFun (congrFun (H_map f b (pair h)) i) j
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
  simp [MarkedGraph.rawP,map_ofNat]
@[simp] theorem rawQ_map (A T : F) :
    (MarkedGraph.rawQ A T).map f=MarkedGraph.rawQ (f A) (f T) := by
  simp [MarkedGraph.rawQ,ActualGraph.q,map_ofNat]
@[simp] theorem had_map (A T : F) :
    (MarkedGraph.had A T).map f=MarkedGraph.had (f A) (f T) := by
  simp [MarkedGraph.had]

@[simp] theorem hadamard_map {I J : Type*} (A B : Matrix I J F) :
    Matrix.map (fun i j => A i j*B i j : Matrix I J F) f=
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
  have hHad (A B : M2 (K:=F)) :
      (Matrix.of (fun i j => A i j * B i j)).map f =
        Matrix.of (fun i j => (A.map f) i j * (B.map f) i j) := by
    ext i j
    exact map_mul f _ _
  have hQ (A T : F) (i j : Fin 2) :
      f (MarkedGraph.rawQ A T i j) =
        MarkedGraph.rawQ (f A) (f T) i j :=
    congrFun (congrFun (rawQ_map f A T) i) j
  have hH (A T : F) (i j : Fin 2) :
      f (MarkedGraph.had A T i j) =
        MarkedGraph.had (f A) (f T) i j :=
    congrFun (congrFun (had_map f A T) i) j
  have hC (A : M2 (K:=F)) (i j : Fin 2) :
      f (cache A i j) = cache (A.map f) i j :=
    congrFun (congrFun (cache_map f A) i) j
  simp [mapGauge,Receiving.gauge,mapGraph,Matrix.map_mul,Matrix.map_add,Matrix.map_sub,
    Matrix.map_one,map_ofNat,hHad,hQ,hH,hC]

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
    simp [hj,coeff_map,MatrixScalarMap.map_neg,block_map,X_map,physical_map,mapGraph,h1,h2]

theorem ruling_map (b : GraphBase F) (g : Gauge F) (j : Fin 2) :
    f (ruling b g j)=ruling (mapGraph f b) (mapGauge f g) j := by
  let M : M2 (K:=F) :=
    !![g.tg 1 1,b.A*(-g.tg 1 0);-g.tg 1 0,
      g.tg 1 1-PhysicalSource.cg b.physical*(-g.tg 1 0)]
  let N : M2 (K:=G) :=
    !![(mapGauge f g).tg 1 1,(mapGraph f b).A*(-(mapGauge f g).tg 1 0);
      -(mapGauge f g).tg 1 0,
      (mapGauge f g).tg 1 1-
        PhysicalSource.cg (mapGraph f b).physical*(-(mapGauge f g).tg 1 0)]
  have hM : M.map f = N := by
    simp [M,N,mapGauge,mapGraph]
  have hv : (fun k => f (quarticRemainder b k)) =
      quarticRemainder (mapGraph f b) := funext (quartic_map f b)
  change f ((inv M).mulVec (quarticRemainder b) j) =
    (inv N).mulVec (quarticRemainder (mapGraph f b)) j
  calc
    _ = ((inv M).map f).mulVec (fun k => f (quarticRemainder b k)) j := by
      simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply]
    _ = _ := by rw [inv_map,hM,hv]

theorem actual_ruling_map (b : GraphBase F) (j : Fin 2) :
    f (ruling b (gauge b) j)=ruling (mapGraph f b) (gauge (mapGraph f b)) j := by
  rw [ruling_map,gauge_map]

theorem ratio_map (b : GraphBase F) :
    f (PhysicalReference.rulingRatio b)=PhysicalReference.rulingRatio (mapGraph f b) := by
  simp [PhysicalReference.rulingRatio,actual_ruling_map]

end
end Brent.Paper2.Nonlinear.MarkedDescentNaturality
