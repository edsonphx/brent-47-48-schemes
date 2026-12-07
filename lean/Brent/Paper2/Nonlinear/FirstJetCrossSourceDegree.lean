import Brent.Paper2.Nonlinear.FirstJetCrossQuotient
import Brent.Paper2.Nonlinear.DonorDivisionSourceDegree

/-! Separate quartic degree bounds for the original first-jet cross
quotient. Only the two source coordinates vary; the four physical graph
coordinates and the original trace-slot coefficients are preserved. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossSourceDegree
open scoped BigOperators
open PhysicalSource SourceAlternating GraphReflection DonorDivisionPolynomial
open DonorResolventSourceDegree FirstJetSlots FirstJetCoefficient
open FirstJetCrossPolynomial FirstJetCrossQuotient
open QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def vary (p : Base K) (d : Fin 2) (x : K) : Base K :=
  if d=0 then sourceAt p x p.r else sourceAt p p.s x

private theorem vary_A (p : Base K) (d : Fin 2) (x : K) :
    (vary p d x).A=p.A := by fin_cases d <;> rfl
private theorem vary_z (p : Base K) (d : Fin 2) (x : K) :
    (vary p d x).z=p.z := by fin_cases d <;> rfl
private theorem vary_w (p : Base K) (d : Fin 2) (x : K) :
    (vary p d x).w=p.w := by fin_cases d <;> rfl
private theorem flip_vary (p : Base K) (d : Fin 2) (x : K) :
    flip (vary p d x)=vary (flip p) d (-x) := by
  fin_cases d <;> rfl

private theorem vary_ratioD (p : Base K) (d : Fin 2) (x : K) :
    ratioD (vary p d x)=ratioD p := by fin_cases d <;> rfl
private theorem vary_ratioN (p : Base K) (d : Fin 2) (x : K) :
    ratioN (vary p d x)=ratioN p := by fin_cases d <;> rfl
private theorem vary_scalarW (p : Base K) (d : Fin 2) (x : K) :
    scalarW (vary p d x)=scalarW p := by fin_cases d <;> rfl
private theorem vary_scalarT (p : Base K) (d : Fin 2) (x : K) :
    scalarT (vary p d x)=scalarT p := by fin_cases d <;> rfl
private theorem vary_lvN (p : Base K) (d : Fin 2) (x : K) :
    lvN (vary p d x)=lvN p := by fin_cases d <;> rfl
private theorem vary_F (p : Base K) (d : Fin 2) (x : K) :
    F (vary p d x)=F p := by fin_cases d <;> rfl
private theorem vary_cgDen (p : Base K) (d : Fin 2) (x : K) :
    cgDen (vary p d x)=cgDen p := by fin_cases d <;> rfl
private theorem vary_VN (p : Base K) (d : Fin 2) (x : K) :
    VN (vary p d x)=VN p := by fin_cases d <;> rfl
private theorem vary_NN (p : Base K) (d : Fin 2) (x : K) :
    NN (vary p d x)=NN p := by fin_cases d <;> rfl
private theorem vary_Jgraph (p : Base K) (d : Fin 2) (x : K) :
    Jgraph (vary p d x)=Jgraph p := by fin_cases d <;> rfl
private theorem vary_graphEntry (p : Base K) (d : Fin 2) (x : K) (h : Fin 4) :
    graphEntry (vary p d x) h=graphEntry p h := by fin_cases d <;> rfl
private theorem vary_dslot (p : Base K) (d : Fin 2) (x : K) (j : Fin 4) :
    dslot (vary p d x) j=dslot p j := by fin_cases d <;> rfl
private theorem vary_ellNum (p : Base K) (d : Fin 2) (x : K) (j : Fin 4) :
    ellNum (vary p d x) j=ellNum p j := by fin_cases d <;> rfl

private theorem quadratic_sub {V : Type*} [AddCommGroup V] [Module K V]
    {f g : K → V} (hf : Quadratic f) (hg : Quadratic g) :
    Quadratic (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    quadratic_add hf (quadratic_smul (-1 : K) hg)

private theorem quartic_sub {V : Type*} [AddCommGroup V] [Module K V]
    {f g : K → V} (hf : Quartic f) (hg : Quartic g) :
    Quartic (fun x => f x-g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    quartic_add hf (quartic_smul (-1 : K) hg)

private theorem quadratic_neg_argument {V : Type*} [AddCommGroup V] [Module K V]
    {f : K → V} (hf : Quadratic f) : Quadratic (fun x => f (-x)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨![c 0,-c 1,c 2],?_⟩
  intro x
  rw [hc (-x)]
  simp [QuarticMatrixSampling.quadratic,smul_add,smul_neg,neg_smul] <;> module

private theorem quartic_neg_argument {V : Type*} [AddCommGroup V] [Module K V]
    {f : K → V} (hf : Quartic f) : Quartic (fun x => f (-x)) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨![c 0,-c 1,c 2,-c 3,c 4],?_⟩
  intro x
  rw [hc (-x)]
  simp [quartic,smul_add,smul_neg,neg_smul] <;> module

private theorem quartic_entry {m n : Type*} {f : K → Matrix m n K}
    (hf : Quartic f) (i : m) (j : n) :
    Quartic (fun x => f x i j) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => c k i j,?_⟩
  intro x
  rw [hc x]
  simp only [quartic,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

private theorem quadratic_mul_left (M : M2 (K:=K)) {f : K → M2 (K:=K)}
    (hf : Quadratic f) : Quadratic (fun x => M*f x) := by
  rcases hf with ⟨c,hc⟩
  refine ⟨fun k => M*c k,?_⟩
  intro x
  rw [hc x]
  simp only [QuarticMatrixSampling.quadratic,Matrix.mul_add,Matrix.mul_smul]

theorem pencil_quadratic (p : Base K) (d : Fin 2) (h : Fin 4) :
    Quadratic (fun x => DonorPolynomial.P (vary p d x) h) := by
  fin_cases d
  · exact DonorDivisionSourceDegree.pencil_first p h
  · exact DonorDivisionSourceDegree.pencil_second p h

theorem resolvent_quadratic (p : Base K) (d e : Fin 2) :
    Quadratic (fun x => DonorResolventSourcePolynomial.quotient (vary p d x) e) := by
  fin_cases d
  · exact DonorDivisionSourceDegree.quotient_first_quadratic p e
  · exact DonorDivisionSourceDegree.quotient_second_quadratic p e

theorem eta_quadratic (p : Base K) (d : Fin 2) :
    Quadratic (fun x => etaNumer (vary p d x)) := by
  fin_cases d
  · exact DonorDivisionSourceDegree.eta_first p
  · exact DonorDivisionSourceDegree.eta_second p

theorem slot_combination_quadratic (p : Base K) (d : Fin 2) (c : Fin 4 → K) :
    Quadratic (fun x => ∑ j : Fin 4,slot (vary p d x) j*c j) := by
  fin_cases d
  · refine ⟨![p.r*c 0,c 1+p.r^2*c 2,p.r*c 3],?_⟩
    intro x
    simp [vary,sourceAt,slot,QuarticMatrixSampling.quadratic,Fin.sum_univ_four]
    ring
  · refine ⟨![p.s*c 1,c 0+p.s^2*c 3,p.s*c 2],?_⟩
    intro x
    simp [vary,sourceAt,slot,QuarticMatrixSampling.quadratic,Fin.sum_univ_four]
    ring

theorem etaDen_quadratic (p : Base K) (d : Fin 2) :
    Quadratic (fun x => EtaDivisionData.etaDen (vary p d x)) := by
  simpa only [D_slots,vary_dslot] using slot_combination_quadratic p d (dslot p)

theorem trace_quadratic (p : Base K) (d : Fin 2) :
    Quadratic (fun x => Ltotal (vary p d x)) := by
  simpa only [Ltotal,vary_ellNum] using slot_combination_quadratic p d (ellNum p)

theorem reducedW_quartic (p : Base K) (d : Fin 2) (h : Fin 4) :
    Quartic (fun x => reducedW (vary p d x) h) := by
  have hq := quadratic_sub
    (quadratic_smul (ratioD p*(p.w+p.z)) (resolvent_quadratic p d 1))
    (quadratic_smul (ratioN p*p.A*p.w) (resolvent_quadratic p d 0))
  simpa only [reducedW,vary_ratioD,vary_ratioN,vary_A,vary_w,vary_z] using
    quartic_of_mul hq (pencil_quadratic p d h)

theorem reducedWEntry_quartic (p : Base K) (d : Fin 2)
    (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    Quartic (fun x => reducedWEntry (vary p d x) h g i j) := by
  fin_cases g
  · exact quartic_entry (reducedW_quartic p d h) i j
  · change Quartic (fun x => reducedW (flip (vary p d x)) h i j)
    simpa only [flip_vary] using
      quartic_entry (quartic_neg_argument (reducedW_quartic (flip p) d h)) i j

theorem mRed_quadratic (p : Base K) (d : Fin 2)
    (h : Fin 4) (g : Fin 2) (i j : Fin 4) :
    Quadratic (fun x => mRed (vary p d x) h g i j) := by
  fin_cases g
  · simpa only [mRed,baseOf,signOf,if_pos rfl,one_mul] using
      quadratic_entry (pencil_quadratic p d h) i j
  · have hp := quadratic_smul (-1 : K)
      (quadratic_entry (quadratic_neg_argument (pencil_quadratic (flip p) d h)) i j)
    simpa [mRed,baseOf,signOf,flip_vary] using hp

theorem etaPart_quadratic (p : Base K) (d : Fin 2) (h k : Fin 2) :
    Quadratic (fun x => etaPart (vary p d x) h k) := by
  simpa only [etaPart,vary_NN,vary_Jgraph] using
    quadratic_entry (quadratic_mul_left (adj (NN p)*Jgraph p) (eta_quadratic p d)) h k

theorem even_quartic (p : Base K) (d h g : Fin 2) (i j : Fin 4) :
    Quartic (fun x => evenQuotient (vary p d x) h g i j) := by
  let cw := 12*p.A^2*(p.z+1)^2*lvN p*scalarT p*cgDen p
  let ce := 12*p.A*(p.z+1)^2*lvN p*scalarW p*scalarT p
  let cl := p.A*(p.z+1)^2*lvN p
  have ht (k : Fin 2) : Quartic (fun x =>
      VN p h k*(cw*reducedWEntry (vary p d x) (evenIndex k) g i j+
        (((if k=1 then ce else 0)*EtaDivisionData.etaDen (vary p d x)-
          cl*Ltotal (vary p d x))*mRed (vary p d x) (evenIndex k) g i j))) :=
    quartic_smul (VN p h k)
      (quartic_add (quartic_smul cw (reducedWEntry_quartic p d (evenIndex k) g i j))
        (quartic_of_smul
          (quadratic_sub
            (quadratic_smul (if k=1 then ce else 0) (etaDen_quadratic p d))
            (quadratic_smul cl (trace_quadratic p d)))
          (mRed_quadratic p d (evenIndex k) g i j)))
  simpa [evenQuotient,Fin.sum_univ_two,vary_A,vary_z,vary_VN,vary_lvN,
    vary_scalarW,vary_scalarT,vary_cgDen,cw,ce,cl] using quartic_add (ht 0) (ht 1)

theorem odd_quartic (p : Base K) (d h g : Fin 2) (i j : Fin 4) :
    Quartic (fun x => oddQuotient (vary p d x) h g i j) := by
  let cw := 12*p.A^2*(p.z+1)^2*F p*scalarT p*cgDen p
  let cl := p.A*(p.z+1)*lvN p
  let ce := 12*F p*scalarW p*scalarT p
  have ht (k : Fin 2) : Quartic (fun x =>
      adj (NN p) h k*
        (cw*reducedWEntry (vary p d x) (oddIndex k) g i j+
          cl*Ltotal (vary p d x)*mRed (vary p d x) (oddIndex k) g i j)-
      ce*etaPart (vary p d x) h k*mRed (vary p d x) (oddIndex k) g i j) :=
    quartic_sub
      (quartic_smul (adj (NN p) h k)
        (quartic_add (quartic_smul cw (reducedWEntry_quartic p d (oddIndex k) g i j))
          (quartic_of_smul (quadratic_smul cl (trace_quadratic p d))
            (mRed_quadratic p d (oddIndex k) g i j))))
      (quartic_of_smul (quadratic_smul ce (etaPart_quadratic p d h k))
        (mRed_quadratic p d (oddIndex k) g i j))
  simpa only [oddQuotient,Fin.sum_univ_two,vary_A,vary_z,vary_F,vary_NN,
    vary_lvN,vary_scalarW,vary_scalarT,vary_cgDen,cw,ce,cl] using
      quartic_add (ht 0) (ht 1)

theorem cross_quartic (p : Base K) (d h g : Fin 2) (i j : Fin 4) :
    Quartic (fun x => crossQuotient (vary p d x) h g i j) := by
  have hO := odd_quartic p d h g i j
  have hE0 := even_quartic p d 0 g i j
  have hE1 := even_quartic p d 1 g i j
  have hF0 := even_quartic p d 0 (1-g) i j
  have hF1 := even_quartic p d 1 (1-g) i j
  simpa only [crossQuotient,vary_graphEntry] using
    quartic_sub
      (quartic_add
        (quartic_smul (graphEntry p 0 i*graphEntry p 1 j-
          graphEntry p 0 j*graphEntry p 1 i) hO)
        (quartic_smul (graphEntry p (FirstJetCoefficient.oddIndex h) j)
          (quartic_sub (quartic_smul (graphEntry p 1 i) hE0)
            (quartic_smul (graphEntry p 0 i) hE1))))
      (quartic_smul (graphEntry p (FirstJetCoefficient.oddIndex h) i)
        (quartic_sub (quartic_smul (graphEntry p 1 j) hF0)
          (quartic_smul (graphEntry p 0 j) hF1)))

theorem quotient_zero_of_grid (p : Base K) (h g : Fin 2) (i j : Fin 4)
    (hq : ∀ a b : Fin 5,
      crossQuotient (sourceAt p (nodes a) (nodes b)) h g i j=0) :
    crossQuotient p h g i j=0 := by
  have hs (r : K) :
      Quartic (fun s => crossQuotient (sourceAt p s r) h g i j) :=
    cross_quartic (sourceAt p p.s r) 0 h g i j
  have hr (s : K) :
      Quartic (fun r => crossQuotient (sourceAt p s r) h g i j) :=
    cross_quartic (sourceAt p s p.r) 1 h g i j
  have hz := zero_of_separate_quartic
    (fun s r => crossQuotient (sourceAt p s r) h g i j) hs hr hq p.s p.r
  simpa only [sourceAt_self] using hz

theorem cross_zero_of_grid (p : Base K) (h g : Fin 2) (i j : Fin 4)
    (hq : ∀ a b : Fin 5,
      crossQuotient (sourceAt p (nodes a) (nodes b)) h g i j=0) :
    crossPolynomial p h g i j=0 :=
  cross_zero_of_quotient p h g i j (quotient_zero_of_grid p h g i j hq)

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossSourceDegree
