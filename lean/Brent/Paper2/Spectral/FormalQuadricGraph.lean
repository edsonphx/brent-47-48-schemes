import Brent.Paper2.Spectral.FormalSpectralRoots

/-! Formal target data and their two-parameter common quadric.
This file assembles the scalar-root lifts, operator identities and
actual nine-group moving graph theorem. Target data are allowed
to vary in additional formal parameters. The marked target and
quadric bindings are explicit obligations, not hidden axioms. -/
namespace Brent.Paper2.Spectral.FormalQuadricGraph
open scoped BigOperators
open MvPowerSeries GraphTransport JointProjectors
open QuadricOperatorFamily (M BM scalar scalarUnit scalarHom)
open FormalSpectralRoots (Roots)
open Residual.RationalAnchor (group eta delta kappa chi quadCoeff)
variable {σ K : Type} [Field K] [CharZero K] [Algebra Rat K] [Fintype σ]

abbrev P := MvPowerSeries (σ ⊕ Fin 16) K
abbrev N := M (Fin 8) (P (σ:=σ) (K:=K))
abbrev B8 := BM (Fin 8) (P (σ:=σ) (K:=K))

structure Target where
  a : N (σ:=σ) (K:=K)
  b : N (σ:=σ) (K:=K)
  c : N (σ:=σ) (K:=K)
  gamma : N (σ:=σ) (K:=K)
  alpha : P (σ:=σ) (K:=K)
  delta : P (σ:=σ) (K:=K)
  eta : P (σ:=σ) (K:=K)
  chi : P (σ:=σ) (K:=K)
  k : (P (σ:=σ) (K:=K))ˣ
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  parity_a : gamma*a=a*gamma
  parity_b : gamma*b= -b*gamma
  parity_c : gamma*c= -c*gamma
  grading_square : gamma*gamma=1
  quadric : a*a+(2*alpha) • a+(alpha*alpha-chi) • (1 : N)+
    eta • (c*c)+(2*eta*delta) • (b*c)+
    (eta*delta*delta-(k : P)) • (b*b)=0

def S (d : Target (σ:=σ) (K:=K)) (r : Roots d.eta d.chi d.k) : B8 :=
  QuadricOperatorFamily.S d.a d.b d.c d.alpha d.delta r.eps d.k

def J (d : Target (σ:=σ) (K:=K)) : B8 :=
  QuadricOperatorFamily.J d.gamma d.k

noncomputable def projectors (d : Target (σ:=σ) (K:=K))
    (r : Roots d.eta d.chi d.k) : Label → B8 :=
  FormalJointProjectors.projectors FormalSpectralRoots.half (S d r) (J d)
    r.lam r.mu

theorem projector_properties (d : Target (σ:=σ) (K:=K))
    (r : Roots d.eta d.chi d.k) :
    (∀ i j, projectors d r i*projectors d r j=
      if i=j then projectors d r i else 0) ∧
    (∑ i, projectors d r i)=1 ∧
    (∀ i, S d r*projectors d r i=
      FormalJointProjectors.signed i.1 (r.lam : P) • projectors d r i) ∧
    (∀ i, J d*projectors d r i=
      FormalJointProjectors.signed i.2 (r.mu : P) • projectors d r i) := by
  obtain ⟨hs,hj,hc⟩ := QuadricOperatorFamily.squares_and_commute
    d.a d.b d.c d.gamma d.alpha d.delta d.eta d.chi r.eps d.k
    d.ab d.ac d.bc d.parity_a d.parity_b d.parity_c d.grading_square
    r.eps_square d.quadric
  apply FormalJointProjectors.properties _ FormalSpectralRoots.half_add
  · rw [r.lam_square,FormalJointProjectors.scalar_diag]
    exact hs
  · rw [r.mu_square,FormalJointProjectors.scalar_diag]
    exact hj
  · exact hc

/-- The spectral transfer variables satisfy both matrix equations
and the common transfer quadric over the complete series ring. -/
theorem transfer_equations (d : Target (σ:=σ) (K:=K))
    (r : Roots d.eta d.chi d.k) (T : N)
    (hS : invariant (S d r) T) (hJ : invariant (J d) T) :
    ∃ X Z : N,
      d.gamma*X*d.gamma= -X ∧ d.gamma*Z*d.gamma=Z ∧
      X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
        (d.eta*d.delta*d.delta-(d.k : P)) • (1 : N)=0 ∧
      bracket X Z=0 ∧
      bracket d.a Z+bracket X d.c+Z*d.b*X-X*d.b*Z=0 ∧
      T=X+(r.eps : P) • (Z+scalar d.delta) := by
  let half : P := FormalSpectralRoots.half
  have hh : half+half=1 := FormalSpectralRoots.half_add
  have h2 : IsUnit (2 : P) := by
    refine ⟨⟨2,half,?_,?_⟩,rfl⟩ <;>
      simpa [two_mul,mul_two] using hh
  obtain ⟨two,htwo⟩ := h2
  let e := scalarUnit (I:=Fin 8) r.eps
  let k := scalarUnit (I:=Fin 8) d.k
  let u := scalarUnit (I:=Fin 8) two
  have hu : (u : N)=1+1 := by
    change scalar (two : P)=_
    rw [htwo,show (2 : P)=1+1 by norm_num]
    simp [scalar,add_smul]
  have hui : (↑u⁻¹ : N)=scalar half := by
    change scalar (↑two⁻¹ : P)=_
    congr 1
    have h : (two : P)*half=1 := by rw [htwo,two_mul,hh]
    calc
      (↑two⁻¹ : P) = (↑two⁻¹ : P)*((two : P)*half) := by rw [h,mul_one]
      _ = half := by rw [← mul_assoc,Units.inv_mul,one_mul]
  have hhalf : (↑u⁻¹ : N)+(↑u⁻¹ : N)=1 := by
    rw [hui,← (scalarHom (I:=Fin 8)).map_add]
    change scalar (half+half)=1
    simp [hh,scalar]
  have hc (x : N) : Commute (↑u⁻¹ : N) x := by
    rw [hui]
    exact QuadricOperatorFamily.scalar_central half x
  have he (x : N) : Commute (e : N) x := QuadricOperatorFamily.scalar_central _ x
  have hei (x : N) : Commute (↑e⁻¹ : N) x := QuadricOperatorFamily.scalar_central _ x
  have hk (x : N) : Commute (k : N) x := QuadricOperatorFamily.scalar_central _ x
  let Um := QuadricOperatorFamily.um d.a d.b d.c d.alpha d.delta r.eps
  let Up := QuadricOperatorFamily.up d.a d.b d.c d.alpha d.delta r.eps
  let X := TransferFromGraph.transferX (↑u⁻¹ : N) d.gamma T
  let Z := TransferFromGraph.transferZ (↑u⁻¹ : N) (↑e⁻¹ : N) d.gamma T
    (scalar d.delta)
  obtain ⟨hb0,hb1,hU⟩ := QuadricOperatorFamily.shifted_commutes
    d.a d.b d.c d.alpha d.delta (r.eps : P) d.ab d.ac d.bc
  have hprod := QuadricOperatorFamily.product_quadric d.a d.b d.c
    d.alpha d.delta (r.eps : P) d.eta d.chi (d.k : P)
    d.ac d.ab d.bc r.eps_square d.quadric
  have hm : Um=d.a+scalar d.alpha-(e : N)*(d.c+scalar d.delta*d.b) := by
    simp [Um,QuadricOperatorFamily.um,e,QuadricOperatorFamily.scalarUnit_val,
      QuadricOperatorFamily.scalar_mul_left]
  have hp : Up=d.a+scalar d.alpha+(e : N)*(d.c+scalar d.delta*d.b) := by
    simp [Up,QuadricOperatorFamily.up,e,QuadricOperatorFamily.scalarUnit_val,
      QuadricOperatorFamily.scalar_mul_left]
  have hES : scalar d.eta= -((e : N)*(e : N)) := by
    change scalar d.eta= -(scalar (r.eps : P)*scalar (r.eps : P))
    rw [← (scalarHom (I:=Fin 8)).map_mul,r.eps_square]
    simp [scalar,neg_smul]
  have hJ' : invariant (GraphOperators.J k d.gamma) T := hJ
  have hS' : invariant (GraphOperators.S k d.b Um Up) T := hS
  obtain ⟨hX,hZ⟩ := TransferFromGraph.spectral u e k (scalar d.chi)
    (scalar d.delta) (scalar d.alpha) d.a d.b d.c d.gamma T Um Up
    hk he hei hu hc (QuadricOperatorFamily.scalar_central _)
    (QuadricOperatorFamily.scalar_central _) d.ab d.ac d.bc hU hb0 hb1 hprod
    d.grading_square hm hp hS' hJ'
  have hq := TransferFromGraph.transfer_quadric (↑u⁻¹ : N) e k d.gamma T
    (scalar d.delta) (scalar d.eta) hhalf hc he hei hES d.grading_square hk hJ'
  change X*X+scalar d.eta*((Z+scalar d.delta)*(Z+scalar d.delta))=scalar (d.k : P) at hq
  have hq' : X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
      (d.eta*d.delta*d.delta-(d.k : P)) • (1 : N)=0 := by
    have h := sub_eq_zero.mpr hq
    simp only [QuadricOperatorFamily.scalar,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_add,smul_smul,
      sub_smul,two_mul,add_mul,add_smul,mul_assoc] at h ⊢
    convert h using 1 <;> abel
  refine ⟨X,Z,TransferFromGraph.X_odd _ _ _ d.grading_square hc,
    TransferFromGraph.Z_even _ _ _ _ _ d.grading_square hc hei
      (QuadricOperatorFamily.scalar_central _),hq',hX,hZ,?_⟩
  have hT := TransferFromGraph.recover_T (↑u⁻¹ : N) e d.gamma T
    (scalar d.delta) hhalf hc he
  exact (by simpa [X,Z,e,QuadricOperatorFamily.scalarUnit_val,
    QuadricOperatorFamily.scalar_mul_left] using hT.symm)

/-- Complete moving graph and spectral equations once the actual
formal target and projector specialization have been bound. -/
theorem actual_graph (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (eta g))
    (hl : l*l=algebraMap Rat K (MarkedJointOperators.lambdaSq g))
    (hm : m*m=algebraMap Rat K (MarkedJointOperators.muSq g))
    (d : Target (σ:=σ) (K:=K)) (r : Roots d.eta d.chi d.k)
    (hmark : ∀ i, BlockCoefficientMap.map constantCoeff (projectors d r i)=
      ActualMovingGraph.q g e l m i) :
    ∃ T X Z : N, ∃ Q : B8, ∃ u : Nˣ,
      T.map constantCoeff=ActualMovingGraph.t g e ∧
      d.gamma*X*d.gamma= -X ∧ d.gamma*Z*d.gamma=Z ∧
      X*X+d.eta • (Z*Z)+(2*d.eta*d.delta) • Z+
        (d.eta*d.delta*d.delta-(d.k : P)) • (1 : N)=0 ∧
      bracket X Z=0 ∧
      bracket d.a Z+bracket X d.c+Z*d.b*X-X*d.b*Z=0 ∧
      T=X+(r.eps : P) • (Z+scalar d.delta) ∧
      top Q T=(↑u⁻¹ : N) ∧
      (∀ i, IntertwinerFormalCoordinates.recover
        (ActualMovingGraph.A g e l m) (ActualMovingGraph.D g e l m)
        (ActualMovingGraph.basis g e l m he hl hm) (transform Q T u⁻¹) i=
          MvPowerSeries.X (Sum.inr i)) := by
  obtain ⟨hp,hc,hs,hj⟩ := projector_properties d r
  obtain ⟨T,Q,u,hT,hS,hJ,hu,hr⟩ := ActualMovingGraph.operator_chart
    g e l m he hl hm (projectors d r) hp hc hmark (S d r) (J d)
    (fun i => FormalJointProjectors.signed i.1 (r.lam : P))
    (fun i => FormalJointProjectors.signed i.2 (r.mu : P)) hs hj
  obtain ⟨X,Z,hX,hZ,hq,hf,hg,hTZ⟩ := transfer_equations d r T hS hJ
  exact ⟨T,X,Z,Q,u,hT,hX,hZ,hq,hf,hg,hTZ,hu,hr⟩

end Brent.Paper2.Spectral.FormalQuadricGraph
