import Brent.Paper2.Geometry.AbsoluteMarkedSpectra
import Brent.Paper2.Geometry.LocalMarkDimension

/-! A single marked local root cover for both actual aggregates.
The second tower is adjoined over the first marked localization.
The first eigenframe and root differences are transported by the
second base homomorphism, not chosen on a separate component. -/
namespace Brent.Paper2.Geometry.AbsoluteCommonCover
open AbsoluteMarkedSpectra LocalSpectralRecovery AffinePrimeImage
open OrderedEtaleCover
noncomputable section

variable (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)

structure Cover where
  R : Type
  [ring : CommRing R]
  [alg : Algebra Rat R]
  f : A →ₐ[Rat] R
  markR : R →ₐ[Rat] Rat
  marked : markR.comp f=rho hr
  reflect : ∀ x : R, IsUnit (markR x) → IsUnit x
  strict : StrictMono (PrimeSpectrum.comap f.toRingHom)
  dim : (9 : WithBot ℕ∞)≤ringKrullDim R
  roots : Fin 2 → Fin 8 → R
  basis : Fin 2 → (M R)ˣ
  roots_mark : ∀ g i,markR (roots g i)=mu g i
  basis_mark : ∀ g,(basis g : M R).map markR.toRingHom=(eigenUnit g : M Rat)
  diag : ∀ g,(↑(basis g)⁻¹ : M R)*(generator g).map f.toRingHom*
    (basis g : M R)=Matrix.diagonal (roots g)

attribute [instance] Cover.ring Cover.alg

def localBaseAlg {S : Type} [CommRing S] [Algebra Rat S]
    {ρ : S →ₐ[Rat] Rat} {p : Polynomial S} {n : Nat} {μ : Fin n → Rat}
    (t : Tower ρ p n μ) : S →ₐ[Rat] Local t :=
  { base t with
    commutes' := fun q => by
      change algebraMap t.B (Local t) (t.base (algebraMap Rat S q))=_
      rw [t.base.commutes,IsScalarTower.algebraMap_apply Rat t.B (Local t)] }

def localMarkAlg {S : Type} [CommRing S] [Algebra Rat S]
    (ρ : S →ₐ[Rat] Rat) : Localization.AtPrime (mark ρ) →ₐ[Rat] Rat :=
  { residue ρ with
    commutes' := fun q => by
      rw [IsScalarTower.algebraMap_apply Rat S (Localization.AtPrime (mark ρ)),
        residue_base,ρ.commutes,Algebra.algebraMap_self_apply] }

theorem mark_localBase {S : Type} [CommRing S] [Algebra Rat S]
    {ρ : S →ₐ[Rat] Rat} {p : Polynomial S} {n : Nat} {μ : Fin n → Rat}
    (t : Tower ρ p n μ) :
    (localMarkAlg t.residue).comp (localBaseAlg t)=ρ := by
  ext x
  exact base_mark t x

theorem exists_cover : Nonempty (Cover hr) := by
  classical
  obtain ⟨t0,B0,hB0,hD0,h9⟩ := exists_ordered_cover hr 0
  let f0 := localBaseAlg t0
  let m0 := localMarkAlg t0.residue
  let G1 := (generator 1).map f0.toRingHom
  have hG1 : G1.map m0.toRingHom=(generator 1).map (rho hr).toRingHom := by
    ext i j
    exact base_mark t0 _
  have hd1 : (↑(eigenUnit 1)⁻¹ : M Rat)*G1.map m0.toRingHom*
      (eigenUnit 1 : M Rat)=Matrix.diagonal (mu 1) := by
    rw [hG1]
    exact diagonal_mark hr 1
  obtain ⟨t1,B1,hB1,hD1⟩ := exists_matrix_cover m0 8 G1 (eigenUnit 1)
    (mu 1) (roots_distinct 1) hd1
  let f1 := localBaseAlg t1
  let m1 := localMarkAlg t1.residue
  let liftM := RingHom.mapMatrix f1.toRingHom
  let C0 := Units.map liftM.toMonoidHom B0
  have hm : m1.comp f1=m0 := mark_localBase t1
  have hd : (9 : WithBot ℕ∞)≤ringKrullDim (Local t1) := by
    rw [Local,t1.dim_eq,local_mark_dimension m0]
    exact h9
  refine ⟨{
    R := Local t1
    ring := inferInstance
    alg := inferInstance
    f := f1.comp f0
    markR := m1
    marked := by rw [← AlgHom.comp_assoc,hm]; exact mark_localBase t0
    reflect := unit_of_residue t1.residue
    strict := ?_
    dim := hd
    roots := fun g => if g=0 then f1 ∘ LocalSpectralRecovery.roots t0 else LocalSpectralRecovery.roots t1
    basis := fun g => if g=0 then C0 else B1
    roots_mark := ?_
    basis_mark := ?_
    diag := ?_ }⟩
  · intro p q hpq
    rw [show (f1.comp f0).toRingHom=f1.toRingHom.comp f0.toRingHom from rfl,
      PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
    exact strict_base_comap t0 (strict_base_comap t1 hpq)
  · intro g i
    fin_cases g
    · change m1 (f1 (LocalSpectralRecovery.roots t0 i))=mu 0 i
      rw [show m1 (f1 (LocalSpectralRecovery.roots t0 i))=m0 (LocalSpectralRecovery.roots t0 i)
        from DFunLike.congr_fun hm _]
      exact root_mark t0 i
    · exact root_mark t1 i
  · intro g
    fin_cases g
    · ext i j
      change m1 (f1 ((B0 : M (Local t0)) i j))=_
      rw [show m1 (f1 ((B0 : M (Local t0)) i j))=m0 ((B0 : M (Local t0)) i j)
        from DFunLike.congr_fun hm _]
      exact congrFun (congrFun hB0 i) j
    · exact hB1
  · intro g
    fin_cases g
    · have h := congrArg (fun X : M (Local t0) => X.map f1.toRingHom) hD0
      simpa [C0,liftM,Matrix.map_mul,Matrix.map_map,Matrix.map_diagonal,
        Function.comp_def,localBaseAlg] using h
    · exact hD1

def actual : Cover hr := Classical.choice (exists_cover hr)

theorem root_difference (c : Cover hr) (g : Fin 2) (i j : Fin 8) (hij : i≠j) :
    IsUnit (c.roots g i-c.roots g j) := by
  apply c.reflect
  rw [map_sub,c.roots_mark,c.roots_mark]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (roots_distinct g h)))

end
end Brent.Paper2.Geometry.AbsoluteCommonCover
