import Brent.Paper2.Geometry.GenericBoundarySpecialization
import Brent.Paper2.Geometry.AbsoluteBoundary
import Mathlib.RingTheory.Localization.Away.Basic

/-! The rational zero section factors through the six graph variables.
The reciprocal chart is birational: z = -2+v²k, y=(z+1)/v,
with inverse v=(z+1)/y, k=(z+2)/v².  Thus the same generic
zero-section kernel specializes to the actual original marked point. -/
namespace Brent.Paper2.Geometry.AbsoluteComponentBoundary
open Nonlinear Residual
open RelativeFrame RelativeTransport AbsoluteRawDescent
open RelativeTargetBinding AbsoluteDivisorBinding GenericReceivingNaturality
open AbsoluteParameterDominance (genericBase)
open MvPowerSeries
noncomputable section
abbrev P := GenericBoundaryArc.GraphP
abbrev G := FractionRing P
abbrev F := AbsoluteParameterDominance.F
abbrev K := AbsoluteBoundary.K
local instance : DecidableEq G := Classical.decEq G
local instance : DecidableEq F := Classical.decEq F
local instance : DecidableEq K := Classical.decEq K

def x (i : Fin 6) : G := algebraMap P G (MvPolynomial.X i)
def graph : Receiving.GraphBase G := ⟨x 0,x 1,x 2,x 3,x 4,x 5⟩

def intoGeneric : G →+* F :=
  IsFractionRing.lift GenericBoundaryArc.graphCoefficients_injective

theorem intoGeneric_x (i : Fin 6) :
    intoGeneric (x i)=algebraMap AbsoluteParameterDominance.P F
      (MvPolynomial.X (.inl i)) := by
  rw [x,intoGeneric,IsFractionRing.lift_algebraMap]
  simp [GenericBoundaryArc.graphCoefficients]

theorem graph_generic : mapBase intoGeneric graph=genericBase := by
  simp [mapBase,graph,genericBase,intoGeneric_x]

section Naturality
variable {L E : Type*} [Field L] [Field E] [CharZero L] [CharZero E]
  [DecidableEq L] [DecidableEq E] (f : L →+* E)

def physical (b : Receiving.GraphBase L) (g : Fin 2) : Full (R:=L) :=
  if g=0 then stack (upperTensor b) (Receiving.inv (graphMatrix b)*upperTensor b)
  else stack 0 (lowerTensor b-Receiving.inv (graphMatrix b)*upperTensor b)

theorem upper_map (b : Receiving.GraphBase L) :
    (upperTensor b).map f=upperTensor (mapBase f b) := by
  ext h j
  change f (OriginalTotal.upper b.physical h _ _)=_
  unfold OriginalTotal.upper PhysicalSource.graded
  split
  · fin_cases h <;> simp [mapPhysical,physical_natural,mapBase,
      Receiving.GraphBase.physical,OriginalTotal.physicalBase,PhysicalSource.H,
      PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
      PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,
      PhysicalSource.flipT,PhysicalSource.oddSign,PhysicalSource.columnSign,map_div₀]
  · exact map_zero f

theorem lower_map (b : Receiving.GraphBase L) :
    (lowerTensor b).map f=lowerTensor (mapBase f b) := by
  ext h j
  change f (OriginalTotal.lower b.A b.T b.c h _ _)=_
  unfold OriginalTotal.lower
  split
  · fin_cases h <;> fin_cases j <;>
      simp [OriginalTotal.lowerRow,Fin.ofNat,mapBase,map_modulus f b,map_div₀]
  · exact map_zero f

theorem physical_map (b : Receiving.GraphBase L) (g : Fin 2) :
    (physical b g).map f=physical (mapBase f b) g := by
  have hs (A B : Half (R:=L)) :
      (stack A B).map f=stack (A.map f) (B.map f) := by
    ext i j; unfold stack; split <;> rfl
  unfold physical
  split <;>
    simp only [hs,map_mul_mat,map_sub_mat,map_inv_mat,graph_natural,upper_map,lower_map,
      Matrix.map_zero]

def graphMap (b : Receiving.GraphBase L) : AbsoluteAggregates.P →ₐ[Rat] L :=
  AbsoluteAggregates.evaluation
    (OriginalFrames.graphSectionBase b.A b.T b.s b.r b.c)
    (entries b.A b.T b.s b.r b.c (physical b))

def asAlg : L →ₐ[Rat] E :=
  { f with commutes' := fun q => by simp [Rat.algebraMap_eq_cast] }

theorem graphMap_map (b : Receiving.GraphBase L) :
    (asAlg f).comp (graphMap b)=graphMap (mapBase f b) := by
  unfold graphMap
  rw [AbsoluteAggregates.evaluation_natural]
  congr 1
  · exact base_natural f b
  · funext p
    change f (raw b.A b.T b.s b.r b.c (physical b p.1) p.2.1
      (pairCol (p.2.2.1,p.2.2.2)))=_
    rw [← Matrix.map_apply,raw_map,physical_map]
    rfl

end Naturality

theorem graphMap_generic : (asAlg intoGeneric).comp (graphMap graph)=
    GenericBoundarySpecialization.zeroMap := by
  rw [graphMap_map,graph_generic]
  unfold graphMap GenericBoundarySpecialization.zeroMap
    GenericBoundarySpecialization.zeroBases GenericBoundarySpecialization.zeroEntries
  congr 1
  funext p
  have h : physical genericBase =
      fun g => undoField genericBase (full (Receiving.aggregate
        GenericBoundarySpecialization.s0 GenericBoundarySpecialization.v0 g)) := by
    funext g
    exact (GenericZeroSection.zero_physical g).symm
  rw [h]

theorem B_le_graph : Bideal≤RingHom.ker (graphMap graph).toRingHom := by
  intro p hp
  have h := GenericBoundarySpecialization.B_le_zero hp
  change GenericBoundarySpecialization.zeroMap p=0 at h
  rw [← graphMap_generic] at h
  change intoGeneric (graphMap graph p)=0 at h
  exact intoGeneric.injective (by simpa using h)

/-! Birational reciprocal substitution, with both rational inverses
checked on generators before passing to any marked series ring. -/
def V : P := MvPolynomial.X 4
abbrev Away := Localization.Away V
def loc (p : P) : Away := algebraMap P Away p
def vLoc : Away := loc V
def kLoc : Away := loc (MvPolynomial.X 5)
def viLoc : Away := IsLocalization.Away.invSelf V

theorem vLoc_mul_viLoc : vLoc*viLoc=1 :=
  IsLocalization.Away.mul_invSelf V

def graphValues (i : Fin 6) : Away :=
  if i=4 then -2+vLoc^2*kLoc
  else if i=5 then (-1+vLoc^2*kLoc)*viLoc
  else loc (MvPolynomial.X i)

def graphPoly : P →+* Away :=
  MvPolynomial.eval₂Hom (loc.comp MvPolynomial.C) graphValues

theorem x5_ne : x 5≠0 := by
  intro h
  have hh : (MvPolynomial.X (5:Fin 6) : P)=0 :=
    (IsFractionRing.injective P G) (by simpa [x] using h)
  exact MvPolynomial.X_ne_zero _ hh

theorem x4_add_one_ne : x 4+1≠0 := by
  intro h
  have hh : (MvPolynomial.X (4:Fin 6) : P)+1=0 :=
    (IsFractionRing.injective P G) (by simpa [x] using h)
  have he := congrArg (MvPolynomial.coeff (Finsupp.single (4:Fin 6) 1)) hh
  simp at he

def backV : G := (x 4+1)/x 5
theorem backV_ne : backV≠0 := div_ne_zero x4_add_one_ne x5_ne

def backValues (i : Fin 6) : G :=
  if i=4 then backV
  else if i=5 then (x 4+2)/backV^2
  else x i

def backPoly : P →+* G :=
  MvPolynomial.eval₂Hom (algebraMap Rat G) backValues

theorem backPoly_V : backPoly V=backV := by simp [backPoly,V,backValues]

def backLoc : Away →+* G :=
  IsLocalization.Away.lift V (isUnit_iff_ne_zero.mpr (by rw [backPoly_V]; exact backV_ne))

theorem backLoc_loc (p : P) : backLoc (loc p)=backPoly p :=
  IsLocalization.Away.lift_eq _ _ _

theorem backLoc_v : backLoc vLoc=backV := by rw [vLoc,backLoc_loc,backPoly_V]
theorem backLoc_k : backLoc kLoc=(x 4+2)/backV^2 := by
  rw [kLoc,backLoc_loc]; simp [backPoly,backValues]

theorem backLoc_vi : backLoc viLoc=backV⁻¹ := by
  have h := congrArg backLoc vLoc_mul_viLoc
  rw [map_mul,map_one,backLoc_v] at h
  rw [← one_div]
  apply (eq_div_iff backV_ne).mpr
  simpa [div_eq_mul_inv,mul_comm] using h

theorem back_graphPoly : backLoc.comp graphPoly=algebraMap P G := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [graphPoly,backLoc_loc,backPoly,Rat.algebraMap_eq_cast]
  · intro i
    change backLoc (graphPoly (MvPolynomial.X i))=x i
    simp only [graphPoly,MvPolynomial.eval₂Hom_X']
    fin_cases i <;>
      simp [graphValues,backLoc_loc,backPoly,backValues,backLoc_v,backLoc_k,backLoc_vi]
    all_goals unfold backV <;> field_simp [x5_ne,x4_add_one_ne] <;> ring

theorem graphPoly_injective : Function.Injective graphPoly := by
  intro p q h
  apply IsFractionRing.injective P G
  have he := congrArg backLoc h
  change (backLoc.comp graphPoly) p=(backLoc.comp graphPoly) q at he
  simpa only [back_graphPoly] using he

def translated : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.C (AbsoluteBoundary.mark i)+MvPolynomial.X i)

def untranslated : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i-MvPolynomial.C (AbsoluteBoundary.mark i))

theorem translated_injective : Function.Injective translated := by
  have h : untranslated.comp translated=RingHom.id P := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [untranslated,translated]
    · intro i; simp [untranslated,translated]
  exact Function.LeftInverse.injective (fun p => DFunLike.congr_fun h p)

def reciprocalPoly : P →+* AbsoluteBoundary.R :=
  MvPolynomial.coeToMvPowerSeries.ringHom.comp translated

theorem reciprocalPoly_injective : Function.Injective reciprocalPoly :=
  (MvPolynomial.coe_injective _ _).comp translated_injective

def reciprocalEval : P →+* K := AbsoluteBoundary.ctx.emb.comp reciprocalPoly
theorem reciprocalEval_injective : Function.Injective reciprocalEval :=
  AbsoluteBoundary.ctx.inj.comp reciprocalPoly_injective

theorem reciprocalEval_X (i : Fin 6) :
    reciprocalEval (MvPolynomial.X i)=AbsoluteBoundary.param i := by
  simp [reciprocalEval,reciprocalPoly,translated,AbsoluteBoundary.param,
    AbsoluteBoundary.series,MvPolynomial.coeToMvPowerSeries.ringHom_apply]

theorem reciprocalEval_V : reciprocalEval V=AbsoluteBoundary.v := reciprocalEval_X 4

def boundaryLoc : Away →+* K :=
  IsLocalization.Away.lift V
    (isUnit_iff_ne_zero.mpr (by rw [reciprocalEval_V]; exact AbsoluteBoundary.v_ne))

theorem boundaryLoc_injective : Function.Injective boundaryLoc := by
  apply IsLocalization.lift_injective_iff.mpr
  intro p q
  constructor
  · intro h
    have he := congrArg boundaryLoc h
    simpa only [boundaryLoc,IsLocalization.Away.lift_eq] using he
  · intro h
    exact congrArg (algebraMap P Away) (reciprocalEval_injective h)

theorem boundaryLoc_loc (p : P) : boundaryLoc (loc p)=reciprocalEval p :=
  IsLocalization.Away.lift_eq _ _ _
theorem boundaryLoc_v : boundaryLoc vLoc=AbsoluteBoundary.v := by
  rw [vLoc,boundaryLoc_loc,reciprocalEval_V]
theorem boundaryLoc_k : boundaryLoc kLoc=AbsoluteBoundary.k := by
  rw [kLoc,boundaryLoc_loc,reciprocalEval_X]
theorem boundaryLoc_vi : boundaryLoc viLoc=AbsoluteBoundary.v⁻¹ := by
  have h := congrArg boundaryLoc vLoc_mul_viLoc
  rw [map_mul,map_one,boundaryLoc_v] at h
  rw [← one_div]
  apply (eq_div_iff AbsoluteBoundary.v_ne).mpr
  simpa [div_eq_mul_inv,mul_comm] using h

def intoBoundary : G →+* K :=
  IsFractionRing.lift (boundaryLoc_injective.comp graphPoly_injective)

theorem intoBoundary_x (i : Fin 6) :
    intoBoundary (x i)=
      if i=4 then AbsoluteBoundary.z
      else if i=5 then AbsoluteBoundary.y
      else AbsoluteBoundary.param i := by
  rw [x,intoBoundary,IsFractionRing.lift_algebraMap]
  change boundaryLoc (graphPoly (MvPolynomial.X i))=_
  simp only [graphPoly,MvPolynomial.eval₂Hom_X']
  fin_cases i <;>
    simp [graphValues,boundaryLoc_loc,reciprocalEval_X,boundaryLoc_v,boundaryLoc_k,
      boundaryLoc_vi,AbsoluteBoundary.z,AbsoluteBoundary.y,ActualGraph.regZ,
      div_eq_mul_inv] <;> ring

def bdy : Receiving.GraphBase K :=
  ⟨AbsoluteBoundary.A,AbsoluteBoundary.T,AbsoluteBoundary.s,AbsoluteBoundary.r,
    AbsoluteBoundary.z,AbsoluteBoundary.y⟩

theorem graph_boundary : mapBase intoBoundary graph=bdy := by
  simp [mapBase,graph,bdy,intoBoundary_x,AbsoluteBoundary.A,AbsoluteBoundary.T,
    AbsoluteBoundary.s,AbsoluteBoundary.r]

theorem bdy_c : bdy.c=AbsoluteBoundary.c := AbsoluteBoundary.c_binding

theorem bdy_upper : upperTensor bdy=AbsoluteBoundary.H := by
  change upperTensor bdy=upperTensor
    (⟨AbsoluteBoundary.A,AbsoluteBoundary.T,AbsoluteBoundary.s,AbsoluteBoundary.r,0,0⟩ :
      Receiving.GraphBase K)
  exact upper_independent _ _ _ _ _ _ _ _

theorem bdy_lower : lowerTensor bdy=AbsoluteBoundary.N := by
  unfold lowerTensor AbsoluteBoundary.N
  rw [bdy_c]
  rfl

theorem bdy_inverse : Receiving.inv (graphMatrix bdy)=AbsoluteBoundary.Yinv := by
  apply Receiving.inv_of_left
  unfold graphMatrix
  rw [bdy_c]
  exact AbsoluteBoundary.Yinv_left

theorem bdy_physical : physical bdy=AbsoluteBoundary.boundaryPhysical := by
  funext g
  simp only [physical,AbsoluteBoundary.boundaryPhysical,bdy_upper,bdy_lower,bdy_inverse]

theorem graphMap_boundary :
    (asAlg intoBoundary).comp (graphMap graph)=AbsoluteBoundary.boundaryMap := by
  rw [graphMap_map,graph_boundary]
  unfold graphMap AbsoluteBoundary.boundaryMap AbsoluteBoundary.boundaryBase
    AbsoluteBoundary.boundaryEntries
  rw [bdy_physical,bdy_c]
  rfl

/-- The actual absolute prime inclusion, through a single irreducible
generic component and its rational zero section. -/
theorem B_le_boundary : Bideal≤AbsoluteBoundary.boundaryIdeal := by
  intro p hp
  have h := B_le_graph hp
  change graphMap graph p=0 at h
  change AbsoluteBoundary.boundaryMap p=0
  rw [← graphMap_boundary]
  change intoBoundary (graphMap graph p)=0
  rw [h,map_zero]

/-- The compatible absolute component contains the original DPS48 mark. -/
theorem compatible_at_original_mark :
    Bideal≤AffinePrimeImage.mark AbsoluteAggregates.point :=
  AbsoluteBoundary.compatible_at_original_mark_of_component B_le_boundary

end
end Brent.Paper2.Geometry.AbsoluteComponentBoundary
