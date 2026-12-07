import Brent.Paper2.Geometry.GenericReceivingNaturality
import Mathlib.RingTheory.AdjoinRoot

/-! The generic component of the actual compatible absolute image.
The irreducible receiving cubic gives a field, not a choice of a
component in a potentially reducible root algebra. Its embedding
into the relative source takes the last coordinate to the actual
Hensel root. Every raw output, including all five base coordinates,
is evaluated on that same field. -/
namespace Brent.Paper2.Geometry.GenericCompatibleComponent
open Nonlinear Residual RelativeSourceSubstitution
open RelativeGraphSource RelativeReceivingRoot
open AbsoluteParameterDominance (F genericBase genericU genericA genericToSource genericToSource_var values)
open GenericCubicLocal (genericPolynomial generic_irreducible genericSource)
open GenericReceivingNaturality RelativeTargetBinding AbsoluteDivisorBinding
open AbsoluteRawDescent RelativeTransport
noncomputable section

local instance : Fact (Irreducible genericPolynomial) := ⟨generic_irreducible⟩
abbrev Component := AdjoinRoot genericPolynomial
local instance : DecidableEq Component := Classical.decEq _
def coefficient : F →+* Component := AdjoinRoot.of genericPolynomial
local instance : CharZero Component := CharZero.of_injective coefficient coefficient.injective

def graph : Receiving.GraphBase Component := mapBase coefficient genericBase
def input : Receiving.Input Component :=
  ⟨coefficient genericU,coefficient genericA,AdjoinRoot.root genericPolynomial⟩

theorem graph_in_source : mapBase genericToSource genericBase=movingBase := by
  simp only [mapBase,genericBase,genericToSource_var,values]
  rfl

theorem u_in_source : genericToSource genericU=ctx.emb rulingU := by
  rw [genericU,genericToSource_var]
  rfl
theorem a_in_source : genericToSource genericA=ctx.emb receivingA := by
  rw [genericA,genericToSource_var]
  rfl

theorem polynomial_in_source : genericPolynomial.map genericToSource=p.map ctx.emb := by
  rw [GenericCubicLocal.genericPolynomial,map_cubicPolynomial,offset_map,slope_map,
    u_in_source,a_in_source,p,map_cubicPolynomial,coeff0_emb,coeff1_emb]
  have h : (mapSource genericToSource genericSource).base=actualSource.base := by
    exact graph_in_source
  congr 1

theorem root_in_source : genericPolynomial.eval₂ genericToSource (ctx.emb receivingB)=0 := by
  rw [← Polynomial.eval_map,polynomial_in_source,Polynomial.eval_map_apply,receivingB_root,map_zero]

def intoSource : Component →+* K :=
  AdjoinRoot.lift genericToSource (ctx.emb receivingB) root_in_source

theorem intoSource_coeff (x : F) : intoSource (coefficient x)=genericToSource x :=
  AdjoinRoot.lift_of root_in_source

theorem intoSource_graph : mapBase intoSource graph=movingBase := by
  unfold graph mapBase
  simp only [intoSource_coeff]
  exact graph_in_source

theorem intoSource_input : mapInput intoSource input=actualInput := by
  simp [mapInput,input,intoSource_coeff,u_in_source,a_in_source,intoSource,
    actualInput,RelativeReceivingRoot.input]

def bases : Core.Base → Component :=
  OriginalFrames.graphSectionBase graph.A graph.T graph.s graph.r graph.c

def aggregates : AbsoluteAggregates.AggregateIndex → Component :=
  entries graph.A graph.T graph.s graph.r graph.c
    (fun g => undoField graph
      (full (Receiving.aggregate (Receiving.EtaArchive.actualSource graph) input g)))

def map : AbsoluteAggregates.P →ₐ[Rat] Component :=
  AbsoluteAggregates.evaluation bases aggregates

def intoSourceAlg : Component →ₐ[Rat] K :=
  { intoSource with commutes' := fun r => by
      simp only [Rat.algebraMap_eq_cast,map_ratCast] }

theorem base_binding : intoSource ∘ bases=Bbase := by
  rw [bases,base_natural,intoSource_graph]
  rfl

theorem aggregate_binding : intoSource ∘ aggregates=Bentries := by
  rw [aggregates,output_map,intoSource_graph,intoSource_input]
  rfl

theorem map_binding : intoSourceAlg.comp map=Bmap := by
  rw [map,AbsoluteAggregates.evaluation_natural]
  change AbsoluteAggregates.evaluation (intoSource ∘ bases) (intoSource ∘ aggregates)=_
  rw [base_binding,aggregate_binding]
  rfl

/-- Identifies the generic and relative prime kernels, using the
actual formulas rather than only their residue or their tangent. -/
theorem actual_prime_kernel : RingHom.ker map.toRingHom=Bideal := by
  ext p
  change map p=0 ↔ Bmap p=0
  rw [← map_binding]
  change map p=0 ↔ intoSource (map p)=0
  exact (map_eq_zero_iff intoSource intoSource.injective).symm

end
end Brent.Paper2.Geometry.GenericCompatibleComponent
