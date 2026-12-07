import Brent.Paper2.Nonlinear.SourceTangentRemainder

/-! The three remaining coefficients of the middle source identity.
All words use the original physical matrices.  The cubic coefficient
is the already isolated infinity endpoint, with its exact scalar A. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder

open PhysicalSource SourceTangentAtZero
open SourceTangentAtInfinity (polar00With referenceMiddle referenceBracket)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false

def boundaryQuadraticWord (b : Base K) (h : Fin 2) : M4 (K:=K) :=
  adjugate0 b*coefficient1 b h+b.A • (adjugate3 b*coefficient0 b h)

def boundaryZeroConstant (b : Base K) (h : Fin 2) : M4 (K:=K) :=
  (adjugate1 b-cg b • adjugate2 b+(cg b)^2 • adjugate3 b)*coefficient0 b h-
    adjugate0 b*coefficient1 b h

def boundaryZeroLinear (b : Base K) (h : Fin 2) : M4 (K:=K) :=
  (-adjugate0 b-b.A • adjugate2 b+(2*b.A*cg b) • adjugate3 b)*coefficient0 b h+
    cg b • (adjugate0 b*coefficient1 b h)

def boundaryLinearConstant (b : Base K) (h : Fin 2) : M4 (K:=K) :=
  (adjugate2 b-cg b • adjugate3 b)*coefficient1 b h-adjugate3 b*coefficient0 b h

def boundaryLinearLinear (b : Base K) (h : Fin 2) : M4 (K:=K) :=
  (-adjugate1 b-b.A • adjugate3 b)*coefficient1 b h+
    cg b • (adjugate3 b*coefficient0 b h)

def quadraticBracket (b : Base K) : K :=
  pf (gram2 b)*bracket00 b+
    (mixed (gram1 b) (gram2 b)-cg b*pf (gram2 b))*referenceBracket b

def quadraticConstantCoefficient (b : Base K) : K :=
  -polar00With b (fun q => middleCoefficient q 2) boundaryLinearConstant-
    quadraticBracket b

def quadraticLinearCoefficient (b : Base K) : K :=
  -polar00With b (fun q => middleCoefficient q 2) boundaryLinearLinear+
    polar00With b referenceMiddle boundaryZeroConstant+
    cg b*quadraticBracket b+b.A*pf (gram2 b)*referenceBracket b

def quadraticQuadraticCoefficient (b : Base K) : K :=
  -polar00With b (fun q => middleCoefficient q 2) boundaryQuadraticWord+
    polar00With b referenceMiddle boundaryZeroLinear+
    b.A*quadraticBracket b-b.A*cg b*pf (gram2 b)*referenceBracket b


end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
