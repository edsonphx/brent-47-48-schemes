import Brent.Paper2.Archive.SixthLine.Initial
import Brent.Paper2.Archive.Transport.TensorCertified

/-! Actual all-orders transport of the universal normalized slice
into the six-base chart, with both unit scale anchors restored. -/
namespace Brent.Paper2.Archive.SixthLine
open AmbientChart AmbientChart.Differential AmbientChart.FormalSource
open SparseRat TransportCheck QRingTransportFlow QRingTransportFactors
open QRingTransportRestore ActualOffshellTransport PowerSeries
open scoped BigOperators

noncomputable def initialTuple (s : Slot) : K :=
  initialCore s.1 s.2.1 s.2.2

def ratMap : Rat →+* K := algebraMap Rat K

noncomputable def initialResidual (x : Base K) (e : Equation) : K :=
  (∑ s : Fin 16,initialCore s 0 e.1*initialCore s 1 e.2.1*initialCore s 2 e.2.2)-
    constantCoeff (QRingTransportRestore.target ActualTransport.actual ratMap x e)

structure Flow where
  x : Base K
  z : Factors K
  base0 : ∀ i,coeff 0 (x i)=initialBase i
  baseODE : ∀ i,(x i).derivativeFun=baseField ActualTransport.actual ratMap x i
  factor0 : ∀ s,coeff 0 (z s)=initialTuple s
  anchor0 : ∀ s,z (s,0,anchor s 0)=C (MvPowerSeries.C (coreMark s 0 (anchor s 0)))
  anchor1 : ∀ s,z (s,1,anchor s 1)=C (MvPowerSeries.C (coreMark s 1 (anchor s 1)))
  ideal : Closure.equationsIdeal (fun e => tensor z e-
      QRingTransportRestore.target ActualTransport.actual ratMap x e)=
    Closure.equationsIdeal (fun e => C (initialResidual x e))

theorem exists_flow : Nonempty Flow := by
  obtain ⟨x,z,hx0,hx,hz0,hI⟩ := base_and_tuple ratMap initialBase
    (startEval_unit _ (by rw [ActualTransport.commonDen_mark]; norm_num))
    (startEval_unit _ (by rw [ActualTransport.scale_mark]; norm_num))
    (fun e => startEval_unit _ (ActualTransport.tensor_den_mark e)) initialTuple
  let w : AnchorNormalization.Tuple Iterated := fun s m i => z (s,m,i)
  have h0 (s : Fin 16) :
      constantCoeff (w s 0 (anchor s 0))=
        MvPowerSeries.C (coreMark s 0 (anchor s 0)) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (z (s,0,anchor s 0))=_
    rw [hz0,initialTuple,initialCore_anchor _ _ (by decide)]
  have h1 (s : Fin 16) :
      constantCoeff (w s 1 (anchor s 1))=
        MvPowerSeries.C (coreMark s 1 (anchor s 1)) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (z (s,1,anchor s 1))=_
    rw [hz0,initialTuple,initialCore_anchor _ _ (by decide)]
  obtain ⟨w',hA,hB,hres,hagg⟩ := AnchorNormalization.normalize_preserving w
    (fun s => anchor s 0) (fun s => anchor s 1) _ _ h0 h1
    (fun s => initialAnchor_unit s 0) (fun s => initialAnchor_unit s 1)
  let z' : Factors K := fun s => w' s.1 s.2.1 s.2.2
  refine ⟨⟨x,z',hx0,hx,?_,hA,hB,?_⟩⟩
  · rintro ⟨s,m,i⟩
    rw [coeff_zero_eq_constantCoeff_apply]
    change constantCoeff (w' s m i)=_
    rw [hres]
    exact (coeff_zero_eq_constantCoeff_apply _).symm.trans (hz0 (s,m,i))
  · have he : tensor z'=tensor z := by
      funext e
      exact hagg e
    rw [he]
    exact hI

noncomputable def flow : Flow := Classical.choice exists_flow

theorem time_derivative : coeff 1 (flow.x 2)=1 := by
  have h := congrArg (coeff 0) (flow.baseODE 2)
  rw [PowerSeries.coeff_derivativeFun] at h
  simpa [baseField] using h

theorem target_units (e : Equation) :
    IsUnit (constantCoeff (value ratMap flow.x (ActualTransport.actual.tensorDen e))) :=
  start_units ratMap flow.x initialBase flow.base0 _
    (startEval_unit _ (ActualTransport.tensor_den_mark e))

end Brent.Paper2.Archive.SixthLine
