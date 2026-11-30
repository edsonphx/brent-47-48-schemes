import Brent.Paper2.Archive.Transport.Decode

namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck

def encode (e : Equation) : Fin 512 := ⟨64*e.1.val+8*e.2.1.val+e.2.2.val, by
  have h₁ := e.1.isLt
  have h₂ := e.2.1.isLt
  have h₃ := e.2.2.isLt
  omega⟩

def decode (i : Fin 512) : Equation :=
  (Fin.ofNat 8 (i.val/64),Fin.ofNat 8 (i.val/8),Fin.ofNat 8 i.val)

theorem decode_encode : ∀ e : Equation, decode (encode e)=e := by decide

def tfrac (e : Equation) : Factored :=
  tensorFractions.getD (encode e).val ⟨0,[],[]⟩
def cfrac (i : Idx) : Factored :=
  coeffFractions.getD i.val ⟨0,[],[]⟩

def actual : Data where
  scale := numerator scaleFraction
  commonDen := numerator clearFraction
  tensorNum e := numerator (tfrac e)
  tensorDen e := denominatorPoly (tfrac e)
  scaled e := cleared scaleFraction (tfrac e)
  coefficientNum i := numerator (cfrac i)
  coefficientDen i := denominatorPoly (cfrac i)
  cleared i := cleared clearFraction (cfrac i)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem scale_mark : mark actual.scale=1 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem commonDen_mark : mark actual.commonDen= -8 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tensor_den_mark : ∀ e : Equation, mark (actual.tensorDen e)≠0 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient_den_mark : ∀ i : Idx, mark (actual.coefficientDen i)≠0 := by decide

end Brent.Paper2.Archive.ActualTransport
