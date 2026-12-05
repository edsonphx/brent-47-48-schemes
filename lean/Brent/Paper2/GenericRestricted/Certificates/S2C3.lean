import Brent.Paper2.GenericRestricted.Certificates.S2C3.Checks0
import Brent.Paper2.GenericRestricted.Certificates.S2C3.Checks1
import Brent.Paper2.GenericRestricted.Certificates.S2C3.Checks2
import Brent.Paper2.GenericRestricted.Certificates.S2C3.Checks3
import Brent.Paper2.GenericRestricted.Certificates.S2C3.Checks4

namespace Brent.Paper2.GenericRestricted.S2C3
open Brent.Paper2.GenericRestricted
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checks : ∀ k, rowCheck M trace k := by
  apply rowChecks_of_blocks
  intro b
  fin_cases b
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48
  · exact block49
  · exact block50
  · exact block51
  · exact block52
  · exact block53
  · exact block54
  · exact block55
  · exact block56
  · exact block57
  · exact block58
  · exact block59
  · exact block60
  · exact block61
  · exact block62
  · exact block63
  · exact block64
  · exact block65
  · exact block66
  · exact block67
  · exact block68

theorem sample_det : (minor 1 2 (1 : F) cols eqs).det ≠ 0 := by
  rw [← sampleMinor_binding]
  exact det_ne_zero_of_trace M trace checks

end Brent.Paper2.GenericRestricted.S2C3
