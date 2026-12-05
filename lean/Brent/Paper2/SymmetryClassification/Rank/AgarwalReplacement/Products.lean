import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Tensor
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Product0
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Product1
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Product2
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Product3
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Product4

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
theorem tail_exact (i : Fin 10) (e : E48) : evalTail point (tail i) e = 0 := by
  fin_cases i
  · exact product_0 e
  · exact product_1 e
  · exact product_2 e
  · exact product_3 e
  · exact product_4 e
  · exact product_5 e
  · exact product_6 e
  · exact product_7 e
  · exact product_8 e
  · exact product_9 e

theorem exact_kernel :
    integralJac point * (kernelMatrix point dir tail).transpose = 0 :=
  kernel_product point 1024 tensor_exact dir tail tail_exact

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
