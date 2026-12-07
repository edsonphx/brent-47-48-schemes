import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Tensor
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Product0
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Product1
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Product2
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Product3
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.Product4

namespace Brent.Paper2.SymmetryClassification.Rank.LwhOne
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
  kernel_product point 512 tensor_exact dir tail tail_exact

end Brent.Paper2.SymmetryClassification.Rank.LwhOne
