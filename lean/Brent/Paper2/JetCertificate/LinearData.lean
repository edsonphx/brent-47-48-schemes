import Brent.Paper2.JetCertificate.LinearChunks.Row0
import Brent.Paper2.JetCertificate.LinearChunks.Row1
import Brent.Paper2.JetCertificate.LinearChunks.Row2
import Brent.Paper2.JetCertificate.LinearChunks.Row3
import Brent.Paper2.JetCertificate.LinearChunks.Row4
import Brent.Paper2.JetCertificate.LinearChunks.Row5
import Brent.Paper2.JetCertificate.LinearChunks.Row6
import Brent.Paper2.JetCertificate.LinearChunks.Row7
import Brent.Paper2.JetCertificate.LinearChunks.Row8
import Brent.Paper2.JetCertificate.LinearChunks.Row9

/-! Independent sixth-jet source, item 46.
Generated from rational-DPS48.npz Git blob 4da1db440451524e82192d77f0eaf3348f9c8ec4
and inputs.npz Git blob b00224274744026baf7c77c0269a24f91e623108.
The row selection is the actual verification/dps48_local.py selection,
in original summand/mode/row-major order, with Fortran-stored NumPy
arrays converted to logical row order. These are NOT the unrelated ten
rows of ActualJacobianKernel.Decoded. All arithmetic witnesses below
are untrusted inputs to separate exact checks. No compilation receipt
is claimed. -/

namespace Brent.Paper2.JetCertificate

def archiveRowNumbers : Fin 10 → Fin 151 :=
  ![67, 77, 103, 104, 109, 110, 112, 113, 115, 117]

/-! Bounded access to the exact archived coefficients. The dense arrays are
compatibility views, not the representation used by the residual replay. -/

def linearRow0 : Array Int := Array.ofFn linearAt0

def linearRow1 : Array Int := Array.ofFn linearAt1

def linearRow2 : Array Int := Array.ofFn linearAt2

def linearRow3 : Array Int := Array.ofFn linearAt3

def linearRow4 : Array Int := Array.ofFn linearAt4

def linearRow5 : Array Int := Array.ofFn linearAt5

def linearRow6 : Array Int := Array.ofFn linearAt6

def linearRow7 : Array Int := Array.ofFn linearAt7

def linearRow8 : Array Int := Array.ofFn linearAt8

def linearRow9 : Array Int := Array.ofFn linearAt9

def linearAt (i : Fin 10) (j : Fin 2304) : Int :=
  match i.val with
  | 0 => linearAt0 j
  | 1 => linearAt1 j
  | 2 => linearAt2 j
  | 3 => linearAt3 j
  | 4 => linearAt4 j
  | 5 => linearAt5 j
  | 6 => linearAt6 j
  | 7 => linearAt7 j
  | 8 => linearAt8 j
  | 9 => linearAt9 j
  | _ => 0

def linearRows (i : Fin 10) : Array Int := Array.ofFn (linearAt i)

/-- The efficient indexed representation has exactly the dense array semantics. -/
theorem linearRows_getD (i : Fin 10) (j : Fin 2304) :
    (linearRows i).getD j.val 0 = linearAt i j := by
  simp only [linearRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dif_pos j.isLt, Option.getD_some]

def dualRow0 : Array (Fin 2304 × Int) := #[
  (0, 2), (1, 2), (2, 1), (4, 1), (8, 2), (12, 2), (16, 1), (20, 2),
  (24, 1), (25, 1), (26, 1), (27, 1), (28, 2), (32, 2), (36, 1), (41, 2),
  (42, 1), (43, 2), (48, 2), (49, 1), (52, 1), (56, 1), (60, 1), (69, 2),
  (73, 2), (77, 2), (81, 2), (82, 2), (83, 2), (88, 2), (98, 1), (99, 2),
  (112, 1), (113, 2), (117, 2), (129, 2), (134, 2), (147, 2), (150, 2), (152, 1),
  (160, 2), (164, 1), (168, 2), (169, 1), (176, 2), (178, 2), (192, 2), (194, 1),
  (384, 2)
]

def dualRow1 : Array (Fin 2304 × Int) := #[
  (96, 2), (144, 1), (152, 2)
]

def dualRow2 : Array (Fin 2304 × Int) := #[
  (3, 1), (8, 2), (16, 1), (20, 1), (26, 1), (27, 2), (36, 1), (40, 1),
  (41, 2), (43, 1), (48, 2), (49, 1), (50, 2), (52, 2), (56, 1), (65, 2),
  (81, 2), (82, 2), (83, 1), (88, 2), (96, 2), (102, 2), (106, 2), (112, 1),
  (113, 1), (117, 2), (129, 2), (134, 1), (144, 2), (146, 2), (147, 1), (150, 1),
  (152, 2), (155, 1), (164, 1), (168, 2), (169, 1), (172, 1), (176, 2), (178, 1)
]

def dualRow3 : Array (Fin 2304 × Int) := #[
  (16, 2), (50, 2), (160, 1)
]

def dualRow4 : Array (Fin 2304 × Int) := #[
  (0, 2), (1, 2), (2, 1), (4, 1), (8, 2), (12, 2), (16, 1), (20, 2),
  (24, 2), (26, 2), (27, 1), (28, 1), (32, 2), (36, 1), (40, 2), (41, 2),
  (49, 2), (56, 1), (60, 1), (65, 2), (69, 2), (73, 2), (77, 2), (81, 2),
  (82, 1), (88, 1), (98, 1), (112, 2), (113, 2), (117, 2), (129, 2), (134, 2),
  (144, 2), (150, 1), (152, 1), (160, 2), (164, 1), (168, 1), (169, 2), (172, 2),
  (176, 1), (178, 2), (192, 2), (194, 1)
]

def dualRow5 : Array (Fin 2304 × Int) := #[
  (2, 1), (3, 2), (20, 2), (41, 2), (43, 2), (48, 2), (49, 2), (50, 2),
  (52, 1), (65, 1), (81, 2), (83, 2), (88, 1), (144, 1), (147, 2), (150, 1),
  (160, 2), (164, 2), (384, 2)
]

def dualRow6 : Array (Fin 2304 × Int) := #[
  (2, 2), (3, 2), (4, 2), (8, 2), (12, 1), (16, 2), (20, 1), (24, 1),
  (28, 2), (32, 1), (36, 1), (48, 2), (50, 2), (56, 1), (60, 2), (88, 2),
  (96, 1), (98, 2), (102, 1), (106, 1), (117, 1), (129, 2), (146, 2), (147, 2),
  (155, 2), (192, 1), (194, 2)
]

def dualRow7 : Array (Fin 2304 × Int) := #[
  (1, 1), (8, 2), (16, 1), (24, 2), (26, 1), (27, 2), (28, 1), (36, 1),
  (40, 1), (41, 1), (48, 1), (49, 1), (56, 1), (65, 1), (69, 1), (73, 1),
  (77, 1), (81, 1), (82, 2), (96, 2), (99, 2), (102, 2), (106, 2), (112, 1),
  (113, 1), (117, 2), (129, 2), (134, 1), (146, 1), (147, 1), (150, 2), (155, 1),
  (160, 2), (168, 2), (169, 1), (172, 1), (176, 2), (178, 1), (192, 2), (194, 1)
]

def dualRow8 : Array (Fin 2304 × Int) := #[
  (25, 2), (26, 2), (27, 2), (41, 2), (43, 2), (48, 2), (49, 2), (52, 1),
  (65, 1), (81, 2), (83, 2), (88, 1), (96, 1), (144, 2), (146, 2), (150, 1),
  (152, 1), (176, 1)
]

def dualRow9 : Array (Fin 2304 × Int) := #[
  (1, 1), (3, 1), (8, 1), (16, 2), (20, 1), (24, 2), (26, 2), (27, 1),
  (28, 1), (36, 2), (40, 2), (41, 2), (48, 2), (49, 1), (50, 2), (56, 2),
  (65, 1), (69, 1), (73, 1), (77, 1), (81, 2), (82, 1), (96, 2), (99, 2),
  (102, 1), (106, 1), (112, 2), (113, 2), (117, 1), (129, 1), (134, 2), (144, 1),
  (146, 2), (147, 2), (150, 1), (155, 2), (160, 2), (164, 1), (168, 1), (169, 2),
  (172, 2), (176, 1), (178, 2), (192, 2), (194, 1)
]

def dualRows (i : Fin 10) : Array (Fin 2304 × Int) :=
  ![dualRow0, dualRow1, dualRow2, dualRow3, dualRow4, dualRow5, dualRow6, dualRow7, dualRow8, dualRow9] i

end Brent.Paper2.JetCertificate
