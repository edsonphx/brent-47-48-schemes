import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear2Chunk0 : Array Int := #[
  12, Int.negSucc 7, Int.negSucc 7, Int.negSucc 3, 8, Int.negSucc 3, Int.negSucc 3, 0,
  Int.negSucc 7, 4, 4, 0, 4, 0, 0, 4,
  Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 1, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 12, Int.negSucc 7, Int.negSucc 3, 0, Int.negSucc 7, 8, 0,
  2, Int.negSucc 1, Int.negSucc 1, 0, 2, 2, 2, 0,
  2, 2, 2, 0, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, 0
]

private def linear2Chunk1 : Array Int := #[
  1, Int.negSucc 2, Int.negSucc 1, 0, Int.negSucc 0, 3, 2, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, 1,
  0, 4, Int.negSucc 11, Int.negSucc 7, Int.negSucc 7, Int.negSucc 3, 12, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, 0, 5, Int.negSucc 0, 1, 0, Int.negSucc 2, 1,
  1, 0, Int.negSucc 2, 1, 1, 0, Int.negSucc 0, 1,
  1, 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  1, 0, 0, 0, 0, Int.negSucc 0, 0, 0
]

private def linear2Chunk2 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, 16, Int.negSucc 15, Int.negSucc 7,
  0, 0, 0, 0, Int.negSucc 7, 0, 0, Int.negSucc 7,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0, 0,
  2, Int.negSucc 1, 4, Int.negSucc 3, 2, Int.negSucc 1, 0, 0,
  0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0,
  3, Int.negSucc 0, 0, Int.negSucc 1, Int.negSucc 1, 2, 0, 6,
  8, Int.negSucc 3, 8, 4, 0, Int.negSucc 3, 4, 0,
  4, 4, Int.negSucc 11, 4, 4, 4, Int.negSucc 7, 0
]

private def linear2Chunk3 : Array Int := #[
  Int.negSucc 13, Int.negSucc 17, Int.negSucc 17, 22, 10, 14, 14, Int.negSucc 17,
  Int.negSucc 9, Int.negSucc 13, Int.negSucc 13, 18, Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, 14,
  Int.negSucc 4, Int.negSucc 0, 8, 0, Int.negSucc 4, Int.negSucc 0, 8, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, 4, 0, 0, 8, 0,
  Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, 2,
  2, Int.negSucc 1, Int.negSucc 5, 2, 2, 6, 2, 2
]

private def linear2Chunk4 : Array Int := #[
  0, Int.negSucc 0, 0, Int.negSucc 0, 1, Int.negSucc 2, Int.negSucc 1, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 1, Int.negSucc 2, Int.negSucc 1, 0,
  0, 0, 0, 0, 16, Int.negSucc 7, 4, 4,
  0, 0, 0, 0, Int.negSucc 11, 4, 0, Int.negSucc 3,
  0, Int.negSucc 0, Int.negSucc 0, 4, 0, 1, 1, Int.negSucc 1,
  0, 1, 1, Int.negSucc 1, 0, 1, 1, 0,
  0, Int.negSucc 0, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, Int.negSucc 0, 0, 0, 0
]

private def linear2Chunk5 : Array Int := #[
  Int.negSucc 7, 40, Int.negSucc 31, Int.negSucc 15, 0, 0, 0, 0,
  8, Int.negSucc 23, 32, 0, 0, 0, 0, 0,
  Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, 14, 2, 6, 6, Int.negSucc 9,
  Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 10, Int.negSucc 1, 2, 2, Int.negSucc 5,
  2, 2, 2, 0, Int.negSucc 0, 0, 0, 1,
  2, 2, 2, 0, Int.negSucc 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 8, 4,
  0, 0, 0, 0, 0, 0, 8, 0
]

private def linear2Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 6, 0, 0, 2, Int.negSucc 5,
  2, Int.negSucc 1, 0, Int.negSucc 3, 2, Int.negSucc 1, 0, Int.negSucc 3,
  0, Int.negSucc 3, 8, Int.negSucc 3, 0, 4, Int.negSucc 3, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  Int.negSucc 3, 1, 1, 0, Int.negSucc 1, 1, 1, 0,
  Int.negSucc 1, 1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0
]

private def linear2Chunk7 : Array Int := #[
  1, 1, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 1, 1, 1,
  0, Int.negSucc 7, 24, 16, 0, 0, 0, 0,
  Int.negSucc 15, Int.negSucc 7, 24, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 2, Int.negSucc 5, 6, 2, 2, 2,
  6, 2, 2, 2, Int.negSucc 9, Int.negSucc 5, Int.negSucc 5, 2,
  0, Int.negSucc 0, 0, Int.negSucc 0, 1, Int.negSucc 2, Int.negSucc 1, 0,
  0, 1, 0, 1, Int.negSucc 0, 3, 2, 0
]

private def linear2Chunk8 : Array Int := #[
  0, 0, Int.negSucc 7, Int.negSucc 3, 0, 0, 0, 0,
  0, 0, 8, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, 2, 0, 4,
  2, 2, 2, Int.negSucc 1, Int.negSucc 1, 2, 0, 4,
  6, Int.negSucc 5, 4, 4, 0, 0, Int.negSucc 3, 0,
  2, Int.negSucc 1, 0, 0, 0, 0, Int.negSucc 3, 0
]

private def linear2Chunk9 : Array Int := #[
  1, 0, Int.negSucc 3, 1, Int.negSucc 0, 0, 2, Int.negSucc 0,
  1, 0, Int.negSucc 1, 1, 1, 0, 0, 1,
  Int.negSucc 0, 1, Int.negSucc 1, 6, Int.negSucc 0, 0, 1, 1,
  1, Int.negSucc 0, 2, Int.negSucc 5, 1, 0, Int.negSucc 0, Int.negSucc 0,
  8, Int.negSucc 15, 16, 8, 0, 0, 0, 0,
  8, 0, 0, 8, 0, 0, 0, 0,
  2, 0, Int.negSucc 1, 2, 2, 0, 2, 2,
  Int.negSucc 1, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 5, Int.negSucc 1
]

private def linear2Chunk10 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, 1, 0, Int.negSucc 0, 0,
  Int.negSucc 4, 1, 0, 4, 5, Int.negSucc 0, 0, Int.negSucc 3,
  Int.negSucc 3, 8, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, 2, 1,
  0, 1, 0, 1, 0, Int.negSucc 0, 0, 1,
  2, 0, 0, 0, 0, 1, 0, 0,
  0, Int.negSucc 1, 0, 0, Int.negSucc 0, 0, 0, 0
]

private def linear2Chunk11 : Array Int := #[
  Int.negSucc 15, 16, Int.negSucc 15, Int.negSucc 15, 0, 0, 16, 0,
  8, Int.negSucc 7, 8, 8, Int.negSucc 7, Int.negSucc 7, 8, 8,
  Int.negSucc 13, Int.negSucc 9, 18, Int.negSucc 13, 10, 6, Int.negSucc 13, 10,
  Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9, 6, 2, Int.negSucc 9, 6,
  2, 2, 2, 0, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0, 1, 0, 0, Int.negSucc 0,
  16, Int.negSucc 7, 4, 4, 0, 0, 0, 0,
  12, Int.negSucc 3, 0, 4, 0, 0, 0, 0
]

private def linear2Chunk12 : Array Int := #[
  4, 4, 2, 2, 0, 0, 2, 2,
  Int.negSucc 3, 4, Int.negSucc 1, 2, 0, 0, Int.negSucc 1, 2,
  Int.negSucc 0, 3, 0, 2, Int.negSucc 3, 0, 0, 6,
  0, 1, 1, 0, Int.negSucc 0, 0, 1, 0,
  Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 8, 0,
  4, Int.negSucc 7, 4, 8, 4, 0, 0, 4,
  2, 2, 2, 6, Int.negSucc 1, 6, 6, 10,
  2, Int.negSucc 5, Int.negSucc 5, Int.negSucc 9, 6, Int.negSucc 9, Int.negSucc 9, Int.negSucc 13
]

private def linear2Chunk13 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, Int.negSucc 4, 1, 0, 4,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 4, 1, 0, 4,
  0, 0, 0, 0, 4, Int.negSucc 11, 8, 4,
  0, 0, 0, 0, 0, 8, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, 4, 0, 0, Int.negSucc 5, 6,
  2, Int.negSucc 1, 0, Int.negSucc 3, 0, 0, Int.negSucc 5, 6
]

private def linear2Chunk14 : Array Int := #[
  0, 0, 8, Int.negSucc 3, Int.negSucc 5, 6, Int.negSucc 3, Int.negSucc 3,
  0, 0, Int.negSucc 7, 4, 2, Int.negSucc 1, 0, 0,
  2, Int.negSucc 5, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  2, 2, 6, 2, 6, Int.negSucc 1, 10, 6,
  1, 0, Int.negSucc 0, 0, 5, Int.negSucc 0, 0, Int.negSucc 3,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 4, 1, 0, 4,
  0, 0, 4, 4, 0, 0, 0, 0,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, 0
]

private def linear2Chunk15 : Array Int := #[
  2, 0, Int.negSucc 5, 2, Int.negSucc 1, 0, 2, Int.negSucc 1,
  Int.negSucc 1, 0, 2, Int.negSucc 1, 2, 0, 2, 2,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0,
  1, Int.negSucc 2, Int.negSucc 1, 0, 1, Int.negSucc 2, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 7, 8, 4, Int.negSucc 3, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear2Chunk16 : Array Int := #[
  2, 2, 2, Int.negSucc 1, 2, Int.negSucc 1, 0, Int.negSucc 3,
  2, 2, 2, Int.negSucc 1, Int.negSucc 1, 2, 0, 4,
  4, 4, Int.negSucc 7, 4, Int.negSucc 1, 2, Int.negSucc 3, Int.negSucc 3,
  4, 4, Int.negSucc 7, 4, 2, Int.negSucc 1, 0, 0,
  0, 1, 1, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, 2,
  0, 1, 1, Int.negSucc 1, 0, 1, 1, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, 3, Int.negSucc 4,
  1, 0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, 3, Int.negSucc 4
]

private def linear2Chunk17 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, 40, Int.negSucc 31, Int.negSucc 15,
  0, 0, 0, 0, 8, Int.negSucc 23, 32, 0,
  Int.negSucc 21, 26, Int.negSucc 17, Int.negSucc 21, 18, Int.negSucc 21, 14, 18,
  Int.negSucc 17, 22, Int.negSucc 13, Int.negSucc 17, Int.negSucc 13, 18, Int.negSucc 9, Int.negSucc 13,
  5, 1, Int.negSucc 7, 0, Int.negSucc 4, Int.negSucc 0, 8, 0,
  Int.negSucc 0, 0, 1, 1, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear2Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 6, 0, 0, Int.negSucc 1, 6,
  2, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 1, 2, 0, 4,
  Int.negSucc 5, 2, Int.negSucc 3, Int.negSucc 3, 6, Int.negSucc 1, 4, 4,
  Int.negSucc 3, 0, 8, Int.negSucc 3, Int.negSucc 3, 0, 4, 0,
  Int.negSucc 13, 18, Int.negSucc 9, Int.negSucc 13, Int.negSucc 9, 14, Int.negSucc 5, Int.negSucc 9,
  Int.negSucc 9, 14, Int.negSucc 5, Int.negSucc 9, 6, Int.negSucc 9, 2, 6
]

private def linear2Chunk19 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  1, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 4, 0, 0, 0, Int.negSucc 3,
  2, Int.negSucc 11, 0, 2, 2, Int.negSucc 7, 0, 2,
  2, Int.negSucc 7, 0, 2, 2, Int.negSucc 3, 0, 2,
  2, 0, 0, Int.negSucc 3, 2, 0, 0, Int.negSucc 3,
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0
]

private def linear2Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  28, Int.negSucc 3, 8, 8, 20, Int.negSucc 3, 0, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, 4, 2, Int.negSucc 1, 0, Int.negSucc 3,
  0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1,
  2, Int.negSucc 5, 4, 4, 2, Int.negSucc 5, 4, 4,
  0, Int.negSucc 3, 8, Int.negSucc 3, 0, 4, Int.negSucc 3, 0
]

private def linear2Chunk21 : Array Int := #[
  Int.negSucc 11, 8, 8, 4, 8, Int.negSucc 3, Int.negSucc 3, 0,
  8, Int.negSucc 3, Int.negSucc 3, 0, 4, 0, 0, 4,
  Int.negSucc 0, 0, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, 0, Int.negSucc 0, 0, 0,
  4, Int.negSucc 11, 8, 4, 0, 8, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 2, Int.negSucc 7, 0, 2, 2, Int.negSucc 3,
  0, 2, 2, Int.negSucc 3, 0, 2, 2, 0
]

private def linear2Chunk22 : Array Int := #[
  0, 1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  Int.negSucc 1, 0, 0, 4, 2, 0, 0, Int.negSucc 3,
  Int.negSucc 3, 20, Int.negSucc 15, Int.negSucc 7, Int.negSucc 3, 12, Int.negSucc 15, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 15, 0, 2, Int.negSucc 1, 12, 0, Int.negSucc 1,
  2, Int.negSucc 11, 0, 2, Int.negSucc 1, 8, 0, Int.negSucc 1,
  2, 2, 2, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0,
  Int.negSucc 0, 0, 0, 1, 1, 0, 0, Int.negSucc 0
]

private def linear2Chunk23 : Array Int := #[
  Int.negSucc 27, 4, Int.negSucc 7, Int.negSucc 7, 20, Int.negSucc 3, 0, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, 4, 0, 0, Int.negSucc 5, 6,
  Int.negSucc 1, 2, 0, 4, 0, 0, 6, Int.negSucc 5,
  Int.negSucc 1, 2, Int.negSucc 3, Int.negSucc 3, 4, 4, Int.negSucc 3, 0,
  Int.negSucc 1, 2, 0, 0, Int.negSucc 3, Int.negSucc 3, 4, 0
]

private def linear2Chunk24 : Array Int := #[
  Int.negSucc 11, Int.negSucc 7, 16, Int.negSucc 11, 8, 4, Int.negSucc 11, 8,
  8, 4, Int.negSucc 11, 8, 4, 0, Int.negSucc 7, 4,
  1, 0, 0, 0, 1, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  16, Int.negSucc 7, 4, 4, 12, Int.negSucc 3, 0, 4,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, 2, 2, 0, 0,
  2, Int.negSucc 1, 4, Int.negSucc 3, Int.negSucc 1, 2, 0, 0
]

private def linear2Chunk25 : Array Int := #[
  1, 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0,
  1, Int.negSucc 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 3, 0,
  4, 4, Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3,
  8, 4, 4, 0, 0, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, 0, Int.negSucc 3, 2, Int.negSucc 1, 0, Int.negSucc 3,
  0, 0, 2, 2, 0, 0, Int.negSucc 1, Int.negSucc 1
]

private def linear2Chunk26 : Array Int := #[
  Int.negSucc 3, 0, 8, Int.negSucc 3, Int.negSucc 3, 0, 4, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2, 0, 0,
  Int.negSucc 9, 14, Int.negSucc 5, Int.negSucc 9, Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, 6, 2, Int.negSucc 1,
  2, 0, 0, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, 0,
  2, 0, 0, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, 0,
  0, 0, 0, 0, 0, 0, 4, 4,
  0, 0, 0, 0, 0, 0, 0, 4
]

private def linear2Chunk27 : Array Int := #[
  1, Int.negSucc 3, 0, 1, 1, Int.negSucc 1, 0, 1,
  1, Int.negSucc 1, 0, 1, Int.negSucc 0, 0, 0, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, 0, 56, Int.negSucc 7, 16, 16,
  0, 0, 0, 0, Int.negSucc 39, 8, 0, Int.negSucc 15,
  Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, 1, 2,
  Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0
]

private def linear2Chunk28 : Array Int := #[
  Int.negSucc 0, 0, 1, 1, Int.negSucc 1, Int.negSucc 1, 4, Int.negSucc 3,
  0, 1, 1, 1, 2, 2, 0, 0,
  8, Int.negSucc 7, 8, 8, Int.negSucc 7, Int.negSucc 7, 32, Int.negSucc 15,
  0, 0, 0, 0, 0, 0, Int.negSucc 23, 8,
  1, Int.negSucc 5, 0, 1, 1, Int.negSucc 3, 0, 1,
  Int.negSucc 0, 4, 0, Int.negSucc 0, 1, Int.negSucc 1, 0, 1,
  1, 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  Int.negSucc 0, 0, 0, 0, 0, 1, 0, 0
]

private def linear2Chunk29 : Array Int := #[
  Int.negSucc 55, 8, Int.negSucc 15, Int.negSucc 15, 0, 0, 0, 0,
  40, Int.negSucc 7, 0, 16, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2,
  4, Int.negSucc 3, 2, Int.negSucc 1, 0, 0, Int.negSucc 1, 2,
  1, 3, 0, 0, 2, 0, Int.negSucc 3, 0,
  Int.negSucc 0, 0, 0, 1, 0, Int.negSucc 0, 0, Int.negSucc 0,
  4, 8, 0, Int.negSucc 3, Int.negSucc 3, 0, Int.negSucc 3, 0,
  4, 4, Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3
]

private def linear2Chunk30 : Array Int := #[
  10, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 6, Int.negSucc 1, Int.negSucc 1, 2,
  6, Int.negSucc 1, Int.negSucc 1, 2, 2, 2, 2, 6,
  2, 0, 0, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, 0,
  Int.negSucc 1, 0, 0, 4, 0, 1, 1, 0,
  4, Int.negSucc 11, 8, 4, 0, 0, 0, 0,
  0, Int.negSucc 7, 8, 0, 0, 0, 0, 0,
  0, 2, 2, Int.negSucc 11, 0, Int.negSucc 1, Int.negSucc 1, 8,
  0, 2, 2, Int.negSucc 7, 0, Int.negSucc 1, Int.negSucc 1, 4
]

private def linear2Chunk31 : Array Int := #[
  Int.negSucc 0, 0, 0, 1, Int.negSucc 0, 0, 0, 1,
  2, 2, 2, 0, 2, 2, 2, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 20, Int.negSucc 15, Int.negSucc 7, 4, Int.negSucc 11, 16, 0,
  Int.negSucc 2, 1, 1, 0, Int.negSucc 0, 1, 1, 0,
  1, Int.negSucc 0, Int.negSucc 0, 0, 1, 1, 1, 0,
  0, 1, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 1, 0, 0, Int.negSucc 0, 0, 0, 0
]

private def linear2Chunk32 : Array Int := #[
  0, 0, 0, 0, 0, Int.negSucc 7, 24, 16,
  0, 0, 0, 0, Int.negSucc 15, Int.negSucc 7, 24, 0,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, 2, 1,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0,
  0, 0, Int.negSucc 3, 4, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 1, 1, 1,
  Int.negSucc 7, Int.negSucc 7, 24, Int.negSucc 7, Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7,
  Int.negSucc 15, Int.negSucc 15, 16, 0, 0, 0, 0, 0
]

private def linear2Chunk33 : Array Int := #[
  Int.negSucc 11, Int.negSucc 7, 16, Int.negSucc 11, Int.negSucc 7, Int.negSucc 3, 12, Int.negSucc 7,
  8, 4, Int.negSucc 11, 8, Int.negSucc 3, 0, 8, Int.negSucc 3,
  1, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 1, 0, 0,
  16, Int.negSucc 7, 4, 4, 12, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, 14, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 10,
  Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 10, Int.negSucc 1, 2, 2, Int.negSucc 5
]

private def linear2Chunk34 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 1, 1, 1,
  1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 8, 4, 0, 0, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, 0,
  6, 2, 2, 0, 10, 2, 2, 0,
  Int.negSucc 4, 1, 0, 4, Int.negSucc 4, 1, 0, 4,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 1, 0
]

private def linear2Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 12, 8, Int.negSucc 7, Int.negSucc 3, 12, 0,
  1, 2, 1, 2, 1, 2, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, 32, Int.negSucc 15, 8, Int.negSucc 7, 8, 8,
  0, 0, Int.negSucc 23, 8, 0, 0, 0, 0
]

def linearAt2 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear2Chunk0
    | 1 => linear2Chunk1
    | 2 => linear2Chunk2
    | 3 => linear2Chunk3
    | 4 => linear2Chunk4
    | 5 => linear2Chunk5
    | 6 => linear2Chunk6
    | 7 => linear2Chunk7
    | 8 => linear2Chunk8
    | 9 => linear2Chunk9
    | 10 => linear2Chunk10
    | 11 => linear2Chunk11
    | 12 => linear2Chunk12
    | 13 => linear2Chunk13
    | 14 => linear2Chunk14
    | 15 => linear2Chunk15
    | 16 => linear2Chunk16
    | 17 => linear2Chunk17
    | 18 => linear2Chunk18
    | 19 => linear2Chunk19
    | 20 => linear2Chunk20
    | 21 => linear2Chunk21
    | 22 => linear2Chunk22
    | 23 => linear2Chunk23
    | 24 => linear2Chunk24
    | 25 => linear2Chunk25
    | 26 => linear2Chunk26
    | 27 => linear2Chunk27
    | 28 => linear2Chunk28
    | 29 => linear2Chunk29
    | 30 => linear2Chunk30
    | 31 => linear2Chunk31
    | 32 => linear2Chunk32
    | 33 => linear2Chunk33
    | 34 => linear2Chunk34
    | 35 => linear2Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
