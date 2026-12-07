import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear5Chunk0 : Array Int := #[
  2, 2, Int.negSucc 1, 2, 6, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, 6, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  1, 0, 0, 0, Int.negSucc 2, 0, 0, 0,
  0, 3, 0, 0, 0, 3, 0, 0,
  4, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 0, 4,
  Int.negSucc 5, 6, Int.negSucc 9, 4, 10, Int.negSucc 9, 10, 0,
  0, 0, 2, 0, 4, 0, Int.negSucc 1, 0,
  0, 0, Int.negSucc 1, 0, Int.negSucc 3, 0, 2, 0
]

private def linear5Chunk1 : Array Int := #[
  3, Int.negSucc 1, 1, 0, Int.negSucc 2, 2, Int.negSucc 0, 0,
  0, 1, 0, 1, 0, 3, 0, 3,
  0, 12, Int.negSucc 3, 8, 8, Int.negSucc 11, 4, 0,
  8, 0, 0, 8, 8, 0, 0, 8,
  1, 0, Int.negSucc 2, 0, Int.negSucc 0, 0, 1, 0,
  Int.negSucc 0, 0, 3, 0, Int.negSucc 0, 0, 1, 0,
  3, 0, 0, 0, 0, 0, 0, 0,
  3, 0, 0, 0, 0, 0, 0, 0
]

private def linear5Chunk2 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 23, 0, 0, 8,
  0, 0, 0, 0, Int.negSucc 23, 0, 0, 8,
  2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 11, 2, Int.negSucc 5, Int.negSucc 7, 0,
  Int.negSucc 1, Int.negSucc 5, 4, Int.negSucc 11, Int.negSucc 1, Int.negSucc 5, 8, 0,
  0, 1, 1, 0, Int.negSucc 2, 0, 3, 0,
  1, 0, 0, 1, 0, 1, 0, Int.negSucc 0,
  12, 8, Int.negSucc 5, Int.negSucc 5, 12, 0, 6, Int.negSucc 9,
  0, 8, Int.negSucc 9, 2, 0, Int.negSucc 7, 2, 6
]

private def linear5Chunk3 : Array Int := #[
  8, 4, 8, Int.negSucc 3, Int.negSucc 3, 0, Int.negSucc 3, 0,
  8, 4, 8, Int.negSucc 3, 4, 0, 4, 0,
  1, 1, 0, 0, 1, 1, 0, 0,
  Int.negSucc 0, 0, 1, 1, 3, 0, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, 4,
  0, 0, Int.negSucc 1, Int.negSucc 3, 0, 0, Int.negSucc 1, 0,
  4, 8, Int.negSucc 3, 8, Int.negSucc 7, Int.negSucc 11, 8, Int.negSucc 11,
  Int.negSucc 3, Int.negSucc 7, 4, Int.negSucc 7, 8, 12, Int.negSucc 7, 12
]

private def linear5Chunk4 : Array Int := #[
  0, 0, 0, 0, 3, Int.negSucc 1, 1, 0,
  0, 0, 0, 0, 3, Int.negSucc 1, 1, 0,
  0, 0, 0, 0, 2, Int.negSucc 1, 0, 2,
  0, 0, 0, 0, Int.negSucc 1, 2, 0, Int.negSucc 1,
  0, Int.negSucc 2, 0, Int.negSucc 0, 0, 3, 0, Int.negSucc 0,
  0, 3, 0, 1, 0, 3, 0, Int.negSucc 0,
  0, 0, 0, 0, 3, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 2, 0, 0, 0
]

private def linear5Chunk5 : Array Int := #[
  Int.negSucc 23, 16, Int.negSucc 7, 0, 0, 0, 0, 0,
  24, Int.negSucc 15, 8, 0, 0, 0, 0, 0,
  12, 8, 12, Int.negSucc 7, 0, 4, 0, Int.negSucc 3,
  12, 8, 12, Int.negSucc 7, 0, 4, 0, Int.negSucc 3,
  Int.negSucc 1, 3, Int.negSucc 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 3, Int.negSucc 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 1, 0
]

private def linear5Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 2, 2, 0, 4, Int.negSucc 1, Int.negSucc 1,
  4, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 8, 0, Int.negSucc 1, Int.negSucc 1,
  6, Int.negSucc 5, 4, 0, Int.negSucc 5, 6, 0, Int.negSucc 3,
  6, Int.negSucc 5, 8, 0, 6, Int.negSucc 5, 8, 0,
  2, 0, Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0,
  2, 0, Int.negSucc 0, 0, 0, 0, 1, 0
]

private def linear5Chunk7 : Array Int := #[
  Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, 0, 0, 0, 0,
  16, Int.negSucc 23, 8, 0, 0, 0, 0, 0,
  16, Int.negSucc 23, 8, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, Int.negSucc 3, 0, 8, 4, 8, Int.negSucc 3,
  4, 0, 4, 0, Int.negSucc 7, Int.negSucc 3, Int.negSucc 7, 4,
  0, 0, 0, 0, 3, Int.negSucc 1, 1, 0,
  0, 0, 0, 0, Int.negSucc 2, 2, Int.negSucc 0, 0
]

private def linear5Chunk8 : Array Int := #[
  0, 0, 2, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, 0, 0,
  0, 16, 0, 16, 0, 0, 0, 0,
  0, 16, 0, 16, 0, 0, 0, 0,
  0, Int.negSucc 3, 0, 0, 0, 4, Int.negSucc 3, Int.negSucc 3,
  0, 4, 0, 0, Int.negSucc 3, 0, Int.negSucc 3, Int.negSucc 3,
  0, 0, 4, Int.negSucc 3, 0, 0, 0, 0,
  0, 0, 4, Int.negSucc 3, 0, 0, 0, 0
]

private def linear5Chunk9 : Array Int := #[
  Int.negSucc 0, 0, 2, 0, 1, 0, 0, 0,
  Int.negSucc 0, 0, 2, 0, Int.negSucc 0, 0, 0, 0,
  1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, 0, 0, 0, 0,
  Int.negSucc 0, 1, 2, 2, 0, 0, 0, 0,
  24, 0, 0, Int.negSucc 7, 0, 0, 0, 0,
  24, 0, 0, Int.negSucc 7, 0, 0, 0, 0,
  Int.negSucc 1, 0, 4, 0, Int.negSucc 1, 0, 8, 0,
  2, 0, Int.negSucc 3, 0, 2, 0, Int.negSucc 7, 0
]

private def linear5Chunk10 : Array Int := #[
  1, 0, Int.negSucc 0, 0, 3, 0, Int.negSucc 2, 0,
  0, 1, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1,
  Int.negSucc 11, Int.negSucc 7, 8, 4, Int.negSucc 11, 0, 0, 4,
  0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 1, 0, 0, 0, 0, 0, 0
]

private def linear5Chunk11 : Array Int := #[
  Int.negSucc 7, 8, Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7, 8, Int.negSucc 7,
  8, Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7, Int.negSucc 7, Int.negSucc 7, 8,
  12, 16, Int.negSucc 11, 16, 0, Int.negSucc 3, 0, Int.negSucc 3,
  12, 16, Int.negSucc 11, 16, 0, Int.negSucc 3, 0, Int.negSucc 3,
  Int.negSucc 1, 3, Int.negSucc 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 2, 1, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, 0, 2, 0, 0, 0, 0,
  2, Int.negSucc 1, 0, 2, 0, 0, 0, 0
]

private def linear5Chunk12 : Array Int := #[
  4, 12, Int.negSucc 1, 6, 8, 0, Int.negSucc 1, 6,
  Int.negSucc 3, 12, 2, 6, Int.negSucc 7, 0, 2, 6,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 2, 0, 3, 0,
  Int.negSucc 7, 0, 2, Int.negSucc 9, 8, 0, 6, 2,
  Int.negSucc 7, Int.negSucc 11, 2, Int.negSucc 13, 0, Int.negSucc 11, Int.negSucc 1, Int.negSucc 1,
  4, 0, Int.negSucc 3, 0, 0, 4, 0, 4,
  Int.negSucc 3, 0, 4, 0, 0, Int.negSucc 3, 0, Int.negSucc 3
]

private def linear5Chunk13 : Array Int := #[
  0, 0, 0, 0, 0, 1, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 1, 0, Int.negSucc 0,
  0, 0, 0, 0, 10, Int.negSucc 9, 10, 0,
  0, 0, 0, 0, Int.negSucc 9, 10, Int.negSucc 9, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, 0, 0, 4, 0, 0, 0,
  0, Int.negSucc 3, 0, 0, 4, 0, 0, 0
]

private def linear5Chunk14 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, 8, Int.negSucc 7, 0,
  0, 0, 0, 0, 8, Int.negSucc 7, 8, 0,
  Int.negSucc 3, 0, Int.negSucc 3, 0, Int.negSucc 7, 4, Int.negSucc 7, Int.negSucc 3,
  4, 0, 4, 0, 8, Int.negSucc 3, 8, 4,
  0, 0, 0, 0, 0, Int.negSucc 0, 0, 1,
  0, 0, 0, 0, 0, 1, 0, Int.negSucc 0,
  0, 0, 0, Int.negSucc 1, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0
]

private def linear5Chunk15 : Array Int := #[
  Int.negSucc 1, 0, 4, 0, 2, 0, Int.negSucc 7, 0,
  2, 0, Int.negSucc 3, 0, Int.negSucc 1, 0, 8, 0,
  0, 1, 0, 1, 0, Int.negSucc 2, 0, Int.negSucc 2,
  3, Int.negSucc 1, 1, 0, 3, Int.negSucc 1, 1, 0,
  0, 8, Int.negSucc 7, 0, 0, 8, Int.negSucc 7, 0,
  12, 8, Int.negSucc 7, Int.negSucc 3, Int.negSucc 11, 0, 0, 4,
  16, 0, 16, 0, 0, 0, 0, 0,
  16, 0, 16, 0, 0, 0, 0, 0
]

private def linear5Chunk16 : Array Int := #[
  Int.negSucc 3, 0, Int.negSucc 3, 4, 4, Int.negSucc 7, 0, 0,
  Int.negSucc 3, 0, Int.negSucc 3, 4, Int.negSucc 7, 4, 0, 0,
  0, 0, Int.negSucc 3, 4, 0, 0, 0, 0,
  0, 0, Int.negSucc 3, 4, 0, 0, 0, 0,
  0, 3, 0, 2, 0, Int.negSucc 2, 0, 0,
  0, 3, 0, 2, 0, 3, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 1, 1, 0, 0
]

private def linear5Chunk17 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 23, 16, Int.negSucc 7, 0,
  0, 0, 0, 0, 24, Int.negSucc 15, 8, 0,
  8, Int.negSucc 3, 8, 4, Int.negSucc 3, 0, Int.negSucc 3, 0,
  8, Int.negSucc 3, 8, 4, 4, 0, 4, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 3, 0, Int.negSucc 2, Int.negSucc 2,
  0, 0, 4, 2, 0, 0, 0, Int.negSucc 1,
  0, 0, 4, 0, 0, 0, 4, 0
]

private def linear5Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 0, Int.negSucc 1, Int.negSucc 1, 4, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 2, 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1, 0, 0,
  Int.negSucc 1, 2, 0, Int.negSucc 3, Int.negSucc 1, 2, Int.negSucc 3, 0,
  8, Int.negSucc 3, 8, 4, 4, 0, 4, 0,
  8, Int.negSucc 3, 8, 4, Int.negSucc 3, 0, Int.negSucc 3, 0
]

private def linear5Chunk19 : Array Int := #[
  0, 1, 1, 1, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0,
  0, 0, Int.negSucc 3, Int.negSucc 1, 0, 0, 0, 2,
  0, 12, 0, 6, 0, 0, 0, 6,
  0, 12, 0, 6, 0, 0, 0, 6,
  1, 0, 0, 1, 1, 0, 0, 1,
  0, 1, 1, 0, 0, Int.negSucc 2, Int.negSucc 2, 0
]

private def linear5Chunk20 : Array Int := #[
  Int.negSucc 7, 0, Int.negSucc 7, 0, 8, 0, 8, 0,
  Int.negSucc 7, Int.negSucc 11, Int.negSucc 7, Int.negSucc 3, 0, Int.negSucc 11, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3, 2, 2,
  0, 4, 2, 2, 0, 4, 2, 2,
  2, Int.negSucc 1, 4, Int.negSucc 3, 2, Int.negSucc 1, 4, Int.negSucc 3,
  2, Int.negSucc 1, 8, Int.negSucc 3, Int.negSucc 1, 2, Int.negSucc 3, 0
]

private def linear5Chunk21 : Array Int := #[
  Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, 6, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  2, 2, Int.negSucc 1, 2, 6, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  Int.negSucc 2, 0, 0, 0, 3, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, Int.negSucc 2, 0, 0,
  6, Int.negSucc 5, 10, Int.negSucc 3, Int.negSucc 9, 10, Int.negSucc 9, 0,
  Int.negSucc 3, 4, 0, Int.negSucc 3, Int.negSucc 3, 4, 0, Int.negSucc 3,
  0, 6, 0, 8, 0, 6, 0, Int.negSucc 3,
  0, 6, 0, 8, 0, 6, 0, Int.negSucc 3
]

private def linear5Chunk22 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 1, 0, 0, 1,
  Int.negSucc 11, 0, Int.negSucc 3, 8, Int.negSucc 11, 8, Int.negSucc 3, 0,
  0, Int.negSucc 7, 0, 8, 0, 8, 0, Int.negSucc 7,
  0, 12, 0, 6, 0, 0, 0, Int.negSucc 5,
  0, 12, 0, 6, 0, 0, 0, Int.negSucc 5,
  Int.negSucc 1, 3, Int.negSucc 0, 0, 2, Int.negSucc 2, 1, 0,
  1, 0, 0, Int.negSucc 0, 3, 0, 0, Int.negSucc 2
]

private def linear5Chunk23 : Array Int := #[
  8, 12, 8, 4, 0, Int.negSucc 11, 0, Int.negSucc 3,
  8, 0, 8, 0, 8, 0, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, 0, 0, 4, 0, 0, 0,
  0, 4, 0, 0, Int.negSucc 3, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear5Chunk24 : Array Int := #[
  6, 10, Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5,
  Int.negSucc 5, Int.negSucc 9, 6, Int.negSucc 9, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5,
  3, 0, 0, 0, 3, 0, 0, 0,
  0, 1, 0, 0, 0, Int.negSucc 2, 0, 0,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 4, Int.negSucc 3, 4, 0,
  Int.negSucc 1, 2, Int.negSucc 3, 2, 2, Int.negSucc 1, 0, 2,
  2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 11, Int.negSucc 1, 6, 8, 0,
  Int.negSucc 1, Int.negSucc 5, 4, Int.negSucc 11, 2, 6, Int.negSucc 7, 0
]

private def linear5Chunk25 : Array Int := #[
  Int.negSucc 0, 0, 0, 1, 0, Int.negSucc 2, 0, Int.negSucc 2,
  2, Int.negSucc 2, 1, 0, 3, Int.negSucc 1, 1, 0,
  0, 8, Int.negSucc 9, 2, 0, 8, Int.negSucc 1, Int.negSucc 5,
  12, 8, Int.negSucc 5, Int.negSucc 5, Int.negSucc 11, 0, Int.negSucc 5, 10,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 2, Int.negSucc 3, Int.negSucc 3, 2, 2,
  0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0, 4, 2, 2
]

private def linear5Chunk26 : Array Int := #[
  Int.negSucc 1, 2, 0, Int.negSucc 3, Int.negSucc 1, 2, Int.negSucc 3, 0,
  Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1, 0, 0,
  12, Int.negSucc 7, 12, 8, 0, 4, 0, Int.negSucc 3,
  12, Int.negSucc 7, 12, 8, 0, 4, 0, Int.negSucc 3,
  1, 0, 0, 1, 0, 0, 0, 0,
  1, 0, 0, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 1
]

private def linear5Chunk27 : Array Int := #[
  0, 2, 0, 3, 0, 0, 0, 3,
  0, 2, 0, 3, 0, 0, 0, Int.negSucc 2,
  0, 0, 0, 0, Int.negSucc 0, 1, 2, 2,
  0, 0, 0, 0, Int.negSucc 0, 1, 2, 2,
  0, 0, 0, 0, 0, Int.negSucc 23, 0, Int.negSucc 7,
  0, 0, 0, 0, 0, 24, 0, 8,
  0, 8, 0, 8, 0, 0, 0, 0,
  0, 8, 0, 8, 0, 0, 0, 0
]

private def linear5Chunk28 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, 0, 0, 0, 2, 2, 0, 0,
  16, Int.negSucc 15, 0, Int.negSucc 15, 16, 16, 16, Int.negSucc 15,
  16, Int.negSucc 15, 0, Int.negSucc 15, Int.negSucc 15, Int.negSucc 15, 0, 0,
  0, 3, 0, 3, 0, 1, 0, 3,
  0, Int.negSucc 2, 0, Int.negSucc 2, 0, 1, 0, 3,
  0, 0, 0, 0, 0, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 0, 3, 0, 0
]

private def linear5Chunk29 : Array Int := #[
  0, 24, 0, 8, 0, 0, 0, 0,
  0, Int.negSucc 23, 0, Int.negSucc 7, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 11, 2, Int.negSucc 5, 8, 0, Int.negSucc 1, 6,
  4, Int.negSucc 11, Int.negSucc 1, Int.negSucc 5, Int.negSucc 7, 0, 2, 6,
  Int.negSucc 1, 3, Int.negSucc 0, 0, 3, Int.negSucc 1, 1, 0,
  1, 0, 0, Int.negSucc 0, 0, Int.negSucc 2, 0, Int.negSucc 2,
  8, 12, Int.negSucc 1, 14, 0, Int.negSucc 11, Int.negSucc 1, Int.negSucc 1,
  8, 0, Int.negSucc 1, 10, 8, 0, 6, 2
]

private def linear5Chunk30 : Array Int := #[
  Int.negSucc 3, 8, 4, 8, 8, Int.negSucc 3, Int.negSucc 7, Int.negSucc 3,
  Int.negSucc 3, 8, 4, 8, 8, Int.negSucc 3, Int.negSucc 7, Int.negSucc 3,
  1, 0, 0, 1, 0, 0, 0, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 0, 0, 0, 0,
  10, Int.negSucc 9, 10, 0, 0, 0, 0, 0,
  10, Int.negSucc 9, 10, 0, 0, 0, 0, 0,
  0, 6, 0, 8, 0, Int.negSucc 5, 0, 4,
  0, 6, 0, 8, 0, Int.negSucc 5, 0, 4
]

private def linear5Chunk31 : Array Int := #[
  1, 0, 0, Int.negSucc 0, Int.negSucc 2, 0, 0, 3,
  Int.negSucc 1, 3, Int.negSucc 0, 0, Int.negSucc 1, 3, Int.negSucc 0, 0,
  0, Int.negSucc 7, 0, 8, 0, Int.negSucc 7, 0, 8,
  Int.negSucc 11, 0, Int.negSucc 3, 8, 12, Int.negSucc 7, 4, 0,
  1, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 0,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, Int.negSucc 0, 0,
  0, 3, 0, 0, 0, 0, 0, 0,
  0, 3, 0, 0, 0, 0, 0, 0
]

private def linear5Chunk32 : Array Int := #[
  0, 0, 0, 0, 16, Int.negSucc 23, 8, 0,
  0, 0, 0, 0, 16, Int.negSucc 23, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 15, 16, Int.negSucc 15, 0,
  0, 0, Int.negSucc 15, 16, 16, Int.negSucc 15, 16, 0
]

private def linear5Chunk33 : Array Int := #[
  6, 10, Int.negSucc 5, 10, 2, 6, Int.negSucc 1, 6,
  Int.negSucc 5, Int.negSucc 9, 6, Int.negSucc 9, 2, 6, Int.negSucc 1, 6,
  Int.negSucc 0, 0, 0, 0, Int.negSucc 2, 0, 0, 0,
  0, Int.negSucc 2, 0, 0, 0, 3, 0, 0,
  Int.negSucc 1, 2, Int.negSucc 3, 2, 2, Int.negSucc 1, 0, 2,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 4, Int.negSucc 3, 4, 0,
  8, 4, 8, Int.negSucc 3, 4, 0, 4, 0,
  8, 4, 8, Int.negSucc 3, Int.negSucc 3, 0, Int.negSucc 3, 0
]

private def linear5Chunk34 : Array Int := #[
  0, 1, 1, 1, 0, 3, 3, 3,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  0, 0, Int.negSucc 1, Int.negSucc 3, 0, 0, Int.negSucc 1, 0,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, 4,
  0, 0, 2, 0, Int.negSucc 3, 0, 2, 0,
  0, 0, Int.negSucc 1, 0, 4, 0, Int.negSucc 1, 0,
  0, 1, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0,
  1, 0, Int.negSucc 0, 0, Int.negSucc 2, 0, 3, 0
]

private def linear5Chunk35 : Array Int := #[
  Int.negSucc 7, 0, 0, Int.negSucc 7, 8, 0, 0, 8,
  0, Int.negSucc 11, 4, Int.negSucc 7, 8, Int.negSucc 11, 4, 0,
  0, Int.negSucc 7, 0, Int.negSucc 7, 0, 0, 0, 0,
  0, 8, 0, 8, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  32, 32, 32, Int.negSucc 31, 0, 0, Int.negSucc 15, Int.negSucc 31,
  Int.negSucc 31, Int.negSucc 31, Int.negSucc 15, 16, 0, 0, Int.negSucc 15, Int.negSucc 31
]

def linearAt5 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear5Chunk0
    | 1 => linear5Chunk1
    | 2 => linear5Chunk2
    | 3 => linear5Chunk3
    | 4 => linear5Chunk4
    | 5 => linear5Chunk5
    | 6 => linear5Chunk6
    | 7 => linear5Chunk7
    | 8 => linear5Chunk8
    | 9 => linear5Chunk9
    | 10 => linear5Chunk10
    | 11 => linear5Chunk11
    | 12 => linear5Chunk12
    | 13 => linear5Chunk13
    | 14 => linear5Chunk14
    | 15 => linear5Chunk15
    | 16 => linear5Chunk16
    | 17 => linear5Chunk17
    | 18 => linear5Chunk18
    | 19 => linear5Chunk19
    | 20 => linear5Chunk20
    | 21 => linear5Chunk21
    | 22 => linear5Chunk22
    | 23 => linear5Chunk23
    | 24 => linear5Chunk24
    | 25 => linear5Chunk25
    | 26 => linear5Chunk26
    | 27 => linear5Chunk27
    | 28 => linear5Chunk28
    | 29 => linear5Chunk29
    | 30 => linear5Chunk30
    | 31 => linear5Chunk31
    | 32 => linear5Chunk32
    | 33 => linear5Chunk33
    | 34 => linear5Chunk34
    | 35 => linear5Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
