import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear8Chunk0 : Array Int := #[
  4, Int.negSucc 3, Int.negSucc 7, Int.negSucc 7, 4, Int.negSucc 3, Int.negSucc 7, Int.negSucc 7,
  0, 0, 4, 4, 0, 0, Int.negSucc 3, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 5, 6, Int.negSucc 5, 0, 6, Int.negSucc 5, 6, 0,
  14, 0, 2, Int.negSucc 1, Int.negSucc 5, 0, Int.negSucc 1, 2,
  Int.negSucc 9, 0, Int.negSucc 1, 2, 10, 0, 2, Int.negSucc 1
]

private def linear8Chunk1 : Array Int := #[
  6, 3, 1, 0, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, 0,
  0, 2, 0, 2, 0, 2, 0, 2,
  Int.negSucc 7, 4, Int.negSucc 3, 0, 8, Int.negSucc 3, 4, 0,
  8, 0, 0, 8, 8, 0, 0, 8,
  1, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, 1, 1, 0,
  Int.negSucc 0, 1, 3, 0, Int.negSucc 0, 1, 3, 0,
  1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 0, 0, 0, 1, 0, 0
]

private def linear8Chunk2 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, Int.negSucc 15, 16, 8,
  0, 0, 0, 0, Int.negSucc 7, 0, 0, 8,
  4, Int.negSucc 3, 4, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, 1, 2, 0, Int.negSucc 0, 1, 2, 0,
  Int.negSucc 0, 0, 0, 1, 5, 4, 0, Int.negSucc 0,
  8, 8, Int.negSucc 9, 2, 0, 16, Int.negSucc 17, Int.negSucc 5,
  4, 4, 2, Int.negSucc 9, 4, Int.negSucc 11, 10, Int.negSucc 1
]

private def linear8Chunk3 : Array Int := #[
  6, 6, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 2,
  2, 2, Int.negSucc 1, 2, 2, 2, Int.negSucc 1, 2,
  1, 1, 0, 0, 1, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 5, Int.negSucc 5, 10, Int.negSucc 9,
  Int.negSucc 1, Int.negSucc 1, 6, Int.negSucc 5, 2, 2, Int.negSucc 5, 6
]

private def linear8Chunk4 : Array Int := #[
  0, Int.negSucc 0, 0, Int.negSucc 0, 6, 3, 1, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 6, 3, 1, 0,
  0, 0, 0, 0, 2, Int.negSucc 1, 4, Int.negSucc 1,
  0, 0, 0, 0, 2, Int.negSucc 1, 0, 2,
  1, Int.negSucc 0, 0, Int.negSucc 3, Int.negSucc 0, 1, 0, 4,
  Int.negSucc 0, 1, 0, 6, Int.negSucc 0, 1, 0, 6,
  0, 1, 0, 0, 1, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, Int.negSucc 0, 0, 0, 0
]

private def linear8Chunk5 : Array Int := #[
  Int.negSucc 7, Int.negSucc 39, 32, 16, 0, 0, 0, 0,
  8, 24, Int.negSucc 31, 0, 0, 0, 0, 0,
  10, 10, 6, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1,
  6, 6, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 2,
  Int.negSucc 1, 1, Int.negSucc 0, 0, 1, 0, 0, Int.negSucc 0,
  Int.negSucc 1, 1, Int.negSucc 0, 0, 1, 0, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 1, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, Int.negSucc 1, 0
]

private def linear8Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 5, 2, 2, 2, 6, Int.negSucc 1, Int.negSucc 1,
  10, Int.negSucc 1, Int.negSucc 3, Int.negSucc 7, 6, Int.negSucc 5, Int.negSucc 3, Int.negSucc 7,
  6, Int.negSucc 5, 0, 4, Int.negSucc 5, 6, 0, Int.negSucc 3,
  4, Int.negSucc 3, 8, 0, 4, Int.negSucc 3, 8, 0,
  2, 0, Int.negSucc 0, 1, 2, 0, Int.negSucc 0, 1,
  0, 0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0
]

private def linear8Chunk7 : Array Int := #[
  Int.negSucc 0, Int.negSucc 2, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  1, 3, 2, 2, 0, 1, 1, 1,
  32, Int.negSucc 7, 8, 16, 0, 0, 0, 0,
  16, Int.negSucc 7, 8, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, 10, 10, 6, Int.negSucc 5,
  6, 6, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 2,
  0, 1, 0, 1, 6, 3, 1, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 5, Int.negSucc 2, Int.negSucc 0, 0
]

private def linear8Chunk8 : Array Int := #[
  0, 0, 2, 4, 0, 0, 0, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, 0, 0,
  0, 8, 0, 8, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 4, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 1, 6, 4, 0, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  Int.negSucc 1, 2, 4, Int.negSucc 3, 0, 0, Int.negSucc 3, 4,
  Int.negSucc 5, 6, 0, Int.negSucc 7, 0, 0, 0, 0
]

private def linear8Chunk9 : Array Int := #[
  Int.negSucc 0, 1, 2, 0, 1, Int.negSucc 0, Int.negSucc 1, 0,
  Int.negSucc 0, 1, 0, 0, Int.negSucc 0, 1, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, 0, 1, 1,
  1, 1, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  8, Int.negSucc 15, 16, Int.negSucc 7, 0, 0, 0, 0,
  8, 0, 0, Int.negSucc 7, 0, 0, 0, 0,
  Int.negSucc 1, 2, Int.negSucc 9, 0, Int.negSucc 1, 2, Int.negSucc 1, 0,
  2, Int.negSucc 1, 6, 0, 2, Int.negSucc 1, 6, 0
]

private def linear8Chunk10 : Array Int := #[
  2, 0, Int.negSucc 1, 0, 2, 0, Int.negSucc 1, 0,
  5, 4, 0, Int.negSucc 0, Int.negSucc 4, Int.negSucc 3, 0, 1,
  Int.negSucc 3, 0, 0, 4, Int.negSucc 3, 0, 0, 4,
  0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7, 0,
  Int.negSucc 3, 1, Int.negSucc 3, 1, Int.negSucc 1, Int.negSucc 0, 2, 1,
  2, Int.negSucc 0, 2, Int.negSucc 0, 0, Int.negSucc 0, 0, 1,
  0, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1, 0, 0
]

private def linear8Chunk11 : Array Int := #[
  Int.negSucc 7, 8, Int.negSucc 7, 8, 0, 0, 0, 0,
  16, Int.negSucc 15, 16, 0, 8, 8, Int.negSucc 7, 8,
  6, 6, Int.negSucc 9, 10, 2, 2, 2, Int.negSucc 1,
  2, 2, Int.negSucc 5, 6, Int.negSucc 1, Int.negSucc 1, 6, Int.negSucc 5,
  Int.negSucc 1, 1, Int.negSucc 0, 0, Int.negSucc 0, 0, 0, 1,
  2, Int.negSucc 0, 1, 0, 1, 0, 0, Int.negSucc 0,
  2, Int.negSucc 1, 4, Int.negSucc 1, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, Int.negSucc 1, 0, 0, 0, 0
]

private def linear8Chunk12 : Array Int := #[
  Int.negSucc 3, 4, Int.negSucc 3, 4, 4, Int.negSucc 3, Int.negSucc 3, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, Int.negSucc 0, 5, 4, 0, Int.negSucc 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  4, Int.negSucc 3, 2, Int.negSucc 1, 4, Int.negSucc 3, 2, Int.negSucc 1,
  Int.negSucc 7, Int.negSucc 7, 14, Int.negSucc 21, Int.negSucc 15, 0, Int.negSucc 1, Int.negSucc 21,
  6, Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 1, 2, 6, 6, Int.negSucc 1, 2, 6, 6
]

private def linear8Chunk13 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, 5, 4, 0, Int.negSucc 0,
  Int.negSucc 0, 0, 1, 0, 5, 4, 0, Int.negSucc 0,
  0, 0, 0, 0, 10, Int.negSucc 9, 6, 4,
  0, 0, 0, 0, Int.negSucc 5, 6, Int.negSucc 5, 0,
  0, 0, 0, 0, Int.negSucc 7, 0, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 5, 6, 6, 2, 4, 4, 8, Int.negSucc 3,
  6, Int.negSucc 5, Int.negSucc 1, Int.negSucc 5, 8, 0, 4, Int.negSucc 7
]

private def linear8Chunk14 : Array Int := #[
  0, 0, Int.negSucc 3, 4, Int.negSucc 13, 14, Int.negSucc 11, Int.negSucc 3,
  0, 0, 8, Int.negSucc 7, 10, Int.negSucc 9, 8, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, 6, Int.negSucc 9, Int.negSucc 9,
  2, Int.negSucc 1, 6, 6, 2, Int.negSucc 1, 6, 6,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 4, Int.negSucc 3, 0, 1,
  1, 0, Int.negSucc 0, 0, 5, 4, 0, Int.negSucc 0,
  0, 0, Int.negSucc 3, Int.negSucc 1, 0, 0, 0, 0,
  0, 0, 0, 2, 0, 0, 0, 0
]

private def linear8Chunk15 : Array Int := #[
  Int.negSucc 1, 2, Int.negSucc 9, 0, 2, Int.negSucc 1, 2, 0,
  2, Int.negSucc 1, 6, 0, Int.negSucc 1, 2, Int.negSucc 5, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  6, 3, 1, 0, 6, 3, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, 4,
  8, 4, 8, 4, Int.negSucc 3, 0, 4, 0,
  0, 4, 0, 4, Int.negSucc 3, 0, 4, 0
]

private def linear8Chunk16 : Array Int := #[
  Int.negSucc 3, 0, Int.negSucc 1, 2, 4, 0, 0, 0,
  Int.negSucc 3, 0, Int.negSucc 1, 2, 0, 4, 0, 0,
  0, 0, 0, 0, Int.negSucc 1, 2, 0, 0,
  0, 0, 0, 0, 2, Int.negSucc 1, 0, 0,
  Int.negSucc 0, 1, 0, 2, 1, Int.negSucc 0, 0, Int.negSucc 1,
  Int.negSucc 0, 1, 0, 0, Int.negSucc 0, 1, 0, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, 1, 3, 3,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, 1, 3, 3
]

private def linear8Chunk17 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, Int.negSucc 7, 32, Int.negSucc 15,
  0, 0, 0, 0, 8, 24, Int.negSucc 31, 0,
  2, Int.negSucc 1, 6, 6, Int.negSucc 1, 2, Int.negSucc 5, Int.negSucc 5,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, 2, 2, 2,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  2, 0, Int.negSucc 1, Int.negSucc 1, 2, 0, Int.negSucc 1, Int.negSucc 1,
  0, 0, 0, 2, 0, 0, 0, Int.negSucc 1,
  0, 0, 4, 0, 0, 0, 4, 0
]

private def linear8Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 2, Int.negSucc 1, Int.negSucc 1, 2, 2, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 1, 6, 8, 4, 6, Int.negSucc 1, Int.negSucc 7, Int.negSucc 3,
  0, 0, 0, 4, 0, 0, 0, Int.negSucc 3,
  2, Int.negSucc 1, 0, 0, 2, Int.negSucc 1, 0, 0,
  2, Int.negSucc 1, 6, 6, 2, Int.negSucc 1, 6, 6,
  Int.negSucc 1, 2, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]

private def linear8Chunk19 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, Int.negSucc 1, 0, 0, 0, 2,
  0, 8, Int.negSucc 1, 2, 0, 0, Int.negSucc 1, 2,
  0, 4, Int.negSucc 1, 2, 0, 4, Int.negSucc 1, 2,
  Int.negSucc 0, 0, 0, 1, Int.negSucc 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear8Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 19, Int.negSucc 3, 0, Int.negSucc 23, Int.negSucc 19, Int.negSucc 3, 0, Int.negSucc 23,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 2, 0, Int.negSucc 3, 2, 2, 0, 4,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  4, Int.negSucc 3, 4, 0, 4, Int.negSucc 3, 4, 0,
  2, Int.negSucc 1, 0, 0, Int.negSucc 1, 2, 0, 0
]

private def linear8Chunk21 : Array Int := #[
  Int.negSucc 3, 4, 8, 8, 4, Int.negSucc 3, Int.negSucc 7, Int.negSucc 7,
  0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, Int.negSucc 3, Int.negSucc 3,
  Int.negSucc 0, 0, 0, 0, 1, 0, 0, 0,
  0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0,
  6, Int.negSucc 5, 6, 0, Int.negSucc 5, 6, Int.negSucc 5, 0,
  Int.negSucc 3, 4, 0, Int.negSucc 3, Int.negSucc 3, 4, 0, Int.negSucc 3,
  Int.negSucc 1, 2, 0, 4, Int.negSucc 1, 2, 0, Int.negSucc 3,
  Int.negSucc 1, 2, 0, 0, Int.negSucc 1, 2, 0, 0
]

private def linear8Chunk22 : Array Int := #[
  0, Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0,
  1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 3, Int.negSucc 11, 16, 0, Int.negSucc 3, Int.negSucc 11, 16, 0,
  0, Int.negSucc 7, 0, 8, 0, 8, 0, Int.negSucc 7,
  0, 8, Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1,
  0, 4, Int.negSucc 1, 2, 0, Int.negSucc 3, 2, Int.negSucc 1,
  Int.negSucc 1, 1, Int.negSucc 0, 0, 2, Int.negSucc 0, 1, 0,
  2, 0, 0, Int.negSucc 1, 2, 0, 0, Int.negSucc 1
]

private def linear8Chunk23 : Array Int := #[
  20, 4, 0, 24, Int.negSucc 19, Int.negSucc 3, 0, Int.negSucc 23,
  8, 0, 8, 0, 8, 0, 8, 0,
  0, 4, 0, 4, Int.negSucc 3, Int.negSucc 7, 4, 8,
  0, Int.negSucc 3, 0, Int.negSucc 3, 4, 0, Int.negSucc 3, 0,
  0, 4, 0, 0, 10, 6, 2, Int.negSucc 1,
  Int.negSucc 3, 0, 0, 0, Int.negSucc 9, Int.negSucc 5, Int.negSucc 1, 2,
  Int.negSucc 1, 2, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, 0, 0, 0, 0, 0
]

private def linear8Chunk24 : Array Int := #[
  0, 0, Int.negSucc 3, 4, 0, 0, 4, Int.negSucc 3,
  Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 7,
  1, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, Int.negSucc 1, Int.negSucc 1, 2, 0, Int.negSucc 1,
  4, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, 4, 4, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear8Chunk25 : Array Int := #[
  Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0,
  2, Int.negSucc 0, 1, 0, 6, 3, 1, 0,
  4, Int.negSucc 3, Int.negSucc 1, 2, Int.negSucc 3, 4, 2, Int.negSucc 1,
  8, 8, Int.negSucc 13, 6, 0, Int.negSucc 15, 14, 10,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 5, Int.negSucc 3, 0, 2, Int.negSucc 1, Int.negSucc 3, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2
]

private def linear8Chunk26 : Array Int := #[
  Int.negSucc 1, 2, Int.negSucc 3, 0, Int.negSucc 1, 2, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  6, Int.negSucc 5, 10, 10, Int.negSucc 1, 2, 2, 2,
  2, Int.negSucc 1, 6, 6, 2, Int.negSucc 1, 6, 6,
  Int.negSucc 0, 0, 0, 1, 0, 1, 1, 0,
  Int.negSucc 0, 0, 0, 1, 0, 1, 1, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 1
]

private def linear8Chunk27 : Array Int := #[
  0, 2, Int.negSucc 0, 1, 0, 2, Int.negSucc 0, 1,
  0, 0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 4, 5, 5,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 4, 5, 5,
  0, 0, 0, 0, Int.negSucc 23, Int.negSucc 7, 16, Int.negSucc 47,
  0, 0, 0, 0, 40, 8, 0, 48,
  Int.negSucc 0, 4, Int.negSucc 0, 4, 1, 2, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 0, 2, Int.negSucc 0, 2, Int.negSucc 0, 0, 1, 0
]

private def linear8Chunk28 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0,
  8, Int.negSucc 7, 8, Int.negSucc 7, 0, 0, Int.negSucc 39, 40,
  0, 0, 0, Int.negSucc 15, Int.negSucc 7, Int.negSucc 7, 32, Int.negSucc 31,
  0, 6, Int.negSucc 0, 1, 0, 6, Int.negSucc 0, 1,
  0, Int.negSucc 7, 1, Int.negSucc 0, 0, 8, Int.negSucc 0, 1,
  Int.negSucc 0, 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  1, 0, 0, 0, 0, 1, 0, 0
]

private def linear8Chunk29 : Array Int := #[
  56, 8, 16, 48, 0, 0, 0, 0,
  Int.negSucc 39, Int.negSucc 7, 0, Int.negSucc 47, 0, 0, 0, 0,
  4, Int.negSucc 3, 4, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 1, Int.negSucc 0, 0, 6, 3, 1, 0,
  1, Int.negSucc 0, 0, Int.negSucc 1, 1, Int.negSucc 0, 0, Int.negSucc 1,
  8, 8, Int.negSucc 9, 18, Int.negSucc 15, 0, 2, Int.negSucc 25,
  4, 4, 10, Int.negSucc 1, 12, Int.negSucc 3, Int.negSucc 1, 10
]

private def linear8Chunk30 : Array Int := #[
  Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, 6, Int.negSucc 5, Int.negSucc 9, Int.negSucc 9,
  2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5,
  Int.negSucc 0, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0, 0,
  1, 0, 0, Int.negSucc 0, 0, 1, 1, 0,
  10, Int.negSucc 9, 6, 4, 0, 0, 0, 0,
  6, Int.negSucc 5, 6, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 0, 4, 2, Int.negSucc 1, 0, 4,
  Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1, 0, 0
]

private def linear8Chunk31 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 1, Int.negSucc 0, 0, Int.negSucc 1, 1, Int.negSucc 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 11, 16, 0, 4, 12, Int.negSucc 15, 0,
  Int.negSucc 0, 0, Int.negSucc 0, 1, Int.negSucc 0, 0, Int.negSucc 0, 1,
  Int.negSucc 0, 0, 1, Int.negSucc 0, 1, 0, Int.negSucc 0, 1,
  0, 1, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, 1, 0, 0, 0
]

private def linear8Chunk32 : Array Int := #[
  0, 0, 0, 0, 0, Int.negSucc 7, 8, Int.negSucc 15,
  0, 0, 0, 0, 16, Int.negSucc 7, 8, 0,
  0, 1, 0, 1, 2, Int.negSucc 0, Int.negSucc 1, 1,
  Int.negSucc 1, 1, Int.negSucc 1, 1, 0, 1, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 1, 1, 1,
  0, 0, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  8, 8, Int.negSucc 7, 8, Int.negSucc 15, 16, Int.negSucc 15, 0,
  0, 0, 0, 0, 8, Int.negSucc 7, 8, Int.negSucc 7
]

private def linear8Chunk33 : Array Int := #[
  0, 0, Int.negSucc 3, 4, 0, 0, Int.negSucc 3, 4,
  Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 7, 4, 4, Int.negSucc 7, 8,
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 1, 0, 0,
  Int.negSucc 1, 2, 0, Int.negSucc 1, Int.negSucc 1, 2, 0, Int.negSucc 1,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 4, Int.negSucc 3, 4, 0,
  6, 6, 2, Int.negSucc 1, 6, 6, 2, Int.negSucc 1,
  2, 2, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1
]

private def linear8Chunk34 : Array Int := #[
  0, 2, 2, 2, 0, 2, 2, 2,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, 4,
  14, 0, 2, Int.negSucc 1, 6, 0, 2, Int.negSucc 1,
  Int.negSucc 9, 0, Int.negSucc 1, 2, Int.negSucc 9, 0, Int.negSucc 1, 2,
  5, 4, 0, Int.negSucc 0, 5, 4, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear8Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  8, Int.negSucc 3, 4, 0, 8, Int.negSucc 3, 4, 0,
  1, 0, 1, 0, Int.negSucc 0, 2, 1, Int.negSucc 1,
  Int.negSucc 0, 2, Int.negSucc 0, 2, Int.negSucc 0, 0, 1, 0,
  Int.negSucc 0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  8, 8, Int.negSucc 31, 32, 0, 0, 0, Int.negSucc 15,
  0, 0, 40, Int.negSucc 39, 8, Int.negSucc 7, 8, Int.negSucc 7
]

def linearAt8 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear8Chunk0
    | 1 => linear8Chunk1
    | 2 => linear8Chunk2
    | 3 => linear8Chunk3
    | 4 => linear8Chunk4
    | 5 => linear8Chunk5
    | 6 => linear8Chunk6
    | 7 => linear8Chunk7
    | 8 => linear8Chunk8
    | 9 => linear8Chunk9
    | 10 => linear8Chunk10
    | 11 => linear8Chunk11
    | 12 => linear8Chunk12
    | 13 => linear8Chunk13
    | 14 => linear8Chunk14
    | 15 => linear8Chunk15
    | 16 => linear8Chunk16
    | 17 => linear8Chunk17
    | 18 => linear8Chunk18
    | 19 => linear8Chunk19
    | 20 => linear8Chunk20
    | 21 => linear8Chunk21
    | 22 => linear8Chunk22
    | 23 => linear8Chunk23
    | 24 => linear8Chunk24
    | 25 => linear8Chunk25
    | 26 => linear8Chunk26
    | 27 => linear8Chunk27
    | 28 => linear8Chunk28
    | 29 => linear8Chunk29
    | 30 => linear8Chunk30
    | 31 => linear8Chunk31
    | 32 => linear8Chunk32
    | 33 => linear8Chunk33
    | 34 => linear8Chunk34
    | 35 => linear8Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
