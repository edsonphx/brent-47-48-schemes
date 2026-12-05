import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear1Chunk0 : Array Int := #[
  10, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 6, Int.negSucc 1, Int.negSucc 1, 2,
  Int.negSucc 5, 2, 2, Int.negSucc 1, 2, 2, 2, 6,
  Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 0, 1, Int.negSucc 0, 0, 0, 1, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 6, 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0, 0,
  4, Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2, 0,
  0, 2, 2, 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0
]

private def linear1Chunk1 : Array Int := #[
  0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, 1,
  Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, Int.negSucc 7, 0, 4, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, 0, 4, Int.negSucc 0, 1, 0, Int.negSucc 1, 1,
  1, 0, Int.negSucc 1, 1, 1, 0, 0, 1,
  0, 0, 1, Int.negSucc 0, 0, Int.negSucc 0, 0, 0,
  0, 0, 1, Int.negSucc 0, 0, Int.negSucc 0, 0, 0
]

private def linear1Chunk2 : Array Int := #[
  0, 0, 0, 0, 8, 16, Int.negSucc 15, Int.negSucc 7,
  0, 0, 0, 0, 8, 0, 0, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 0, 4, 0, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk3 : Array Int := #[
  Int.negSucc 3, Int.negSucc 7, Int.negSucc 7, 12, 0, 4, 4, Int.negSucc 7,
  0, Int.negSucc 3, Int.negSucc 3, 8, 4, 0, 0, 4,
  Int.negSucc 0, 0, 2, 0, Int.negSucc 0, 0, 2, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 2, 0, 4, 2, 2, 0, 0,
  Int.negSucc 3, 0, 8, Int.negSucc 3, 0, Int.negSucc 3, Int.negSucc 3, 0,
  0, Int.negSucc 3, Int.negSucc 3, 0, 4, 8, 0, 4
]

private def linear1Chunk4 : Array Int := #[
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 1, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 1, 0,
  0, 0, 0, 0, 6, Int.negSucc 1, 4, 0,
  0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, Int.negSucc 0, Int.negSucc 0, 3, 0, 1, 1, Int.negSucc 0,
  0, 1, 1, Int.negSucc 0, 0, 1, 1, 1,
  0, Int.negSucc 0, 0, 0, 0, 0, 1, Int.negSucc 0,
  0, 1, 0, 0, 0, 0, Int.negSucc 0, 1
]

private def linear1Chunk5 : Array Int := #[
  Int.negSucc 7, 24, 0, Int.negSucc 15, 0, 0, 0, 0,
  8, Int.negSucc 7, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 7, Int.negSucc 7, 12, 0, 4, 4, Int.negSucc 7,
  0, Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 3, 0, 0, Int.negSucc 3,
  0, Int.negSucc 0, 1, 0, Int.negSucc 0, 0, 0, 1,
  0, Int.negSucc 0, 1, 0, Int.negSucc 0, 0, 0, 1,
  0, 0, 0, 0, 2, 2, 0, 4,
  0, 0, 0, 0, 2, 2, 0, 0
]

private def linear1Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 1, 1, 0, Int.negSucc 1, 1, 1, 0,
  Int.negSucc 1, 1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0
]

private def linear1Chunk7 : Array Int := #[
  0, 0, Int.negSucc 0, 1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 1, Int.negSucc 0, 0, 1, 1, 1,
  16, 8, 8, 16, 0, 0, 0, 0,
  0, 8, 8, 0, 0, 0, 0, 0,
  0, 4, 4, Int.negSucc 7, 4, 0, 0, 4,
  4, 0, 0, 4, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 1, 0,
  0, 1, 0, 1, 0, 1, Int.negSucc 0, 0
]

private def linear1Chunk8 : Array Int := #[
  Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 3, 0, 0, 0, 0,
  2, 2, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 2, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk9 : Array Int := #[
  1, 0, Int.negSucc 3, 1, Int.negSucc 0, 0, 2, Int.negSucc 0,
  1, 0, Int.negSucc 1, 1, 1, 0, 0, 1,
  0, 0, Int.negSucc 0, 1, Int.negSucc 0, 0, 1, 1,
  0, 0, 1, Int.negSucc 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 7, Int.negSucc 15, 16, 8, 0, 0, 0, 0,
  Int.negSucc 7, 0, 0, 8, 0, 0, 0, 0,
  2, 0, Int.negSucc 3, 2, 2, 0, 0, 2,
  Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 1
]

private def linear1Chunk10 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, 1, 0, Int.negSucc 0, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 1, 0, 0, 1,
  4, 8, Int.negSucc 7, Int.negSucc 3, 4, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk11 : Array Int := #[
  0, 0, 0, 0, 0, 0, 8, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 8, Int.negSucc 7,
  Int.negSucc 7, Int.negSucc 3, 12, Int.negSucc 7, 4, 0, Int.negSucc 7, 4,
  Int.negSucc 3, 0, 8, Int.negSucc 3, 0, Int.negSucc 3, Int.negSucc 3, 0,
  0, Int.negSucc 0, 1, 0, Int.negSucc 0, 0, 0, 1,
  0, 1, Int.negSucc 0, 0, 1, 0, 0, Int.negSucc 0,
  6, Int.negSucc 1, 4, 0, 0, 0, 0, 0,
  2, 2, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk12 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 0, 4, 0, 4, 0, 4, 0,
  8, Int.negSucc 3, Int.negSucc 3, 0, 4, 0, 0, 4,
  Int.negSucc 3, 0, 0, Int.negSucc 3, 0, Int.negSucc 3, Int.negSucc 3, Int.negSucc 7
]

private def linear1Chunk13 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 0, Int.negSucc 0,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 0, Int.negSucc 0,
  0, 0, 0, 0, 2, Int.negSucc 5, 0, 4,
  0, 0, 0, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk14 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 7, 0, 4, 0, Int.negSucc 3, Int.negSucc 3, 0,
  0, 4, 4, 0, 4, 0, 8, 4,
  1, 0, Int.negSucc 0, 0, 1, 0, 0, 1,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 0, Int.negSucc 0,
  Int.negSucc 1, Int.negSucc 1, 4, 0, 0, 0, 0, 0,
  2, 2, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk15 : Array Int := #[
  2, 0, Int.negSucc 3, 2, Int.negSucc 1, 0, 0, Int.negSucc 1,
  Int.negSucc 1, 0, 0, Int.negSucc 1, 2, 0, 4, 2,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0,
  0, Int.negSucc 0, 1, 0, 0, Int.negSucc 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 7, 8, 4, 4, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk16 : Array Int := #[
  Int.negSucc 1, Int.negSucc 1, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, 2,
  0, 1, 1, Int.negSucc 1, 0, 1, 1, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 2, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 2, 0
]

private def linear1Chunk17 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 7, 24, 0, Int.negSucc 15,
  0, 0, 0, 0, 8, Int.negSucc 7, 0, 0,
  Int.negSucc 7, 12, Int.negSucc 3, Int.negSucc 7, 4, Int.negSucc 7, 0, 4,
  Int.negSucc 3, 8, 0, Int.negSucc 3, 0, 4, 4, 0,
  1, 0, Int.negSucc 1, 0, Int.negSucc 0, 0, 2, 0,
  Int.negSucc 0, 0, 1, 1, 1, 0, Int.negSucc 0, Int.negSucc 0,
  2, 2, Int.negSucc 3, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 8, 0, Int.negSucc 3, 0, 4, 4, 0,
  0, 4, 4, 0, Int.negSucc 3, 0, Int.negSucc 7, Int.negSucc 3
]

private def linear1Chunk19 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 1, 0, 0, Int.negSucc 0, Int.negSucc 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 4, 0, 2, 2, 0, 0,
  2, Int.negSucc 5, 0, 2, 2, Int.negSucc 1, 0, 2,
  2, Int.negSucc 1, 0, 2, 2, 2, 0, 2,
  Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0
]

private def linear1Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  12, Int.negSucc 3, 8, 0, 4, Int.negSucc 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk21 : Array Int := #[
  Int.negSucc 9, 6, 6, 2, 6, Int.negSucc 1, Int.negSucc 1, 2,
  6, Int.negSucc 1, Int.negSucc 1, 2, 2, 2, 2, 6,
  0, 0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0,
  0, 1, 0, 0, 0, Int.negSucc 0, 0, 0,
  2, Int.negSucc 5, 0, 4, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 2, 2, Int.negSucc 5, 0, 2, 2, Int.negSucc 1,
  0, 2, 2, Int.negSucc 1, 0, 2, 2, 2
]

private def linear1Chunk22 : Array Int := #[
  0, 1, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  1, 0, 0, 1, Int.negSucc 0, 0, 0, Int.negSucc 0,
  Int.negSucc 3, 12, 0, Int.negSucc 7, Int.negSucc 3, 4, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 5, 0, 2, Int.negSucc 1, 2, 0, Int.negSucc 1,
  2, Int.negSucc 1, 0, 2, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 1,
  0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0, 0,
  Int.negSucc 0, 0, 0, 1, 1, 0, 0, Int.negSucc 0
]

private def linear1Chunk23 : Array Int := #[
  Int.negSucc 11, 4, Int.negSucc 7, 0, 4, Int.negSucc 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk24 : Array Int := #[
  Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, 2,
  2, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1,
  0, 0, 1, Int.negSucc 0, 0, 0, 1, Int.negSucc 0,
  0, Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  6, Int.negSucc 1, 4, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk25 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 0, 4, 0, 4, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk26 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, 12, Int.negSucc 3, Int.negSucc 7, Int.negSucc 3, 8, 0, Int.negSucc 3,
  Int.negSucc 3, 8, 0, Int.negSucc 3, 0, 4, 4, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 4, 0,
  0, 0, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0
]

private def linear1Chunk27 : Array Int := #[
  1, Int.negSucc 3, 0, 1, 1, Int.negSucc 1, 0, 1,
  1, Int.negSucc 1, 0, 1, Int.negSucc 0, 0, 0, Int.negSucc 0,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 1, 0, 2,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 1, 0, 2,
  0, 0, 0, 0, 24, Int.negSucc 7, 16, 0,
  0, 0, 0, 0, Int.negSucc 7, 8, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk28 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, Int.negSucc 2, 0, 1, 1, Int.negSucc 0, 0, 1,
  Int.negSucc 0, 1, 0, Int.negSucc 0, 1, 1, 0, 1,
  1, 0, 0, 0, 0, 0, Int.negSucc 0, 1,
  Int.negSucc 0, 0, 0, 0, 0, 0, 1, Int.negSucc 0
]

private def linear1Chunk29 : Array Int := #[
  Int.negSucc 23, 8, Int.negSucc 15, 0, 0, 0, 0, 0,
  8, Int.negSucc 7, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 0, Int.negSucc 3, 0, 4, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear1Chunk30 : Array Int := #[
  12, Int.negSucc 7, Int.negSucc 7, Int.negSucc 3, 8, Int.negSucc 3, Int.negSucc 3, 0,
  8, Int.negSucc 3, Int.negSucc 3, 0, 4, 0, 0, 4,
  Int.negSucc 0, 0, 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  1, 0, 0, 1, 0, 1, 1, 0,
  2, Int.negSucc 5, 0, 4, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 0, 0, 0, 0,
  0, 2, 2, Int.negSucc 5, 0, Int.negSucc 1, Int.negSucc 1, 2,
  0, 2, 2, Int.negSucc 1, 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]

private def linear1Chunk31 : Array Int := #[
  Int.negSucc 0, 0, 0, 1, Int.negSucc 0, 0, 0, 1,
  0, Int.negSucc 0, 1, 0, 0, Int.negSucc 0, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 12, 0, Int.negSucc 7, 4, Int.negSucc 3, 0, 0,
  Int.negSucc 3, 1, 1, 0, Int.negSucc 1, 1, 1, 0,
  2, Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0,
  0, 0, 1, Int.negSucc 0, Int.negSucc 0, 0, 0, 0,
  0, 0, 1, Int.negSucc 0, Int.negSucc 0, 0, 0, 0
]

private def linear1Chunk32 : Array Int := #[
  0, 0, 0, 0, 16, 8, 8, 16,
  0, 0, 0, 0, 0, 8, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8, Int.negSucc 7, 0, 0, 0, 0,
  0, 0, 8, Int.negSucc 7, 0, 0, 0, 0
]

private def linear1Chunk33 : Array Int := #[
  Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5, Int.negSucc 1, 2, 6, Int.negSucc 1,
  2, Int.negSucc 1, Int.negSucc 5, 2, 2, 6, 2, 2,
  1, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 0, Int.negSucc 0, 1, 0, 0, 1, Int.negSucc 0,
  6, Int.negSucc 1, 4, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, Int.negSucc 3, 8, 4, 0, 0, 4,
  4, 0, 0, 4, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 0
]

private def linear1Chunk34 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 1, 1, 1,
  0, Int.negSucc 0, Int.negSucc 1, 0, 0, 1, 2, 0,
  2, 2, 0, 4, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0,
  0, 2, 2, 0, 4, 2, 2, 0,
  Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 1, 0
]

private def linear1Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  8, 4, 4, 8, 0, 4, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

def linearAt1 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear1Chunk0
    | 1 => linear1Chunk1
    | 2 => linear1Chunk2
    | 3 => linear1Chunk3
    | 4 => linear1Chunk4
    | 5 => linear1Chunk5
    | 6 => linear1Chunk6
    | 7 => linear1Chunk7
    | 8 => linear1Chunk8
    | 9 => linear1Chunk9
    | 10 => linear1Chunk10
    | 11 => linear1Chunk11
    | 12 => linear1Chunk12
    | 13 => linear1Chunk13
    | 14 => linear1Chunk14
    | 15 => linear1Chunk15
    | 16 => linear1Chunk16
    | 17 => linear1Chunk17
    | 18 => linear1Chunk18
    | 19 => linear1Chunk19
    | 20 => linear1Chunk20
    | 21 => linear1Chunk21
    | 22 => linear1Chunk22
    | 23 => linear1Chunk23
    | 24 => linear1Chunk24
    | 25 => linear1Chunk25
    | 26 => linear1Chunk26
    | 27 => linear1Chunk27
    | 28 => linear1Chunk28
    | 29 => linear1Chunk29
    | 30 => linear1Chunk30
    | 31 => linear1Chunk31
    | 32 => linear1Chunk32
    | 33 => linear1Chunk33
    | 34 => linear1Chunk34
    | 35 => linear1Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
