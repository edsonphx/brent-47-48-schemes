import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear3Chunk0 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 5, 0, 0, 0, 6, 0, 0, 0,
  6, 0, 0, 0, Int.negSucc 5, 0, 0, 0
]

private def linear3Chunk1 : Array Int := #[
  Int.negSucc 2, Int.negSucc 2, 0, 0, 3, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk2 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 1, 1, 1,
  3, 2, 2, Int.negSucc 0, Int.negSucc 0, 0, 0, 3,
  0, 0, 6, Int.negSucc 5, 0, 0, 6, Int.negSucc 5,
  0, 0, Int.negSucc 5, 6, 0, 0, Int.negSucc 5, 6
]

private def linear3Chunk3 : Array Int := #[
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, 4, 4, 4, Int.negSucc 3,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk4 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 4, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, Int.negSucc 3, 4, 0, Int.negSucc 3,
  0, 0, 0, 3, 0, 0, 0, Int.negSucc 2,
  0, 0, 0, Int.negSucc 2, 0, 0, 0, Int.negSucc 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk5 : Array Int := #[
  0, 24, Int.negSucc 23, 0, 0, 0, 0, 0,
  0, Int.negSucc 23, 24, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 4, 0
]

private def linear3Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 2, 2, 2, 2, Int.negSucc 1, Int.negSucc 1,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  2, Int.negSucc 1, 0, 0, Int.negSucc 1, 2, 4, Int.negSucc 3,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk7 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 3, 3, 0, 0
]

private def linear3Chunk8 : Array Int := #[
  0, 0, Int.negSucc 3, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 1, 2, 2, 2,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0
]

private def linear3Chunk9 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, 0, 0, 0, 2, 0,
  0, 0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0
]

private def linear3Chunk10 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 2, Int.negSucc 0, 0, 2, 3, 1, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, 2, 1,
  0, 1, 0, 1, 0, Int.negSucc 0, 0, 1,
  0, 0, 0, 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0
]

private def linear3Chunk11 : Array Int := #[
  Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7, 8, 8, 0, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 7, 8,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 0, 0, 0, 0
]

private def linear3Chunk12 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 0, 0, Int.negSucc 1, 1, Int.negSucc 2, Int.negSucc 1, 0, 3,
  Int.negSucc 0, 1, 1, 1, Int.negSucc 0, 1, 1, 1,
  0, 0, 6, Int.negSucc 5, 0, 0, 6, Int.negSucc 5,
  0, 0, Int.negSucc 5, 6, 0, 0, Int.negSucc 5, 6,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk13 : Array Int := #[
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 0, 0, 2,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, 0, Int.negSucc 1, 6,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 3, 0, Int.negSucc 1, 6
]

private def linear3Chunk14 : Array Int := #[
  0, 0, 4, Int.negSucc 3, 4, Int.negSucc 3, 4, 0,
  0, 0, Int.negSucc 3, 4, Int.negSucc 3, 4, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3, 1, 0, Int.negSucc 1,
  0, 0, 0, 0, Int.negSucc 2, Int.negSucc 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk15 : Array Int := #[
  0, 0, 6, 0, 0, 0, Int.negSucc 5, 0,
  0, 0, Int.negSucc 5, 0, 0, 0, 6, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 2, Int.negSucc 2, 0, 0, Int.negSucc 2, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk16 : Array Int := #[
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 3, 0, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, 0, 3, 0, Int.negSucc 2, Int.negSucc 2
]

private def linear3Chunk17 : Array Int := #[
  0, 0, 0, 0, 0, 24, Int.negSucc 23, 0,
  0, 0, 0, 0, 0, Int.negSucc 23, 24, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 2, 2, Int.negSucc 1, Int.negSucc 1, 2, 2,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2,
  Int.negSucc 5, 2, Int.negSucc 3, Int.negSucc 3, 6, Int.negSucc 1, 4, 4,
  Int.negSucc 1, 2, 4, Int.negSucc 3, Int.negSucc 1, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk19 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0, 0,
  0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0, 0,
  2, 0, 0, Int.negSucc 1, 2, 0, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  12, 0, 0, 12, 12, 0, 0, 12,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  Int.negSucc 1, 2, 4, Int.negSucc 3, 2, Int.negSucc 1, 0, 0
]

private def linear3Chunk21 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3
]

private def linear3Chunk22 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 0, 0, 2, 2, 0, 0, Int.negSucc 1,
  0, 12, Int.negSucc 11, 0, 0, 12, Int.negSucc 11, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk23 : Array Int := #[
  Int.negSucc 11, 0, 0, Int.negSucc 11, 12, 0, 0, 12,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 2, 2, 2, Int.negSucc 7, Int.negSucc 3, 2, 2,
  Int.negSucc 1, 2, 2, 2, 8, 4, Int.negSucc 1, Int.negSucc 1,
  0, 0, Int.negSucc 3, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, 0, 0
]

private def linear3Chunk24 : Array Int := #[
  Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, 4, 4, Int.negSucc 3, 4,
  4, 4, Int.negSucc 3, 4, 4, 4, Int.negSucc 3, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk25 : Array Int := #[
  1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, 1, 1, 2, Int.negSucc 3, Int.negSucc 2, Int.negSucc 0, 0,
  0, 0, Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1,
  0, Int.negSucc 7, 10, Int.negSucc 1, 0, 8, Int.negSucc 9, 2,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  2, 2, 2, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1
]

private def linear3Chunk26 : Array Int := #[
  Int.negSucc 1, 2, 4, Int.negSucc 3, Int.negSucc 1, 2, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, Int.negSucc 1, 0, 0, 0, 0,
  2, 0, 0, Int.negSucc 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk27 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, 0, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  0, 0, 0, 0, 24, 0, 0, 24,
  0, 0, 0, 0, Int.negSucc 23, 0, 0, Int.negSucc 23,
  Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, 1, 2,
  Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0
]

private def linear3Chunk28 : Array Int := #[
  0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0,
  8, Int.negSucc 7, 8, 8, Int.negSucc 7, Int.negSucc 7, 24, Int.negSucc 23,
  0, 0, 0, 0, 0, 0, Int.negSucc 15, 16,
  0, Int.negSucc 2, 0, 0, 0, Int.negSucc 2, 0, 0,
  0, 3, 0, 0, 0, Int.negSucc 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk29 : Array Int := #[
  Int.negSucc 23, 0, 0, Int.negSucc 23, 0, 0, 0, 0,
  24, 0, 0, 24, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, Int.negSucc 0, Int.negSucc 0, 0,
  Int.negSucc 0, 1, 1, 1, 1, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 7, 0, 2, Int.negSucc 9, 8, 0, Int.negSucc 1, 10,
  0, 0, Int.negSucc 1, 2, 0, 0, 2, Int.negSucc 1
]

private def linear3Chunk30 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, 0, 0, Int.negSucc 1, 0, 0, 0, 0,
  Int.negSucc 1, 0, 0, 2, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk31 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 12, Int.negSucc 11, 0, 0, Int.negSucc 11, 12, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk32 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, Int.negSucc 1, Int.negSucc 0, 2, 1,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0,
  8, 8, 0, 0, Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7,
  0, 0, Int.negSucc 7, 8, 0, 0, 0, 0
]

private def linear3Chunk33 : Array Int := #[
  Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3,
  4, 4, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 0, 4,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, 4, 4, 4, Int.negSucc 3
]

private def linear3Chunk34 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0, 0,
  2, 0, 0, 0, 2, 0, 0, 0,
  Int.negSucc 2, Int.negSucc 0, 0, 2, Int.negSucc 2, Int.negSucc 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear3Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 2, 1, 2, 1, 2, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, 0, 0,
  0, 1, 1, 1, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, 24, Int.negSucc 23, 8, Int.negSucc 7, 8, 8,
  0, 0, Int.negSucc 15, 16, 0, 0, 0, 0
]

def linearAt3 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear3Chunk0
    | 1 => linear3Chunk1
    | 2 => linear3Chunk2
    | 3 => linear3Chunk3
    | 4 => linear3Chunk4
    | 5 => linear3Chunk5
    | 6 => linear3Chunk6
    | 7 => linear3Chunk7
    | 8 => linear3Chunk8
    | 9 => linear3Chunk9
    | 10 => linear3Chunk10
    | 11 => linear3Chunk11
    | 12 => linear3Chunk12
    | 13 => linear3Chunk13
    | 14 => linear3Chunk14
    | 15 => linear3Chunk15
    | 16 => linear3Chunk16
    | 17 => linear3Chunk17
    | 18 => linear3Chunk18
    | 19 => linear3Chunk19
    | 20 => linear3Chunk20
    | 21 => linear3Chunk21
    | 22 => linear3Chunk22
    | 23 => linear3Chunk23
    | 24 => linear3Chunk24
    | 25 => linear3Chunk25
    | 26 => linear3Chunk26
    | 27 => linear3Chunk27
    | 28 => linear3Chunk28
    | 29 => linear3Chunk29
    | 30 => linear3Chunk30
    | 31 => linear3Chunk31
    | 32 => linear3Chunk32
    | 33 => linear3Chunk33
    | 34 => linear3Chunk34
    | 35 => linear3Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
