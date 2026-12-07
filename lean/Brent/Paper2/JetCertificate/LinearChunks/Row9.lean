import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear9Chunk0 : Array Int := #[
  Int.negSucc 9, 6, 6, 2, Int.negSucc 5, 2, 2, Int.negSucc 1,
  6, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5,
  3, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, Int.negSucc 1, 0, 0, 0, Int.negSucc 1, 0, 0,
  4, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 0, 4,
  4, Int.negSucc 11, 8, 4, 0, 8, Int.negSucc 7, 0,
  Int.negSucc 3, 0, 4, 2, 0, 0, Int.negSucc 3, Int.negSucc 1,
  8, 0, Int.negSucc 3, Int.negSucc 1, 4, 0, 4, 2
]

private def linear9Chunk1 : Array Int := #[
  0, 4, 2, 0, 0, Int.negSucc 3, Int.negSucc 1, 0,
  0, 1, 0, 1, 0, Int.negSucc 0, 0, Int.negSucc 0,
  Int.negSucc 7, 0, 8, 8, 16, 0, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 0, Int.negSucc 3, 2, 0, 1, 2, Int.negSucc 1,
  0, 1, 2, Int.negSucc 1, 0, 1, 0, Int.negSucc 1,
  0, 0, 0, 0, 0, 1, 0, 0,
  0, 0, 0, 0, 0, 1, 0, 0
]

private def linear9Chunk2 : Array Int := #[
  0, 0, 0, 0, 16, Int.negSucc 15, 16, 0,
  0, 0, 0, 0, 16, 0, 0, 0,
  2, 2, 8, 8, 2, 2, 4, 4,
  2, 6, Int.negSucc 19, Int.negSucc 3, 2, 6, Int.negSucc 7, 0,
  1, 2, 1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0,
  Int.negSucc 1, 2, 0, 2, 0, Int.negSucc 3, 0, Int.negSucc 5,
  Int.negSucc 11, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, Int.negSucc 7, 16,
  Int.negSucc 3, Int.negSucc 3, 16, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3
]

private def linear9Chunk3 : Array Int := #[
  14, 18, 18, Int.negSucc 21, Int.negSucc 9, Int.negSucc 13, Int.negSucc 13, 18,
  10, 14, 14, Int.negSucc 17, 6, 10, 10, Int.negSucc 13,
  6, 2, Int.negSucc 7, 0, 6, 2, Int.negSucc 7, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 2, 0, 3, 3,
  0, 0, 0, 4, 0, 0, 0, Int.negSucc 3,
  0, 0, Int.negSucc 7, Int.negSucc 3, 0, 0, Int.negSucc 7, 0,
  6, 2, Int.negSucc 9, 6, Int.negSucc 1, 2, 6, Int.negSucc 1,
  Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1
]

private def linear9Chunk4 : Array Int := #[
  0, 1, 0, 1, 0, 4, 2, 0,
  0, 1, 0, 1, 0, 4, 2, 0,
  0, 0, 0, 0, Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3,
  0, 0, 0, 0, 12, Int.negSucc 3, 0, 4,
  1, 2, 0, Int.negSucc 5, Int.negSucc 0, Int.negSucc 1, 0, 4,
  Int.negSucc 0, Int.negSucc 1, 0, 4, Int.negSucc 0, Int.negSucc 1, 0, 2,
  0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 2, 0, 0, 0, 0, 0, 0
]

private def linear9Chunk5 : Array Int := #[
  16, Int.negSucc 47, 32, 16, 0, 16, 0, Int.negSucc 15,
  Int.negSucc 15, 32, Int.negSucc 31, 0, 0, 16, 0, Int.negSucc 15,
  6, 10, 10, Int.negSucc 13, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 10,
  Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, Int.negSucc 1, Int.negSucc 1, 6,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0, 1, 0, 0, Int.negSucc 0,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0, 1, 0, 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 7, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, Int.negSucc 7, 0
]

private def linear9Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2, Int.negSucc 5, 0, 0, Int.negSucc 1, 6,
  0, 4, 0, 4, 0, 4, 0, 4,
  0, 4, Int.negSucc 7, 4, 0, Int.negSucc 3, 4, 0,
  2, 2, 0, 0, 2, 2, 0, 0,
  4, 0, Int.negSucc 1, Int.negSucc 0, 2, 0, Int.negSucc 1, Int.negSucc 0,
  2, 0, Int.negSucc 1, Int.negSucc 0, 0, 0, 2, 1
]

private def linear9Chunk7 : Array Int := #[
  0, 0, 0, 0, 0, 3, 3, 3,
  0, 0, 0, 0, 0, 1, 1, 1,
  16, 0, Int.negSucc 15, Int.negSucc 15, Int.negSucc 15, 0, 0, Int.negSucc 15,
  32, 0, Int.negSucc 15, 0, 16, 0, 0, 16,
  2, Int.negSucc 1, Int.negSucc 1, 6, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1,
  2, 6, 6, Int.negSucc 9, 10, 6, 6, Int.negSucc 1,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, 4, 2, 0,
  0, Int.negSucc 2, 0, Int.negSucc 2, 0, Int.negSucc 3, Int.negSucc 1, 0
]

private def linear9Chunk8 : Array Int := #[
  0, 0, 8, 4, 0, 0, 0, Int.negSucc 3,
  0, 0, Int.negSucc 7, 0, 0, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, 0, 8, 0, 0, 0, 0, 0,
  8, 4, 2, Int.negSucc 5, Int.negSucc 3, Int.negSucc 3, 0, 0,
  Int.negSucc 7, Int.negSucc 3, Int.negSucc 1, 6, Int.negSucc 3, Int.negSucc 3, 0, 0,
  Int.negSucc 1, 2, 0, Int.negSucc 3, Int.negSucc 3, 4, 4, Int.negSucc 3,
  2, Int.negSucc 1, 4, 0, 4, Int.negSucc 3, 8, 0
]

private def linear9Chunk9 : Array Int := #[
  0, 1, 4, Int.negSucc 1, 0, Int.negSucc 0, Int.negSucc 1, 2,
  0, 1, 2, Int.negSucc 1, 0, 1, 0, Int.negSucc 1,
  Int.negSucc 1, Int.negSucc 1, 4, Int.negSucc 3, 3, 0, Int.negSucc 2, Int.negSucc 2,
  2, 2, Int.negSucc 3, 4, 1, 0, Int.negSucc 0, Int.negSucc 0,
  Int.negSucc 15, 16, Int.negSucc 15, 0, 0, 16, Int.negSucc 15, 0,
  Int.negSucc 15, 0, 0, 0, 0, Int.negSucc 15, 16, 0,
  0, 2, 0, Int.negSucc 3, 0, 2, Int.negSucc 3, Int.negSucc 3,
  0, Int.negSucc 1, 12, 4, 0, Int.negSucc 1, 8, 4
]

private def linear9Chunk10 : Array Int := #[
  1, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, 1, 0,
  4, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 3, 2, 0, 4,
  8, Int.negSucc 7, 8, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  4, 3, 0, Int.negSucc 0, 2, 1, Int.negSucc 1, Int.negSucc 0,
  Int.negSucc 1, Int.negSucc 2, 2, 1, 0, 1, 0, Int.negSucc 0,
  Int.negSucc 1, 0, 0, 0, 1, 0, 0, 0,
  0, 2, 0, 0, 2, 1, 0, 0
]

private def linear9Chunk11 : Array Int := #[
  16, Int.negSucc 15, 16, 16, 8, Int.negSucc 7, Int.negSucc 7, Int.negSucc 7,
  Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7, 16, 0, 0, Int.negSucc 15,
  14, 10, Int.negSucc 17, 14, Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9,
  2, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0, 3, 0, 0, Int.negSucc 2,
  4, 4, 2, 0, 1, 0, 0, Int.negSucc 0,
  Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, 0,
  Int.negSucc 11, 4, 0, Int.negSucc 3, 4, Int.negSucc 3, 4, 0
]

private def linear9Chunk12 : Array Int := #[
  0, 0, Int.negSucc 1, Int.negSucc 1, 4, 4, Int.negSucc 1, Int.negSucc 1,
  4, 4, 6, 2, Int.negSucc 7, 0, 6, 2,
  0, Int.negSucc 3, 0, Int.negSucc 1, 2, Int.negSucc 1, 0, Int.negSucc 5,
  Int.negSucc 0, 0, 1, 0, 2, Int.negSucc 0, Int.negSucc 2, 0,
  12, 4, Int.negSucc 3, 4, Int.negSucc 3, 4, Int.negSucc 7, Int.negSucc 7,
  Int.negSucc 3, 4, Int.negSucc 7, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5, Int.negSucc 5, Int.negSucc 9,
  Int.negSucc 9, 14, 14, 18, Int.negSucc 5, 10, 10, 14
]

private def linear9Chunk13 : Array Int := #[
  1, 0, Int.negSucc 0, 0, 4, Int.negSucc 1, 0, Int.negSucc 3,
  1, 0, Int.negSucc 0, 0, 4, Int.negSucc 1, 0, Int.negSucc 3,
  0, 0, 0, 0, Int.negSucc 3, 12, Int.negSucc 7, Int.negSucc 3,
  0, 0, 0, 0, 0, Int.negSucc 7, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, 0, 8, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 0, Int.negSucc 3, 0, 0, 6, Int.negSucc 5,
  0, 4, 0, 4, 0, 0, 6, Int.negSucc 5
]

private def linear9Chunk14 : Array Int := #[
  0, 0, Int.negSucc 7, 4, 6, Int.negSucc 5, 0, 8,
  0, 0, 8, Int.negSucc 3, Int.negSucc 1, 2, 0, 0,
  Int.negSucc 1, 6, 2, Int.negSucc 1, 2, 2, 6, 2,
  Int.negSucc 9, 6, Int.negSucc 13, Int.negSucc 9, Int.negSucc 5, 2, Int.negSucc 9, Int.negSucc 5,
  1, 0, Int.negSucc 0, 0, Int.negSucc 3, 2, 0, 4,
  3, 0, Int.negSucc 2, 0, 4, Int.negSucc 1, 0, Int.negSucc 3,
  0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, 4, 0,
  0, 0, 0, 4, 0, 0, 4, 0
]

private def linear9Chunk15 : Array Int := #[
  0, 2, 4, Int.negSucc 3, 0, Int.negSucc 1, 0, 4,
  0, Int.negSucc 1, Int.negSucc 7, 4, 0, 2, Int.negSucc 3, Int.negSucc 3,
  0, 3, 0, 3, 0, Int.negSucc 0, 0, Int.negSucc 0,
  0, 4, 2, 0, 0, 4, 2, 0,
  0, 8, Int.negSucc 7, 0, 0, 8, Int.negSucc 7, 0,
  Int.negSucc 7, 8, Int.negSucc 7, 0, 8, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 7, 0, 8, 0, 0, 0, 0
]

private def linear9Chunk16 : Array Int := #[
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 2, 0, 4, 0, 4,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 2, 0, Int.negSucc 3, 0, Int.negSucc 3,
  Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 3, 2, Int.negSucc 1, 0, 8,
  Int.negSucc 3, Int.negSucc 3, 8, Int.negSucc 3, Int.negSucc 1, 2, 0, 0,
  Int.negSucc 0, Int.negSucc 1, 0, 4, 1, 2, 0, Int.negSucc 1,
  Int.negSucc 0, Int.negSucc 1, 0, 2, Int.negSucc 0, Int.negSucc 1, 0, 0,
  Int.negSucc 0, 0, 1, 1, 0, 2, Int.negSucc 1, 6,
  Int.negSucc 0, 0, 1, 1, 0, 2, Int.negSucc 1, 6
]

private def linear9Chunk17 : Array Int := #[
  0, 0, 0, 0, 16, Int.negSucc 47, 32, 16,
  0, 0, 0, 0, Int.negSucc 15, 32, Int.negSucc 31, 0,
  22, Int.negSucc 25, 18, 22, Int.negSucc 17, 22, Int.negSucc 13, Int.negSucc 17,
  18, Int.negSucc 21, 14, 18, 14, Int.negSucc 17, 10, 14,
  Int.negSucc 5, Int.negSucc 1, 8, 0, 6, 2, Int.negSucc 7, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, 1, 1,
  0, 0, 4, 4, 0, 0, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear9Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, 2, Int.negSucc 5, 0, Int.negSucc 3, 2, Int.negSucc 5,
  0, 0, 0, 4, 0, 0, 0, Int.negSucc 3,
  2, 2, 0, 4, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 3,
  0, 4, Int.negSucc 11, 4, 0, 4, Int.negSucc 7, 0,
  14, Int.negSucc 17, 10, 14, 10, Int.negSucc 13, 6, 10,
  10, Int.negSucc 13, 6, 10, Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5
]

private def linear9Chunk19 : Array Int := #[
  0, 3, 3, 3, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0,
  0, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, 0, 4,
  Int.negSucc 3, 12, 2, 0, Int.negSucc 3, 8, 2, 0,
  Int.negSucc 3, 16, 2, 0, Int.negSucc 3, 4, 2, 0,
  Int.negSucc 1, 0, 0, 4, Int.negSucc 1, 0, 0, 4,
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, 3, 3, 0
]

private def linear9Chunk20 : Array Int := #[
  8, 0, 8, 0, Int.negSucc 7, 0, Int.negSucc 7, 0,
  Int.negSucc 23, 0, Int.negSucc 7, Int.negSucc 7, Int.negSucc 15, 0, 0, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, Int.negSucc 3, 0,
  0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 1, 6, 0, Int.negSucc 3, Int.negSucc 1, 6, 0, Int.negSucc 3,
  0, 4, Int.negSucc 11, 4, 0, Int.negSucc 3, 8, 0
]

private def linear9Chunk21 : Array Int := #[
  14, Int.negSucc 9, Int.negSucc 9, Int.negSucc 5, Int.negSucc 9, 6, 6, 2,
  Int.negSucc 9, 6, 6, 2, Int.negSucc 5, 2, 2, Int.negSucc 1,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 1, 0, 0,
  Int.negSucc 3, 12, Int.negSucc 7, Int.negSucc 3, 0, Int.negSucc 7, 8, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 3, 0, 12, Int.negSucc 1, Int.negSucc 3, 0, 8,
  Int.negSucc 1, Int.negSucc 3, 0, 16, Int.negSucc 1, Int.negSucc 3, 0, 4
]

private def linear9Chunk22 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, 1, 1, 0,
  2, 0, 0, Int.negSucc 3, Int.negSucc 1, 0, 0, 4,
  8, Int.negSucc 23, 16, 8, 8, Int.negSucc 15, 16, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 16, 2, 0, 4, Int.negSucc 11, Int.negSucc 1, 0,
  Int.negSucc 3, 4, 2, 0, 4, Int.negSucc 7, Int.negSucc 1, 0,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0, 4, 4, 2, 0,
  1, 0, 0, Int.negSucc 0, Int.negSucc 0, 0, 0, 1
]

private def linear9Chunk23 : Array Int := #[
  24, 0, 8, 8, Int.negSucc 15, 0, 0, Int.negSucc 7,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 7, 0, 8, 0, 0, 0, 0,
  Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3, 0, 10, Int.negSucc 5,
  Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3, 4, 0, Int.negSucc 9, 6,
  2, Int.negSucc 1, 0, 4, Int.negSucc 3, Int.negSucc 3, 4, Int.negSucc 3,
  2, Int.negSucc 1, 4, 0, 4, 4, Int.negSucc 7, 0
]

private def linear9Chunk24 : Array Int := #[
  14, 10, Int.negSucc 17, 14, Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9,
  Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9, Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 3, 0, 0,
  4, Int.negSucc 3, 4, 0, Int.negSucc 3, 4, Int.negSucc 3, 0,
  Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3, Int.negSucc 11, 4, 0, Int.negSucc 3,
  2, 2, 8, 8, Int.negSucc 1, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3,
  2, 6, Int.negSucc 3, 12, Int.negSucc 1, Int.negSucc 5, 8, 0
]

private def linear9Chunk25 : Array Int := #[
  Int.negSucc 1, 1, 0, 3, 1, 0, 0, Int.negSucc 0,
  2, 4, 0, 0, 2, 4, 4, 0,
  Int.negSucc 3, 4, 16, Int.negSucc 15, 4, 12, Int.negSucc 19, 4,
  Int.negSucc 11, Int.negSucc 11, Int.negSucc 3, 12, 4, 12, 0, Int.negSucc 15,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 4, 0, 4, 0, 4, 0, 4,
  0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2
]

private def linear9Chunk26 : Array Int := #[
  4, 0, Int.negSucc 7, 4, 4, 0, Int.negSucc 3, 0,
  2, 2, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  10, Int.negSucc 13, 6, 10, 6, Int.negSucc 9, 2, 6,
  14, Int.negSucc 17, 10, 14, 2, Int.negSucc 5, Int.negSucc 1, 2,
  Int.negSucc 1, 0, 0, 4, 0, 1, 1, 0,
  Int.negSucc 1, 0, 0, 4, 0, 1, 1, 0,
  0, 0, 0, 0, 0, 0, Int.negSucc 3, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 3
]

private def linear9Chunk27 : Array Int := #[
  Int.negSucc 1, 4, 1, 0, Int.negSucc 1, 2, 1, 0,
  Int.negSucc 1, 2, 1, 0, 2, 0, Int.negSucc 0, 0,
  0, 1, 1, 1, 0, 2, 2, 2,
  0, 1, 1, 1, 0, 2, 2, 2,
  0, 0, 0, 0, Int.negSucc 47, 0, Int.negSucc 15, Int.negSucc 15,
  0, 0, 0, 0, 32, 0, 0, 16,
  Int.negSucc 0, 0, 3, 4, 1, 2, Int.negSucc 0, Int.negSucc 1,
  Int.negSucc 0, Int.negSucc 1, 3, 2, Int.negSucc 0, 0, 1, 0
]

private def linear9Chunk28 : Array Int := #[
  2, 1, Int.negSucc 0, Int.negSucc 0, 2, 2, Int.negSucc 3, 4,
  1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 7, 0, 16, Int.negSucc 31, 16,
  0, 0, 0, 0, 8, Int.negSucc 7, 24, Int.negSucc 7,
  Int.negSucc 1, 4, 1, 0, Int.negSucc 1, 2, 1, 0,
  2, Int.negSucc 1, Int.negSucc 0, 0, Int.negSucc 1, 0, 1, 0,
  1, 0, 0, 0, 0, 2, 0, 0,
  3, 0, 0, 0, 0, Int.negSucc 1, 0, 0
]

private def linear9Chunk29 : Array Int := #[
  48, 0, 16, 16, Int.negSucc 15, 0, Int.negSucc 15, 0,
  Int.negSucc 31, 0, 0, Int.negSucc 15, Int.negSucc 15, 0, Int.negSucc 15, 0,
  0, 0, 2, 2, 4, 4, Int.negSucc 1, Int.negSucc 1,
  12, 12, Int.negSucc 5, Int.negSucc 1, Int.negSucc 7, 0, 6, 2,
  Int.negSucc 3, Int.negSucc 5, 0, 0, 0, 2, 4, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, 1, 2, 0, 1,
  Int.negSucc 3, Int.negSucc 3, 0, 8, 4, Int.negSucc 3, Int.negSucc 3, 4,
  Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3, 4, 4, Int.negSucc 7, 0
]

private def linear9Chunk30 : Array Int := #[
  Int.negSucc 9, 6, 6, 2, Int.negSucc 5, 2, 2, Int.negSucc 1,
  Int.negSucc 13, 10, 10, 6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 1, 0, 0, 4, 0, 3, 3, 0,
  2, 0, 0, Int.negSucc 3, 0, 1, 1, 0,
  Int.negSucc 3, 12, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 4, 0, Int.negSucc 3,
  0, 8, Int.negSucc 7, 0, 4, Int.negSucc 3, 0, 4,
  Int.negSucc 1, Int.negSucc 3, 0, 16, 2, 4, 0, Int.negSucc 11,
  Int.negSucc 1, Int.negSucc 3, 0, 4, 2, 4, 0, Int.negSucc 7
]

private def linear9Chunk31 : Array Int := #[
  3, 0, 0, Int.negSucc 2, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 3, Int.negSucc 1, 0,
  0, Int.negSucc 7, 0, 8, 0, Int.negSucc 7, 0, 8,
  8, Int.negSucc 23, 16, 8, Int.negSucc 7, 16, Int.negSucc 15, 0,
  2, 0, Int.negSucc 1, Int.negSucc 0, 0, 0, Int.negSucc 1, Int.negSucc 0,
  0, 0, 2, 1, Int.negSucc 1, 0, Int.negSucc 1, Int.negSucc 0,
  0, Int.negSucc 1, 0, 0, 1, 0, 0, 0,
  0, Int.negSucc 1, 0, 0, 1, 0, 0, 0
]

private def linear9Chunk32 : Array Int := #[
  0, 0, 0, 0, 16, 0, Int.negSucc 15, Int.negSucc 15,
  0, 0, 0, 0, 32, 0, Int.negSucc 15, 0,
  4, 3, 0, Int.negSucc 0, 2, 1, Int.negSucc 1, Int.negSucc 0,
  2, 3, Int.negSucc 1, Int.negSucc 0, 0, Int.negSucc 0, 0, 1,
  0, 0, 4, Int.negSucc 3, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 1, Int.negSucc 1, Int.negSucc 2, Int.negSucc 2,
  24, Int.negSucc 7, Int.negSucc 7, 8, 0, Int.negSucc 15, 16, 0,
  32, 0, 0, 0, 8, 8, Int.negSucc 7, 8
]

private def linear9Chunk33 : Array Int := #[
  10, 6, Int.negSucc 13, 10, 6, 2, Int.negSucc 9, 6,
  Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, 2,
  Int.negSucc 0, 0, 0, 0, 1, 0, 0, 0,
  0, 2, 0, 0, 0, Int.negSucc 1, 0, 0,
  Int.negSucc 15, 8, Int.negSucc 3, Int.negSucc 3, Int.negSucc 11, 4, 0, Int.negSucc 3,
  0, 0, 0, 0, 0, 0, 0, 0,
  6, 10, 10, Int.negSucc 13, 2, 6, 6, Int.negSucc 9,
  2, 6, 6, Int.negSucc 9, 2, Int.negSucc 1, Int.negSucc 1, 6
]

private def linear9Chunk34 : Array Int := #[
  0, 1, 1, 1, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 7, Int.negSucc 3, 0, 0, Int.negSucc 7, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 2, 4, 0, 4, 2,
  Int.negSucc 11, 0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 7, 0, Int.negSucc 3, Int.negSucc 1,
  4, Int.negSucc 1, 0, Int.negSucc 3, 4, Int.negSucc 1, 0, Int.negSucc 3,
  Int.negSucc 0, 0, 1, 0, 3, 0, Int.negSucc 2, 0
]

private def linear9Chunk35 : Array Int := #[
  8, 0, 0, 8, Int.negSucc 7, 0, 0, Int.negSucc 7,
  8, 0, Int.negSucc 7, Int.negSucc 7, 16, 0, Int.negSucc 7, 0,
  1, 0, Int.negSucc 2, Int.negSucc 3, Int.negSucc 0, Int.negSucc 1, 1, 2,
  Int.negSucc 0, Int.negSucc 1, 3, 2, Int.negSucc 0, 0, 1, 0,
  1, Int.negSucc 1, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, 0, 0, 0,
  8, 8, Int.negSucc 23, 24, Int.negSucc 15, 0, Int.negSucc 15, 0,
  0, 0, 16, Int.negSucc 15, Int.negSucc 7, Int.negSucc 7, Int.negSucc 7, 8
]

def linearAt9 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear9Chunk0
    | 1 => linear9Chunk1
    | 2 => linear9Chunk2
    | 3 => linear9Chunk3
    | 4 => linear9Chunk4
    | 5 => linear9Chunk5
    | 6 => linear9Chunk6
    | 7 => linear9Chunk7
    | 8 => linear9Chunk8
    | 9 => linear9Chunk9
    | 10 => linear9Chunk10
    | 11 => linear9Chunk11
    | 12 => linear9Chunk12
    | 13 => linear9Chunk13
    | 14 => linear9Chunk14
    | 15 => linear9Chunk15
    | 16 => linear9Chunk16
    | 17 => linear9Chunk17
    | 18 => linear9Chunk18
    | 19 => linear9Chunk19
    | 20 => linear9Chunk20
    | 21 => linear9Chunk21
    | 22 => linear9Chunk22
    | 23 => linear9Chunk23
    | 24 => linear9Chunk24
    | 25 => linear9Chunk25
    | 26 => linear9Chunk26
    | 27 => linear9Chunk27
    | 28 => linear9Chunk28
    | 29 => linear9Chunk29
    | 30 => linear9Chunk30
    | 31 => linear9Chunk31
    | 32 => linear9Chunk32
    | 33 => linear9Chunk33
    | 34 => linear9Chunk34
    | 35 => linear9Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
