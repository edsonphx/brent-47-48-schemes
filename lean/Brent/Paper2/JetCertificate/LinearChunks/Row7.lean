import Brent.Paper2.Data.Base

namespace Brent.Paper2.JetCertificate

private def linear7Chunk0 : Array Int := #[
  14, Int.negSucc 9, Int.negSucc 9, Int.negSucc 5, 10, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1,
  Int.negSucc 9, 6, 6, 2, 6, Int.negSucc 1, Int.negSucc 1, 2,
  Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 12, Int.negSucc 7, Int.negSucc 3, 0, Int.negSucc 7, 8, 0,
  0, 0, 0, Int.negSucc 1, 12, 0, 0, 2,
  12, 0, 0, 2, Int.negSucc 15, 0, 0, Int.negSucc 1
]

private def linear7Chunk1 : Array Int := #[
  Int.negSucc 1, Int.negSucc 5, 0, 0, 2, 6, 0, 0,
  0, Int.negSucc 2, 0, Int.negSucc 2, 0, Int.negSucc 0, 0, Int.negSucc 0,
  Int.negSucc 15, 8, Int.negSucc 23, Int.negSucc 7, 8, Int.negSucc 7, 24, 0,
  Int.negSucc 7, 0, 0, Int.negSucc 7, Int.negSucc 7, 0, 0, Int.negSucc 7,
  Int.negSucc 1, 1, 6, Int.negSucc 1, 2, Int.negSucc 0, Int.negSucc 3, 2,
  2, Int.negSucc 0, Int.negSucc 3, 2, 2, Int.negSucc 0, Int.negSucc 1, 2,
  2, 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  2, 0, 0, 0, 0, Int.negSucc 0, 0, 0
]

private def linear7Chunk2 : Array Int := #[
  0, 0, 0, 0, 0, 16, Int.negSucc 15, Int.negSucc 15,
  0, 0, 0, 0, 0, 0, 0, Int.negSucc 15,
  Int.negSucc 5, 2, Int.negSucc 7, 0, Int.negSucc 5, 2, 4, Int.negSucc 3,
  2, Int.negSucc 1, 4, Int.negSucc 3, 2, Int.negSucc 1, 0, 0,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 1, 1, 3, 0,
  2, Int.negSucc 1, 0, Int.negSucc 3, Int.negSucc 3, 0, 0, 8,
  4, Int.negSucc 11, 16, 8, Int.negSucc 3, Int.negSucc 11, 12, 4,
  4, 12, Int.negSucc 19, 4, 4, Int.negSucc 3, Int.negSucc 7, 8
]

private def linear7Chunk3 : Array Int := #[
  Int.negSucc 17, Int.negSucc 21, Int.negSucc 21, 26, 14, 18, 18, Int.negSucc 21,
  Int.negSucc 13, Int.negSucc 17, Int.negSucc 17, 22, Int.negSucc 9, Int.negSucc 13, Int.negSucc 13, 18,
  Int.negSucc 3, 0, 8, 0, Int.negSucc 3, 0, 8, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 1, 0, Int.negSucc 0, Int.negSucc 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 12, 4, 0, 0, 12, 0,
  Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1,
  Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, 6, 10, Int.negSucc 1, 6
]

private def linear7Chunk4 : Array Int := #[
  0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 5, 0, 0,
  0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 1, Int.negSucc 5, 0, 0,
  0, 0, 0, 0, 16, Int.negSucc 7, 4, 4,
  0, 0, 0, 0, Int.negSucc 11, 4, 0, Int.negSucc 3,
  Int.negSucc 0, 0, 0, 6, 1, 0, 0, Int.negSucc 3,
  1, 0, 0, Int.negSucc 3, 1, 0, 0, Int.negSucc 1,
  0, 1, 0, 0, 2, 0, 0, 0,
  0, 3, 0, 0, Int.negSucc 1, 0, 0, 0
]

private def linear7Chunk5 : Array Int := #[
  0, 64, Int.negSucc 63, Int.negSucc 15, 0, 16, 0, Int.negSucc 15,
  0, Int.negSucc 47, 64, 0, 0, 16, 0, Int.negSucc 15,
  2, Int.negSucc 1, Int.negSucc 1, 6, 2, 6, 6, Int.negSucc 9,
  Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 10, Int.negSucc 1, 2, 2, Int.negSucc 5,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 0, 0, 0, 1,
  0, 0, 0, 0, 0, 0, 12, 4,
  0, 0, 0, 0, 0, 0, 12, 0
]

private def linear7Chunk6 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 3, 4, Int.negSucc 1, 2, 4, Int.negSucc 3,
  2, Int.negSucc 1, 2, Int.negSucc 1, 2, Int.negSucc 1, 2, Int.negSucc 1,
  2, Int.negSucc 5, 8, 0, Int.negSucc 1, 6, Int.negSucc 3, Int.negSucc 3,
  0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0, 0,
  Int.negSucc 3, 0, 0, 1, Int.negSucc 1, 0, 0, 1,
  Int.negSucc 1, 0, 0, 1, 0, 0, 0, Int.negSucc 0
]

private def linear7Chunk7 : Array Int := #[
  2, 0, Int.negSucc 1, Int.negSucc 1, 0, Int.negSucc 2, Int.negSucc 2, Int.negSucc 2,
  Int.negSucc 1, 0, 2, 2, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  32, Int.negSucc 15, 48, 16, Int.negSucc 15, 0, 0, Int.negSucc 15,
  16, Int.negSucc 15, 48, 0, 16, 0, 0, 16,
  6, 10, 10, Int.negSucc 13, 6, 2, 2, 2,
  6, 2, 2, 2, Int.negSucc 9, Int.negSucc 5, Int.negSucc 5, 2,
  0, 1, 0, 1, Int.negSucc 1, Int.negSucc 5, 0, 0,
  0, 3, 0, 3, 2, 6, 0, 0
]

private def linear7Chunk8 : Array Int := #[
  0, 0, Int.negSucc 11, Int.negSucc 3, 0, 0, 0, Int.negSucc 3,
  0, 0, 12, 0, 0, 0, 0, Int.negSucc 3,
  8, 0, Int.negSucc 7, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 8, 6, 6, Int.negSucc 3, 4, 4, 4,
  0, Int.negSucc 7, Int.negSucc 5, Int.negSucc 5, Int.negSucc 3, 4, 4, 4,
  10, Int.negSucc 9, 4, 8, Int.negSucc 3, 4, Int.negSucc 3, Int.negSucc 3,
  6, Int.negSucc 5, 0, 4, 4, Int.negSucc 3, 0, 0
]

private def linear7Chunk9 : Array Int := #[
  2, Int.negSucc 0, Int.negSucc 3, 2, Int.negSucc 1, 1, 2, Int.negSucc 1,
  2, Int.negSucc 0, Int.negSucc 1, 2, 2, Int.negSucc 0, 0, 2,
  Int.negSucc 3, 0, 0, 8, Int.negSucc 2, 0, 3, 3,
  4, 0, 0, Int.negSucc 7, Int.negSucc 0, 0, 1, 1,
  0, Int.negSucc 15, 16, 16, 0, 16, Int.negSucc 15, 0,
  0, 0, 0, 16, 0, Int.negSucc 15, 16, 0,
  4, Int.negSucc 1, 8, 4, 4, Int.negSucc 1, 4, 4,
  Int.negSucc 3, 2, Int.negSucc 3, Int.negSucc 3, Int.negSucc 3, 2, Int.negSucc 7, Int.negSucc 3
]

private def linear7Chunk10 : Array Int := #[
  1, 0, Int.negSucc 0, 0, 3, 0, Int.negSucc 2, 0,
  Int.negSucc 7, Int.negSucc 1, 0, 6, 8, 2, 0, Int.negSucc 5,
  0, 8, Int.negSucc 7, Int.negSucc 7, 0, 0, 0, Int.negSucc 7,
  0, Int.negSucc 7, 8, 0, 0, 8, Int.negSucc 7, 0,
  0, Int.negSucc 2, Int.negSucc 3, 1, Int.negSucc 1, Int.negSucc 0, 2, 1,
  Int.negSucc 1, 3, 2, Int.negSucc 0, 0, Int.negSucc 0, 0, 1,
  2, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 0, 0, 0
]

private def linear7Chunk11 : Array Int := #[
  Int.negSucc 15, 16, Int.negSucc 23, Int.negSucc 7, 8, Int.negSucc 7, 32, Int.negSucc 15,
  8, Int.negSucc 7, 16, 0, 0, Int.negSucc 15, 24, Int.negSucc 7,
  Int.negSucc 1, 2, 6, Int.negSucc 1, 6, 2, Int.negSucc 9, 6,
  Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 5, 2,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 2, 0, 0, 3,
  2, 2, 0, 0, Int.negSucc 0, 0, 0, 1,
  16, Int.negSucc 7, 4, 4, Int.negSucc 3, 4, Int.negSucc 3, 0,
  12, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 4, 0
]

private def linear7Chunk12 : Array Int := #[
  16, Int.negSucc 7, Int.negSucc 1, 6, 4, Int.negSucc 3, Int.negSucc 1, 6,
  Int.negSucc 3, 4, Int.negSucc 1, 2, 0, 0, Int.negSucc 1, 2,
  0, 4, 0, 4, Int.negSucc 5, Int.negSucc 1, 0, 8,
  1, 2, 1, 0, 0, 1, 1, 0,
  Int.negSucc 3, Int.negSucc 3, 16, Int.negSucc 7, Int.negSucc 3, Int.negSucc 3, 12, Int.negSucc 3,
  20, Int.negSucc 11, 12, 12, 20, Int.negSucc 3, 0, 16,
  Int.negSucc 1, 6, 6, 10, 2, 2, 2, 6,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5, Int.negSucc 5, Int.negSucc 9
]

private def linear7Chunk13 : Array Int := #[
  Int.negSucc 0, 0, 1, 0, Int.negSucc 7, Int.negSucc 1, 0, 6,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 7, Int.negSucc 1, 0, 6,
  0, 0, 0, 0, 4, Int.negSucc 11, 8, 4,
  0, 0, 0, 0, 0, 8, Int.negSucc 7, 0,
  Int.negSucc 7, 0, 8, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 3, Int.negSucc 3, 0, Int.negSucc 3, 0, Int.negSucc 5, 14,
  0, 4, 4, 0, Int.negSucc 3, 0, Int.negSucc 5, 14
]

private def linear7Chunk14 : Array Int := #[
  0, 0, 12, Int.negSucc 7, 2, Int.negSucc 1, 0, 0,
  0, 0, Int.negSucc 11, 8, Int.negSucc 5, 6, Int.negSucc 7, 0,
  Int.negSucc 5, 2, Int.negSucc 9, Int.negSucc 5, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1,
  2, 2, 6, 2, 6, Int.negSucc 1, 10, 6,
  Int.negSucc 0, 0, 1, 0, 8, 2, 0, Int.negSucc 5,
  Int.negSucc 2, 0, 3, 0, Int.negSucc 7, Int.negSucc 1, 0, 6,
  0, 0, 4, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 4, 0
]

private def linear7Chunk15 : Array Int := #[
  4, Int.negSucc 1, Int.negSucc 3, 4, Int.negSucc 3, 2, Int.negSucc 7, Int.negSucc 3,
  Int.negSucc 3, 2, Int.negSucc 7, Int.negSucc 3, 4, Int.negSucc 1, 12, 4,
  0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0, 0, Int.negSucc 0,
  Int.negSucc 1, Int.negSucc 5, 0, 0, Int.negSucc 1, Int.negSucc 5, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, Int.negSucc 7, 8, 8, 0, 0, 0, Int.negSucc 7,
  0, 8, 0, Int.negSucc 7, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear7Chunk16 : Array Int := #[
  0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 5, 4, 0, 0, Int.negSucc 3,
  0, Int.negSucc 3, Int.negSucc 1, Int.negSucc 5, Int.negSucc 3, 0, 0, 4,
  4, 4, Int.negSucc 7, 4, Int.negSucc 1, 2, Int.negSucc 7, 0,
  4, 4, Int.negSucc 7, 4, 2, Int.negSucc 1, 0, 0,
  1, 0, 0, Int.negSucc 3, Int.negSucc 0, 0, 0, 2,
  1, 0, 0, Int.negSucc 1, 1, 0, 0, 0,
  1, 0, Int.negSucc 0, Int.negSucc 0, 4, 0, 0, Int.negSucc 7,
  1, 0, Int.negSucc 0, Int.negSucc 0, 4, 0, 0, Int.negSucc 7
]

private def linear7Chunk17 : Array Int := #[
  0, 0, 0, 0, 0, 64, Int.negSucc 63, Int.negSucc 15,
  0, 0, 0, 0, 0, Int.negSucc 47, 64, 0,
  Int.negSucc 17, 22, Int.negSucc 13, Int.negSucc 17, 14, Int.negSucc 17, 10, 14,
  Int.negSucc 13, 18, Int.negSucc 9, Int.negSucc 13, Int.negSucc 9, 14, Int.negSucc 5, Int.negSucc 9,
  4, 0, Int.negSucc 7, 0, Int.negSucc 3, 0, 8, 0,
  Int.negSucc 2, 0, 3, 3, Int.negSucc 0, 0, 1, 1,
  0, 0, Int.negSucc 3, 0, 0, 0, 0, 0,
  0, 0, Int.negSucc 3, 0, 0, 0, Int.negSucc 3, 0
]

private def linear7Chunk18 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, 0, 8, Int.negSucc 1, Int.negSucc 1, 0, 8,
  6, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, Int.negSucc 5, 2, 2, 6,
  Int.negSucc 7, 4, Int.negSucc 7, Int.negSucc 3, 8, Int.negSucc 3, 8, 4,
  Int.negSucc 5, 2, 8, Int.negSucc 3, Int.negSucc 5, 2, 4, 0,
  Int.negSucc 9, 14, Int.negSucc 5, Int.negSucc 9, Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 5, Int.negSucc 1, 2
]

private def linear7Chunk19 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0,
  2, 2, 0, 0, 2, 2, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 4, 0, 0, 0, 0, 0,
  4, Int.negSucc 19, Int.negSucc 1, 4, 4, Int.negSucc 7, Int.negSucc 1, 4,
  4, Int.negSucc 7, Int.negSucc 1, 4, 4, Int.negSucc 3, Int.negSucc 1, 4,
  2, 0, 0, Int.negSucc 5, 2, 0, 0, Int.negSucc 5,
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 0, Int.negSucc 0, 0
]

private def linear7Chunk20 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  40, Int.negSucc 7, 8, 16, 32, Int.negSucc 7, 0, 16,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 1, Int.negSucc 1, Int.negSucc 1, 2, 2, 2, 2, Int.negSucc 1,
  2, 2, 0, 0, 2, 2, 0, 0,
  0, Int.negSucc 3, 4, 0, 0, Int.negSucc 3, 4, 0,
  Int.negSucc 1, Int.negSucc 1, 8, Int.negSucc 3, 2, 2, Int.negSucc 3, 0
]

private def linear7Chunk21 : Array Int := #[
  Int.negSucc 9, 6, 6, 2, 6, Int.negSucc 1, Int.negSucc 1, 2,
  6, Int.negSucc 1, Int.negSucc 1, 2, 2, 2, 2, 6,
  Int.negSucc 1, 0, 0, 0, 2, 0, 0, 0,
  0, 3, 0, 0, 0, 1, 0, 0,
  4, Int.negSucc 11, 8, 4, 0, 8, Int.negSucc 7, 0,
  4, Int.negSucc 3, 0, 4, 4, Int.negSucc 3, 0, 4,
  2, 0, 0, Int.negSucc 15, 2, 0, 0, Int.negSucc 3,
  2, 0, 0, Int.negSucc 3, 2, 0, 0, 0
]

private def linear7Chunk22 : Array Int := #[
  0, Int.negSucc 0, Int.negSucc 0, 0, 0, Int.negSucc 2, Int.negSucc 2, 0,
  Int.negSucc 1, 0, 0, 6, 2, 0, 0, Int.negSucc 5,
  0, 32, Int.negSucc 31, Int.negSucc 7, 0, 24, Int.negSucc 31, 0,
  0, Int.negSucc 7, 0, 8, 0, 8, 0, Int.negSucc 7,
  4, 0, Int.negSucc 1, 4, Int.negSucc 3, 4, 2, Int.negSucc 3,
  4, Int.negSucc 3, Int.negSucc 1, 4, Int.negSucc 3, 0, 2, Int.negSucc 3,
  Int.negSucc 1, Int.negSucc 1, 0, 0, 2, 2, 0, 0,
  Int.negSucc 2, 0, 0, 3, Int.negSucc 0, 0, 0, 1
]

private def linear7Chunk23 : Array Int := #[
  Int.negSucc 39, 8, Int.negSucc 7, Int.negSucc 15, 32, Int.negSucc 7, 0, 16,
  Int.negSucc 7, 0, Int.negSucc 7, 0, Int.negSucc 7, 0, Int.negSucc 7, 0,
  0, Int.negSucc 7, 0, 8, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 3, 4, 0, 8, Int.negSucc 7, Int.negSucc 7, Int.negSucc 1, 6,
  Int.negSucc 3, 4, 0, 8, 8, 8, 2, Int.negSucc 5,
  Int.negSucc 1, 2, Int.negSucc 7, Int.negSucc 3, 4, 4, Int.negSucc 3, Int.negSucc 3,
  Int.negSucc 1, 2, 4, 0, Int.negSucc 3, Int.negSucc 3, 0, 0
]

private def linear7Chunk24 : Array Int := #[
  Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9, 6, 2, Int.negSucc 9, 6,
  6, 2, Int.negSucc 9, 6, 2, Int.negSucc 1, Int.negSucc 5, 2,
  2, 0, 0, 0, 2, 0, 0, 0,
  0, Int.negSucc 0, 0, 0, 0, Int.negSucc 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  16, Int.negSucc 7, 4, 4, 12, Int.negSucc 3, 0, 4,
  Int.negSucc 5, 2, 8, Int.negSucc 15, 6, Int.negSucc 1, Int.negSucc 3, 4,
  2, Int.negSucc 1, 4, Int.negSucc 3, Int.negSucc 1, 2, 0, 0
]

private def linear7Chunk25 : Array Int := #[
  0, Int.negSucc 0, 0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 1, 0, Int.negSucc 0,
  4, 2, 2, 0, Int.negSucc 3, Int.negSucc 5, Int.negSucc 1, 0,
  4, 4, Int.negSucc 11, 4, Int.negSucc 3, Int.negSucc 3, 8, 0,
  4, Int.negSucc 19, 24, 8, 4, 20, Int.negSucc 11, Int.negSucc 11,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5, 2, Int.negSucc 1, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 1, 2, 4, 4, 2, Int.negSucc 1, Int.negSucc 3, Int.negSucc 3
]

private def linear7Chunk26 : Array Int := #[
  Int.negSucc 1, Int.negSucc 1, 12, Int.negSucc 3, Int.negSucc 1, Int.negSucc 1, 8, 0,
  0, Int.negSucc 3, 0, 0, 0, 4, 0, 0,
  Int.negSucc 17, 22, Int.negSucc 13, Int.negSucc 17, Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5,
  Int.negSucc 5, 10, Int.negSucc 1, Int.negSucc 5, Int.negSucc 1, 6, 2, Int.negSucc 1,
  2, 0, 0, Int.negSucc 5, 0, Int.negSucc 0, Int.negSucc 0, 0,
  2, 0, 0, Int.negSucc 5, 0, Int.negSucc 0, Int.negSucc 0, 0,
  0, 0, 0, 0, 0, 0, 4, 0,
  0, 0, 0, 0, 0, 0, 0, 0
]

private def linear7Chunk27 : Array Int := #[
  2, Int.negSucc 3, Int.negSucc 0, 2, 2, Int.negSucc 1, Int.negSucc 0, 2,
  2, Int.negSucc 1, Int.negSucc 0, 2, Int.negSucc 1, 0, 1, Int.negSucc 1,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 2, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5,
  0, Int.negSucc 0, Int.negSucc 0, Int.negSucc 0, 2, Int.negSucc 3, Int.negSucc 5, Int.negSucc 5,
  0, 0, 0, 0, 80, Int.negSucc 15, 16, 32,
  0, 0, 0, 0, Int.negSucc 63, 16, 0, Int.negSucc 31,
  1, Int.negSucc 3, Int.negSucc 2, 0, Int.negSucc 0, Int.negSucc 1, 1, 2,
  1, Int.negSucc 1, Int.negSucc 2, 2, 1, 0, Int.negSucc 0, 0
]

private def linear7Chunk28 : Array Int := #[
  Int.negSucc 1, Int.negSucc 0, 1, 1, Int.negSucc 1, Int.negSucc 1, 4, Int.negSucc 3,
  Int.negSucc 0, 0, 1, 1, 2, 2, 0, 0,
  8, Int.negSucc 7, 16, 0, Int.negSucc 15, 0, 56, Int.negSucc 39,
  0, 0, 8, Int.negSucc 7, 8, Int.negSucc 7, Int.negSucc 47, 32,
  2, Int.negSucc 9, Int.negSucc 0, 2, 2, Int.negSucc 7, Int.negSucc 0, 2,
  Int.negSucc 1, 8, 1, Int.negSucc 1, 2, Int.negSucc 5, Int.negSucc 0, 2,
  Int.negSucc 0, 0, 0, 0, 0, 0, 0, 0,
  Int.negSucc 2, 0, 0, 0, 0, 0, 0, 0
]

private def linear7Chunk29 : Array Int := #[
  Int.negSucc 79, 16, Int.negSucc 15, Int.negSucc 31, Int.negSucc 15, 0, Int.negSucc 15, 0,
  64, Int.negSucc 15, 0, 32, Int.negSucc 15, 0, Int.negSucc 15, 0,
  0, Int.negSucc 7, 2, Int.negSucc 5, 4, Int.negSucc 3, Int.negSucc 1, 6,
  4, Int.negSucc 3, 2, Int.negSucc 1, 0, 0, Int.negSucc 1, 2,
  Int.negSucc 1, 0, Int.negSucc 1, 0, Int.negSucc 1, Int.negSucc 3, Int.negSucc 1, 0,
  Int.negSucc 1, 1, 0, 3, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 27, 12, Int.negSucc 11, Int.negSucc 19, 28, Int.negSucc 3, 8, 16,
  Int.negSucc 3, 4, Int.negSucc 15, 0, Int.negSucc 11, Int.negSucc 3, 4, Int.negSucc 3
]

private def linear7Chunk30 : Array Int := #[
  22, Int.negSucc 17, Int.negSucc 17, Int.negSucc 13, 10, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1,
  10, Int.negSucc 5, Int.negSucc 5, Int.negSucc 1, 6, Int.negSucc 1, Int.negSucc 1, 2,
  2, 0, 0, Int.negSucc 5, 0, Int.negSucc 2, Int.negSucc 2, 0,
  Int.negSucc 1, 0, 0, 6, 0, Int.negSucc 0, Int.negSucc 0, 0,
  4, Int.negSucc 11, 8, 4, Int.negSucc 3, 4, 0, Int.negSucc 3,
  0, Int.negSucc 7, 8, 0, 4, Int.negSucc 3, 0, 4,
  2, 0, 0, 4, Int.negSucc 1, 0, 0, 0,
  2, 0, 0, 0, Int.negSucc 1, 0, 0, Int.negSucc 3
]

private def linear7Chunk31 : Array Int := #[
  Int.negSucc 0, 0, 0, 1, Int.negSucc 0, 0, 0, 1,
  Int.negSucc 1, Int.negSucc 1, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 32, Int.negSucc 31, Int.negSucc 7, 0, Int.negSucc 23, 32, 0,
  Int.negSucc 5, 0, 0, 1, Int.negSucc 3, 0, 0, 1,
  4, 0, 0, Int.negSucc 0, Int.negSucc 1, 0, 0, 1,
  0, 0, 0, 0, Int.negSucc 0, 0, 0, 0,
  0, 0, 0, 0, Int.negSucc 0, 0, 0, 0
]

private def linear7Chunk32 : Array Int := #[
  0, 0, 0, 0, 32, Int.negSucc 15, 48, 16,
  0, 0, 0, 0, 16, Int.negSucc 15, 48, 0,
  0, Int.negSucc 2, Int.negSucc 3, 1, Int.negSucc 1, Int.negSucc 0, 2, 1,
  2, Int.negSucc 2, Int.negSucc 1, 1, 0, 1, 0, Int.negSucc 0,
  0, 0, Int.negSucc 3, 4, 0, 1, 1, 1,
  0, 0, 0, 0, Int.negSucc 0, 2, 3, 3,
  8, Int.negSucc 23, 48, Int.negSucc 15, Int.negSucc 15, 0, Int.negSucc 7, Int.negSucc 7,
  0, Int.negSucc 31, 40, Int.negSucc 7, 8, 8, 0, 0
]

private def linear7Chunk33 : Array Int := #[
  Int.negSucc 13, Int.negSucc 9, 18, Int.negSucc 13, Int.negSucc 9, Int.negSucc 5, 14, Int.negSucc 9,
  10, 6, Int.negSucc 13, 10, Int.negSucc 5, Int.negSucc 1, 10, Int.negSucc 5,
  Int.negSucc 0, 0, 0, 0, Int.negSucc 2, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  16, Int.negSucc 7, 4, 4, 12, Int.negSucc 3, 0, 4,
  Int.negSucc 3, 4, Int.negSucc 3, 0, 4, Int.negSucc 3, 4, 0,
  Int.negSucc 9, Int.negSucc 13, Int.negSucc 13, 18, Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, 14,
  Int.negSucc 5, Int.negSucc 9, Int.negSucc 9, 14, 2, 6, 6, Int.negSucc 9
]

private def linear7Chunk34 : Array Int := #[
  0, 1, 1, 1, 0, 3, 3, 3,
  2, 2, 0, 0, Int.negSucc 1, Int.negSucc 1, 0, 0,
  0, 0, 12, 4, 0, 0, 12, 0,
  0, 0, 0, Int.negSucc 3, 0, 0, 0, 4,
  Int.negSucc 11, 0, 0, Int.negSucc 1, Int.negSucc 7, 0, 0, Int.negSucc 1,
  8, 0, 0, 2, 12, 0, 0, 2,
  Int.negSucc 7, Int.negSucc 1, 0, 6, Int.negSucc 7, Int.negSucc 1, 0, 6,
  Int.negSucc 0, 0, 1, 0, Int.negSucc 0, 0, 1, 0
]

private def linear7Chunk35 : Array Int := #[
  0, 0, 0, 0, 0, 0, 0, 0,
  16, Int.negSucc 7, 24, 8, 8, Int.negSucc 7, 24, 0,
  Int.negSucc 0, 4, 3, 0, 1, 2, Int.negSucc 0, Int.negSucc 1,
  1, Int.negSucc 1, Int.negSucc 2, 2, 1, 0, Int.negSucc 0, 0,
  Int.negSucc 0, 2, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0,
  Int.negSucc 7, Int.negSucc 7, 64, Int.negSucc 31, 0, Int.negSucc 15, 8, 8,
  0, 0, Int.negSucc 55, 24, Int.negSucc 7, Int.negSucc 7, 0, 0
]

def linearAt7 (j : Fin 2304) : Int :=
  let a := match j.val / 64 with
    | 0 => linear7Chunk0
    | 1 => linear7Chunk1
    | 2 => linear7Chunk2
    | 3 => linear7Chunk3
    | 4 => linear7Chunk4
    | 5 => linear7Chunk5
    | 6 => linear7Chunk6
    | 7 => linear7Chunk7
    | 8 => linear7Chunk8
    | 9 => linear7Chunk9
    | 10 => linear7Chunk10
    | 11 => linear7Chunk11
    | 12 => linear7Chunk12
    | 13 => linear7Chunk13
    | 14 => linear7Chunk14
    | 15 => linear7Chunk15
    | 16 => linear7Chunk16
    | 17 => linear7Chunk17
    | 18 => linear7Chunk18
    | 19 => linear7Chunk19
    | 20 => linear7Chunk20
    | 21 => linear7Chunk21
    | 22 => linear7Chunk22
    | 23 => linear7Chunk23
    | 24 => linear7Chunk24
    | 25 => linear7Chunk25
    | 26 => linear7Chunk26
    | 27 => linear7Chunk27
    | 28 => linear7Chunk28
    | 29 => linear7Chunk29
    | 30 => linear7Chunk30
    | 31 => linear7Chunk31
    | 32 => linear7Chunk32
    | 33 => linear7Chunk33
    | 34 => linear7Chunk34
    | 35 => linear7Chunk35
    | _ => #[]
  a.getD (j.val % 64) 0

end Brent.Paper2.JetCertificate
