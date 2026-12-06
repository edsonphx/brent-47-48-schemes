import Brent.Paper2.JetCertificate.ArchiveReplay

/-! Exact simplex node checks [2016,2048). Each node is its own kernel decision. -/
namespace Brent.Paper2.JetCertificate
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem node2016 : checkNode (2016 : NodeIndex) = true := by
  decide +kernel

private theorem node2017 : checkNode (2017 : NodeIndex) = true := by
  decide +kernel

private theorem node2018 : checkNode (2018 : NodeIndex) = true := by
  decide +kernel

private theorem node2019 : checkNode (2019 : NodeIndex) = true := by
  decide +kernel

private theorem node2020 : checkNode (2020 : NodeIndex) = true := by
  decide +kernel

private theorem node2021 : checkNode (2021 : NodeIndex) = true := by
  decide +kernel

private theorem node2022 : checkNode (2022 : NodeIndex) = true := by
  decide +kernel

private theorem node2023 : checkNode (2023 : NodeIndex) = true := by
  decide +kernel

private theorem node2024 : checkNode (2024 : NodeIndex) = true := by
  decide +kernel

private theorem node2025 : checkNode (2025 : NodeIndex) = true := by
  decide +kernel

private theorem node2026 : checkNode (2026 : NodeIndex) = true := by
  decide +kernel

private theorem node2027 : checkNode (2027 : NodeIndex) = true := by
  decide +kernel

private theorem node2028 : checkNode (2028 : NodeIndex) = true := by
  decide +kernel

private theorem node2029 : checkNode (2029 : NodeIndex) = true := by
  decide +kernel

private theorem node2030 : checkNode (2030 : NodeIndex) = true := by
  decide +kernel

private theorem node2031 : checkNode (2031 : NodeIndex) = true := by
  decide +kernel

private theorem node2032 : checkNode (2032 : NodeIndex) = true := by
  decide +kernel

private theorem node2033 : checkNode (2033 : NodeIndex) = true := by
  decide +kernel

private theorem node2034 : checkNode (2034 : NodeIndex) = true := by
  decide +kernel

private theorem node2035 : checkNode (2035 : NodeIndex) = true := by
  decide +kernel

private theorem node2036 : checkNode (2036 : NodeIndex) = true := by
  decide +kernel

private theorem node2037 : checkNode (2037 : NodeIndex) = true := by
  decide +kernel

private theorem node2038 : checkNode (2038 : NodeIndex) = true := by
  decide +kernel

private theorem node2039 : checkNode (2039 : NodeIndex) = true := by
  decide +kernel

private theorem node2040 : checkNode (2040 : NodeIndex) = true := by
  decide +kernel

private theorem node2041 : checkNode (2041 : NodeIndex) = true := by
  decide +kernel

private theorem node2042 : checkNode (2042 : NodeIndex) = true := by
  decide +kernel

private theorem node2043 : checkNode (2043 : NodeIndex) = true := by
  decide +kernel

private theorem node2044 : checkNode (2044 : NodeIndex) = true := by
  decide +kernel

private theorem node2045 : checkNode (2045 : NodeIndex) = true := by
  decide +kernel

private theorem node2046 : checkNode (2046 : NodeIndex) = true := by
  decide +kernel

private theorem node2047 : checkNode (2047 : NodeIndex) = true := by
  decide +kernel

theorem checkedBlock063 (i : Fin 32) :
    checkNode (Fin.ofNat 5005 (2016 + i.val)) = true := by
  fin_cases i
  · exact node2016
  · exact node2017
  · exact node2018
  · exact node2019
  · exact node2020
  · exact node2021
  · exact node2022
  · exact node2023
  · exact node2024
  · exact node2025
  · exact node2026
  · exact node2027
  · exact node2028
  · exact node2029
  · exact node2030
  · exact node2031
  · exact node2032
  · exact node2033
  · exact node2034
  · exact node2035
  · exact node2036
  · exact node2037
  · exact node2038
  · exact node2039
  · exact node2040
  · exact node2041
  · exact node2042
  · exact node2043
  · exact node2044
  · exact node2045
  · exact node2046
  · exact node2047

end Brent.Paper2.JetCertificate
