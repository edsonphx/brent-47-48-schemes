import Brent.Paper2.Geometry.MovingCoreFrameData

/-! Common-denominator replay data. Products are checked as literal
sparse polynomial identities, not by sampling. -/
namespace Brent.Paper2.Geometry.MovingCoreFrameData
open Archive.SparseRat Archive.TransportCheck
structure Cleared where
  den : Poly
  num : Array Poly
/- Exact exponent and rational literals are shared transparently.
Small balanced chunks preserve every polynomial term and its order. -/

private def ce0000 : Archive.SparseRat.Exponent 6 := ![0,0,0,0,0,0]

private def ce0001 : Archive.SparseRat.Exponent 6 := ![0,0,0,1,0,0]

private def ce0002 : Archive.SparseRat.Exponent 6 := ![0,0,1,0,1,0]

private def ce0003 : Archive.SparseRat.Exponent 6 := ![1,1,0,0,0,0]

private def ce0004 : Archive.SparseRat.Exponent 6 := ![1,0,1,0,1,0]

private def ce0005 : Archive.SparseRat.Exponent 6 := ![0,1,0,0,0,0]

private def ce0006 : Archive.SparseRat.Exponent 6 := ![0,2,0,0,0,0]

private def ce0007 : Archive.SparseRat.Exponent 6 := ![0,0,1,0,0,0]

private def ce0008 : Archive.SparseRat.Exponent 6 := ![0,1,1,0,0,0]

private def ce0009 : Archive.SparseRat.Exponent 6 := ![0,1,0,1,0,0]

private def ce0010 : Archive.SparseRat.Exponent 6 := ![0,0,1,1,1,0]

private def ce0011 : Archive.SparseRat.Exponent 6 := ![1,2,0,0,0,0]

private def ce0012 : Archive.SparseRat.Exponent 6 := ![1,1,1,0,1,0]

private def ce0013 : Archive.SparseRat.Exponent 6 := ![0,1,1,0,1,0]

private def ce0014 : Archive.SparseRat.Exponent 6 := ![0,2,1,0,1,0]

private def ce0015 : Archive.SparseRat.Exponent 6 := ![1,0,0,0,0,0]

private def ce0016 : Archive.SparseRat.Exponent 6 := ![1,1,0,1,0,0]

private def ce0017 : Archive.SparseRat.Exponent 6 := ![1,0,1,1,1,0]

private def ce0018 : Archive.SparseRat.Exponent 6 := ![0,1,1,1,1,0]

private def ce0019 : Archive.SparseRat.Exponent 6 := ![2,1,0,0,0,0]

private def ce0020 : Archive.SparseRat.Exponent 6 := ![2,0,1,0,1,0]

private def ce0021 : Archive.SparseRat.Exponent 6 := ![0,3,0,1,0,0]

private def ce0022 : Archive.SparseRat.Exponent 6 := ![0,2,1,1,0,0]

private def ce0023 : Archive.SparseRat.Exponent 6 := ![0,2,1,1,1,0]

private def ce0024 : Archive.SparseRat.Exponent 6 := ![0,1,2,1,1,0]

private def ce0025 : Archive.SparseRat.Exponent 6 := ![0,1,2,0,0,0]

private def ce0026 : Archive.SparseRat.Exponent 6 := ![0,0,3,0,1,0]

private def ce0027 : Archive.SparseRat.Exponent 6 := ![0,1,2,0,1,0]

private def ce0028 : Archive.SparseRat.Exponent 6 := ![0,2,1,0,0,0]

private def ce0029 : Archive.SparseRat.Exponent 6 := ![0,3,0,0,0,0]

private def ce0030 : Archive.SparseRat.Exponent 6 := ![1,2,0,1,0,0]

private def ce0031 : Archive.SparseRat.Exponent 6 := ![1,1,1,1,1,0]

private def ce0032 : Archive.SparseRat.Exponent 6 := ![0,0,2,0,1,0]

private def ce0033 : Archive.SparseRat.Exponent 6 := ![1,0,1,0,0,0]

private def ce0034 : Archive.SparseRat.Exponent 6 := ![1,1,1,0,0,0]

private def ce0035 : Archive.SparseRat.Exponent 6 := ![1,0,2,0,2,0]

private def ce0036 : Archive.SparseRat.Exponent 6 := ![0,1,2,0,2,0]

private def ce0037 : Archive.SparseRat.Exponent 6 := ![1,2,1,0,1,0]

private def ce0038 : Archive.SparseRat.Exponent 6 := ![1,1,2,0,2,0]

private def ce0039 : Archive.SparseRat.Exponent 6 := ![1,2,1,0,0,0]

private def ce0040 : Archive.SparseRat.Exponent 6 := ![1,1,2,0,1,0]

private def ce0041 : Archive.SparseRat.Exponent 6 := ![0,3,1,0,1,0]

private def ce0042 : Archive.SparseRat.Exponent 6 := ![1,0,2,0,1,0]

private def ce0043 : Archive.SparseRat.Exponent 6 := ![1,3,0,0,0,0]

private def ce0044 : Archive.SparseRat.Exponent 6 := ![0,2,2,1,1,0]

private def ce0045 : Archive.SparseRat.Exponent 6 := ![1,4,0,0,0,0]

private def ce0046 : Archive.SparseRat.Exponent 6 := ![1,3,0,1,0,0]

private def ce0047 : Archive.SparseRat.Exponent 6 := ![1,4,0,1,0,0]

private def ce0048 : Archive.SparseRat.Exponent 6 := ![1,3,1,0,1,0]

private def ce0049 : Archive.SparseRat.Exponent 6 := ![1,2,1,1,1,0]

private def ce0050 : Archive.SparseRat.Exponent 6 := ![1,3,1,1,1,0]

private def ce0051 : Archive.SparseRat.Exponent 6 := ![1,1,2,1,2,0]

private def ce0052 : Archive.SparseRat.Exponent 6 := ![1,2,2,1,2,0]

private def ce0053 : Archive.SparseRat.Exponent 6 := ![1,2,2,0,1,0]

private def ce0054 : Archive.SparseRat.Exponent 6 := ![1,1,2,1,1,0]

private def ce0055 : Archive.SparseRat.Exponent 6 := ![1,2,2,1,1,0]

private def ce0056 : Archive.SparseRat.Exponent 6 := ![1,0,3,1,2,0]

private def ce0057 : Archive.SparseRat.Exponent 6 := ![1,1,3,1,2,0]

private def ce0058 : Archive.SparseRat.Exponent 6 := ![0,3,1,1,1,0]

private def ce0059 : Archive.SparseRat.Exponent 6 := ![0,2,2,1,2,0]

private def ce0060 : Archive.SparseRat.Exponent 6 := ![0,2,0,1,0,0]

private def ce0061 : Archive.SparseRat.Exponent 6 := ![0,0,2,1,1,0]

private def ce0062 : Archive.SparseRat.Exponent 6 := ![0,0,1,1,0,0]

private def ce0063 : Archive.SparseRat.Exponent 6 := ![0,1,0,0,1,0]

private def ce0064 : Archive.SparseRat.Exponent 6 := ![0,2,0,0,1,0]

private def ce0065 : Archive.SparseRat.Exponent 6 := ![0,0,1,0,2,0]

private def ce0066 : Archive.SparseRat.Exponent 6 := ![0,1,1,0,2,0]

private def ce0067 : Archive.SparseRat.Exponent 6 := ![0,0,2,0,2,0]

private def ce0068 : Archive.SparseRat.Exponent 6 := ![1,0,2,1,2,0]

private def ce0069 : Archive.SparseRat.Exponent 6 := ![1,3,2,1,1,0]

private def ce0070 : Archive.SparseRat.Exponent 6 := ![1,2,3,1,2,0]

private def ce0071 : Archive.SparseRat.Exponent 6 := ![0,3,3,1,2,0]

private def ce0072 : Archive.SparseRat.Exponent 6 := ![1,1,4,1,3,0]

private def ce0073 : Archive.SparseRat.Exponent 6 := ![0,2,4,1,3,0]

private def ce0074 : Archive.SparseRat.Exponent 6 := ![2,4,0,0,0,0]

private def ce0075 : Archive.SparseRat.Exponent 6 := ![2,5,0,0,0,0]

private def ce0076 : Archive.SparseRat.Exponent 6 := ![2,3,1,0,1,0]

private def ce0077 : Archive.SparseRat.Exponent 6 := ![1,4,1,0,1,0]

private def ce0078 : Archive.SparseRat.Exponent 6 := ![2,4,1,0,1,0]

private def ce0079 : Archive.SparseRat.Exponent 6 := ![1,5,1,0,1,0]

private def ce0080 : Archive.SparseRat.Exponent 6 := ![1,4,1,1,1,0]

private def ce0081 : Archive.SparseRat.Exponent 6 := ![1,5,1,1,1,0]

private def ce0082 : Archive.SparseRat.Exponent 6 := ![2,2,2,0,2,0]

private def ce0083 : Archive.SparseRat.Exponent 6 := ![1,3,2,0,2,0]

private def ce0084 : Archive.SparseRat.Exponent 6 := ![2,3,2,0,2,0]

private def ce0085 : Archive.SparseRat.Exponent 6 := ![1,4,2,0,2,0]

private def ce0086 : Archive.SparseRat.Exponent 6 := ![1,3,2,1,2,0]

private def ce0087 : Archive.SparseRat.Exponent 6 := ![1,4,2,1,2,0]

private def ce0088 : Archive.SparseRat.Exponent 6 := ![2,1,3,0,3,0]

private def ce0089 : Archive.SparseRat.Exponent 6 := ![1,2,3,0,3,0]

private def ce0090 : Archive.SparseRat.Exponent 6 := ![2,2,3,0,3,0]

private def ce0091 : Archive.SparseRat.Exponent 6 := ![1,3,3,0,3,0]

private def ce0092 : Archive.SparseRat.Exponent 6 := ![1,2,3,1,3,0]

private def ce0093 : Archive.SparseRat.Exponent 6 := ![1,3,3,1,3,0]

private def ce0094 : Archive.SparseRat.Exponent 6 := ![2,2,2,0,1,0]

private def ce0095 : Archive.SparseRat.Exponent 6 := ![2,3,2,0,1,0]

private def ce0096 : Archive.SparseRat.Exponent 6 := ![2,1,3,0,2,0]

private def ce0097 : Archive.SparseRat.Exponent 6 := ![1,2,3,0,2,0]

private def ce0098 : Archive.SparseRat.Exponent 6 := ![2,2,3,0,2,0]

private def ce0099 : Archive.SparseRat.Exponent 6 := ![1,3,3,0,2,0]

private def ce0100 : Archive.SparseRat.Exponent 6 := ![1,3,3,1,2,0]

private def ce0101 : Archive.SparseRat.Exponent 6 := ![2,0,4,0,3,0]

private def ce0102 : Archive.SparseRat.Exponent 6 := ![1,1,4,0,3,0]

private def ce0103 : Archive.SparseRat.Exponent 6 := ![2,1,4,0,3,0]

private def ce0104 : Archive.SparseRat.Exponent 6 := ![0,2,4,0,3,0]

private def ce0105 : Archive.SparseRat.Exponent 6 := ![1,2,4,0,3,0]

private def ce0106 : Archive.SparseRat.Exponent 6 := ![0,3,4,0,3,0]

private def ce0107 : Archive.SparseRat.Exponent 6 := ![1,2,4,1,3,0]

private def ce0108 : Archive.SparseRat.Exponent 6 := ![0,3,4,1,3,0]

private def ce0109 : Archive.SparseRat.Exponent 6 := ![0,1,1,1,0,0]

private def ce0110 : Archive.SparseRat.Exponent 6 := ![0,2,3,1,2,0]

private def ce0111 : Archive.SparseRat.Exponent 6 := ![1,0,4,1,3,0]

private def ce0112 : Archive.SparseRat.Exponent 6 := ![0,1,4,1,3,0]

private def ce0113 : Archive.SparseRat.Exponent 6 := ![1,3,2,0,1,0]

private def ce0114 : Archive.SparseRat.Exponent 6 := ![0,3,3,0,2,0]

private def ce0115 : Archive.SparseRat.Exponent 6 := ![0,1,2,1,2,0]

private def ce0116 : Archive.SparseRat.Exponent 6 := ![5,4,1,1,1,0]

private def ce0117 : Archive.SparseRat.Exponent 6 := ![5,5,1,1,1,0]

private def ce0118 : Archive.SparseRat.Exponent 6 := ![5,6,1,1,1,0]

private def ce0119 : Archive.SparseRat.Exponent 6 := ![5,7,1,1,1,0]

private def ce0120 : Archive.SparseRat.Exponent 6 := ![4,5,2,1,1,0]

private def ce0121 : Archive.SparseRat.Exponent 6 := ![4,6,2,1,1,0]

private def ce0122 : Archive.SparseRat.Exponent 6 := ![4,7,2,1,1,0]

private def ce0123 : Archive.SparseRat.Exponent 6 := ![4,8,2,1,1,0]

private def ce0124 : Archive.SparseRat.Exponent 6 := ![3,6,3,1,1,0]

private def ce0125 : Archive.SparseRat.Exponent 6 := ![3,7,3,1,1,0]

private def ce0126 : Archive.SparseRat.Exponent 6 := ![3,8,3,1,1,0]

private def ce0127 : Archive.SparseRat.Exponent 6 := ![3,9,3,1,1,0]

private def ce0128 : Archive.SparseRat.Exponent 6 := ![5,3,2,1,2,0]

private def ce0129 : Archive.SparseRat.Exponent 6 := ![5,4,2,1,2,0]

private def ce0130 : Archive.SparseRat.Exponent 6 := ![5,5,2,1,2,0]

private def ce0131 : Archive.SparseRat.Exponent 6 := ![5,6,2,1,2,0]

private def ce0132 : Archive.SparseRat.Exponent 6 := ![4,4,3,1,2,0]

private def ce0133 : Archive.SparseRat.Exponent 6 := ![4,5,3,1,2,0]

private def ce0134 : Archive.SparseRat.Exponent 6 := ![4,6,3,1,2,0]

private def ce0135 : Archive.SparseRat.Exponent 6 := ![4,7,3,1,2,0]

private def ce0136 : Archive.SparseRat.Exponent 6 := ![3,5,4,1,2,0]

private def ce0137 : Archive.SparseRat.Exponent 6 := ![3,6,4,1,2,0]

private def ce0138 : Archive.SparseRat.Exponent 6 := ![3,7,4,1,2,0]

private def ce0139 : Archive.SparseRat.Exponent 6 := ![3,8,4,1,2,0]

private def ce0140 : Archive.SparseRat.Exponent 6 := ![2,6,5,1,2,0]

private def ce0141 : Archive.SparseRat.Exponent 6 := ![2,7,5,1,2,0]

private def ce0142 : Archive.SparseRat.Exponent 6 := ![2,8,5,1,2,0]

private def ce0143 : Archive.SparseRat.Exponent 6 := ![5,2,3,1,3,0]

private def ce0144 : Archive.SparseRat.Exponent 6 := ![5,3,3,1,3,0]

private def ce0145 : Archive.SparseRat.Exponent 6 := ![5,4,3,1,3,0]

private def ce0146 : Archive.SparseRat.Exponent 6 := ![5,5,3,1,3,0]

private def ce0147 : Archive.SparseRat.Exponent 6 := ![4,3,4,1,3,0]

private def ce0148 : Archive.SparseRat.Exponent 6 := ![4,4,4,1,3,0]

private def ce0149 : Archive.SparseRat.Exponent 6 := ![4,5,4,1,3,0]

private def ce0150 : Archive.SparseRat.Exponent 6 := ![4,6,4,1,3,0]

private def ce0151 : Archive.SparseRat.Exponent 6 := ![3,4,5,1,3,0]

private def ce0152 : Archive.SparseRat.Exponent 6 := ![3,5,5,1,3,0]

private def ce0153 : Archive.SparseRat.Exponent 6 := ![3,6,5,1,3,0]

private def ce0154 : Archive.SparseRat.Exponent 6 := ![3,7,5,1,3,0]

private def ce0155 : Archive.SparseRat.Exponent 6 := ![2,5,6,1,3,0]

private def ce0156 : Archive.SparseRat.Exponent 6 := ![2,6,6,1,3,0]

private def ce0157 : Archive.SparseRat.Exponent 6 := ![2,7,6,1,3,0]

private def ce0158 : Archive.SparseRat.Exponent 6 := ![1,6,7,1,3,0]

private def ce0159 : Archive.SparseRat.Exponent 6 := ![1,7,7,1,3,0]

private def ce0160 : Archive.SparseRat.Exponent 6 := ![5,1,4,1,4,0]

private def ce0161 : Archive.SparseRat.Exponent 6 := ![5,2,4,1,4,0]

private def ce0162 : Archive.SparseRat.Exponent 6 := ![5,3,4,1,4,0]

private def ce0163 : Archive.SparseRat.Exponent 6 := ![5,4,4,1,4,0]

private def ce0164 : Archive.SparseRat.Exponent 6 := ![4,2,5,1,4,0]

private def ce0165 : Archive.SparseRat.Exponent 6 := ![4,3,5,1,4,0]

private def ce0166 : Archive.SparseRat.Exponent 6 := ![4,4,5,1,4,0]

private def ce0167 : Archive.SparseRat.Exponent 6 := ![4,5,5,1,4,0]

private def ce0168 : Archive.SparseRat.Exponent 6 := ![3,3,6,1,4,0]

private def ce0169 : Archive.SparseRat.Exponent 6 := ![3,4,6,1,4,0]

private def ce0170 : Archive.SparseRat.Exponent 6 := ![3,5,6,1,4,0]

private def ce0171 : Archive.SparseRat.Exponent 6 := ![3,6,6,1,4,0]

private def ce0172 : Archive.SparseRat.Exponent 6 := ![2,4,7,1,4,0]

private def ce0173 : Archive.SparseRat.Exponent 6 := ![2,5,7,1,4,0]

private def ce0174 : Archive.SparseRat.Exponent 6 := ![2,6,7,1,4,0]

private def ce0175 : Archive.SparseRat.Exponent 6 := ![1,5,8,1,4,0]

private def ce0176 : Archive.SparseRat.Exponent 6 := ![1,6,8,1,4,0]

private def ce0177 : Archive.SparseRat.Exponent 6 := ![6,5,0,0,0,0]

private def ce0178 : Archive.SparseRat.Exponent 6 := ![6,6,0,0,0,0]

private def ce0179 : Archive.SparseRat.Exponent 6 := ![6,7,0,0,0,0]

private def ce0180 : Archive.SparseRat.Exponent 6 := ![6,8,0,0,0,0]

private def ce0181 : Archive.SparseRat.Exponent 6 := ![5,6,1,0,0,0]

private def ce0182 : Archive.SparseRat.Exponent 6 := ![5,7,1,0,0,0]

private def ce0183 : Archive.SparseRat.Exponent 6 := ![5,8,1,0,0,0]

private def ce0184 : Archive.SparseRat.Exponent 6 := ![5,9,1,0,0,0]

private def ce0185 : Archive.SparseRat.Exponent 6 := ![4,7,2,0,0,0]

private def ce0186 : Archive.SparseRat.Exponent 6 := ![4,8,2,0,0,0]

private def ce0187 : Archive.SparseRat.Exponent 6 := ![4,9,2,0,0,0]

private def ce0188 : Archive.SparseRat.Exponent 6 := ![4,10,2,0,0,0]

private def ce0189 : Archive.SparseRat.Exponent 6 := ![6,4,1,0,1,0]

private def ce0190 : Archive.SparseRat.Exponent 6 := ![6,5,1,0,1,0]

private def ce0191 : Archive.SparseRat.Exponent 6 := ![6,6,1,0,1,0]

private def ce0192 : Archive.SparseRat.Exponent 6 := ![6,7,1,0,1,0]

private def ce0193 : Archive.SparseRat.Exponent 6 := ![5,5,2,0,1,0]

private def ce0194 : Archive.SparseRat.Exponent 6 := ![5,6,2,0,1,0]

private def ce0195 : Archive.SparseRat.Exponent 6 := ![5,7,2,0,1,0]

private def ce0196 : Archive.SparseRat.Exponent 6 := ![5,8,2,0,1,0]

private def ce0197 : Archive.SparseRat.Exponent 6 := ![4,6,3,0,1,0]

private def ce0198 : Archive.SparseRat.Exponent 6 := ![4,7,3,0,1,0]

private def ce0199 : Archive.SparseRat.Exponent 6 := ![4,8,3,0,1,0]

private def ce0200 : Archive.SparseRat.Exponent 6 := ![4,9,3,0,1,0]

private def ce0201 : Archive.SparseRat.Exponent 6 := ![3,7,4,0,1,0]

private def ce0202 : Archive.SparseRat.Exponent 6 := ![3,8,4,0,1,0]

private def ce0203 : Archive.SparseRat.Exponent 6 := ![3,9,4,0,1,0]

private def ce0204 : Archive.SparseRat.Exponent 6 := ![6,3,2,0,2,0]

private def ce0205 : Archive.SparseRat.Exponent 6 := ![6,4,2,0,2,0]

private def ce0206 : Archive.SparseRat.Exponent 6 := ![6,5,2,0,2,0]

private def ce0207 : Archive.SparseRat.Exponent 6 := ![6,6,2,0,2,0]

private def ce0208 : Archive.SparseRat.Exponent 6 := ![5,4,3,0,2,0]

private def ce0209 : Archive.SparseRat.Exponent 6 := ![5,5,3,0,2,0]

private def ce0210 : Archive.SparseRat.Exponent 6 := ![5,6,3,0,2,0]

private def ce0211 : Archive.SparseRat.Exponent 6 := ![5,7,3,0,2,0]

private def ce0212 : Archive.SparseRat.Exponent 6 := ![4,5,4,0,2,0]

private def ce0213 : Archive.SparseRat.Exponent 6 := ![4,6,4,0,2,0]

private def ce0214 : Archive.SparseRat.Exponent 6 := ![4,7,4,0,2,0]

private def ce0215 : Archive.SparseRat.Exponent 6 := ![4,8,4,0,2,0]

private def ce0216 : Archive.SparseRat.Exponent 6 := ![3,6,5,0,2,0]

private def ce0217 : Archive.SparseRat.Exponent 6 := ![3,7,5,0,2,0]

private def ce0218 : Archive.SparseRat.Exponent 6 := ![3,8,5,0,2,0]

private def ce0219 : Archive.SparseRat.Exponent 6 := ![2,7,6,0,2,0]

private def ce0220 : Archive.SparseRat.Exponent 6 := ![2,8,6,0,2,0]

private def ce0221 : Archive.SparseRat.Exponent 6 := ![6,2,3,0,3,0]

private def ce0222 : Archive.SparseRat.Exponent 6 := ![6,3,3,0,3,0]

private def ce0223 : Archive.SparseRat.Exponent 6 := ![6,4,3,0,3,0]

private def ce0224 : Archive.SparseRat.Exponent 6 := ![6,5,3,0,3,0]

private def ce0225 : Archive.SparseRat.Exponent 6 := ![5,3,4,0,3,0]

private def ce0226 : Archive.SparseRat.Exponent 6 := ![5,4,4,0,3,0]

private def ce0227 : Archive.SparseRat.Exponent 6 := ![5,5,4,0,3,0]

private def ce0228 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,3,0]

private def ce0229 : Archive.SparseRat.Exponent 6 := ![4,4,5,0,3,0]

private def ce0230 : Archive.SparseRat.Exponent 6 := ![4,5,5,0,3,0]

private def ce0231 : Archive.SparseRat.Exponent 6 := ![4,6,5,0,3,0]

private def ce0232 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,3,0]

private def ce0233 : Archive.SparseRat.Exponent 6 := ![3,5,6,0,3,0]

private def ce0234 : Archive.SparseRat.Exponent 6 := ![3,6,6,0,3,0]

private def ce0235 : Archive.SparseRat.Exponent 6 := ![3,7,6,0,3,0]

private def ce0236 : Archive.SparseRat.Exponent 6 := ![2,6,7,0,3,0]

private def ce0237 : Archive.SparseRat.Exponent 6 := ![2,7,7,0,3,0]

private def ce0238 : Archive.SparseRat.Exponent 6 := ![6,1,4,0,4,0]

private def ce0239 : Archive.SparseRat.Exponent 6 := ![6,2,4,0,4,0]

private def ce0240 : Archive.SparseRat.Exponent 6 := ![6,3,4,0,4,0]

private def ce0241 : Archive.SparseRat.Exponent 6 := ![6,4,4,0,4,0]

private def ce0242 : Archive.SparseRat.Exponent 6 := ![5,2,5,0,4,0]

private def ce0243 : Archive.SparseRat.Exponent 6 := ![5,3,5,0,4,0]

private def ce0244 : Archive.SparseRat.Exponent 6 := ![5,4,5,0,4,0]

private def ce0245 : Archive.SparseRat.Exponent 6 := ![5,5,5,0,4,0]

private def ce0246 : Archive.SparseRat.Exponent 6 := ![4,3,6,0,4,0]

private def ce0247 : Archive.SparseRat.Exponent 6 := ![4,4,6,0,4,0]

private def ce0248 : Archive.SparseRat.Exponent 6 := ![4,5,6,0,4,0]

private def ce0249 : Archive.SparseRat.Exponent 6 := ![4,6,6,0,4,0]

private def ce0250 : Archive.SparseRat.Exponent 6 := ![3,4,7,0,4,0]

private def ce0251 : Archive.SparseRat.Exponent 6 := ![3,5,7,0,4,0]

private def ce0252 : Archive.SparseRat.Exponent 6 := ![3,6,7,0,4,0]

private def ce0253 : Archive.SparseRat.Exponent 6 := ![2,5,8,0,4,0]

private def ce0254 : Archive.SparseRat.Exponent 6 := ![2,6,8,0,4,0]

private def ce0255 : Archive.SparseRat.Exponent 6 := ![6,5,0,1,0,0]

private def ce0256 : Archive.SparseRat.Exponent 6 := ![6,6,0,1,0,0]

private def ce0257 : Archive.SparseRat.Exponent 6 := ![6,7,0,1,0,0]

private def ce0258 : Archive.SparseRat.Exponent 6 := ![6,8,0,1,0,0]

private def ce0259 : Archive.SparseRat.Exponent 6 := ![5,6,1,1,0,0]

private def ce0260 : Archive.SparseRat.Exponent 6 := ![5,7,1,1,0,0]

private def ce0261 : Archive.SparseRat.Exponent 6 := ![5,8,1,1,0,0]

private def ce0262 : Archive.SparseRat.Exponent 6 := ![5,9,1,1,0,0]

private def ce0263 : Archive.SparseRat.Exponent 6 := ![4,7,2,1,0,0]

private def ce0264 : Archive.SparseRat.Exponent 6 := ![4,8,2,1,0,0]

private def ce0265 : Archive.SparseRat.Exponent 6 := ![4,9,2,1,0,0]

private def ce0266 : Archive.SparseRat.Exponent 6 := ![4,10,2,1,0,0]

private def ce0267 : Archive.SparseRat.Exponent 6 := ![6,4,1,1,1,0]

private def ce0268 : Archive.SparseRat.Exponent 6 := ![6,5,1,1,1,0]

private def ce0269 : Archive.SparseRat.Exponent 6 := ![6,6,1,1,1,0]

private def ce0270 : Archive.SparseRat.Exponent 6 := ![6,7,1,1,1,0]

private def ce0271 : Archive.SparseRat.Exponent 6 := ![5,5,2,1,1,0]

private def ce0272 : Archive.SparseRat.Exponent 6 := ![5,6,2,1,1,0]

private def ce0273 : Archive.SparseRat.Exponent 6 := ![5,7,2,1,1,0]

private def ce0274 : Archive.SparseRat.Exponent 6 := ![5,8,2,1,1,0]

private def ce0275 : Archive.SparseRat.Exponent 6 := ![4,6,3,1,1,0]

private def ce0276 : Archive.SparseRat.Exponent 6 := ![4,7,3,1,1,0]

private def ce0277 : Archive.SparseRat.Exponent 6 := ![4,8,3,1,1,0]

private def ce0278 : Archive.SparseRat.Exponent 6 := ![4,9,3,1,1,0]

private def ce0279 : Archive.SparseRat.Exponent 6 := ![3,7,4,1,1,0]

private def ce0280 : Archive.SparseRat.Exponent 6 := ![3,8,4,1,1,0]

private def ce0281 : Archive.SparseRat.Exponent 6 := ![3,9,4,1,1,0]

private def ce0282 : Archive.SparseRat.Exponent 6 := ![6,3,2,1,2,0]

private def ce0283 : Archive.SparseRat.Exponent 6 := ![6,4,2,1,2,0]

private def ce0284 : Archive.SparseRat.Exponent 6 := ![6,5,2,1,2,0]

private def ce0285 : Archive.SparseRat.Exponent 6 := ![6,6,2,1,2,0]

private def ce0286 : Archive.SparseRat.Exponent 6 := ![5,4,3,1,2,0]

private def ce0287 : Archive.SparseRat.Exponent 6 := ![5,5,3,1,2,0]

private def ce0288 : Archive.SparseRat.Exponent 6 := ![5,6,3,1,2,0]

private def ce0289 : Archive.SparseRat.Exponent 6 := ![5,7,3,1,2,0]

private def ce0290 : Archive.SparseRat.Exponent 6 := ![4,5,4,1,2,0]

private def ce0291 : Archive.SparseRat.Exponent 6 := ![4,6,4,1,2,0]

private def ce0292 : Archive.SparseRat.Exponent 6 := ![4,7,4,1,2,0]

private def ce0293 : Archive.SparseRat.Exponent 6 := ![4,8,4,1,2,0]

private def ce0294 : Archive.SparseRat.Exponent 6 := ![3,6,5,1,2,0]

private def ce0295 : Archive.SparseRat.Exponent 6 := ![3,7,5,1,2,0]

private def ce0296 : Archive.SparseRat.Exponent 6 := ![3,8,5,1,2,0]

private def ce0297 : Archive.SparseRat.Exponent 6 := ![2,7,6,1,2,0]

private def ce0298 : Archive.SparseRat.Exponent 6 := ![2,8,6,1,2,0]

private def ce0299 : Archive.SparseRat.Exponent 6 := ![6,2,3,1,3,0]

private def ce0300 : Archive.SparseRat.Exponent 6 := ![6,3,3,1,3,0]

private def ce0301 : Archive.SparseRat.Exponent 6 := ![6,4,3,1,3,0]

private def ce0302 : Archive.SparseRat.Exponent 6 := ![6,5,3,1,3,0]

private def ce0303 : Archive.SparseRat.Exponent 6 := ![5,3,4,1,3,0]

private def ce0304 : Archive.SparseRat.Exponent 6 := ![5,4,4,1,3,0]

private def ce0305 : Archive.SparseRat.Exponent 6 := ![5,5,4,1,3,0]

private def ce0306 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,3,0]

private def ce0307 : Archive.SparseRat.Exponent 6 := ![4,4,5,1,3,0]

private def ce0308 : Archive.SparseRat.Exponent 6 := ![4,5,5,1,3,0]

private def ce0309 : Archive.SparseRat.Exponent 6 := ![4,6,5,1,3,0]

private def ce0310 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,3,0]

private def ce0311 : Archive.SparseRat.Exponent 6 := ![3,5,6,1,3,0]

private def ce0312 : Archive.SparseRat.Exponent 6 := ![3,6,6,1,3,0]

private def ce0313 : Archive.SparseRat.Exponent 6 := ![3,7,6,1,3,0]

private def ce0314 : Archive.SparseRat.Exponent 6 := ![2,6,7,1,3,0]

private def ce0315 : Archive.SparseRat.Exponent 6 := ![2,7,7,1,3,0]

private def ce0316 : Archive.SparseRat.Exponent 6 := ![6,1,4,1,4,0]

private def ce0317 : Archive.SparseRat.Exponent 6 := ![6,2,4,1,4,0]

private def ce0318 : Archive.SparseRat.Exponent 6 := ![6,3,4,1,4,0]

private def ce0319 : Archive.SparseRat.Exponent 6 := ![6,4,4,1,4,0]

private def ce0320 : Archive.SparseRat.Exponent 6 := ![5,2,5,1,4,0]

private def ce0321 : Archive.SparseRat.Exponent 6 := ![5,3,5,1,4,0]

private def ce0322 : Archive.SparseRat.Exponent 6 := ![5,4,5,1,4,0]

private def ce0323 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,4,0]

private def ce0324 : Archive.SparseRat.Exponent 6 := ![4,3,6,1,4,0]

private def ce0325 : Archive.SparseRat.Exponent 6 := ![4,4,6,1,4,0]

private def ce0326 : Archive.SparseRat.Exponent 6 := ![4,5,6,1,4,0]

private def ce0327 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,4,0]

private def ce0328 : Archive.SparseRat.Exponent 6 := ![3,4,7,1,4,0]

private def ce0329 : Archive.SparseRat.Exponent 6 := ![3,5,7,1,4,0]

private def ce0330 : Archive.SparseRat.Exponent 6 := ![3,6,7,1,4,0]

private def ce0331 : Archive.SparseRat.Exponent 6 := ![2,5,8,1,4,0]

private def ce0332 : Archive.SparseRat.Exponent 6 := ![2,6,8,1,4,0]

private def ce0333 : Archive.SparseRat.Exponent 6 := ![6,9,0,0,0,0]

private def ce0334 : Archive.SparseRat.Exponent 6 := ![5,10,1,0,0,0]

private def ce0335 : Archive.SparseRat.Exponent 6 := ![4,11,2,0,0,0]

private def ce0336 : Archive.SparseRat.Exponent 6 := ![5,5,1,0,1,0]

private def ce0337 : Archive.SparseRat.Exponent 6 := ![5,6,1,0,1,0]

private def ce0338 : Archive.SparseRat.Exponent 6 := ![5,7,1,0,1,0]

private def ce0339 : Archive.SparseRat.Exponent 6 := ![5,8,1,0,1,0]

private def ce0340 : Archive.SparseRat.Exponent 6 := ![6,8,1,0,1,0]

private def ce0341 : Archive.SparseRat.Exponent 6 := ![4,6,2,0,1,0]

private def ce0342 : Archive.SparseRat.Exponent 6 := ![4,7,2,0,1,0]

private def ce0343 : Archive.SparseRat.Exponent 6 := ![4,8,2,0,1,0]

private def ce0344 : Archive.SparseRat.Exponent 6 := ![4,9,2,0,1,0]

private def ce0345 : Archive.SparseRat.Exponent 6 := ![5,9,2,0,1,0]

private def ce0346 : Archive.SparseRat.Exponent 6 := ![3,7,3,0,1,0]

private def ce0347 : Archive.SparseRat.Exponent 6 := ![3,8,3,0,1,0]

private def ce0348 : Archive.SparseRat.Exponent 6 := ![3,9,3,0,1,0]

private def ce0349 : Archive.SparseRat.Exponent 6 := ![3,10,3,0,1,0]

private def ce0350 : Archive.SparseRat.Exponent 6 := ![4,10,3,0,1,0]

private def ce0351 : Archive.SparseRat.Exponent 6 := ![3,10,4,0,1,0]

private def ce0352 : Archive.SparseRat.Exponent 6 := ![5,8,1,1,1,0]

private def ce0353 : Archive.SparseRat.Exponent 6 := ![4,9,2,1,1,0]

private def ce0354 : Archive.SparseRat.Exponent 6 := ![3,10,3,1,1,0]

private def ce0355 : Archive.SparseRat.Exponent 6 := ![5,4,2,0,2,0]

private def ce0356 : Archive.SparseRat.Exponent 6 := ![5,5,2,0,2,0]

private def ce0357 : Archive.SparseRat.Exponent 6 := ![5,6,2,0,2,0]

private def ce0358 : Archive.SparseRat.Exponent 6 := ![5,7,2,0,2,0]

private def ce0359 : Archive.SparseRat.Exponent 6 := ![6,7,2,0,2,0]

private def ce0360 : Archive.SparseRat.Exponent 6 := ![4,5,3,0,2,0]

private def ce0361 : Archive.SparseRat.Exponent 6 := ![4,6,3,0,2,0]

private def ce0362 : Archive.SparseRat.Exponent 6 := ![4,7,3,0,2,0]

private def ce0363 : Archive.SparseRat.Exponent 6 := ![4,8,3,0,2,0]

private def ce0364 : Archive.SparseRat.Exponent 6 := ![5,8,3,0,2,0]

private def ce0365 : Archive.SparseRat.Exponent 6 := ![3,6,4,0,2,0]

private def ce0366 : Archive.SparseRat.Exponent 6 := ![3,7,4,0,2,0]

private def ce0367 : Archive.SparseRat.Exponent 6 := ![3,8,4,0,2,0]

private def ce0368 : Archive.SparseRat.Exponent 6 := ![3,9,4,0,2,0]

private def ce0369 : Archive.SparseRat.Exponent 6 := ![4,9,4,0,2,0]

private def ce0370 : Archive.SparseRat.Exponent 6 := ![2,7,5,0,2,0]

private def ce0371 : Archive.SparseRat.Exponent 6 := ![2,8,5,0,2,0]

private def ce0372 : Archive.SparseRat.Exponent 6 := ![2,9,5,0,2,0]

private def ce0373 : Archive.SparseRat.Exponent 6 := ![3,9,5,0,2,0]

private def ce0374 : Archive.SparseRat.Exponent 6 := ![2,9,6,0,2,0]

private def ce0375 : Archive.SparseRat.Exponent 6 := ![5,7,2,1,2,0]

private def ce0376 : Archive.SparseRat.Exponent 6 := ![4,8,3,1,2,0]

private def ce0377 : Archive.SparseRat.Exponent 6 := ![3,9,4,1,2,0]

private def ce0378 : Archive.SparseRat.Exponent 6 := ![2,9,5,1,2,0]

private def ce0379 : Archive.SparseRat.Exponent 6 := ![5,3,3,0,3,0]

private def ce0380 : Archive.SparseRat.Exponent 6 := ![5,4,3,0,3,0]

private def ce0381 : Archive.SparseRat.Exponent 6 := ![5,5,3,0,3,0]

private def ce0382 : Archive.SparseRat.Exponent 6 := ![5,6,3,0,3,0]

private def ce0383 : Archive.SparseRat.Exponent 6 := ![6,6,3,0,3,0]

private def ce0384 : Archive.SparseRat.Exponent 6 := ![4,4,4,0,3,0]

private def ce0385 : Archive.SparseRat.Exponent 6 := ![4,5,4,0,3,0]

private def ce0386 : Archive.SparseRat.Exponent 6 := ![4,6,4,0,3,0]

private def ce0387 : Archive.SparseRat.Exponent 6 := ![4,7,4,0,3,0]

private def ce0388 : Archive.SparseRat.Exponent 6 := ![5,7,4,0,3,0]

private def ce0389 : Archive.SparseRat.Exponent 6 := ![3,5,5,0,3,0]

private def ce0390 : Archive.SparseRat.Exponent 6 := ![3,6,5,0,3,0]

private def ce0391 : Archive.SparseRat.Exponent 6 := ![3,7,5,0,3,0]

private def ce0392 : Archive.SparseRat.Exponent 6 := ![3,8,5,0,3,0]

private def ce0393 : Archive.SparseRat.Exponent 6 := ![4,8,5,0,3,0]

private def ce0394 : Archive.SparseRat.Exponent 6 := ![2,6,6,0,3,0]

private def ce0395 : Archive.SparseRat.Exponent 6 := ![2,7,6,0,3,0]

private def ce0396 : Archive.SparseRat.Exponent 6 := ![2,8,6,0,3,0]

private def ce0397 : Archive.SparseRat.Exponent 6 := ![3,8,6,0,3,0]

private def ce0398 : Archive.SparseRat.Exponent 6 := ![1,7,7,0,3,0]

private def ce0399 : Archive.SparseRat.Exponent 6 := ![1,8,7,0,3,0]

private def ce0400 : Archive.SparseRat.Exponent 6 := ![2,8,7,0,3,0]

private def ce0401 : Archive.SparseRat.Exponent 6 := ![5,6,3,1,3,0]

private def ce0402 : Archive.SparseRat.Exponent 6 := ![4,7,4,1,3,0]

private def ce0403 : Archive.SparseRat.Exponent 6 := ![3,8,5,1,3,0]

private def ce0404 : Archive.SparseRat.Exponent 6 := ![2,8,6,1,3,0]

private def ce0405 : Archive.SparseRat.Exponent 6 := ![1,8,7,1,3,0]

private def ce0406 : Archive.SparseRat.Exponent 6 := ![5,2,4,0,4,0]

private def ce0407 : Archive.SparseRat.Exponent 6 := ![5,3,4,0,4,0]

private def ce0408 : Archive.SparseRat.Exponent 6 := ![5,4,4,0,4,0]

private def ce0409 : Archive.SparseRat.Exponent 6 := ![5,5,4,0,4,0]

private def ce0410 : Archive.SparseRat.Exponent 6 := ![6,5,4,0,4,0]

private def ce0411 : Archive.SparseRat.Exponent 6 := ![4,3,5,0,4,0]

private def ce0412 : Archive.SparseRat.Exponent 6 := ![4,4,5,0,4,0]

private def ce0413 : Archive.SparseRat.Exponent 6 := ![4,5,5,0,4,0]

private def ce0414 : Archive.SparseRat.Exponent 6 := ![4,6,5,0,4,0]

private def ce0415 : Archive.SparseRat.Exponent 6 := ![5,6,5,0,4,0]

private def ce0416 : Archive.SparseRat.Exponent 6 := ![3,4,6,0,4,0]

private def ce0417 : Archive.SparseRat.Exponent 6 := ![3,5,6,0,4,0]

private def ce0418 : Archive.SparseRat.Exponent 6 := ![3,6,6,0,4,0]

private def ce0419 : Archive.SparseRat.Exponent 6 := ![3,7,6,0,4,0]

private def ce0420 : Archive.SparseRat.Exponent 6 := ![4,7,6,0,4,0]

private def ce0421 : Archive.SparseRat.Exponent 6 := ![2,5,7,0,4,0]

private def ce0422 : Archive.SparseRat.Exponent 6 := ![2,6,7,0,4,0]

private def ce0423 : Archive.SparseRat.Exponent 6 := ![2,7,7,0,4,0]

private def ce0424 : Archive.SparseRat.Exponent 6 := ![3,7,7,0,4,0]

private def ce0425 : Archive.SparseRat.Exponent 6 := ![1,6,8,0,4,0]

private def ce0426 : Archive.SparseRat.Exponent 6 := ![1,7,8,0,4,0]

private def ce0427 : Archive.SparseRat.Exponent 6 := ![2,7,8,0,4,0]

private def ce0428 : Archive.SparseRat.Exponent 6 := ![5,5,4,1,4,0]

private def ce0429 : Archive.SparseRat.Exponent 6 := ![4,6,5,1,4,0]

private def ce0430 : Archive.SparseRat.Exponent 6 := ![3,7,6,1,4,0]

private def ce0431 : Archive.SparseRat.Exponent 6 := ![2,7,7,1,4,0]

private def ce0432 : Archive.SparseRat.Exponent 6 := ![1,7,8,1,4,0]

private def ce0433 : Archive.SparseRat.Exponent 6 := ![6,4,0,1,0,0]

private def ce0434 : Archive.SparseRat.Exponent 6 := ![5,5,1,1,0,0]

private def ce0435 : Archive.SparseRat.Exponent 6 := ![4,6,2,1,0,0]

private def ce0436 : Archive.SparseRat.Exponent 6 := ![6,3,1,1,1,0]

private def ce0437 : Archive.SparseRat.Exponent 6 := ![5,4,2,1,1,0]

private def ce0438 : Archive.SparseRat.Exponent 6 := ![4,5,3,1,1,0]

private def ce0439 : Archive.SparseRat.Exponent 6 := ![3,6,4,1,1,0]

private def ce0440 : Archive.SparseRat.Exponent 6 := ![5,4,1,2,1,0]

private def ce0441 : Archive.SparseRat.Exponent 6 := ![5,5,1,2,1,0]

private def ce0442 : Archive.SparseRat.Exponent 6 := ![5,6,1,2,1,0]

private def ce0443 : Archive.SparseRat.Exponent 6 := ![5,7,1,2,1,0]

private def ce0444 : Archive.SparseRat.Exponent 6 := ![4,5,2,2,1,0]

private def ce0445 : Archive.SparseRat.Exponent 6 := ![4,6,2,2,1,0]

private def ce0446 : Archive.SparseRat.Exponent 6 := ![4,7,2,2,1,0]

private def ce0447 : Archive.SparseRat.Exponent 6 := ![4,8,2,2,1,0]

private def ce0448 : Archive.SparseRat.Exponent 6 := ![3,6,3,2,1,0]

private def ce0449 : Archive.SparseRat.Exponent 6 := ![3,7,3,2,1,0]

private def ce0450 : Archive.SparseRat.Exponent 6 := ![3,8,3,2,1,0]

private def ce0451 : Archive.SparseRat.Exponent 6 := ![3,9,3,2,1,0]

private def ce0452 : Archive.SparseRat.Exponent 6 := ![6,2,2,1,2,0]

private def ce0453 : Archive.SparseRat.Exponent 6 := ![5,3,3,1,2,0]

private def ce0454 : Archive.SparseRat.Exponent 6 := ![4,4,4,1,2,0]

private def ce0455 : Archive.SparseRat.Exponent 6 := ![3,5,5,1,2,0]

private def ce0456 : Archive.SparseRat.Exponent 6 := ![2,6,6,1,2,0]

private def ce0457 : Archive.SparseRat.Exponent 6 := ![5,3,2,2,2,0]

private def ce0458 : Archive.SparseRat.Exponent 6 := ![5,4,2,2,2,0]

private def ce0459 : Archive.SparseRat.Exponent 6 := ![5,5,2,2,2,0]

private def ce0460 : Archive.SparseRat.Exponent 6 := ![5,6,2,2,2,0]

private def ce0461 : Archive.SparseRat.Exponent 6 := ![4,4,3,2,2,0]

private def ce0462 : Archive.SparseRat.Exponent 6 := ![4,5,3,2,2,0]

private def ce0463 : Archive.SparseRat.Exponent 6 := ![4,6,3,2,2,0]

private def ce0464 : Archive.SparseRat.Exponent 6 := ![4,7,3,2,2,0]

private def ce0465 : Archive.SparseRat.Exponent 6 := ![3,5,4,2,2,0]

private def ce0466 : Archive.SparseRat.Exponent 6 := ![3,6,4,2,2,0]

private def ce0467 : Archive.SparseRat.Exponent 6 := ![3,7,4,2,2,0]

private def ce0468 : Archive.SparseRat.Exponent 6 := ![3,8,4,2,2,0]

private def ce0469 : Archive.SparseRat.Exponent 6 := ![2,6,5,2,2,0]

private def ce0470 : Archive.SparseRat.Exponent 6 := ![2,7,5,2,2,0]

private def ce0471 : Archive.SparseRat.Exponent 6 := ![2,8,5,2,2,0]

private def ce0472 : Archive.SparseRat.Exponent 6 := ![6,1,3,1,3,0]

private def ce0473 : Archive.SparseRat.Exponent 6 := ![5,2,4,1,3,0]

private def ce0474 : Archive.SparseRat.Exponent 6 := ![4,3,5,1,3,0]

private def ce0475 : Archive.SparseRat.Exponent 6 := ![3,4,6,1,3,0]

private def ce0476 : Archive.SparseRat.Exponent 6 := ![2,5,7,1,3,0]

private def ce0477 : Archive.SparseRat.Exponent 6 := ![5,2,3,2,3,0]

private def ce0478 : Archive.SparseRat.Exponent 6 := ![5,3,3,2,3,0]

private def ce0479 : Archive.SparseRat.Exponent 6 := ![5,4,3,2,3,0]

private def ce0480 : Archive.SparseRat.Exponent 6 := ![5,5,3,2,3,0]

private def ce0481 : Archive.SparseRat.Exponent 6 := ![4,3,4,2,3,0]

private def ce0482 : Archive.SparseRat.Exponent 6 := ![4,4,4,2,3,0]

private def ce0483 : Archive.SparseRat.Exponent 6 := ![4,5,4,2,3,0]

private def ce0484 : Archive.SparseRat.Exponent 6 := ![4,6,4,2,3,0]

private def ce0485 : Archive.SparseRat.Exponent 6 := ![3,4,5,2,3,0]

private def ce0486 : Archive.SparseRat.Exponent 6 := ![3,5,5,2,3,0]

private def ce0487 : Archive.SparseRat.Exponent 6 := ![3,6,5,2,3,0]

private def ce0488 : Archive.SparseRat.Exponent 6 := ![3,7,5,2,3,0]

private def ce0489 : Archive.SparseRat.Exponent 6 := ![2,5,6,2,3,0]

private def ce0490 : Archive.SparseRat.Exponent 6 := ![2,6,6,2,3,0]

private def ce0491 : Archive.SparseRat.Exponent 6 := ![2,7,6,2,3,0]

private def ce0492 : Archive.SparseRat.Exponent 6 := ![1,6,7,2,3,0]

private def ce0493 : Archive.SparseRat.Exponent 6 := ![1,7,7,2,3,0]

private def ce0494 : Archive.SparseRat.Exponent 6 := ![6,0,4,1,4,0]

private def ce0495 : Archive.SparseRat.Exponent 6 := ![5,1,5,1,4,0]

private def ce0496 : Archive.SparseRat.Exponent 6 := ![4,2,6,1,4,0]

private def ce0497 : Archive.SparseRat.Exponent 6 := ![3,3,7,1,4,0]

private def ce0498 : Archive.SparseRat.Exponent 6 := ![2,4,8,1,4,0]

private def ce0499 : Archive.SparseRat.Exponent 6 := ![5,1,4,2,4,0]

private def ce0500 : Archive.SparseRat.Exponent 6 := ![5,2,4,2,4,0]

private def ce0501 : Archive.SparseRat.Exponent 6 := ![5,3,4,2,4,0]

private def ce0502 : Archive.SparseRat.Exponent 6 := ![5,4,4,2,4,0]

private def ce0503 : Archive.SparseRat.Exponent 6 := ![4,2,5,2,4,0]

private def ce0504 : Archive.SparseRat.Exponent 6 := ![4,3,5,2,4,0]

private def ce0505 : Archive.SparseRat.Exponent 6 := ![4,4,5,2,4,0]

private def ce0506 : Archive.SparseRat.Exponent 6 := ![4,5,5,2,4,0]

private def ce0507 : Archive.SparseRat.Exponent 6 := ![3,3,6,2,4,0]

private def ce0508 : Archive.SparseRat.Exponent 6 := ![3,4,6,2,4,0]

private def ce0509 : Archive.SparseRat.Exponent 6 := ![3,5,6,2,4,0]

private def ce0510 : Archive.SparseRat.Exponent 6 := ![3,6,6,2,4,0]

private def ce0511 : Archive.SparseRat.Exponent 6 := ![2,4,7,2,4,0]

private def ce0512 : Archive.SparseRat.Exponent 6 := ![2,5,7,2,4,0]

private def ce0513 : Archive.SparseRat.Exponent 6 := ![2,6,7,2,4,0]

private def ce0514 : Archive.SparseRat.Exponent 6 := ![1,5,8,2,4,0]

private def ce0515 : Archive.SparseRat.Exponent 6 := ![1,6,8,2,4,0]

private def ce0516 : Archive.SparseRat.Exponent 6 := ![6,4,0,0,0,0]

private def ce0517 : Archive.SparseRat.Exponent 6 := ![5,5,1,0,0,0]

private def ce0518 : Archive.SparseRat.Exponent 6 := ![4,6,2,0,0,0]

private def ce0519 : Archive.SparseRat.Exponent 6 := ![6,3,1,0,1,0]

private def ce0520 : Archive.SparseRat.Exponent 6 := ![5,4,1,0,1,0]

private def ce0521 : Archive.SparseRat.Exponent 6 := ![5,4,2,0,1,0]

private def ce0522 : Archive.SparseRat.Exponent 6 := ![4,5,2,0,1,0]

private def ce0523 : Archive.SparseRat.Exponent 6 := ![4,5,3,0,1,0]

private def ce0524 : Archive.SparseRat.Exponent 6 := ![3,6,3,0,1,0]

private def ce0525 : Archive.SparseRat.Exponent 6 := ![3,6,4,0,1,0]

private def ce0526 : Archive.SparseRat.Exponent 6 := ![6,2,2,0,2,0]

private def ce0527 : Archive.SparseRat.Exponent 6 := ![5,3,2,0,2,0]

private def ce0528 : Archive.SparseRat.Exponent 6 := ![5,3,3,0,2,0]

private def ce0529 : Archive.SparseRat.Exponent 6 := ![4,4,3,0,2,0]

private def ce0530 : Archive.SparseRat.Exponent 6 := ![4,4,4,0,2,0]

private def ce0531 : Archive.SparseRat.Exponent 6 := ![3,5,4,0,2,0]

private def ce0532 : Archive.SparseRat.Exponent 6 := ![3,5,5,0,2,0]

private def ce0533 : Archive.SparseRat.Exponent 6 := ![2,6,5,0,2,0]

private def ce0534 : Archive.SparseRat.Exponent 6 := ![2,6,6,0,2,0]

private def ce0535 : Archive.SparseRat.Exponent 6 := ![6,1,3,0,3,0]

private def ce0536 : Archive.SparseRat.Exponent 6 := ![5,2,3,0,3,0]

private def ce0537 : Archive.SparseRat.Exponent 6 := ![5,2,4,0,3,0]

private def ce0538 : Archive.SparseRat.Exponent 6 := ![4,3,4,0,3,0]

private def ce0539 : Archive.SparseRat.Exponent 6 := ![4,3,5,0,3,0]

private def ce0540 : Archive.SparseRat.Exponent 6 := ![3,4,5,0,3,0]

private def ce0541 : Archive.SparseRat.Exponent 6 := ![3,4,6,0,3,0]

private def ce0542 : Archive.SparseRat.Exponent 6 := ![2,5,6,0,3,0]

private def ce0543 : Archive.SparseRat.Exponent 6 := ![2,5,7,0,3,0]

private def ce0544 : Archive.SparseRat.Exponent 6 := ![1,6,7,0,3,0]

private def ce0545 : Archive.SparseRat.Exponent 6 := ![6,0,4,0,4,0]

private def ce0546 : Archive.SparseRat.Exponent 6 := ![5,1,4,0,4,0]

private def ce0547 : Archive.SparseRat.Exponent 6 := ![5,1,5,0,4,0]

private def ce0548 : Archive.SparseRat.Exponent 6 := ![4,2,5,0,4,0]

private def ce0549 : Archive.SparseRat.Exponent 6 := ![4,2,6,0,4,0]

private def ce0550 : Archive.SparseRat.Exponent 6 := ![3,3,6,0,4,0]

private def ce0551 : Archive.SparseRat.Exponent 6 := ![3,3,7,0,4,0]

private def ce0552 : Archive.SparseRat.Exponent 6 := ![2,4,7,0,4,0]

private def ce0553 : Archive.SparseRat.Exponent 6 := ![2,4,8,0,4,0]

private def ce0554 : Archive.SparseRat.Exponent 6 := ![1,5,8,0,4,0]

private def ce0555 : Archive.SparseRat.Exponent 6 := ![5,9,1,0,1,0]

private def ce0556 : Archive.SparseRat.Exponent 6 := ![4,10,2,0,1,0]

private def ce0557 : Archive.SparseRat.Exponent 6 := ![3,11,3,0,1,0]

private def ce0558 : Archive.SparseRat.Exponent 6 := ![5,8,2,0,2,0]

private def ce0559 : Archive.SparseRat.Exponent 6 := ![4,9,3,0,2,0]

private def ce0560 : Archive.SparseRat.Exponent 6 := ![3,10,4,0,2,0]

private def ce0561 : Archive.SparseRat.Exponent 6 := ![2,10,5,0,2,0]

private def ce0562 : Archive.SparseRat.Exponent 6 := ![5,7,3,0,3,0]

private def ce0563 : Archive.SparseRat.Exponent 6 := ![4,8,4,0,3,0]

private def ce0564 : Archive.SparseRat.Exponent 6 := ![3,9,5,0,3,0]

private def ce0565 : Archive.SparseRat.Exponent 6 := ![2,9,6,0,3,0]

private def ce0566 : Archive.SparseRat.Exponent 6 := ![1,9,7,0,3,0]

private def ce0567 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,4,0]

private def ce0568 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,4,0]

private def ce0569 : Archive.SparseRat.Exponent 6 := ![3,8,6,0,4,0]

private def ce0570 : Archive.SparseRat.Exponent 6 := ![2,8,7,0,4,0]

private def ce0571 : Archive.SparseRat.Exponent 6 := ![1,8,8,0,4,0]

private def ce0572 : Archive.SparseRat.Exponent 6 := ![4,4,2,1,2,0]

private def ce0573 : Archive.SparseRat.Exponent 6 := ![4,5,2,1,2,0]

private def ce0574 : Archive.SparseRat.Exponent 6 := ![4,6,2,1,2,0]

private def ce0575 : Archive.SparseRat.Exponent 6 := ![4,7,2,1,2,0]

private def ce0576 : Archive.SparseRat.Exponent 6 := ![3,5,3,1,2,0]

private def ce0577 : Archive.SparseRat.Exponent 6 := ![3,6,3,1,2,0]

private def ce0578 : Archive.SparseRat.Exponent 6 := ![3,7,3,1,2,0]

private def ce0579 : Archive.SparseRat.Exponent 6 := ![3,8,3,1,2,0]

private def ce0580 : Archive.SparseRat.Exponent 6 := ![2,6,4,1,2,0]

private def ce0581 : Archive.SparseRat.Exponent 6 := ![2,7,4,1,2,0]

private def ce0582 : Archive.SparseRat.Exponent 6 := ![2,8,4,1,2,0]

private def ce0583 : Archive.SparseRat.Exponent 6 := ![2,9,4,1,2,0]

private def ce0584 : Archive.SparseRat.Exponent 6 := ![4,3,3,1,3,0]

private def ce0585 : Archive.SparseRat.Exponent 6 := ![4,4,3,1,3,0]

private def ce0586 : Archive.SparseRat.Exponent 6 := ![4,5,3,1,3,0]

private def ce0587 : Archive.SparseRat.Exponent 6 := ![4,6,3,1,3,0]

private def ce0588 : Archive.SparseRat.Exponent 6 := ![3,4,4,1,3,0]

private def ce0589 : Archive.SparseRat.Exponent 6 := ![3,5,4,1,3,0]

private def ce0590 : Archive.SparseRat.Exponent 6 := ![3,6,4,1,3,0]

private def ce0591 : Archive.SparseRat.Exponent 6 := ![3,7,4,1,3,0]

private def ce0592 : Archive.SparseRat.Exponent 6 := ![2,5,5,1,3,0]

private def ce0593 : Archive.SparseRat.Exponent 6 := ![2,6,5,1,3,0]

private def ce0594 : Archive.SparseRat.Exponent 6 := ![2,7,5,1,3,0]

private def ce0595 : Archive.SparseRat.Exponent 6 := ![2,8,5,1,3,0]

private def ce0596 : Archive.SparseRat.Exponent 6 := ![1,6,6,1,3,0]

private def ce0597 : Archive.SparseRat.Exponent 6 := ![1,7,6,1,3,0]

private def ce0598 : Archive.SparseRat.Exponent 6 := ![1,8,6,1,3,0]

private def ce0599 : Archive.SparseRat.Exponent 6 := ![4,2,4,1,4,0]

private def ce0600 : Archive.SparseRat.Exponent 6 := ![4,3,4,1,4,0]

private def ce0601 : Archive.SparseRat.Exponent 6 := ![4,4,4,1,4,0]

private def ce0602 : Archive.SparseRat.Exponent 6 := ![4,5,4,1,4,0]

private def ce0603 : Archive.SparseRat.Exponent 6 := ![3,3,5,1,4,0]

private def ce0604 : Archive.SparseRat.Exponent 6 := ![3,4,5,1,4,0]

private def ce0605 : Archive.SparseRat.Exponent 6 := ![3,5,5,1,4,0]

private def ce0606 : Archive.SparseRat.Exponent 6 := ![3,6,5,1,4,0]

private def ce0607 : Archive.SparseRat.Exponent 6 := ![2,4,6,1,4,0]

private def ce0608 : Archive.SparseRat.Exponent 6 := ![2,5,6,1,4,0]

private def ce0609 : Archive.SparseRat.Exponent 6 := ![2,6,6,1,4,0]

private def ce0610 : Archive.SparseRat.Exponent 6 := ![2,7,6,1,4,0]

private def ce0611 : Archive.SparseRat.Exponent 6 := ![1,5,7,1,4,0]

private def ce0612 : Archive.SparseRat.Exponent 6 := ![1,6,7,1,4,0]

private def ce0613 : Archive.SparseRat.Exponent 6 := ![1,7,7,1,4,0]

private def ce0614 : Archive.SparseRat.Exponent 6 := ![0,6,8,1,4,0]

private def ce0615 : Archive.SparseRat.Exponent 6 := ![0,7,8,1,4,0]

private def ce0616 : Archive.SparseRat.Exponent 6 := ![1,3,3,0,1,0]

private def ce0617 : Archive.SparseRat.Exponent 6 := ![0,4,4,0,1,0]

private def ce0618 : Archive.SparseRat.Exponent 6 := ![2,2,2,1,1,0]

private def ce0619 : Archive.SparseRat.Exponent 6 := ![1,3,3,1,1,0]

private def ce0620 : Archive.SparseRat.Exponent 6 := ![0,4,4,1,1,0]

private def ce0621 : Archive.SparseRat.Exponent 6 := ![1,2,4,0,2,0]

private def ce0622 : Archive.SparseRat.Exponent 6 := ![0,3,5,0,2,0]

private def ce0623 : Archive.SparseRat.Exponent 6 := ![2,1,3,1,2,0]

private def ce0624 : Archive.SparseRat.Exponent 6 := ![1,2,4,1,2,0]

private def ce0625 : Archive.SparseRat.Exponent 6 := ![0,3,5,1,2,0]

private def ce0626 : Archive.SparseRat.Exponent 6 := ![2,0,4,1,3,0]

private def ce0627 : Archive.SparseRat.Exponent 6 := ![1,1,5,1,3,0]

private def ce0628 : Archive.SparseRat.Exponent 6 := ![0,2,6,1,3,0]

private def ce0629 : Archive.SparseRat.Exponent 6 := ![2,3,1,1,1,0]

private def ce0630 : Archive.SparseRat.Exponent 6 := ![1,4,2,1,1,0]

private def ce0631 : Archive.SparseRat.Exponent 6 := ![0,5,3,1,1,0]

private def ce0632 : Archive.SparseRat.Exponent 6 := ![2,2,2,1,2,0]

private def ce0633 : Archive.SparseRat.Exponent 6 := ![0,4,4,1,2,0]

private def ce0634 : Archive.SparseRat.Exponent 6 := ![2,1,3,1,3,0]

private def ce0635 : Archive.SparseRat.Exponent 6 := ![0,3,5,1,3,0]

private def ce0636 : Archive.SparseRat.Exponent 6 := ![2,4,0,1,0,0]

private def ce0637 : Archive.SparseRat.Exponent 6 := ![2,3,1,1,0,0]

private def ce0638 : Archive.SparseRat.Exponent 6 := ![1,5,1,1,0,0]

private def ce0639 : Archive.SparseRat.Exponent 6 := ![1,4,2,1,0,0]

private def ce0640 : Archive.SparseRat.Exponent 6 := ![0,6,2,1,0,0]

private def ce0641 : Archive.SparseRat.Exponent 6 := ![0,5,3,1,0,0]

private def ce0642 : Archive.SparseRat.Exponent 6 := ![2,4,0,2,0,0]

private def ce0643 : Archive.SparseRat.Exponent 6 := ![1,5,1,2,0,0]

private def ce0644 : Archive.SparseRat.Exponent 6 := ![0,6,2,2,0,0]

private def ce0645 : Archive.SparseRat.Exponent 6 := ![2,3,1,2,1,0]

private def ce0646 : Archive.SparseRat.Exponent 6 := ![1,4,2,2,1,0]

private def ce0647 : Archive.SparseRat.Exponent 6 := ![0,5,3,2,1,0]

private def ce0648 : Archive.SparseRat.Exponent 6 := ![2,2,2,2,2,0]

private def ce0649 : Archive.SparseRat.Exponent 6 := ![1,3,3,2,2,0]

private def ce0650 : Archive.SparseRat.Exponent 6 := ![0,4,4,2,2,0]

private def ce0651 : Archive.SparseRat.Exponent 6 := ![2,3,1,2,0,0]

private def ce0652 : Archive.SparseRat.Exponent 6 := ![1,4,2,2,0,0]

private def ce0653 : Archive.SparseRat.Exponent 6 := ![0,5,3,2,0,0]

private def ce0654 : Archive.SparseRat.Exponent 6 := ![2,2,2,2,1,0]

private def ce0655 : Archive.SparseRat.Exponent 6 := ![1,3,3,2,1,0]

private def ce0656 : Archive.SparseRat.Exponent 6 := ![0,4,4,2,1,0]

private def ce0657 : Archive.SparseRat.Exponent 6 := ![2,1,3,2,2,0]

private def ce0658 : Archive.SparseRat.Exponent 6 := ![1,2,4,2,2,0]

private def ce0659 : Archive.SparseRat.Exponent 6 := ![0,3,5,2,2,0]

private def ce0660 : Archive.SparseRat.Exponent 6 := ![2,1,3,1,1,0]

private def ce0661 : Archive.SparseRat.Exponent 6 := ![1,2,4,1,1,0]

private def ce0662 : Archive.SparseRat.Exponent 6 := ![0,3,5,1,1,0]

private def ce0663 : Archive.SparseRat.Exponent 6 := ![2,0,4,1,2,0]

private def ce0664 : Archive.SparseRat.Exponent 6 := ![1,1,5,1,2,0]

private def ce0665 : Archive.SparseRat.Exponent 6 := ![0,2,6,1,2,0]

private def ce0666 : Archive.SparseRat.Exponent 6 := ![2,1,3,0,1,0]

private def ce0667 : Archive.SparseRat.Exponent 6 := ![1,2,4,0,1,0]

private def ce0668 : Archive.SparseRat.Exponent 6 := ![0,3,5,0,1,0]

private def ce0669 : Archive.SparseRat.Exponent 6 := ![2,0,4,0,2,0]

private def ce0670 : Archive.SparseRat.Exponent 6 := ![1,1,5,0,2,0]

private def ce0671 : Archive.SparseRat.Exponent 6 := ![0,2,6,0,2,0]

private def ce0672 : Archive.SparseRat.Exponent 6 := ![2,1,3,2,1,0]

private def ce0673 : Archive.SparseRat.Exponent 6 := ![1,2,4,2,1,0]

private def ce0674 : Archive.SparseRat.Exponent 6 := ![0,3,5,2,1,0]

private def ce0675 : Archive.SparseRat.Exponent 6 := ![2,0,4,2,2,0]

private def ce0676 : Archive.SparseRat.Exponent 6 := ![1,1,5,2,2,0]

private def ce0677 : Archive.SparseRat.Exponent 6 := ![0,2,6,2,2,0]

private def ce0678 : Archive.SparseRat.Exponent 6 := ![5,9,2,1,1,0]

private def ce0679 : Archive.SparseRat.Exponent 6 := ![5,6,3,1,1,0]

private def ce0680 : Archive.SparseRat.Exponent 6 := ![5,7,3,1,1,0]

private def ce0681 : Archive.SparseRat.Exponent 6 := ![5,8,3,1,1,0]

private def ce0682 : Archive.SparseRat.Exponent 6 := ![4,10,3,1,1,0]

private def ce0683 : Archive.SparseRat.Exponent 6 := ![4,7,4,1,1,0]

private def ce0684 : Archive.SparseRat.Exponent 6 := ![4,8,4,1,1,0]

private def ce0685 : Archive.SparseRat.Exponent 6 := ![4,9,4,1,1,0]

private def ce0686 : Archive.SparseRat.Exponent 6 := ![3,10,4,1,1,0]

private def ce0687 : Archive.SparseRat.Exponent 6 := ![3,11,4,1,1,0]

private def ce0688 : Archive.SparseRat.Exponent 6 := ![3,8,5,1,1,0]

private def ce0689 : Archive.SparseRat.Exponent 6 := ![3,9,5,1,1,0]

private def ce0690 : Archive.SparseRat.Exponent 6 := ![3,10,5,1,1,0]

private def ce0691 : Archive.SparseRat.Exponent 6 := ![5,8,2,1,2,0]

private def ce0692 : Archive.SparseRat.Exponent 6 := ![5,8,3,1,2,0]

private def ce0693 : Archive.SparseRat.Exponent 6 := ![4,9,3,1,2,0]

private def ce0694 : Archive.SparseRat.Exponent 6 := ![5,5,4,1,2,0]

private def ce0695 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,2,0]

private def ce0696 : Archive.SparseRat.Exponent 6 := ![5,7,4,1,2,0]

private def ce0697 : Archive.SparseRat.Exponent 6 := ![4,9,4,1,2,0]

private def ce0698 : Archive.SparseRat.Exponent 6 := ![3,10,4,1,2,0]

private def ce0699 : Archive.SparseRat.Exponent 6 := ![4,6,5,1,2,0]

private def ce0700 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,2,0]

private def ce0701 : Archive.SparseRat.Exponent 6 := ![4,8,5,1,2,0]

private def ce0702 : Archive.SparseRat.Exponent 6 := ![3,9,5,1,2,0]

private def ce0703 : Archive.SparseRat.Exponent 6 := ![3,10,5,1,2,0]

private def ce0704 : Archive.SparseRat.Exponent 6 := ![3,7,6,1,2,0]

private def ce0705 : Archive.SparseRat.Exponent 6 := ![3,8,6,1,2,0]

private def ce0706 : Archive.SparseRat.Exponent 6 := ![2,9,6,1,2,0]

private def ce0707 : Archive.SparseRat.Exponent 6 := ![3,9,6,1,2,0]

private def ce0708 : Archive.SparseRat.Exponent 6 := ![2,10,6,1,2,0]

private def ce0709 : Archive.SparseRat.Exponent 6 := ![2,8,7,1,2,0]

private def ce0710 : Archive.SparseRat.Exponent 6 := ![2,9,7,1,2,0]

private def ce0711 : Archive.SparseRat.Exponent 6 := ![5,7,3,1,3,0]

private def ce0712 : Archive.SparseRat.Exponent 6 := ![5,7,4,1,3,0]

private def ce0713 : Archive.SparseRat.Exponent 6 := ![4,8,4,1,3,0]

private def ce0714 : Archive.SparseRat.Exponent 6 := ![5,4,5,1,3,0]

private def ce0715 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,3,0]

private def ce0716 : Archive.SparseRat.Exponent 6 := ![5,6,5,1,3,0]

private def ce0717 : Archive.SparseRat.Exponent 6 := ![4,8,5,1,3,0]

private def ce0718 : Archive.SparseRat.Exponent 6 := ![3,9,5,1,3,0]

private def ce0719 : Archive.SparseRat.Exponent 6 := ![4,5,6,1,3,0]

private def ce0720 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,3,0]

private def ce0721 : Archive.SparseRat.Exponent 6 := ![4,7,6,1,3,0]

private def ce0722 : Archive.SparseRat.Exponent 6 := ![3,8,6,1,3,0]

private def ce0723 : Archive.SparseRat.Exponent 6 := ![2,9,6,1,3,0]

private def ce0724 : Archive.SparseRat.Exponent 6 := ![3,9,6,1,3,0]

private def ce0725 : Archive.SparseRat.Exponent 6 := ![3,6,7,1,3,0]

private def ce0726 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,3,0]

private def ce0727 : Archive.SparseRat.Exponent 6 := ![2,8,7,1,3,0]

private def ce0728 : Archive.SparseRat.Exponent 6 := ![3,8,7,1,3,0]

private def ce0729 : Archive.SparseRat.Exponent 6 := ![2,9,7,1,3,0]

private def ce0730 : Archive.SparseRat.Exponent 6 := ![2,7,8,1,3,0]

private def ce0731 : Archive.SparseRat.Exponent 6 := ![2,8,8,1,3,0]

private def ce0732 : Archive.SparseRat.Exponent 6 := ![1,9,8,1,3,0]

private def ce0733 : Archive.SparseRat.Exponent 6 := ![1,8,9,1,3,0]

private def ce0734 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,4,0]

private def ce0735 : Archive.SparseRat.Exponent 6 := ![5,6,5,1,4,0]

private def ce0736 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,4,0]

private def ce0737 : Archive.SparseRat.Exponent 6 := ![5,3,6,1,4,0]

private def ce0738 : Archive.SparseRat.Exponent 6 := ![5,4,6,1,4,0]

private def ce0739 : Archive.SparseRat.Exponent 6 := ![5,5,6,1,4,0]

private def ce0740 : Archive.SparseRat.Exponent 6 := ![4,7,6,1,4,0]

private def ce0741 : Archive.SparseRat.Exponent 6 := ![3,8,6,1,4,0]

private def ce0742 : Archive.SparseRat.Exponent 6 := ![4,4,7,1,4,0]

private def ce0743 : Archive.SparseRat.Exponent 6 := ![4,5,7,1,4,0]

private def ce0744 : Archive.SparseRat.Exponent 6 := ![4,6,7,1,4,0]

private def ce0745 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,4,0]

private def ce0746 : Archive.SparseRat.Exponent 6 := ![2,8,7,1,4,0]

private def ce0747 : Archive.SparseRat.Exponent 6 := ![3,8,7,1,4,0]

private def ce0748 : Archive.SparseRat.Exponent 6 := ![3,5,8,1,4,0]

private def ce0749 : Archive.SparseRat.Exponent 6 := ![3,6,8,1,4,0]

private def ce0750 : Archive.SparseRat.Exponent 6 := ![2,7,8,1,4,0]

private def ce0751 : Archive.SparseRat.Exponent 6 := ![3,7,8,1,4,0]

private def ce0752 : Archive.SparseRat.Exponent 6 := ![1,8,8,1,4,0]

private def ce0753 : Archive.SparseRat.Exponent 6 := ![2,8,8,1,4,0]

private def ce0754 : Archive.SparseRat.Exponent 6 := ![2,6,9,1,4,0]

private def ce0755 : Archive.SparseRat.Exponent 6 := ![1,7,9,1,4,0]

private def ce0756 : Archive.SparseRat.Exponent 6 := ![2,7,9,1,4,0]

private def ce0757 : Archive.SparseRat.Exponent 6 := ![1,8,9,1,4,0]

private def ce0758 : Archive.SparseRat.Exponent 6 := ![1,7,10,1,4,0]

private def ce0759 : Archive.SparseRat.Exponent 6 := ![5,3,5,1,5,0]

private def ce0760 : Archive.SparseRat.Exponent 6 := ![5,4,5,1,5,0]

private def ce0761 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,5,0]

private def ce0762 : Archive.SparseRat.Exponent 6 := ![5,2,6,1,5,0]

private def ce0763 : Archive.SparseRat.Exponent 6 := ![5,3,6,1,5,0]

private def ce0764 : Archive.SparseRat.Exponent 6 := ![4,4,6,1,5,0]

private def ce0765 : Archive.SparseRat.Exponent 6 := ![5,4,6,1,5,0]

private def ce0766 : Archive.SparseRat.Exponent 6 := ![4,5,6,1,5,0]

private def ce0767 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,5,0]

private def ce0768 : Archive.SparseRat.Exponent 6 := ![4,3,7,1,5,0]

private def ce0769 : Archive.SparseRat.Exponent 6 := ![4,4,7,1,5,0]

private def ce0770 : Archive.SparseRat.Exponent 6 := ![3,5,7,1,5,0]

private def ce0771 : Archive.SparseRat.Exponent 6 := ![4,5,7,1,5,0]

private def ce0772 : Archive.SparseRat.Exponent 6 := ![3,6,7,1,5,0]

private def ce0773 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,5,0]

private def ce0774 : Archive.SparseRat.Exponent 6 := ![3,4,8,1,5,0]

private def ce0775 : Archive.SparseRat.Exponent 6 := ![3,5,8,1,5,0]

private def ce0776 : Archive.SparseRat.Exponent 6 := ![2,6,8,1,5,0]

private def ce0777 : Archive.SparseRat.Exponent 6 := ![3,6,8,1,5,0]

private def ce0778 : Archive.SparseRat.Exponent 6 := ![2,7,8,1,5,0]

private def ce0779 : Archive.SparseRat.Exponent 6 := ![2,5,9,1,5,0]

private def ce0780 : Archive.SparseRat.Exponent 6 := ![2,6,9,1,5,0]

private def ce0781 : Archive.SparseRat.Exponent 6 := ![1,7,9,1,5,0]

private def ce0782 : Archive.SparseRat.Exponent 6 := ![1,6,10,1,5,0]

private def ce0783 : Archive.SparseRat.Exponent 6 := ![5,5,3,0,1,0]

private def ce0784 : Archive.SparseRat.Exponent 6 := ![5,6,3,0,1,0]

private def ce0785 : Archive.SparseRat.Exponent 6 := ![5,7,3,0,1,0]

private def ce0786 : Archive.SparseRat.Exponent 6 := ![4,6,4,0,1,0]

private def ce0787 : Archive.SparseRat.Exponent 6 := ![4,7,4,0,1,0]

private def ce0788 : Archive.SparseRat.Exponent 6 := ![4,8,4,0,1,0]

private def ce0789 : Archive.SparseRat.Exponent 6 := ![3,7,5,0,1,0]

private def ce0790 : Archive.SparseRat.Exponent 6 := ![3,8,5,0,1,0]

private def ce0791 : Archive.SparseRat.Exponent 6 := ![3,9,5,0,1,0]

private def ce0792 : Archive.SparseRat.Exponent 6 := ![5,5,3,1,1,0]

private def ce0793 : Archive.SparseRat.Exponent 6 := ![4,6,4,1,1,0]

private def ce0794 : Archive.SparseRat.Exponent 6 := ![3,7,5,1,1,0]

private def ce0795 : Archive.SparseRat.Exponent 6 := ![5,4,4,0,2,0]

private def ce0796 : Archive.SparseRat.Exponent 6 := ![5,5,4,0,2,0]

private def ce0797 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,2,0]

private def ce0798 : Archive.SparseRat.Exponent 6 := ![4,5,5,0,2,0]

private def ce0799 : Archive.SparseRat.Exponent 6 := ![4,6,5,0,2,0]

private def ce0800 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,2,0]

private def ce0801 : Archive.SparseRat.Exponent 6 := ![3,6,6,0,2,0]

private def ce0802 : Archive.SparseRat.Exponent 6 := ![3,7,6,0,2,0]

private def ce0803 : Archive.SparseRat.Exponent 6 := ![3,8,6,0,2,0]

private def ce0804 : Archive.SparseRat.Exponent 6 := ![2,7,7,0,2,0]

private def ce0805 : Archive.SparseRat.Exponent 6 := ![2,8,7,0,2,0]

private def ce0806 : Archive.SparseRat.Exponent 6 := ![5,4,4,1,2,0]

private def ce0807 : Archive.SparseRat.Exponent 6 := ![4,5,5,1,2,0]

private def ce0808 : Archive.SparseRat.Exponent 6 := ![3,6,6,1,2,0]

private def ce0809 : Archive.SparseRat.Exponent 6 := ![2,7,7,1,2,0]

private def ce0810 : Archive.SparseRat.Exponent 6 := ![5,3,5,0,3,0]

private def ce0811 : Archive.SparseRat.Exponent 6 := ![5,4,5,0,3,0]

private def ce0812 : Archive.SparseRat.Exponent 6 := ![5,5,5,0,3,0]

private def ce0813 : Archive.SparseRat.Exponent 6 := ![4,4,6,0,3,0]

private def ce0814 : Archive.SparseRat.Exponent 6 := ![4,5,6,0,3,0]

private def ce0815 : Archive.SparseRat.Exponent 6 := ![4,6,6,0,3,0]

private def ce0816 : Archive.SparseRat.Exponent 6 := ![3,5,7,0,3,0]

private def ce0817 : Archive.SparseRat.Exponent 6 := ![3,6,7,0,3,0]

private def ce0818 : Archive.SparseRat.Exponent 6 := ![3,7,7,0,3,0]

private def ce0819 : Archive.SparseRat.Exponent 6 := ![2,6,8,0,3,0]

private def ce0820 : Archive.SparseRat.Exponent 6 := ![2,7,8,0,3,0]

private def ce0821 : Archive.SparseRat.Exponent 6 := ![1,8,8,0,3,0]

private def ce0822 : Archive.SparseRat.Exponent 6 := ![1,7,9,0,3,0]

private def ce0823 : Archive.SparseRat.Exponent 6 := ![5,3,5,1,3,0]

private def ce0824 : Archive.SparseRat.Exponent 6 := ![4,4,6,1,3,0]

private def ce0825 : Archive.SparseRat.Exponent 6 := ![3,5,7,1,3,0]

private def ce0826 : Archive.SparseRat.Exponent 6 := ![2,6,8,1,3,0]

private def ce0827 : Archive.SparseRat.Exponent 6 := ![1,8,8,1,3,0]

private def ce0828 : Archive.SparseRat.Exponent 6 := ![1,7,9,1,3,0]

private def ce0829 : Archive.SparseRat.Exponent 6 := ![1,6,9,0,4,0]

private def ce0830 : Archive.SparseRat.Exponent 6 := ![5,2,6,1,4,0]

private def ce0831 : Archive.SparseRat.Exponent 6 := ![4,3,7,1,4,0]

private def ce0832 : Archive.SparseRat.Exponent 6 := ![3,4,8,1,4,0]

private def ce0833 : Archive.SparseRat.Exponent 6 := ![2,5,9,1,4,0]

private def ce0834 : Archive.SparseRat.Exponent 6 := ![1,6,9,1,4,0]

private def ce0835 : Archive.SparseRat.Exponent 6 := ![1,6,10,1,4,0]

private def ce0836 : Archive.SparseRat.Exponent 6 := ![5,2,5,1,5,0]

private def ce0837 : Archive.SparseRat.Exponent 6 := ![5,1,6,1,5,0]

private def ce0838 : Archive.SparseRat.Exponent 6 := ![4,3,6,1,5,0]

private def ce0839 : Archive.SparseRat.Exponent 6 := ![4,2,7,1,5,0]

private def ce0840 : Archive.SparseRat.Exponent 6 := ![3,4,7,1,5,0]

private def ce0841 : Archive.SparseRat.Exponent 6 := ![3,3,8,1,5,0]

private def ce0842 : Archive.SparseRat.Exponent 6 := ![2,5,8,1,5,0]

private def ce0843 : Archive.SparseRat.Exponent 6 := ![2,4,9,1,5,0]

private def ce0844 : Archive.SparseRat.Exponent 6 := ![1,6,9,1,5,0]

private def ce0845 : Archive.SparseRat.Exponent 6 := ![1,5,10,1,5,0]

private def ce0846 : Archive.SparseRat.Exponent 6 := ![5,10,1,0,1,0]

private def ce0847 : Archive.SparseRat.Exponent 6 := ![4,11,2,0,1,0]

private def ce0848 : Archive.SparseRat.Exponent 6 := ![3,12,3,0,1,0]

private def ce0849 : Archive.SparseRat.Exponent 6 := ![3,11,4,0,1,0]

private def ce0850 : Archive.SparseRat.Exponent 6 := ![5,9,1,1,1,0]

private def ce0851 : Archive.SparseRat.Exponent 6 := ![5,10,1,1,1,0]

private def ce0852 : Archive.SparseRat.Exponent 6 := ![4,10,2,1,1,0]

private def ce0853 : Archive.SparseRat.Exponent 6 := ![4,11,2,1,1,0]

private def ce0854 : Archive.SparseRat.Exponent 6 := ![3,11,3,1,1,0]

private def ce0855 : Archive.SparseRat.Exponent 6 := ![3,12,3,1,1,0]

private def ce0856 : Archive.SparseRat.Exponent 6 := ![5,6,1,0,2,0]

private def ce0857 : Archive.SparseRat.Exponent 6 := ![5,7,1,0,2,0]

private def ce0858 : Archive.SparseRat.Exponent 6 := ![5,8,1,0,2,0]

private def ce0859 : Archive.SparseRat.Exponent 6 := ![5,9,1,0,2,0]

private def ce0860 : Archive.SparseRat.Exponent 6 := ![4,7,2,0,2,0]

private def ce0861 : Archive.SparseRat.Exponent 6 := ![4,8,2,0,2,0]

private def ce0862 : Archive.SparseRat.Exponent 6 := ![4,9,2,0,2,0]

private def ce0863 : Archive.SparseRat.Exponent 6 := ![5,9,2,0,2,0]

private def ce0864 : Archive.SparseRat.Exponent 6 := ![4,10,2,0,2,0]

private def ce0865 : Archive.SparseRat.Exponent 6 := ![3,8,3,0,2,0]

private def ce0866 : Archive.SparseRat.Exponent 6 := ![3,9,3,0,2,0]

private def ce0867 : Archive.SparseRat.Exponent 6 := ![3,10,3,0,2,0]

private def ce0868 : Archive.SparseRat.Exponent 6 := ![4,10,3,0,2,0]

private def ce0869 : Archive.SparseRat.Exponent 6 := ![3,11,3,0,2,0]

private def ce0870 : Archive.SparseRat.Exponent 6 := ![3,11,4,0,2,0]

private def ce0871 : Archive.SparseRat.Exponent 6 := ![3,10,5,0,2,0]

private def ce0872 : Archive.SparseRat.Exponent 6 := ![2,11,5,0,2,0]

private def ce0873 : Archive.SparseRat.Exponent 6 := ![2,10,6,0,2,0]

private def ce0874 : Archive.SparseRat.Exponent 6 := ![5,6,1,1,2,0]

private def ce0875 : Archive.SparseRat.Exponent 6 := ![5,7,1,1,2,0]

private def ce0876 : Archive.SparseRat.Exponent 6 := ![5,8,1,1,2,0]

private def ce0877 : Archive.SparseRat.Exponent 6 := ![5,9,1,1,2,0]

private def ce0878 : Archive.SparseRat.Exponent 6 := ![4,8,2,1,2,0]

private def ce0879 : Archive.SparseRat.Exponent 6 := ![4,9,2,1,2,0]

private def ce0880 : Archive.SparseRat.Exponent 6 := ![5,9,2,1,2,0]

private def ce0881 : Archive.SparseRat.Exponent 6 := ![4,10,2,1,2,0]

private def ce0882 : Archive.SparseRat.Exponent 6 := ![3,9,3,1,2,0]

private def ce0883 : Archive.SparseRat.Exponent 6 := ![3,10,3,1,2,0]

private def ce0884 : Archive.SparseRat.Exponent 6 := ![4,10,3,1,2,0]

private def ce0885 : Archive.SparseRat.Exponent 6 := ![3,11,3,1,2,0]

private def ce0886 : Archive.SparseRat.Exponent 6 := ![3,11,4,1,2,0]

private def ce0887 : Archive.SparseRat.Exponent 6 := ![2,10,5,1,2,0]

private def ce0888 : Archive.SparseRat.Exponent 6 := ![2,11,5,1,2,0]

private def ce0889 : Archive.SparseRat.Exponent 6 := ![5,5,2,0,3,0]

private def ce0890 : Archive.SparseRat.Exponent 6 := ![5,6,2,0,3,0]

private def ce0891 : Archive.SparseRat.Exponent 6 := ![5,7,2,0,3,0]

private def ce0892 : Archive.SparseRat.Exponent 6 := ![5,8,2,0,3,0]

private def ce0893 : Archive.SparseRat.Exponent 6 := ![4,6,3,0,3,0]

private def ce0894 : Archive.SparseRat.Exponent 6 := ![4,7,3,0,3,0]

private def ce0895 : Archive.SparseRat.Exponent 6 := ![4,8,3,0,3,0]

private def ce0896 : Archive.SparseRat.Exponent 6 := ![5,8,3,0,3,0]

private def ce0897 : Archive.SparseRat.Exponent 6 := ![4,9,3,0,3,0]

private def ce0898 : Archive.SparseRat.Exponent 6 := ![3,7,4,0,3,0]

private def ce0899 : Archive.SparseRat.Exponent 6 := ![3,8,4,0,3,0]

private def ce0900 : Archive.SparseRat.Exponent 6 := ![3,9,4,0,3,0]

private def ce0901 : Archive.SparseRat.Exponent 6 := ![4,9,4,0,3,0]

private def ce0902 : Archive.SparseRat.Exponent 6 := ![3,10,4,0,3,0]

private def ce0903 : Archive.SparseRat.Exponent 6 := ![2,8,5,0,3,0]

private def ce0904 : Archive.SparseRat.Exponent 6 := ![2,9,5,0,3,0]

private def ce0905 : Archive.SparseRat.Exponent 6 := ![2,10,5,0,3,0]

private def ce0906 : Archive.SparseRat.Exponent 6 := ![3,10,5,0,3,0]

private def ce0907 : Archive.SparseRat.Exponent 6 := ![3,9,6,0,3,0]

private def ce0908 : Archive.SparseRat.Exponent 6 := ![2,10,6,0,3,0]

private def ce0909 : Archive.SparseRat.Exponent 6 := ![2,9,7,0,3,0]

private def ce0910 : Archive.SparseRat.Exponent 6 := ![1,10,7,0,3,0]

private def ce0911 : Archive.SparseRat.Exponent 6 := ![1,9,8,0,3,0]

private def ce0912 : Archive.SparseRat.Exponent 6 := ![5,5,2,1,3,0]

private def ce0913 : Archive.SparseRat.Exponent 6 := ![5,6,2,1,3,0]

private def ce0914 : Archive.SparseRat.Exponent 6 := ![5,7,2,1,3,0]

private def ce0915 : Archive.SparseRat.Exponent 6 := ![5,8,2,1,3,0]

private def ce0916 : Archive.SparseRat.Exponent 6 := ![4,7,3,1,3,0]

private def ce0917 : Archive.SparseRat.Exponent 6 := ![4,8,3,1,3,0]

private def ce0918 : Archive.SparseRat.Exponent 6 := ![5,8,3,1,3,0]

private def ce0919 : Archive.SparseRat.Exponent 6 := ![4,9,3,1,3,0]

private def ce0920 : Archive.SparseRat.Exponent 6 := ![3,8,4,1,3,0]

private def ce0921 : Archive.SparseRat.Exponent 6 := ![3,9,4,1,3,0]

private def ce0922 : Archive.SparseRat.Exponent 6 := ![4,9,4,1,3,0]

private def ce0923 : Archive.SparseRat.Exponent 6 := ![3,10,4,1,3,0]

private def ce0924 : Archive.SparseRat.Exponent 6 := ![2,9,5,1,3,0]

private def ce0925 : Archive.SparseRat.Exponent 6 := ![2,10,5,1,3,0]

private def ce0926 : Archive.SparseRat.Exponent 6 := ![3,10,5,1,3,0]

private def ce0927 : Archive.SparseRat.Exponent 6 := ![2,10,6,1,3,0]

private def ce0928 : Archive.SparseRat.Exponent 6 := ![1,9,7,1,3,0]

private def ce0929 : Archive.SparseRat.Exponent 6 := ![1,10,7,1,3,0]

private def ce0930 : Archive.SparseRat.Exponent 6 := ![5,4,3,0,4,0]

private def ce0931 : Archive.SparseRat.Exponent 6 := ![5,5,3,0,4,0]

private def ce0932 : Archive.SparseRat.Exponent 6 := ![5,6,3,0,4,0]

private def ce0933 : Archive.SparseRat.Exponent 6 := ![5,7,3,0,4,0]

private def ce0934 : Archive.SparseRat.Exponent 6 := ![4,5,4,0,4,0]

private def ce0935 : Archive.SparseRat.Exponent 6 := ![4,6,4,0,4,0]

private def ce0936 : Archive.SparseRat.Exponent 6 := ![4,7,4,0,4,0]

private def ce0937 : Archive.SparseRat.Exponent 6 := ![5,7,4,0,4,0]

private def ce0938 : Archive.SparseRat.Exponent 6 := ![4,8,4,0,4,0]

private def ce0939 : Archive.SparseRat.Exponent 6 := ![3,6,5,0,4,0]

private def ce0940 : Archive.SparseRat.Exponent 6 := ![3,7,5,0,4,0]

private def ce0941 : Archive.SparseRat.Exponent 6 := ![3,8,5,0,4,0]

private def ce0942 : Archive.SparseRat.Exponent 6 := ![4,8,5,0,4,0]

private def ce0943 : Archive.SparseRat.Exponent 6 := ![3,9,5,0,4,0]

private def ce0944 : Archive.SparseRat.Exponent 6 := ![2,7,6,0,4,0]

private def ce0945 : Archive.SparseRat.Exponent 6 := ![2,8,6,0,4,0]

private def ce0946 : Archive.SparseRat.Exponent 6 := ![2,9,6,0,4,0]

private def ce0947 : Archive.SparseRat.Exponent 6 := ![3,9,6,0,4,0]

private def ce0948 : Archive.SparseRat.Exponent 6 := ![1,8,7,0,4,0]

private def ce0949 : Archive.SparseRat.Exponent 6 := ![3,8,7,0,4,0]

private def ce0950 : Archive.SparseRat.Exponent 6 := ![1,9,7,0,4,0]

private def ce0951 : Archive.SparseRat.Exponent 6 := ![2,9,7,0,4,0]

private def ce0952 : Archive.SparseRat.Exponent 6 := ![2,8,8,0,4,0]

private def ce0953 : Archive.SparseRat.Exponent 6 := ![1,9,8,0,4,0]

private def ce0954 : Archive.SparseRat.Exponent 6 := ![1,7,9,0,4,0]

private def ce0955 : Archive.SparseRat.Exponent 6 := ![1,8,9,0,4,0]

private def ce0956 : Archive.SparseRat.Exponent 6 := ![5,4,3,1,4,0]

private def ce0957 : Archive.SparseRat.Exponent 6 := ![5,5,3,1,4,0]

private def ce0958 : Archive.SparseRat.Exponent 6 := ![5,6,3,1,4,0]

private def ce0959 : Archive.SparseRat.Exponent 6 := ![5,7,3,1,4,0]

private def ce0960 : Archive.SparseRat.Exponent 6 := ![4,6,4,1,4,0]

private def ce0961 : Archive.SparseRat.Exponent 6 := ![4,7,4,1,4,0]

private def ce0962 : Archive.SparseRat.Exponent 6 := ![5,7,4,1,4,0]

private def ce0963 : Archive.SparseRat.Exponent 6 := ![4,8,4,1,4,0]

private def ce0964 : Archive.SparseRat.Exponent 6 := ![3,7,5,1,4,0]

private def ce0965 : Archive.SparseRat.Exponent 6 := ![3,8,5,1,4,0]

private def ce0966 : Archive.SparseRat.Exponent 6 := ![4,8,5,1,4,0]

private def ce0967 : Archive.SparseRat.Exponent 6 := ![3,9,5,1,4,0]

private def ce0968 : Archive.SparseRat.Exponent 6 := ![2,8,6,1,4,0]

private def ce0969 : Archive.SparseRat.Exponent 6 := ![2,9,6,1,4,0]

private def ce0970 : Archive.SparseRat.Exponent 6 := ![3,9,6,1,4,0]

private def ce0971 : Archive.SparseRat.Exponent 6 := ![1,8,7,1,4,0]

private def ce0972 : Archive.SparseRat.Exponent 6 := ![1,9,7,1,4,0]

private def ce0973 : Archive.SparseRat.Exponent 6 := ![2,9,7,1,4,0]

private def ce0974 : Archive.SparseRat.Exponent 6 := ![1,9,8,1,4,0]

private def ce0975 : Archive.SparseRat.Exponent 6 := ![5,3,4,0,5,0]

private def ce0976 : Archive.SparseRat.Exponent 6 := ![5,4,4,0,5,0]

private def ce0977 : Archive.SparseRat.Exponent 6 := ![5,5,4,0,5,0]

private def ce0978 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,5,0]

private def ce0979 : Archive.SparseRat.Exponent 6 := ![5,2,5,0,5,0]

private def ce0980 : Archive.SparseRat.Exponent 6 := ![5,3,5,0,5,0]

private def ce0981 : Archive.SparseRat.Exponent 6 := ![4,4,5,0,5,0]

private def ce0982 : Archive.SparseRat.Exponent 6 := ![5,4,5,0,5,0]

private def ce0983 : Archive.SparseRat.Exponent 6 := ![4,5,5,0,5,0]

private def ce0984 : Archive.SparseRat.Exponent 6 := ![5,5,5,0,5,0]

private def ce0985 : Archive.SparseRat.Exponent 6 := ![4,6,5,0,5,0]

private def ce0986 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,5,0]

private def ce0987 : Archive.SparseRat.Exponent 6 := ![4,3,6,0,5,0]

private def ce0988 : Archive.SparseRat.Exponent 6 := ![4,4,6,0,5,0]

private def ce0989 : Archive.SparseRat.Exponent 6 := ![3,5,6,0,5,0]

private def ce0990 : Archive.SparseRat.Exponent 6 := ![4,5,6,0,5,0]

private def ce0991 : Archive.SparseRat.Exponent 6 := ![3,6,6,0,5,0]

private def ce0992 : Archive.SparseRat.Exponent 6 := ![4,6,6,0,5,0]

private def ce0993 : Archive.SparseRat.Exponent 6 := ![3,7,6,0,5,0]

private def ce0994 : Archive.SparseRat.Exponent 6 := ![3,8,6,0,5,0]

private def ce0995 : Archive.SparseRat.Exponent 6 := ![3,4,7,0,5,0]

private def ce0996 : Archive.SparseRat.Exponent 6 := ![3,5,7,0,5,0]

private def ce0997 : Archive.SparseRat.Exponent 6 := ![2,6,7,0,5,0]

private def ce0998 : Archive.SparseRat.Exponent 6 := ![3,6,7,0,5,0]

private def ce0999 : Archive.SparseRat.Exponent 6 := ![2,7,7,0,5,0]

private def ce1000 : Archive.SparseRat.Exponent 6 := ![3,7,7,0,5,0]

private def ce1001 : Archive.SparseRat.Exponent 6 := ![2,8,7,0,5,0]

private def ce1002 : Archive.SparseRat.Exponent 6 := ![2,5,8,0,5,0]

private def ce1003 : Archive.SparseRat.Exponent 6 := ![2,6,8,0,5,0]

private def ce1004 : Archive.SparseRat.Exponent 6 := ![1,7,8,0,5,0]

private def ce1005 : Archive.SparseRat.Exponent 6 := ![2,7,8,0,5,0]

private def ce1006 : Archive.SparseRat.Exponent 6 := ![1,8,8,0,5,0]

private def ce1007 : Archive.SparseRat.Exponent 6 := ![1,6,9,0,5,0]

private def ce1008 : Archive.SparseRat.Exponent 6 := ![1,7,9,0,5,0]

private def ce1009 : Archive.SparseRat.Exponent 6 := ![5,3,4,1,5,0]

private def ce1010 : Archive.SparseRat.Exponent 6 := ![5,4,4,1,5,0]

private def ce1011 : Archive.SparseRat.Exponent 6 := ![5,5,4,1,5,0]

private def ce1012 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,5,0]

private def ce1013 : Archive.SparseRat.Exponent 6 := ![4,4,5,1,5,0]

private def ce1014 : Archive.SparseRat.Exponent 6 := ![4,5,5,1,5,0]

private def ce1015 : Archive.SparseRat.Exponent 6 := ![4,6,5,1,5,0]

private def ce1016 : Archive.SparseRat.Exponent 6 := ![5,6,5,1,5,0]

private def ce1017 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,5,0]

private def ce1018 : Archive.SparseRat.Exponent 6 := ![3,5,6,1,5,0]

private def ce1019 : Archive.SparseRat.Exponent 6 := ![5,5,6,1,5,0]

private def ce1020 : Archive.SparseRat.Exponent 6 := ![3,6,6,1,5,0]

private def ce1021 : Archive.SparseRat.Exponent 6 := ![3,7,6,1,5,0]

private def ce1022 : Archive.SparseRat.Exponent 6 := ![4,7,6,1,5,0]

private def ce1023 : Archive.SparseRat.Exponent 6 := ![3,8,6,1,5,0]

private def ce1024 : Archive.SparseRat.Exponent 6 := ![2,6,7,1,5,0]

private def ce1025 : Archive.SparseRat.Exponent 6 := ![4,6,7,1,5,0]

private def ce1026 : Archive.SparseRat.Exponent 6 := ![2,7,7,1,5,0]

private def ce1027 : Archive.SparseRat.Exponent 6 := ![2,8,7,1,5,0]

private def ce1028 : Archive.SparseRat.Exponent 6 := ![3,8,7,1,5,0]

private def ce1029 : Archive.SparseRat.Exponent 6 := ![1,7,8,1,5,0]

private def ce1030 : Archive.SparseRat.Exponent 6 := ![3,7,8,1,5,0]

private def ce1031 : Archive.SparseRat.Exponent 6 := ![1,8,8,1,5,0]

private def ce1032 : Archive.SparseRat.Exponent 6 := ![2,8,8,1,5,0]

private def ce1033 : Archive.SparseRat.Exponent 6 := ![2,7,9,1,5,0]

private def ce1034 : Archive.SparseRat.Exponent 6 := ![1,8,9,1,5,0]

private def ce1035 : Archive.SparseRat.Exponent 6 := ![1,7,10,1,5,0]

private def ce1036 : Archive.SparseRat.Exponent 6 := ![5,2,5,1,6,0]

private def ce1037 : Archive.SparseRat.Exponent 6 := ![5,3,5,1,6,0]

private def ce1038 : Archive.SparseRat.Exponent 6 := ![5,4,5,1,6,0]

private def ce1039 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,6,0]

private def ce1040 : Archive.SparseRat.Exponent 6 := ![5,1,6,1,6,0]

private def ce1041 : Archive.SparseRat.Exponent 6 := ![5,2,6,1,6,0]

private def ce1042 : Archive.SparseRat.Exponent 6 := ![4,3,6,1,6,0]

private def ce1043 : Archive.SparseRat.Exponent 6 := ![5,3,6,1,6,0]

private def ce1044 : Archive.SparseRat.Exponent 6 := ![4,4,6,1,6,0]

private def ce1045 : Archive.SparseRat.Exponent 6 := ![5,4,6,1,6,0]

private def ce1046 : Archive.SparseRat.Exponent 6 := ![4,5,6,1,6,0]

private def ce1047 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,6,0]

private def ce1048 : Archive.SparseRat.Exponent 6 := ![4,2,7,1,6,0]

private def ce1049 : Archive.SparseRat.Exponent 6 := ![4,3,7,1,6,0]

private def ce1050 : Archive.SparseRat.Exponent 6 := ![3,4,7,1,6,0]

private def ce1051 : Archive.SparseRat.Exponent 6 := ![4,4,7,1,6,0]

private def ce1052 : Archive.SparseRat.Exponent 6 := ![3,5,7,1,6,0]

private def ce1053 : Archive.SparseRat.Exponent 6 := ![4,5,7,1,6,0]

private def ce1054 : Archive.SparseRat.Exponent 6 := ![3,6,7,1,6,0]

private def ce1055 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,6,0]

private def ce1056 : Archive.SparseRat.Exponent 6 := ![3,3,8,1,6,0]

private def ce1057 : Archive.SparseRat.Exponent 6 := ![3,4,8,1,6,0]

private def ce1058 : Archive.SparseRat.Exponent 6 := ![2,5,8,1,6,0]

private def ce1059 : Archive.SparseRat.Exponent 6 := ![3,5,8,1,6,0]

private def ce1060 : Archive.SparseRat.Exponent 6 := ![2,6,8,1,6,0]

private def ce1061 : Archive.SparseRat.Exponent 6 := ![3,6,8,1,6,0]

private def ce1062 : Archive.SparseRat.Exponent 6 := ![2,7,8,1,6,0]

private def ce1063 : Archive.SparseRat.Exponent 6 := ![2,4,9,1,6,0]

private def ce1064 : Archive.SparseRat.Exponent 6 := ![2,5,9,1,6,0]

private def ce1065 : Archive.SparseRat.Exponent 6 := ![1,6,9,1,6,0]

private def ce1066 : Archive.SparseRat.Exponent 6 := ![2,6,9,1,6,0]

private def ce1067 : Archive.SparseRat.Exponent 6 := ![1,7,9,1,6,0]

private def ce1068 : Archive.SparseRat.Exponent 6 := ![1,5,10,1,6,0]

private def ce1069 : Archive.SparseRat.Exponent 6 := ![1,6,10,1,6,0]

private def ce1070 : Archive.SparseRat.Exponent 6 := ![6,5,3,0,1,0]

private def ce1071 : Archive.SparseRat.Exponent 6 := ![6,6,3,0,1,0]

private def ce1072 : Archive.SparseRat.Exponent 6 := ![6,7,3,0,1,0]

private def ce1073 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,1,0]

private def ce1074 : Archive.SparseRat.Exponent 6 := ![5,7,4,0,1,0]

private def ce1075 : Archive.SparseRat.Exponent 6 := ![5,8,4,0,1,0]

private def ce1076 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,1,0]

private def ce1077 : Archive.SparseRat.Exponent 6 := ![4,8,5,0,1,0]

private def ce1078 : Archive.SparseRat.Exponent 6 := ![4,9,5,0,1,0]

private def ce1079 : Archive.SparseRat.Exponent 6 := ![6,5,3,1,1,0]

private def ce1080 : Archive.SparseRat.Exponent 6 := ![6,6,3,1,1,0]

private def ce1081 : Archive.SparseRat.Exponent 6 := ![6,7,3,1,1,0]

private def ce1082 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,1,0]

private def ce1083 : Archive.SparseRat.Exponent 6 := ![5,7,4,1,1,0]

private def ce1084 : Archive.SparseRat.Exponent 6 := ![5,8,4,1,1,0]

private def ce1085 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,1,0]

private def ce1086 : Archive.SparseRat.Exponent 6 := ![4,8,5,1,1,0]

private def ce1087 : Archive.SparseRat.Exponent 6 := ![4,9,5,1,1,0]

private def ce1088 : Archive.SparseRat.Exponent 6 := ![6,4,3,0,2,0]

private def ce1089 : Archive.SparseRat.Exponent 6 := ![6,5,3,0,2,0]

private def ce1090 : Archive.SparseRat.Exponent 6 := ![6,6,3,0,2,0]

private def ce1091 : Archive.SparseRat.Exponent 6 := ![6,4,4,0,2,0]

private def ce1092 : Archive.SparseRat.Exponent 6 := ![6,5,4,0,2,0]

private def ce1093 : Archive.SparseRat.Exponent 6 := ![6,6,4,0,2,0]

private def ce1094 : Archive.SparseRat.Exponent 6 := ![5,7,4,0,2,0]

private def ce1095 : Archive.SparseRat.Exponent 6 := ![5,5,5,0,2,0]

private def ce1096 : Archive.SparseRat.Exponent 6 := ![5,6,5,0,2,0]

private def ce1097 : Archive.SparseRat.Exponent 6 := ![5,7,5,0,2,0]

private def ce1098 : Archive.SparseRat.Exponent 6 := ![4,8,5,0,2,0]

private def ce1099 : Archive.SparseRat.Exponent 6 := ![4,6,6,0,2,0]

private def ce1100 : Archive.SparseRat.Exponent 6 := ![4,7,6,0,2,0]

private def ce1101 : Archive.SparseRat.Exponent 6 := ![4,8,6,0,2,0]

private def ce1102 : Archive.SparseRat.Exponent 6 := ![3,7,7,0,2,0]

private def ce1103 : Archive.SparseRat.Exponent 6 := ![3,8,7,0,2,0]

private def ce1104 : Archive.SparseRat.Exponent 6 := ![6,4,3,1,2,0]

private def ce1105 : Archive.SparseRat.Exponent 6 := ![6,5,3,1,2,0]

private def ce1106 : Archive.SparseRat.Exponent 6 := ![6,6,3,1,2,0]

private def ce1107 : Archive.SparseRat.Exponent 6 := ![6,4,4,1,2,0]

private def ce1108 : Archive.SparseRat.Exponent 6 := ![6,5,4,1,2,0]

private def ce1109 : Archive.SparseRat.Exponent 6 := ![6,6,4,1,2,0]

private def ce1110 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,2,0]

private def ce1111 : Archive.SparseRat.Exponent 6 := ![5,6,5,1,2,0]

private def ce1112 : Archive.SparseRat.Exponent 6 := ![5,7,5,1,2,0]

private def ce1113 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,2,0]

private def ce1114 : Archive.SparseRat.Exponent 6 := ![4,7,6,1,2,0]

private def ce1115 : Archive.SparseRat.Exponent 6 := ![4,8,6,1,2,0]

private def ce1116 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,2,0]

private def ce1117 : Archive.SparseRat.Exponent 6 := ![3,8,7,1,2,0]

private def ce1118 : Archive.SparseRat.Exponent 6 := ![6,3,4,0,3,0]

private def ce1119 : Archive.SparseRat.Exponent 6 := ![6,4,4,0,3,0]

private def ce1120 : Archive.SparseRat.Exponent 6 := ![6,5,4,0,3,0]

private def ce1121 : Archive.SparseRat.Exponent 6 := ![6,3,5,0,3,0]

private def ce1122 : Archive.SparseRat.Exponent 6 := ![6,4,5,0,3,0]

private def ce1123 : Archive.SparseRat.Exponent 6 := ![6,5,5,0,3,0]

private def ce1124 : Archive.SparseRat.Exponent 6 := ![5,6,5,0,3,0]

private def ce1125 : Archive.SparseRat.Exponent 6 := ![5,4,6,0,3,0]

private def ce1126 : Archive.SparseRat.Exponent 6 := ![5,5,6,0,3,0]

private def ce1127 : Archive.SparseRat.Exponent 6 := ![5,6,6,0,3,0]

private def ce1128 : Archive.SparseRat.Exponent 6 := ![4,7,6,0,3,0]

private def ce1129 : Archive.SparseRat.Exponent 6 := ![4,5,7,0,3,0]

private def ce1130 : Archive.SparseRat.Exponent 6 := ![4,6,7,0,3,0]

private def ce1131 : Archive.SparseRat.Exponent 6 := ![4,7,7,0,3,0]

private def ce1132 : Archive.SparseRat.Exponent 6 := ![3,6,8,0,3,0]

private def ce1133 : Archive.SparseRat.Exponent 6 := ![3,7,8,0,3,0]

private def ce1134 : Archive.SparseRat.Exponent 6 := ![2,7,9,0,3,0]

private def ce1135 : Archive.SparseRat.Exponent 6 := ![6,3,4,1,3,0]

private def ce1136 : Archive.SparseRat.Exponent 6 := ![6,4,4,1,3,0]

private def ce1137 : Archive.SparseRat.Exponent 6 := ![6,5,4,1,3,0]

private def ce1138 : Archive.SparseRat.Exponent 6 := ![6,3,5,1,3,0]

private def ce1139 : Archive.SparseRat.Exponent 6 := ![6,4,5,1,3,0]

private def ce1140 : Archive.SparseRat.Exponent 6 := ![6,5,5,1,3,0]

private def ce1141 : Archive.SparseRat.Exponent 6 := ![5,4,6,1,3,0]

private def ce1142 : Archive.SparseRat.Exponent 6 := ![5,5,6,1,3,0]

private def ce1143 : Archive.SparseRat.Exponent 6 := ![5,6,6,1,3,0]

private def ce1144 : Archive.SparseRat.Exponent 6 := ![4,5,7,1,3,0]

private def ce1145 : Archive.SparseRat.Exponent 6 := ![4,6,7,1,3,0]

private def ce1146 : Archive.SparseRat.Exponent 6 := ![4,7,7,1,3,0]

private def ce1147 : Archive.SparseRat.Exponent 6 := ![3,6,8,1,3,0]

private def ce1148 : Archive.SparseRat.Exponent 6 := ![3,7,8,1,3,0]

private def ce1149 : Archive.SparseRat.Exponent 6 := ![2,7,9,1,3,0]

private def ce1150 : Archive.SparseRat.Exponent 6 := ![6,2,5,0,4,0]

private def ce1151 : Archive.SparseRat.Exponent 6 := ![6,3,5,0,4,0]

private def ce1152 : Archive.SparseRat.Exponent 6 := ![6,4,5,0,4,0]

private def ce1153 : Archive.SparseRat.Exponent 6 := ![5,3,6,0,4,0]

private def ce1154 : Archive.SparseRat.Exponent 6 := ![5,4,6,0,4,0]

private def ce1155 : Archive.SparseRat.Exponent 6 := ![5,5,6,0,4,0]

private def ce1156 : Archive.SparseRat.Exponent 6 := ![4,4,7,0,4,0]

private def ce1157 : Archive.SparseRat.Exponent 6 := ![4,5,7,0,4,0]

private def ce1158 : Archive.SparseRat.Exponent 6 := ![4,6,7,0,4,0]

private def ce1159 : Archive.SparseRat.Exponent 6 := ![3,5,8,0,4,0]

private def ce1160 : Archive.SparseRat.Exponent 6 := ![3,6,8,0,4,0]

private def ce1161 : Archive.SparseRat.Exponent 6 := ![2,6,9,0,4,0]

private def ce1162 : Archive.SparseRat.Exponent 6 := ![6,2,5,1,4,0]

private def ce1163 : Archive.SparseRat.Exponent 6 := ![6,3,5,1,4,0]

private def ce1164 : Archive.SparseRat.Exponent 6 := ![6,4,5,1,4,0]

private def ce1165 : Archive.SparseRat.Exponent 6 := ![6,2,6,1,4,0]

private def ce1166 : Archive.SparseRat.Exponent 6 := ![6,3,6,1,4,0]

private def ce1167 : Archive.SparseRat.Exponent 6 := ![6,4,6,1,4,0]

private def ce1168 : Archive.SparseRat.Exponent 6 := ![5,3,7,1,4,0]

private def ce1169 : Archive.SparseRat.Exponent 6 := ![5,4,7,1,4,0]

private def ce1170 : Archive.SparseRat.Exponent 6 := ![5,5,7,1,4,0]

private def ce1171 : Archive.SparseRat.Exponent 6 := ![4,4,8,1,4,0]

private def ce1172 : Archive.SparseRat.Exponent 6 := ![4,5,8,1,4,0]

private def ce1173 : Archive.SparseRat.Exponent 6 := ![4,6,8,1,4,0]

private def ce1174 : Archive.SparseRat.Exponent 6 := ![3,5,9,1,4,0]

private def ce1175 : Archive.SparseRat.Exponent 6 := ![3,6,9,1,4,0]

private def ce1176 : Archive.SparseRat.Exponent 6 := ![2,6,10,1,4,0]

private def ce1177 : Archive.SparseRat.Exponent 6 := ![6,1,6,1,5,0]

private def ce1178 : Archive.SparseRat.Exponent 6 := ![6,2,6,1,5,0]

private def ce1179 : Archive.SparseRat.Exponent 6 := ![6,3,6,1,5,0]

private def ce1180 : Archive.SparseRat.Exponent 6 := ![5,2,7,1,5,0]

private def ce1181 : Archive.SparseRat.Exponent 6 := ![5,3,7,1,5,0]

private def ce1182 : Archive.SparseRat.Exponent 6 := ![5,4,7,1,5,0]

private def ce1183 : Archive.SparseRat.Exponent 6 := ![4,3,8,1,5,0]

private def ce1184 : Archive.SparseRat.Exponent 6 := ![4,4,8,1,5,0]

private def ce1185 : Archive.SparseRat.Exponent 6 := ![4,5,8,1,5,0]

private def ce1186 : Archive.SparseRat.Exponent 6 := ![3,4,9,1,5,0]

private def ce1187 : Archive.SparseRat.Exponent 6 := ![3,5,9,1,5,0]

private def ce1188 : Archive.SparseRat.Exponent 6 := ![2,5,10,1,5,0]

private def ce1189 : Archive.SparseRat.Exponent 6 := ![6,7,4,0,2,0]

private def ce1190 : Archive.SparseRat.Exponent 6 := ![5,8,5,0,2,0]

private def ce1191 : Archive.SparseRat.Exponent 6 := ![4,9,6,0,2,0]

private def ce1192 : Archive.SparseRat.Exponent 6 := ![6,7,4,1,2,0]

private def ce1193 : Archive.SparseRat.Exponent 6 := ![5,8,5,1,2,0]

private def ce1194 : Archive.SparseRat.Exponent 6 := ![4,9,6,1,2,0]

private def ce1195 : Archive.SparseRat.Exponent 6 := ![6,6,4,0,3,0]

private def ce1196 : Archive.SparseRat.Exponent 6 := ![6,6,5,0,3,0]

private def ce1197 : Archive.SparseRat.Exponent 6 := ![5,7,5,0,3,0]

private def ce1198 : Archive.SparseRat.Exponent 6 := ![5,7,6,0,3,0]

private def ce1199 : Archive.SparseRat.Exponent 6 := ![4,8,6,0,3,0]

private def ce1200 : Archive.SparseRat.Exponent 6 := ![4,8,7,0,3,0]

private def ce1201 : Archive.SparseRat.Exponent 6 := ![3,8,8,0,3,0]

private def ce1202 : Archive.SparseRat.Exponent 6 := ![6,6,4,1,3,0]

private def ce1203 : Archive.SparseRat.Exponent 6 := ![6,6,5,1,3,0]

private def ce1204 : Archive.SparseRat.Exponent 6 := ![5,7,5,1,3,0]

private def ce1205 : Archive.SparseRat.Exponent 6 := ![5,7,6,1,3,0]

private def ce1206 : Archive.SparseRat.Exponent 6 := ![4,8,6,1,3,0]

private def ce1207 : Archive.SparseRat.Exponent 6 := ![4,8,7,1,3,0]

private def ce1208 : Archive.SparseRat.Exponent 6 := ![3,8,8,1,3,0]

private def ce1209 : Archive.SparseRat.Exponent 6 := ![6,5,5,0,4,0]

private def ce1210 : Archive.SparseRat.Exponent 6 := ![6,2,6,0,4,0]

private def ce1211 : Archive.SparseRat.Exponent 6 := ![6,3,6,0,4,0]

private def ce1212 : Archive.SparseRat.Exponent 6 := ![6,4,6,0,4,0]

private def ce1213 : Archive.SparseRat.Exponent 6 := ![6,5,6,0,4,0]

private def ce1214 : Archive.SparseRat.Exponent 6 := ![5,6,6,0,4,0]

private def ce1215 : Archive.SparseRat.Exponent 6 := ![5,3,7,0,4,0]

private def ce1216 : Archive.SparseRat.Exponent 6 := ![5,4,7,0,4,0]

private def ce1217 : Archive.SparseRat.Exponent 6 := ![5,5,7,0,4,0]

private def ce1218 : Archive.SparseRat.Exponent 6 := ![5,6,7,0,4,0]

private def ce1219 : Archive.SparseRat.Exponent 6 := ![4,7,7,0,4,0]

private def ce1220 : Archive.SparseRat.Exponent 6 := ![4,4,8,0,4,0]

private def ce1221 : Archive.SparseRat.Exponent 6 := ![4,5,8,0,4,0]

private def ce1222 : Archive.SparseRat.Exponent 6 := ![4,6,8,0,4,0]

private def ce1223 : Archive.SparseRat.Exponent 6 := ![3,7,8,0,4,0]

private def ce1224 : Archive.SparseRat.Exponent 6 := ![4,7,8,0,4,0]

private def ce1225 : Archive.SparseRat.Exponent 6 := ![3,5,9,0,4,0]

private def ce1226 : Archive.SparseRat.Exponent 6 := ![3,6,9,0,4,0]

private def ce1227 : Archive.SparseRat.Exponent 6 := ![3,7,9,0,4,0]

private def ce1228 : Archive.SparseRat.Exponent 6 := ![2,6,10,0,4,0]

private def ce1229 : Archive.SparseRat.Exponent 6 := ![2,7,10,0,4,0]

private def ce1230 : Archive.SparseRat.Exponent 6 := ![6,5,5,1,4,0]

private def ce1231 : Archive.SparseRat.Exponent 6 := ![6,5,6,1,4,0]

private def ce1232 : Archive.SparseRat.Exponent 6 := ![5,6,6,1,4,0]

private def ce1233 : Archive.SparseRat.Exponent 6 := ![5,6,7,1,4,0]

private def ce1234 : Archive.SparseRat.Exponent 6 := ![4,7,7,1,4,0]

private def ce1235 : Archive.SparseRat.Exponent 6 := ![4,7,8,1,4,0]

private def ce1236 : Archive.SparseRat.Exponent 6 := ![3,7,9,1,4,0]

private def ce1237 : Archive.SparseRat.Exponent 6 := ![2,7,10,1,4,0]

private def ce1238 : Archive.SparseRat.Exponent 6 := ![6,1,6,0,5,0]

private def ce1239 : Archive.SparseRat.Exponent 6 := ![6,2,6,0,5,0]

private def ce1240 : Archive.SparseRat.Exponent 6 := ![6,3,6,0,5,0]

private def ce1241 : Archive.SparseRat.Exponent 6 := ![6,4,6,0,5,0]

private def ce1242 : Archive.SparseRat.Exponent 6 := ![5,2,7,0,5,0]

private def ce1243 : Archive.SparseRat.Exponent 6 := ![5,3,7,0,5,0]

private def ce1244 : Archive.SparseRat.Exponent 6 := ![5,4,7,0,5,0]

private def ce1245 : Archive.SparseRat.Exponent 6 := ![5,5,7,0,5,0]

private def ce1246 : Archive.SparseRat.Exponent 6 := ![4,3,8,0,5,0]

private def ce1247 : Archive.SparseRat.Exponent 6 := ![4,4,8,0,5,0]

private def ce1248 : Archive.SparseRat.Exponent 6 := ![4,5,8,0,5,0]

private def ce1249 : Archive.SparseRat.Exponent 6 := ![4,6,8,0,5,0]

private def ce1250 : Archive.SparseRat.Exponent 6 := ![3,4,9,0,5,0]

private def ce1251 : Archive.SparseRat.Exponent 6 := ![3,5,9,0,5,0]

private def ce1252 : Archive.SparseRat.Exponent 6 := ![3,6,9,0,5,0]

private def ce1253 : Archive.SparseRat.Exponent 6 := ![2,5,10,0,5,0]

private def ce1254 : Archive.SparseRat.Exponent 6 := ![2,6,10,0,5,0]

private def ce1255 : Archive.SparseRat.Exponent 6 := ![6,4,6,1,5,0]

private def ce1256 : Archive.SparseRat.Exponent 6 := ![6,1,7,1,5,0]

private def ce1257 : Archive.SparseRat.Exponent 6 := ![6,2,7,1,5,0]

private def ce1258 : Archive.SparseRat.Exponent 6 := ![6,3,7,1,5,0]

private def ce1259 : Archive.SparseRat.Exponent 6 := ![6,4,7,1,5,0]

private def ce1260 : Archive.SparseRat.Exponent 6 := ![5,5,7,1,5,0]

private def ce1261 : Archive.SparseRat.Exponent 6 := ![5,2,8,1,5,0]

private def ce1262 : Archive.SparseRat.Exponent 6 := ![5,3,8,1,5,0]

private def ce1263 : Archive.SparseRat.Exponent 6 := ![5,4,8,1,5,0]

private def ce1264 : Archive.SparseRat.Exponent 6 := ![5,5,8,1,5,0]

private def ce1265 : Archive.SparseRat.Exponent 6 := ![4,6,8,1,5,0]

private def ce1266 : Archive.SparseRat.Exponent 6 := ![4,3,9,1,5,0]

private def ce1267 : Archive.SparseRat.Exponent 6 := ![4,4,9,1,5,0]

private def ce1268 : Archive.SparseRat.Exponent 6 := ![4,5,9,1,5,0]

private def ce1269 : Archive.SparseRat.Exponent 6 := ![3,6,9,1,5,0]

private def ce1270 : Archive.SparseRat.Exponent 6 := ![4,6,9,1,5,0]

private def ce1271 : Archive.SparseRat.Exponent 6 := ![3,4,10,1,5,0]

private def ce1272 : Archive.SparseRat.Exponent 6 := ![3,5,10,1,5,0]

private def ce1273 : Archive.SparseRat.Exponent 6 := ![2,6,10,1,5,0]

private def ce1274 : Archive.SparseRat.Exponent 6 := ![3,6,10,1,5,0]

private def ce1275 : Archive.SparseRat.Exponent 6 := ![2,5,11,1,5,0]

private def ce1276 : Archive.SparseRat.Exponent 6 := ![2,6,11,1,5,0]

private def ce1277 : Archive.SparseRat.Exponent 6 := ![6,0,7,1,6,0]

private def ce1278 : Archive.SparseRat.Exponent 6 := ![6,1,7,1,6,0]

private def ce1279 : Archive.SparseRat.Exponent 6 := ![6,2,7,1,6,0]

private def ce1280 : Archive.SparseRat.Exponent 6 := ![6,3,7,1,6,0]

private def ce1281 : Archive.SparseRat.Exponent 6 := ![5,1,8,1,6,0]

private def ce1282 : Archive.SparseRat.Exponent 6 := ![5,2,8,1,6,0]

private def ce1283 : Archive.SparseRat.Exponent 6 := ![5,3,8,1,6,0]

private def ce1284 : Archive.SparseRat.Exponent 6 := ![5,4,8,1,6,0]

private def ce1285 : Archive.SparseRat.Exponent 6 := ![4,2,9,1,6,0]

private def ce1286 : Archive.SparseRat.Exponent 6 := ![4,3,9,1,6,0]

private def ce1287 : Archive.SparseRat.Exponent 6 := ![4,4,9,1,6,0]

private def ce1288 : Archive.SparseRat.Exponent 6 := ![4,5,9,1,6,0]

private def ce1289 : Archive.SparseRat.Exponent 6 := ![3,3,10,1,6,0]

private def ce1290 : Archive.SparseRat.Exponent 6 := ![3,4,10,1,6,0]

private def ce1291 : Archive.SparseRat.Exponent 6 := ![3,5,10,1,6,0]

private def ce1292 : Archive.SparseRat.Exponent 6 := ![2,4,11,1,6,0]

private def ce1293 : Archive.SparseRat.Exponent 6 := ![2,5,11,1,6,0]

private def ce1294 : Archive.SparseRat.Exponent 6 := ![6,6,2,0,1,0]

private def ce1295 : Archive.SparseRat.Exponent 6 := ![6,7,2,0,1,0]

private def ce1296 : Archive.SparseRat.Exponent 6 := ![6,8,2,0,1,0]

private def ce1297 : Archive.SparseRat.Exponent 6 := ![5,8,3,0,1,0]

private def ce1298 : Archive.SparseRat.Exponent 6 := ![5,9,3,0,1,0]

private def ce1299 : Archive.SparseRat.Exponent 6 := ![4,9,4,0,1,0]

private def ce1300 : Archive.SparseRat.Exponent 6 := ![4,10,4,0,1,0]

private def ce1301 : Archive.SparseRat.Exponent 6 := ![6,6,2,1,1,0]

private def ce1302 : Archive.SparseRat.Exponent 6 := ![6,7,2,1,1,0]

private def ce1303 : Archive.SparseRat.Exponent 6 := ![6,8,2,1,1,0]

private def ce1304 : Archive.SparseRat.Exponent 6 := ![5,9,3,1,1,0]

private def ce1305 : Archive.SparseRat.Exponent 6 := ![4,10,4,1,1,0]

private def ce1306 : Archive.SparseRat.Exponent 6 := ![6,7,3,0,2,0]

private def ce1307 : Archive.SparseRat.Exponent 6 := ![5,8,4,0,2,0]

private def ce1308 : Archive.SparseRat.Exponent 6 := ![4,9,5,0,2,0]

private def ce1309 : Archive.SparseRat.Exponent 6 := ![3,9,6,0,2,0]

private def ce1310 : Archive.SparseRat.Exponent 6 := ![6,7,2,1,2,0]

private def ce1311 : Archive.SparseRat.Exponent 6 := ![6,7,3,1,2,0]

private def ce1312 : Archive.SparseRat.Exponent 6 := ![5,8,4,1,2,0]

private def ce1313 : Archive.SparseRat.Exponent 6 := ![4,9,5,1,2,0]

private def ce1314 : Archive.SparseRat.Exponent 6 := ![3,8,7,0,3,0]

private def ce1315 : Archive.SparseRat.Exponent 6 := ![2,8,8,0,3,0]

private def ce1316 : Archive.SparseRat.Exponent 6 := ![6,6,3,1,3,0]

private def ce1317 : Archive.SparseRat.Exponent 6 := ![2,7,9,0,4,0]

private def ce1318 : Archive.SparseRat.Exponent 6 := ![6,5,4,1,4,0]

private def ce1319 : Archive.SparseRat.Exponent 6 := ![6,2,5,0,5,0]

private def ce1320 : Archive.SparseRat.Exponent 6 := ![6,3,5,0,5,0]

private def ce1321 : Archive.SparseRat.Exponent 6 := ![6,4,5,0,5,0]

private def ce1322 : Archive.SparseRat.Exponent 6 := ![5,3,6,0,5,0]

private def ce1323 : Archive.SparseRat.Exponent 6 := ![5,4,6,0,5,0]

private def ce1324 : Archive.SparseRat.Exponent 6 := ![5,5,6,0,5,0]

private def ce1325 : Archive.SparseRat.Exponent 6 := ![4,4,7,0,5,0]

private def ce1326 : Archive.SparseRat.Exponent 6 := ![4,5,7,0,5,0]

private def ce1327 : Archive.SparseRat.Exponent 6 := ![4,6,7,0,5,0]

private def ce1328 : Archive.SparseRat.Exponent 6 := ![3,5,8,0,5,0]

private def ce1329 : Archive.SparseRat.Exponent 6 := ![3,6,8,0,5,0]

private def ce1330 : Archive.SparseRat.Exponent 6 := ![2,6,9,0,5,0]

private def ce1331 : Archive.SparseRat.Exponent 6 := ![6,2,5,1,5,0]

private def ce1332 : Archive.SparseRat.Exponent 6 := ![6,3,5,1,5,0]

private def ce1333 : Archive.SparseRat.Exponent 6 := ![6,4,5,1,5,0]

private def ce1334 : Archive.SparseRat.Exponent 6 := ![6,1,6,1,6,0]

private def ce1335 : Archive.SparseRat.Exponent 6 := ![6,2,6,1,6,0]

private def ce1336 : Archive.SparseRat.Exponent 6 := ![6,3,6,1,6,0]

private def ce1337 : Archive.SparseRat.Exponent 6 := ![5,2,7,1,6,0]

private def ce1338 : Archive.SparseRat.Exponent 6 := ![5,3,7,1,6,0]

private def ce1339 : Archive.SparseRat.Exponent 6 := ![5,4,7,1,6,0]

private def ce1340 : Archive.SparseRat.Exponent 6 := ![4,3,8,1,6,0]

private def ce1341 : Archive.SparseRat.Exponent 6 := ![4,4,8,1,6,0]

private def ce1342 : Archive.SparseRat.Exponent 6 := ![4,5,8,1,6,0]

private def ce1343 : Archive.SparseRat.Exponent 6 := ![3,4,9,1,6,0]

private def ce1344 : Archive.SparseRat.Exponent 6 := ![3,5,9,1,6,0]

private def ce1345 : Archive.SparseRat.Exponent 6 := ![2,5,10,1,6,0]

private def ce1346 : Archive.SparseRat.Exponent 6 := ![5,2,6,0,4,0]

private def ce1347 : Archive.SparseRat.Exponent 6 := ![4,3,7,0,4,0]

private def ce1348 : Archive.SparseRat.Exponent 6 := ![3,4,8,0,4,0]

private def ce1349 : Archive.SparseRat.Exponent 6 := ![2,5,9,0,4,0]

private def ce1350 : Archive.SparseRat.Exponent 6 := ![1,6,10,0,4,0]

private def ce1351 : Archive.SparseRat.Exponent 6 := ![1,7,10,0,4,0]

private def ce1352 : Archive.SparseRat.Exponent 6 := ![5,1,6,0,5,0]

private def ce1353 : Archive.SparseRat.Exponent 6 := ![5,2,6,0,5,0]

private def ce1354 : Archive.SparseRat.Exponent 6 := ![4,2,7,0,5,0]

private def ce1355 : Archive.SparseRat.Exponent 6 := ![4,3,7,0,5,0]

private def ce1356 : Archive.SparseRat.Exponent 6 := ![3,3,8,0,5,0]

private def ce1357 : Archive.SparseRat.Exponent 6 := ![3,4,8,0,5,0]

private def ce1358 : Archive.SparseRat.Exponent 6 := ![2,4,9,0,5,0]

private def ce1359 : Archive.SparseRat.Exponent 6 := ![2,5,9,0,5,0]

private def ce1360 : Archive.SparseRat.Exponent 6 := ![1,5,10,0,5,0]

private def ce1361 : Archive.SparseRat.Exponent 6 := ![1,6,10,0,5,0]

private def ce1362 : Archive.SparseRat.Exponent 6 := ![5,1,7,1,5,0]

private def ce1363 : Archive.SparseRat.Exponent 6 := ![4,2,8,1,5,0]

private def ce1364 : Archive.SparseRat.Exponent 6 := ![3,3,9,1,5,0]

private def ce1365 : Archive.SparseRat.Exponent 6 := ![2,4,10,1,5,0]

private def ce1366 : Archive.SparseRat.Exponent 6 := ![1,5,11,1,5,0]

private def ce1367 : Archive.SparseRat.Exponent 6 := ![1,6,11,1,5,0]

private def ce1368 : Archive.SparseRat.Exponent 6 := ![5,0,7,1,6,0]

private def ce1369 : Archive.SparseRat.Exponent 6 := ![5,1,7,1,6,0]

private def ce1370 : Archive.SparseRat.Exponent 6 := ![4,1,8,1,6,0]

private def ce1371 : Archive.SparseRat.Exponent 6 := ![4,2,8,1,6,0]

private def ce1372 : Archive.SparseRat.Exponent 6 := ![3,2,9,1,6,0]

private def ce1373 : Archive.SparseRat.Exponent 6 := ![3,3,9,1,6,0]

private def ce1374 : Archive.SparseRat.Exponent 6 := ![2,3,10,1,6,0]

private def ce1375 : Archive.SparseRat.Exponent 6 := ![2,4,10,1,6,0]

private def ce1376 : Archive.SparseRat.Exponent 6 := ![1,4,11,1,6,0]

private def ce1377 : Archive.SparseRat.Exponent 6 := ![1,5,11,1,6,0]

private def ce1378 : Archive.SparseRat.Exponent 6 := ![6,7,1,0,0,0]

private def ce1379 : Archive.SparseRat.Exponent 6 := ![6,8,1,0,0,0]

private def ce1380 : Archive.SparseRat.Exponent 6 := ![6,9,1,0,0,0]

private def ce1381 : Archive.SparseRat.Exponent 6 := ![5,8,2,0,0,0]

private def ce1382 : Archive.SparseRat.Exponent 6 := ![5,9,2,0,0,0]

private def ce1383 : Archive.SparseRat.Exponent 6 := ![5,10,2,0,0,0]

private def ce1384 : Archive.SparseRat.Exponent 6 := ![4,9,3,0,0,0]

private def ce1385 : Archive.SparseRat.Exponent 6 := ![4,10,3,0,0,0]

private def ce1386 : Archive.SparseRat.Exponent 6 := ![4,11,3,0,0,0]

private def ce1387 : Archive.SparseRat.Exponent 6 := ![6,7,1,1,0,0]

private def ce1388 : Archive.SparseRat.Exponent 6 := ![6,8,1,1,0,0]

private def ce1389 : Archive.SparseRat.Exponent 6 := ![6,9,1,1,0,0]

private def ce1390 : Archive.SparseRat.Exponent 6 := ![5,8,2,1,0,0]

private def ce1391 : Archive.SparseRat.Exponent 6 := ![5,9,2,1,0,0]

private def ce1392 : Archive.SparseRat.Exponent 6 := ![5,10,2,1,0,0]

private def ce1393 : Archive.SparseRat.Exponent 6 := ![4,9,3,1,0,0]

private def ce1394 : Archive.SparseRat.Exponent 6 := ![4,10,3,1,0,0]

private def ce1395 : Archive.SparseRat.Exponent 6 := ![4,11,3,1,0,0]

private def ce1396 : Archive.SparseRat.Exponent 6 := ![3,10,5,0,1,0]

private def ce1397 : Archive.SparseRat.Exponent 6 := ![6,8,1,1,1,0]

private def ce1398 : Archive.SparseRat.Exponent 6 := ![2,9,7,0,2,0]

private def ce1399 : Archive.SparseRat.Exponent 6 := ![6,9,2,0,1,0]

private def ce1400 : Archive.SparseRat.Exponent 6 := ![5,10,3,0,1,0]

private def ce1401 : Archive.SparseRat.Exponent 6 := ![4,11,4,0,1,0]

private def ce1402 : Archive.SparseRat.Exponent 6 := ![6,9,2,1,1,0]

private def ce1403 : Archive.SparseRat.Exponent 6 := ![5,10,3,1,1,0]

private def ce1404 : Archive.SparseRat.Exponent 6 := ![4,11,4,1,1,0]

private def ce1405 : Archive.SparseRat.Exponent 6 := ![6,8,2,0,2,0]

private def ce1406 : Archive.SparseRat.Exponent 6 := ![6,8,3,0,2,0]

private def ce1407 : Archive.SparseRat.Exponent 6 := ![5,9,3,0,2,0]

private def ce1408 : Archive.SparseRat.Exponent 6 := ![5,9,4,0,2,0]

private def ce1409 : Archive.SparseRat.Exponent 6 := ![4,10,4,0,2,0]

private def ce1410 : Archive.SparseRat.Exponent 6 := ![4,10,5,0,2,0]

private def ce1411 : Archive.SparseRat.Exponent 6 := ![3,10,6,0,2,0]

private def ce1412 : Archive.SparseRat.Exponent 6 := ![6,8,2,1,2,0]

private def ce1413 : Archive.SparseRat.Exponent 6 := ![6,8,3,1,2,0]

private def ce1414 : Archive.SparseRat.Exponent 6 := ![5,9,3,1,2,0]

private def ce1415 : Archive.SparseRat.Exponent 6 := ![5,9,4,1,2,0]

private def ce1416 : Archive.SparseRat.Exponent 6 := ![4,10,4,1,2,0]

private def ce1417 : Archive.SparseRat.Exponent 6 := ![4,10,5,1,2,0]

private def ce1418 : Archive.SparseRat.Exponent 6 := ![3,10,6,1,2,0]

private def ce1419 : Archive.SparseRat.Exponent 6 := ![6,7,3,0,3,0]

private def ce1420 : Archive.SparseRat.Exponent 6 := ![6,7,4,0,3,0]

private def ce1421 : Archive.SparseRat.Exponent 6 := ![5,8,4,0,3,0]

private def ce1422 : Archive.SparseRat.Exponent 6 := ![5,8,5,0,3,0]

private def ce1423 : Archive.SparseRat.Exponent 6 := ![4,9,5,0,3,0]

private def ce1424 : Archive.SparseRat.Exponent 6 := ![4,9,6,0,3,0]

private def ce1425 : Archive.SparseRat.Exponent 6 := ![3,9,7,0,3,0]

private def ce1426 : Archive.SparseRat.Exponent 6 := ![2,9,8,0,3,0]

private def ce1427 : Archive.SparseRat.Exponent 6 := ![6,7,3,1,3,0]

private def ce1428 : Archive.SparseRat.Exponent 6 := ![6,7,4,1,3,0]

private def ce1429 : Archive.SparseRat.Exponent 6 := ![5,8,4,1,3,0]

private def ce1430 : Archive.SparseRat.Exponent 6 := ![5,8,5,1,3,0]

private def ce1431 : Archive.SparseRat.Exponent 6 := ![4,9,5,1,3,0]

private def ce1432 : Archive.SparseRat.Exponent 6 := ![4,9,6,1,3,0]

private def ce1433 : Archive.SparseRat.Exponent 6 := ![3,9,7,1,3,0]

private def ce1434 : Archive.SparseRat.Exponent 6 := ![2,9,8,1,3,0]

private def ce1435 : Archive.SparseRat.Exponent 6 := ![6,6,4,0,4,0]

private def ce1436 : Archive.SparseRat.Exponent 6 := ![6,6,5,0,4,0]

private def ce1437 : Archive.SparseRat.Exponent 6 := ![5,7,5,0,4,0]

private def ce1438 : Archive.SparseRat.Exponent 6 := ![5,7,6,0,4,0]

private def ce1439 : Archive.SparseRat.Exponent 6 := ![4,8,6,0,4,0]

private def ce1440 : Archive.SparseRat.Exponent 6 := ![4,8,7,0,4,0]

private def ce1441 : Archive.SparseRat.Exponent 6 := ![3,8,8,0,4,0]

private def ce1442 : Archive.SparseRat.Exponent 6 := ![2,8,9,0,4,0]

private def ce1443 : Archive.SparseRat.Exponent 6 := ![6,6,4,1,4,0]

private def ce1444 : Archive.SparseRat.Exponent 6 := ![6,6,5,1,4,0]

private def ce1445 : Archive.SparseRat.Exponent 6 := ![5,7,5,1,4,0]

private def ce1446 : Archive.SparseRat.Exponent 6 := ![5,7,6,1,4,0]

private def ce1447 : Archive.SparseRat.Exponent 6 := ![4,8,6,1,4,0]

private def ce1448 : Archive.SparseRat.Exponent 6 := ![4,8,7,1,4,0]

private def ce1449 : Archive.SparseRat.Exponent 6 := ![3,8,8,1,4,0]

private def ce1450 : Archive.SparseRat.Exponent 6 := ![2,8,9,1,4,0]

private def ce1451 : Archive.SparseRat.Exponent 6 := ![6,5,5,0,5,0]

private def ce1452 : Archive.SparseRat.Exponent 6 := ![5,6,6,0,5,0]

private def ce1453 : Archive.SparseRat.Exponent 6 := ![4,7,7,0,5,0]

private def ce1454 : Archive.SparseRat.Exponent 6 := ![3,7,8,0,5,0]

private def ce1455 : Archive.SparseRat.Exponent 6 := ![2,7,9,0,5,0]

private def ce1456 : Archive.SparseRat.Exponent 6 := ![6,5,5,1,5,0]

private def ce1457 : Archive.SparseRat.Exponent 6 := ![6,5,6,1,5,0]

private def ce1458 : Archive.SparseRat.Exponent 6 := ![5,6,6,1,5,0]

private def ce1459 : Archive.SparseRat.Exponent 6 := ![5,6,7,1,5,0]

private def ce1460 : Archive.SparseRat.Exponent 6 := ![4,7,7,1,5,0]

private def ce1461 : Archive.SparseRat.Exponent 6 := ![4,7,8,1,5,0]

private def ce1462 : Archive.SparseRat.Exponent 6 := ![3,7,9,1,5,0]

private def ce1463 : Archive.SparseRat.Exponent 6 := ![2,7,10,1,5,0]

private def ce1464 : Archive.SparseRat.Exponent 6 := ![6,4,6,1,6,0]

private def ce1465 : Archive.SparseRat.Exponent 6 := ![5,5,7,1,6,0]

private def ce1466 : Archive.SparseRat.Exponent 6 := ![4,6,8,1,6,0]

private def ce1467 : Archive.SparseRat.Exponent 6 := ![3,6,9,1,6,0]

private def ce1468 : Archive.SparseRat.Exponent 6 := ![2,6,10,1,6,0]

private def ce1469 : Archive.SparseRat.Exponent 6 := ![6,10,0,0,0,0]

private def ce1470 : Archive.SparseRat.Exponent 6 := ![5,11,1,0,0,0]

private def ce1471 : Archive.SparseRat.Exponent 6 := ![4,12,2,0,0,0]

private def ce1472 : Archive.SparseRat.Exponent 6 := ![6,9,0,1,0,0]

private def ce1473 : Archive.SparseRat.Exponent 6 := ![6,10,0,1,0,0]

private def ce1474 : Archive.SparseRat.Exponent 6 := ![5,10,1,1,0,0]

private def ce1475 : Archive.SparseRat.Exponent 6 := ![5,11,1,1,0,0]

private def ce1476 : Archive.SparseRat.Exponent 6 := ![4,11,2,1,0,0]

private def ce1477 : Archive.SparseRat.Exponent 6 := ![4,12,2,1,0,0]

private def ce1478 : Archive.SparseRat.Exponent 6 := ![6,7,0,0,1,0]

private def ce1479 : Archive.SparseRat.Exponent 6 := ![6,8,0,0,1,0]

private def ce1480 : Archive.SparseRat.Exponent 6 := ![6,9,0,0,1,0]

private def ce1481 : Archive.SparseRat.Exponent 6 := ![6,9,1,0,1,0]

private def ce1482 : Archive.SparseRat.Exponent 6 := ![5,10,2,0,1,0]

private def ce1483 : Archive.SparseRat.Exponent 6 := ![4,11,3,0,1,0]

private def ce1484 : Archive.SparseRat.Exponent 6 := ![6,7,0,1,1,0]

private def ce1485 : Archive.SparseRat.Exponent 6 := ![6,8,0,1,1,0]

private def ce1486 : Archive.SparseRat.Exponent 6 := ![6,9,0,1,1,0]

private def ce1487 : Archive.SparseRat.Exponent 6 := ![6,9,1,1,1,0]

private def ce1488 : Archive.SparseRat.Exponent 6 := ![5,10,2,1,1,0]

private def ce1489 : Archive.SparseRat.Exponent 6 := ![4,11,3,1,1,0]

private def ce1490 : Archive.SparseRat.Exponent 6 := ![6,6,1,0,2,0]

private def ce1491 : Archive.SparseRat.Exponent 6 := ![6,7,1,0,2,0]

private def ce1492 : Archive.SparseRat.Exponent 6 := ![6,8,1,0,2,0]

private def ce1493 : Archive.SparseRat.Exponent 6 := ![6,6,1,1,2,0]

private def ce1494 : Archive.SparseRat.Exponent 6 := ![6,7,1,1,2,0]

private def ce1495 : Archive.SparseRat.Exponent 6 := ![6,8,1,1,2,0]

private def ce1496 : Archive.SparseRat.Exponent 6 := ![6,5,2,0,3,0]

private def ce1497 : Archive.SparseRat.Exponent 6 := ![6,6,2,0,3,0]

private def ce1498 : Archive.SparseRat.Exponent 6 := ![6,7,2,0,3,0]

private def ce1499 : Archive.SparseRat.Exponent 6 := ![6,5,2,1,3,0]

private def ce1500 : Archive.SparseRat.Exponent 6 := ![6,6,2,1,3,0]

private def ce1501 : Archive.SparseRat.Exponent 6 := ![6,7,2,1,3,0]

private def ce1502 : Archive.SparseRat.Exponent 6 := ![6,4,3,0,4,0]

private def ce1503 : Archive.SparseRat.Exponent 6 := ![6,5,3,0,4,0]

private def ce1504 : Archive.SparseRat.Exponent 6 := ![6,6,3,0,4,0]

private def ce1505 : Archive.SparseRat.Exponent 6 := ![6,4,3,1,4,0]

private def ce1506 : Archive.SparseRat.Exponent 6 := ![6,5,3,1,4,0]

private def ce1507 : Archive.SparseRat.Exponent 6 := ![6,6,3,1,4,0]

private def ce1508 : Archive.SparseRat.Exponent 6 := ![6,3,4,0,5,0]

private def ce1509 : Archive.SparseRat.Exponent 6 := ![6,4,4,0,5,0]

private def ce1510 : Archive.SparseRat.Exponent 6 := ![6,5,4,0,5,0]

private def ce1511 : Archive.SparseRat.Exponent 6 := ![5,6,5,0,5,0]

private def ce1512 : Archive.SparseRat.Exponent 6 := ![4,7,6,0,5,0]

private def ce1513 : Archive.SparseRat.Exponent 6 := ![6,3,4,1,5,0]

private def ce1514 : Archive.SparseRat.Exponent 6 := ![6,4,4,1,5,0]

private def ce1515 : Archive.SparseRat.Exponent 6 := ![6,5,4,1,5,0]

private def ce1516 : Archive.SparseRat.Exponent 6 := ![6,2,5,1,6,0]

private def ce1517 : Archive.SparseRat.Exponent 6 := ![6,3,5,1,6,0]

private def ce1518 : Archive.SparseRat.Exponent 6 := ![6,4,5,1,6,0]

private def ce1519 : Archive.SparseRat.Exponent 6 := ![5,5,6,1,6,0]

private def ce1520 : Archive.SparseRat.Exponent 6 := ![4,6,7,1,6,0]

private def ce1521 : Archive.SparseRat.Exponent 6 := ![4,5,3,0,4,0]

private def ce1522 : Archive.SparseRat.Exponent 6 := ![4,6,3,0,4,0]

private def ce1523 : Archive.SparseRat.Exponent 6 := ![4,7,3,0,4,0]

private def ce1524 : Archive.SparseRat.Exponent 6 := ![4,4,4,0,4,0]

private def ce1525 : Archive.SparseRat.Exponent 6 := ![3,6,4,0,4,0]

private def ce1526 : Archive.SparseRat.Exponent 6 := ![3,7,4,0,4,0]

private def ce1527 : Archive.SparseRat.Exponent 6 := ![3,8,4,0,4,0]

private def ce1528 : Archive.SparseRat.Exponent 6 := ![3,5,5,0,4,0]

private def ce1529 : Archive.SparseRat.Exponent 6 := ![2,7,5,0,4,0]

private def ce1530 : Archive.SparseRat.Exponent 6 := ![2,8,5,0,4,0]

private def ce1531 : Archive.SparseRat.Exponent 6 := ![2,9,5,0,4,0]

private def ce1532 : Archive.SparseRat.Exponent 6 := ![2,6,6,0,4,0]

private def ce1533 : Archive.SparseRat.Exponent 6 := ![4,5,3,1,4,0]

private def ce1534 : Archive.SparseRat.Exponent 6 := ![4,6,3,1,4,0]

private def ce1535 : Archive.SparseRat.Exponent 6 := ![4,7,3,1,4,0]

private def ce1536 : Archive.SparseRat.Exponent 6 := ![3,6,4,1,4,0]

private def ce1537 : Archive.SparseRat.Exponent 6 := ![3,7,4,1,4,0]

private def ce1538 : Archive.SparseRat.Exponent 6 := ![3,8,4,1,4,0]

private def ce1539 : Archive.SparseRat.Exponent 6 := ![2,7,5,1,4,0]

private def ce1540 : Archive.SparseRat.Exponent 6 := ![2,8,5,1,4,0]

private def ce1541 : Archive.SparseRat.Exponent 6 := ![2,9,5,1,4,0]

private def ce1542 : Archive.SparseRat.Exponent 6 := ![4,4,4,0,5,0]

private def ce1543 : Archive.SparseRat.Exponent 6 := ![4,5,4,0,5,0]

private def ce1544 : Archive.SparseRat.Exponent 6 := ![4,6,4,0,5,0]

private def ce1545 : Archive.SparseRat.Exponent 6 := ![4,3,5,0,5,0]

private def ce1546 : Archive.SparseRat.Exponent 6 := ![3,5,5,0,5,0]

private def ce1547 : Archive.SparseRat.Exponent 6 := ![3,6,5,0,5,0]

private def ce1548 : Archive.SparseRat.Exponent 6 := ![3,7,5,0,5,0]

private def ce1549 : Archive.SparseRat.Exponent 6 := ![3,4,6,0,5,0]

private def ce1550 : Archive.SparseRat.Exponent 6 := ![2,6,6,0,5,0]

private def ce1551 : Archive.SparseRat.Exponent 6 := ![2,7,6,0,5,0]

private def ce1552 : Archive.SparseRat.Exponent 6 := ![2,8,6,0,5,0]

private def ce1553 : Archive.SparseRat.Exponent 6 := ![2,5,7,0,5,0]

private def ce1554 : Archive.SparseRat.Exponent 6 := ![1,7,7,0,5,0]

private def ce1555 : Archive.SparseRat.Exponent 6 := ![1,8,7,0,5,0]

private def ce1556 : Archive.SparseRat.Exponent 6 := ![1,6,8,0,5,0]

private def ce1557 : Archive.SparseRat.Exponent 6 := ![0,8,9,0,5,0]

private def ce1558 : Archive.SparseRat.Exponent 6 := ![0,7,10,0,5,0]

private def ce1559 : Archive.SparseRat.Exponent 6 := ![4,4,4,1,5,0]

private def ce1560 : Archive.SparseRat.Exponent 6 := ![4,5,4,1,5,0]

private def ce1561 : Archive.SparseRat.Exponent 6 := ![4,6,4,1,5,0]

private def ce1562 : Archive.SparseRat.Exponent 6 := ![4,3,5,1,5,0]

private def ce1563 : Archive.SparseRat.Exponent 6 := ![3,5,5,1,5,0]

private def ce1564 : Archive.SparseRat.Exponent 6 := ![3,6,5,1,5,0]

private def ce1565 : Archive.SparseRat.Exponent 6 := ![3,7,5,1,5,0]

private def ce1566 : Archive.SparseRat.Exponent 6 := ![3,4,6,1,5,0]

private def ce1567 : Archive.SparseRat.Exponent 6 := ![2,6,6,1,5,0]

private def ce1568 : Archive.SparseRat.Exponent 6 := ![2,7,6,1,5,0]

private def ce1569 : Archive.SparseRat.Exponent 6 := ![2,8,6,1,5,0]

private def ce1570 : Archive.SparseRat.Exponent 6 := ![2,5,7,1,5,0]

private def ce1571 : Archive.SparseRat.Exponent 6 := ![1,7,7,1,5,0]

private def ce1572 : Archive.SparseRat.Exponent 6 := ![1,8,7,1,5,0]

private def ce1573 : Archive.SparseRat.Exponent 6 := ![1,6,8,1,5,0]

private def ce1574 : Archive.SparseRat.Exponent 6 := ![0,8,9,1,5,0]

private def ce1575 : Archive.SparseRat.Exponent 6 := ![0,7,10,1,5,0]

private def ce1576 : Archive.SparseRat.Exponent 6 := ![5,2,5,0,6,0]

private def ce1577 : Archive.SparseRat.Exponent 6 := ![4,3,5,0,6,0]

private def ce1578 : Archive.SparseRat.Exponent 6 := ![5,3,5,0,6,0]

private def ce1579 : Archive.SparseRat.Exponent 6 := ![4,4,5,0,6,0]

private def ce1580 : Archive.SparseRat.Exponent 6 := ![5,4,5,0,6,0]

private def ce1581 : Archive.SparseRat.Exponent 6 := ![4,5,5,0,6,0]

private def ce1582 : Archive.SparseRat.Exponent 6 := ![5,1,6,0,6,0]

private def ce1583 : Archive.SparseRat.Exponent 6 := ![4,2,6,0,6,0]

private def ce1584 : Archive.SparseRat.Exponent 6 := ![5,2,6,0,6,0]

private def ce1585 : Archive.SparseRat.Exponent 6 := ![4,3,6,0,6,0]

private def ce1586 : Archive.SparseRat.Exponent 6 := ![5,3,6,0,6,0]

private def ce1587 : Archive.SparseRat.Exponent 6 := ![3,4,6,0,6,0]

private def ce1588 : Archive.SparseRat.Exponent 6 := ![4,4,6,0,6,0]

private def ce1589 : Archive.SparseRat.Exponent 6 := ![3,5,6,0,6,0]

private def ce1590 : Archive.SparseRat.Exponent 6 := ![4,5,6,0,6,0]

private def ce1591 : Archive.SparseRat.Exponent 6 := ![3,6,6,0,6,0]

private def ce1592 : Archive.SparseRat.Exponent 6 := ![4,2,7,0,6,0]

private def ce1593 : Archive.SparseRat.Exponent 6 := ![3,3,7,0,6,0]

private def ce1594 : Archive.SparseRat.Exponent 6 := ![4,3,7,0,6,0]

private def ce1595 : Archive.SparseRat.Exponent 6 := ![4,4,7,0,6,0]

private def ce1596 : Archive.SparseRat.Exponent 6 := ![2,5,7,0,6,0]

private def ce1597 : Archive.SparseRat.Exponent 6 := ![3,5,7,0,6,0]

private def ce1598 : Archive.SparseRat.Exponent 6 := ![2,6,7,0,6,0]

private def ce1599 : Archive.SparseRat.Exponent 6 := ![3,6,7,0,6,0]

private def ce1600 : Archive.SparseRat.Exponent 6 := ![2,7,7,0,6,0]

private def ce1601 : Archive.SparseRat.Exponent 6 := ![3,3,8,0,6,0]

private def ce1602 : Archive.SparseRat.Exponent 6 := ![2,4,8,0,6,0]

private def ce1603 : Archive.SparseRat.Exponent 6 := ![3,4,8,0,6,0]

private def ce1604 : Archive.SparseRat.Exponent 6 := ![2,5,8,0,6,0]

private def ce1605 : Archive.SparseRat.Exponent 6 := ![3,5,8,0,6,0]

private def ce1606 : Archive.SparseRat.Exponent 6 := ![1,6,8,0,6,0]

private def ce1607 : Archive.SparseRat.Exponent 6 := ![2,6,8,0,6,0]

private def ce1608 : Archive.SparseRat.Exponent 6 := ![1,7,8,0,6,0]

private def ce1609 : Archive.SparseRat.Exponent 6 := ![2,4,9,0,6,0]

private def ce1610 : Archive.SparseRat.Exponent 6 := ![1,5,9,0,6,0]

private def ce1611 : Archive.SparseRat.Exponent 6 := ![2,5,9,0,6,0]

private def ce1612 : Archive.SparseRat.Exponent 6 := ![1,6,9,0,6,0]

private def ce1613 : Archive.SparseRat.Exponent 6 := ![0,7,9,0,6,0]

private def ce1614 : Archive.SparseRat.Exponent 6 := ![1,5,10,0,6,0]

private def ce1615 : Archive.SparseRat.Exponent 6 := ![0,6,10,0,6,0]

private def ce1616 : Archive.SparseRat.Exponent 6 := ![4,3,5,1,6,0]

private def ce1617 : Archive.SparseRat.Exponent 6 := ![4,4,5,1,6,0]

private def ce1618 : Archive.SparseRat.Exponent 6 := ![4,5,5,1,6,0]

private def ce1619 : Archive.SparseRat.Exponent 6 := ![4,2,6,1,6,0]

private def ce1620 : Archive.SparseRat.Exponent 6 := ![3,4,6,1,6,0]

private def ce1621 : Archive.SparseRat.Exponent 6 := ![3,5,6,1,6,0]

private def ce1622 : Archive.SparseRat.Exponent 6 := ![3,6,6,1,6,0]

private def ce1623 : Archive.SparseRat.Exponent 6 := ![3,3,7,1,6,0]

private def ce1624 : Archive.SparseRat.Exponent 6 := ![2,5,7,1,6,0]

private def ce1625 : Archive.SparseRat.Exponent 6 := ![2,6,7,1,6,0]

private def ce1626 : Archive.SparseRat.Exponent 6 := ![2,7,7,1,6,0]

private def ce1627 : Archive.SparseRat.Exponent 6 := ![2,4,8,1,6,0]

private def ce1628 : Archive.SparseRat.Exponent 6 := ![1,6,8,1,6,0]

private def ce1629 : Archive.SparseRat.Exponent 6 := ![1,7,8,1,6,0]

private def ce1630 : Archive.SparseRat.Exponent 6 := ![1,5,9,1,6,0]

private def ce1631 : Archive.SparseRat.Exponent 6 := ![0,7,9,1,6,0]

private def ce1632 : Archive.SparseRat.Exponent 6 := ![0,6,10,1,6,0]

private def ce1633 : Archive.SparseRat.Exponent 6 := ![0,7,10,1,6,0]

private def ce1634 : Archive.SparseRat.Exponent 6 := ![0,6,11,1,6,0]

private def ce1635 : Archive.SparseRat.Exponent 6 := ![5,1,6,1,7,0]

private def ce1636 : Archive.SparseRat.Exponent 6 := ![4,2,6,1,7,0]

private def ce1637 : Archive.SparseRat.Exponent 6 := ![5,2,6,1,7,0]

private def ce1638 : Archive.SparseRat.Exponent 6 := ![4,3,6,1,7,0]

private def ce1639 : Archive.SparseRat.Exponent 6 := ![5,3,6,1,7,0]

private def ce1640 : Archive.SparseRat.Exponent 6 := ![4,4,6,1,7,0]

private def ce1641 : Archive.SparseRat.Exponent 6 := ![5,0,7,1,7,0]

private def ce1642 : Archive.SparseRat.Exponent 6 := ![4,1,7,1,7,0]

private def ce1643 : Archive.SparseRat.Exponent 6 := ![5,1,7,1,7,0]

private def ce1644 : Archive.SparseRat.Exponent 6 := ![4,2,7,1,7,0]

private def ce1645 : Archive.SparseRat.Exponent 6 := ![5,2,7,1,7,0]

private def ce1646 : Archive.SparseRat.Exponent 6 := ![3,3,7,1,7,0]

private def ce1647 : Archive.SparseRat.Exponent 6 := ![4,3,7,1,7,0]

private def ce1648 : Archive.SparseRat.Exponent 6 := ![3,4,7,1,7,0]

private def ce1649 : Archive.SparseRat.Exponent 6 := ![4,4,7,1,7,0]

private def ce1650 : Archive.SparseRat.Exponent 6 := ![3,5,7,1,7,0]

private def ce1651 : Archive.SparseRat.Exponent 6 := ![4,1,8,1,7,0]

private def ce1652 : Archive.SparseRat.Exponent 6 := ![3,2,8,1,7,0]

private def ce1653 : Archive.SparseRat.Exponent 6 := ![4,2,8,1,7,0]

private def ce1654 : Archive.SparseRat.Exponent 6 := ![4,3,8,1,7,0]

private def ce1655 : Archive.SparseRat.Exponent 6 := ![2,4,8,1,7,0]

private def ce1656 : Archive.SparseRat.Exponent 6 := ![3,4,8,1,7,0]

private def ce1657 : Archive.SparseRat.Exponent 6 := ![2,5,8,1,7,0]

private def ce1658 : Archive.SparseRat.Exponent 6 := ![3,5,8,1,7,0]

private def ce1659 : Archive.SparseRat.Exponent 6 := ![2,6,8,1,7,0]

private def ce1660 : Archive.SparseRat.Exponent 6 := ![3,2,9,1,7,0]

private def ce1661 : Archive.SparseRat.Exponent 6 := ![2,3,9,1,7,0]

private def ce1662 : Archive.SparseRat.Exponent 6 := ![3,3,9,1,7,0]

private def ce1663 : Archive.SparseRat.Exponent 6 := ![2,4,9,1,7,0]

private def ce1664 : Archive.SparseRat.Exponent 6 := ![3,4,9,1,7,0]

private def ce1665 : Archive.SparseRat.Exponent 6 := ![1,5,9,1,7,0]

private def ce1666 : Archive.SparseRat.Exponent 6 := ![2,5,9,1,7,0]

private def ce1667 : Archive.SparseRat.Exponent 6 := ![1,6,9,1,7,0]

private def ce1668 : Archive.SparseRat.Exponent 6 := ![2,3,10,1,7,0]

private def ce1669 : Archive.SparseRat.Exponent 6 := ![1,4,10,1,7,0]

private def ce1670 : Archive.SparseRat.Exponent 6 := ![2,4,10,1,7,0]

private def ce1671 : Archive.SparseRat.Exponent 6 := ![1,5,10,1,7,0]

private def ce1672 : Archive.SparseRat.Exponent 6 := ![0,6,10,1,7,0]

private def ce1673 : Archive.SparseRat.Exponent 6 := ![1,4,11,1,7,0]

private def ce1674 : Archive.SparseRat.Exponent 6 := ![0,5,11,1,7,0]

private def ce1675 : Archive.SparseRat.Exponent 6 := ![5,10,1,0,2,0]

private def ce1676 : Archive.SparseRat.Exponent 6 := ![4,11,2,0,2,0]

private def ce1677 : Archive.SparseRat.Exponent 6 := ![3,12,3,0,2,0]

private def ce1678 : Archive.SparseRat.Exponent 6 := ![5,10,1,1,2,0]

private def ce1679 : Archive.SparseRat.Exponent 6 := ![4,11,2,1,2,0]

private def ce1680 : Archive.SparseRat.Exponent 6 := ![3,12,3,1,2,0]

private def ce1681 : Archive.SparseRat.Exponent 6 := ![5,7,1,0,3,0]

private def ce1682 : Archive.SparseRat.Exponent 6 := ![5,8,1,0,3,0]

private def ce1683 : Archive.SparseRat.Exponent 6 := ![5,9,1,0,3,0]

private def ce1684 : Archive.SparseRat.Exponent 6 := ![4,8,2,0,3,0]

private def ce1685 : Archive.SparseRat.Exponent 6 := ![4,9,2,0,3,0]

private def ce1686 : Archive.SparseRat.Exponent 6 := ![5,9,2,0,3,0]

private def ce1687 : Archive.SparseRat.Exponent 6 := ![4,10,2,0,3,0]

private def ce1688 : Archive.SparseRat.Exponent 6 := ![3,9,3,0,3,0]

private def ce1689 : Archive.SparseRat.Exponent 6 := ![3,10,3,0,3,0]

private def ce1690 : Archive.SparseRat.Exponent 6 := ![4,10,3,0,3,0]

private def ce1691 : Archive.SparseRat.Exponent 6 := ![3,11,3,0,3,0]

private def ce1692 : Archive.SparseRat.Exponent 6 := ![3,11,4,0,3,0]

private def ce1693 : Archive.SparseRat.Exponent 6 := ![2,11,5,0,3,0]

private def ce1694 : Archive.SparseRat.Exponent 6 := ![5,7,1,1,3,0]

private def ce1695 : Archive.SparseRat.Exponent 6 := ![5,8,1,1,3,0]

private def ce1696 : Archive.SparseRat.Exponent 6 := ![5,9,1,1,3,0]

private def ce1697 : Archive.SparseRat.Exponent 6 := ![4,8,2,1,3,0]

private def ce1698 : Archive.SparseRat.Exponent 6 := ![4,9,2,1,3,0]

private def ce1699 : Archive.SparseRat.Exponent 6 := ![5,9,2,1,3,0]

private def ce1700 : Archive.SparseRat.Exponent 6 := ![4,10,2,1,3,0]

private def ce1701 : Archive.SparseRat.Exponent 6 := ![3,9,3,1,3,0]

private def ce1702 : Archive.SparseRat.Exponent 6 := ![3,10,3,1,3,0]

private def ce1703 : Archive.SparseRat.Exponent 6 := ![4,10,3,1,3,0]

private def ce1704 : Archive.SparseRat.Exponent 6 := ![3,11,3,1,3,0]

private def ce1705 : Archive.SparseRat.Exponent 6 := ![3,11,4,1,3,0]

private def ce1706 : Archive.SparseRat.Exponent 6 := ![2,11,5,1,3,0]

private def ce1707 : Archive.SparseRat.Exponent 6 := ![5,6,2,0,4,0]

private def ce1708 : Archive.SparseRat.Exponent 6 := ![5,7,2,0,4,0]

private def ce1709 : Archive.SparseRat.Exponent 6 := ![5,8,2,0,4,0]

private def ce1710 : Archive.SparseRat.Exponent 6 := ![4,8,3,0,4,0]

private def ce1711 : Archive.SparseRat.Exponent 6 := ![5,8,3,0,4,0]

private def ce1712 : Archive.SparseRat.Exponent 6 := ![4,9,3,0,4,0]

private def ce1713 : Archive.SparseRat.Exponent 6 := ![3,9,4,0,4,0]

private def ce1714 : Archive.SparseRat.Exponent 6 := ![4,9,4,0,4,0]

private def ce1715 : Archive.SparseRat.Exponent 6 := ![3,10,4,0,4,0]

private def ce1716 : Archive.SparseRat.Exponent 6 := ![2,10,5,0,4,0]

private def ce1717 : Archive.SparseRat.Exponent 6 := ![3,10,5,0,4,0]

private def ce1718 : Archive.SparseRat.Exponent 6 := ![2,10,6,0,4,0]

private def ce1719 : Archive.SparseRat.Exponent 6 := ![1,10,7,0,4,0]

private def ce1720 : Archive.SparseRat.Exponent 6 := ![5,6,2,1,4,0]

private def ce1721 : Archive.SparseRat.Exponent 6 := ![5,7,2,1,4,0]

private def ce1722 : Archive.SparseRat.Exponent 6 := ![5,8,2,1,4,0]

private def ce1723 : Archive.SparseRat.Exponent 6 := ![4,8,3,1,4,0]

private def ce1724 : Archive.SparseRat.Exponent 6 := ![5,8,3,1,4,0]

private def ce1725 : Archive.SparseRat.Exponent 6 := ![4,9,3,1,4,0]

private def ce1726 : Archive.SparseRat.Exponent 6 := ![3,9,4,1,4,0]

private def ce1727 : Archive.SparseRat.Exponent 6 := ![4,9,4,1,4,0]

private def ce1728 : Archive.SparseRat.Exponent 6 := ![3,10,4,1,4,0]

private def ce1729 : Archive.SparseRat.Exponent 6 := ![2,10,5,1,4,0]

private def ce1730 : Archive.SparseRat.Exponent 6 := ![3,10,5,1,4,0]

private def ce1731 : Archive.SparseRat.Exponent 6 := ![2,10,6,1,4,0]

private def ce1732 : Archive.SparseRat.Exponent 6 := ![1,10,7,1,4,0]

private def ce1733 : Archive.SparseRat.Exponent 6 := ![5,5,3,0,5,0]

private def ce1734 : Archive.SparseRat.Exponent 6 := ![5,6,3,0,5,0]

private def ce1735 : Archive.SparseRat.Exponent 6 := ![5,7,3,0,5,0]

private def ce1736 : Archive.SparseRat.Exponent 6 := ![4,7,4,0,5,0]

private def ce1737 : Archive.SparseRat.Exponent 6 := ![5,7,4,0,5,0]

private def ce1738 : Archive.SparseRat.Exponent 6 := ![4,8,4,0,5,0]

private def ce1739 : Archive.SparseRat.Exponent 6 := ![3,8,5,0,5,0]

private def ce1740 : Archive.SparseRat.Exponent 6 := ![4,8,5,0,5,0]

private def ce1741 : Archive.SparseRat.Exponent 6 := ![3,9,5,0,5,0]

private def ce1742 : Archive.SparseRat.Exponent 6 := ![2,9,6,0,5,0]

private def ce1743 : Archive.SparseRat.Exponent 6 := ![3,9,6,0,5,0]

private def ce1744 : Archive.SparseRat.Exponent 6 := ![3,8,7,0,5,0]

private def ce1745 : Archive.SparseRat.Exponent 6 := ![1,9,7,0,5,0]

private def ce1746 : Archive.SparseRat.Exponent 6 := ![2,9,7,0,5,0]

private def ce1747 : Archive.SparseRat.Exponent 6 := ![2,8,8,0,5,0]

private def ce1748 : Archive.SparseRat.Exponent 6 := ![1,9,8,0,5,0]

private def ce1749 : Archive.SparseRat.Exponent 6 := ![1,8,9,0,5,0]

private def ce1750 : Archive.SparseRat.Exponent 6 := ![1,7,10,0,5,0]

private def ce1751 : Archive.SparseRat.Exponent 6 := ![5,5,3,1,5,0]

private def ce1752 : Archive.SparseRat.Exponent 6 := ![5,6,3,1,5,0]

private def ce1753 : Archive.SparseRat.Exponent 6 := ![5,7,3,1,5,0]

private def ce1754 : Archive.SparseRat.Exponent 6 := ![4,7,4,1,5,0]

private def ce1755 : Archive.SparseRat.Exponent 6 := ![5,7,4,1,5,0]

private def ce1756 : Archive.SparseRat.Exponent 6 := ![4,8,4,1,5,0]

private def ce1757 : Archive.SparseRat.Exponent 6 := ![3,8,5,1,5,0]

private def ce1758 : Archive.SparseRat.Exponent 6 := ![4,8,5,1,5,0]

private def ce1759 : Archive.SparseRat.Exponent 6 := ![3,9,5,1,5,0]

private def ce1760 : Archive.SparseRat.Exponent 6 := ![2,9,6,1,5,0]

private def ce1761 : Archive.SparseRat.Exponent 6 := ![3,9,6,1,5,0]

private def ce1762 : Archive.SparseRat.Exponent 6 := ![1,9,7,1,5,0]

private def ce1763 : Archive.SparseRat.Exponent 6 := ![2,9,7,1,5,0]

private def ce1764 : Archive.SparseRat.Exponent 6 := ![1,9,8,1,5,0]

private def ce1765 : Archive.SparseRat.Exponent 6 := ![5,4,4,0,6,0]

private def ce1766 : Archive.SparseRat.Exponent 6 := ![5,5,4,0,6,0]

private def ce1767 : Archive.SparseRat.Exponent 6 := ![5,6,4,0,6,0]

private def ce1768 : Archive.SparseRat.Exponent 6 := ![5,5,5,0,6,0]

private def ce1769 : Archive.SparseRat.Exponent 6 := ![4,6,5,0,6,0]

private def ce1770 : Archive.SparseRat.Exponent 6 := ![4,7,5,0,6,0]

private def ce1771 : Archive.SparseRat.Exponent 6 := ![5,4,6,0,6,0]

private def ce1772 : Archive.SparseRat.Exponent 6 := ![4,6,6,0,6,0]

private def ce1773 : Archive.SparseRat.Exponent 6 := ![3,7,6,0,6,0]

private def ce1774 : Archive.SparseRat.Exponent 6 := ![3,8,6,0,6,0]

private def ce1775 : Archive.SparseRat.Exponent 6 := ![4,5,7,0,6,0]

private def ce1776 : Archive.SparseRat.Exponent 6 := ![3,7,7,0,6,0]

private def ce1777 : Archive.SparseRat.Exponent 6 := ![2,8,7,0,6,0]

private def ce1778 : Archive.SparseRat.Exponent 6 := ![3,6,8,0,6,0]

private def ce1779 : Archive.SparseRat.Exponent 6 := ![2,7,8,0,6,0]

private def ce1780 : Archive.SparseRat.Exponent 6 := ![1,8,8,0,6,0]

private def ce1781 : Archive.SparseRat.Exponent 6 := ![2,6,9,0,6,0]

private def ce1782 : Archive.SparseRat.Exponent 6 := ![1,7,9,0,6,0]

private def ce1783 : Archive.SparseRat.Exponent 6 := ![1,6,10,0,6,0]

private def ce1784 : Archive.SparseRat.Exponent 6 := ![5,4,4,1,6,0]

private def ce1785 : Archive.SparseRat.Exponent 6 := ![5,5,4,1,6,0]

private def ce1786 : Archive.SparseRat.Exponent 6 := ![5,6,4,1,6,0]

private def ce1787 : Archive.SparseRat.Exponent 6 := ![4,6,5,1,6,0]

private def ce1788 : Archive.SparseRat.Exponent 6 := ![5,6,5,1,6,0]

private def ce1789 : Archive.SparseRat.Exponent 6 := ![4,7,5,1,6,0]

private def ce1790 : Archive.SparseRat.Exponent 6 := ![3,7,6,1,6,0]

private def ce1791 : Archive.SparseRat.Exponent 6 := ![4,7,6,1,6,0]

private def ce1792 : Archive.SparseRat.Exponent 6 := ![3,8,6,1,6,0]

private def ce1793 : Archive.SparseRat.Exponent 6 := ![2,8,7,1,6,0]

private def ce1794 : Archive.SparseRat.Exponent 6 := ![3,8,7,1,6,0]

private def ce1795 : Archive.SparseRat.Exponent 6 := ![3,7,8,1,6,0]

private def ce1796 : Archive.SparseRat.Exponent 6 := ![1,8,8,1,6,0]

private def ce1797 : Archive.SparseRat.Exponent 6 := ![2,8,8,1,6,0]

private def ce1798 : Archive.SparseRat.Exponent 6 := ![2,7,9,1,6,0]

private def ce1799 : Archive.SparseRat.Exponent 6 := ![1,8,9,1,6,0]

private def ce1800 : Archive.SparseRat.Exponent 6 := ![1,7,10,1,6,0]

private def ce1801 : Archive.SparseRat.Exponent 6 := ![1,6,11,1,6,0]

private def ce1802 : Archive.SparseRat.Exponent 6 := ![5,3,5,1,7,0]

private def ce1803 : Archive.SparseRat.Exponent 6 := ![5,4,5,1,7,0]

private def ce1804 : Archive.SparseRat.Exponent 6 := ![5,5,5,1,7,0]

private def ce1805 : Archive.SparseRat.Exponent 6 := ![5,4,6,1,7,0]

private def ce1806 : Archive.SparseRat.Exponent 6 := ![4,5,6,1,7,0]

private def ce1807 : Archive.SparseRat.Exponent 6 := ![4,6,6,1,7,0]

private def ce1808 : Archive.SparseRat.Exponent 6 := ![5,3,7,1,7,0]

private def ce1809 : Archive.SparseRat.Exponent 6 := ![4,5,7,1,7,0]

private def ce1810 : Archive.SparseRat.Exponent 6 := ![3,6,7,1,7,0]

private def ce1811 : Archive.SparseRat.Exponent 6 := ![3,7,7,1,7,0]

private def ce1812 : Archive.SparseRat.Exponent 6 := ![4,4,8,1,7,0]

private def ce1813 : Archive.SparseRat.Exponent 6 := ![3,6,8,1,7,0]

private def ce1814 : Archive.SparseRat.Exponent 6 := ![2,7,8,1,7,0]

private def ce1815 : Archive.SparseRat.Exponent 6 := ![3,5,9,1,7,0]

private def ce1816 : Archive.SparseRat.Exponent 6 := ![2,6,9,1,7,0]

private def ce1817 : Archive.SparseRat.Exponent 6 := ![1,7,9,1,7,0]

private def ce1818 : Archive.SparseRat.Exponent 6 := ![2,5,10,1,7,0]

private def ce1819 : Archive.SparseRat.Exponent 6 := ![1,6,10,1,7,0]

private def ce1820 : Archive.SparseRat.Exponent 6 := ![1,5,11,1,7,0]

private def ce1821 : Archive.SparseRat.Exponent 6 := ![3,4,7,0,6,0]

private def ce1822 : Archive.SparseRat.Exponent 6 := ![3,3,8,1,7,0]

private def ce1823 : Archive.SparseRat.Exponent 6 := ![9,6,0,2,0,0]

private def ce1824 : Archive.SparseRat.Exponent 6 := ![9,7,0,2,0,0]

private def ce1825 : Archive.SparseRat.Exponent 6 := ![9,8,0,2,0,0]

private def ce1826 : Archive.SparseRat.Exponent 6 := ![9,9,0,2,0,0]

private def ce1827 : Archive.SparseRat.Exponent 6 := ![9,10,0,2,0,0]

private def ce1828 : Archive.SparseRat.Exponent 6 := ![9,11,0,2,0,0]

private def ce1829 : Archive.SparseRat.Exponent 6 := ![8,7,1,2,0,0]

private def ce1830 : Archive.SparseRat.Exponent 6 := ![8,8,1,2,0,0]

private def ce1831 : Archive.SparseRat.Exponent 6 := ![8,9,1,2,0,0]

private def ce1832 : Archive.SparseRat.Exponent 6 := ![8,10,1,2,0,0]

private def ce1833 : Archive.SparseRat.Exponent 6 := ![8,11,1,2,0,0]

private def ce1834 : Archive.SparseRat.Exponent 6 := ![8,12,1,2,0,0]

private def ce1835 : Archive.SparseRat.Exponent 6 := ![7,8,2,2,0,0]

private def ce1836 : Archive.SparseRat.Exponent 6 := ![7,9,2,2,0,0]

private def ce1837 : Archive.SparseRat.Exponent 6 := ![7,10,2,2,0,0]

private def ce1838 : Archive.SparseRat.Exponent 6 := ![7,11,2,2,0,0]

private def ce1839 : Archive.SparseRat.Exponent 6 := ![7,12,2,2,0,0]

private def ce1840 : Archive.SparseRat.Exponent 6 := ![7,13,2,2,0,0]

private def ce1841 : Archive.SparseRat.Exponent 6 := ![6,9,3,2,0,0]

private def ce1842 : Archive.SparseRat.Exponent 6 := ![6,10,3,2,0,0]

private def ce1843 : Archive.SparseRat.Exponent 6 := ![6,11,3,2,0,0]

private def ce1844 : Archive.SparseRat.Exponent 6 := ![6,12,3,2,0,0]

private def ce1845 : Archive.SparseRat.Exponent 6 := ![6,13,3,2,0,0]

private def ce1846 : Archive.SparseRat.Exponent 6 := ![6,14,3,2,0,0]

private def ce1847 : Archive.SparseRat.Exponent 6 := ![5,10,4,2,0,0]

private def ce1848 : Archive.SparseRat.Exponent 6 := ![5,11,4,2,0,0]

private def ce1849 : Archive.SparseRat.Exponent 6 := ![5,12,4,2,0,0]

private def ce1850 : Archive.SparseRat.Exponent 6 := ![5,13,4,2,0,0]

private def ce1851 : Archive.SparseRat.Exponent 6 := ![5,14,4,2,0,0]

private def ce1852 : Archive.SparseRat.Exponent 6 := ![5,15,4,2,0,0]

private def ce1853 : Archive.SparseRat.Exponent 6 := ![9,5,1,2,1,0]

private def ce1854 : Archive.SparseRat.Exponent 6 := ![9,6,1,2,1,0]

private def ce1855 : Archive.SparseRat.Exponent 6 := ![9,7,1,2,1,0]

private def ce1856 : Archive.SparseRat.Exponent 6 := ![9,8,1,2,1,0]

private def ce1857 : Archive.SparseRat.Exponent 6 := ![9,9,1,2,1,0]

private def ce1858 : Archive.SparseRat.Exponent 6 := ![9,10,1,2,1,0]

private def ce1859 : Archive.SparseRat.Exponent 6 := ![8,6,2,2,1,0]

private def ce1860 : Archive.SparseRat.Exponent 6 := ![8,7,2,2,1,0]

private def ce1861 : Archive.SparseRat.Exponent 6 := ![8,8,2,2,1,0]

private def ce1862 : Archive.SparseRat.Exponent 6 := ![8,9,2,2,1,0]

private def ce1863 : Archive.SparseRat.Exponent 6 := ![8,10,2,2,1,0]

private def ce1864 : Archive.SparseRat.Exponent 6 := ![8,11,2,2,1,0]

private def ce1865 : Archive.SparseRat.Exponent 6 := ![7,7,3,2,1,0]

private def ce1866 : Archive.SparseRat.Exponent 6 := ![7,8,3,2,1,0]

private def ce1867 : Archive.SparseRat.Exponent 6 := ![7,9,3,2,1,0]

private def ce1868 : Archive.SparseRat.Exponent 6 := ![7,10,3,2,1,0]

private def ce1869 : Archive.SparseRat.Exponent 6 := ![7,11,3,2,1,0]

private def ce1870 : Archive.SparseRat.Exponent 6 := ![7,12,3,2,1,0]

private def ce1871 : Archive.SparseRat.Exponent 6 := ![6,8,4,2,1,0]

private def ce1872 : Archive.SparseRat.Exponent 6 := ![6,9,4,2,1,0]

private def ce1873 : Archive.SparseRat.Exponent 6 := ![6,10,4,2,1,0]

private def ce1874 : Archive.SparseRat.Exponent 6 := ![6,11,4,2,1,0]

private def ce1875 : Archive.SparseRat.Exponent 6 := ![6,12,4,2,1,0]

private def ce1876 : Archive.SparseRat.Exponent 6 := ![6,13,4,2,1,0]

private def ce1877 : Archive.SparseRat.Exponent 6 := ![5,9,5,2,1,0]

private def ce1878 : Archive.SparseRat.Exponent 6 := ![5,10,5,2,1,0]

private def ce1879 : Archive.SparseRat.Exponent 6 := ![5,11,5,2,1,0]

private def ce1880 : Archive.SparseRat.Exponent 6 := ![5,12,5,2,1,0]

private def ce1881 : Archive.SparseRat.Exponent 6 := ![5,13,5,2,1,0]

private def ce1882 : Archive.SparseRat.Exponent 6 := ![5,14,5,2,1,0]

private def ce1883 : Archive.SparseRat.Exponent 6 := ![4,10,6,2,1,0]

private def ce1884 : Archive.SparseRat.Exponent 6 := ![4,11,6,2,1,0]

private def ce1885 : Archive.SparseRat.Exponent 6 := ![4,12,6,2,1,0]

private def ce1886 : Archive.SparseRat.Exponent 6 := ![4,13,6,2,1,0]

private def ce1887 : Archive.SparseRat.Exponent 6 := ![4,14,6,2,1,0]

private def ce1888 : Archive.SparseRat.Exponent 6 := ![9,4,2,2,2,0]

private def ce1889 : Archive.SparseRat.Exponent 6 := ![9,5,2,2,2,0]

private def ce1890 : Archive.SparseRat.Exponent 6 := ![9,6,2,2,2,0]

private def ce1891 : Archive.SparseRat.Exponent 6 := ![9,7,2,2,2,0]

private def ce1892 : Archive.SparseRat.Exponent 6 := ![9,8,2,2,2,0]

private def ce1893 : Archive.SparseRat.Exponent 6 := ![9,9,2,2,2,0]

private def ce1894 : Archive.SparseRat.Exponent 6 := ![8,5,3,2,2,0]

private def ce1895 : Archive.SparseRat.Exponent 6 := ![8,6,3,2,2,0]

private def ce1896 : Archive.SparseRat.Exponent 6 := ![8,7,3,2,2,0]

private def ce1897 : Archive.SparseRat.Exponent 6 := ![8,8,3,2,2,0]

private def ce1898 : Archive.SparseRat.Exponent 6 := ![8,9,3,2,2,0]

private def ce1899 : Archive.SparseRat.Exponent 6 := ![8,10,3,2,2,0]

private def ce1900 : Archive.SparseRat.Exponent 6 := ![7,6,4,2,2,0]

private def ce1901 : Archive.SparseRat.Exponent 6 := ![7,7,4,2,2,0]

private def ce1902 : Archive.SparseRat.Exponent 6 := ![7,8,4,2,2,0]

private def ce1903 : Archive.SparseRat.Exponent 6 := ![7,9,4,2,2,0]

private def ce1904 : Archive.SparseRat.Exponent 6 := ![7,10,4,2,2,0]

private def ce1905 : Archive.SparseRat.Exponent 6 := ![7,11,4,2,2,0]

private def ce1906 : Archive.SparseRat.Exponent 6 := ![6,7,5,2,2,0]

private def ce1907 : Archive.SparseRat.Exponent 6 := ![6,8,5,2,2,0]

private def ce1908 : Archive.SparseRat.Exponent 6 := ![6,9,5,2,2,0]

private def ce1909 : Archive.SparseRat.Exponent 6 := ![6,10,5,2,2,0]

private def ce1910 : Archive.SparseRat.Exponent 6 := ![6,11,5,2,2,0]

private def ce1911 : Archive.SparseRat.Exponent 6 := ![6,12,5,2,2,0]

private def ce1912 : Archive.SparseRat.Exponent 6 := ![5,8,6,2,2,0]

private def ce1913 : Archive.SparseRat.Exponent 6 := ![5,9,6,2,2,0]

private def ce1914 : Archive.SparseRat.Exponent 6 := ![5,10,6,2,2,0]

private def ce1915 : Archive.SparseRat.Exponent 6 := ![5,11,6,2,2,0]

private def ce1916 : Archive.SparseRat.Exponent 6 := ![5,12,6,2,2,0]

private def ce1917 : Archive.SparseRat.Exponent 6 := ![5,13,6,2,2,0]

private def ce1918 : Archive.SparseRat.Exponent 6 := ![4,9,7,2,2,0]

private def ce1919 : Archive.SparseRat.Exponent 6 := ![4,10,7,2,2,0]

private def ce1920 : Archive.SparseRat.Exponent 6 := ![4,11,7,2,2,0]

private def ce1921 : Archive.SparseRat.Exponent 6 := ![4,12,7,2,2,0]

private def ce1922 : Archive.SparseRat.Exponent 6 := ![4,13,7,2,2,0]

private def ce1923 : Archive.SparseRat.Exponent 6 := ![3,10,8,2,2,0]

private def ce1924 : Archive.SparseRat.Exponent 6 := ![3,11,8,2,2,0]

private def ce1925 : Archive.SparseRat.Exponent 6 := ![3,12,8,2,2,0]

private def ce1926 : Archive.SparseRat.Exponent 6 := ![3,13,8,2,2,0]

private def ce1927 : Archive.SparseRat.Exponent 6 := ![9,3,3,2,3,0]

private def ce1928 : Archive.SparseRat.Exponent 6 := ![9,4,3,2,3,0]

private def ce1929 : Archive.SparseRat.Exponent 6 := ![9,5,3,2,3,0]

private def ce1930 : Archive.SparseRat.Exponent 6 := ![9,6,3,2,3,0]

private def ce1931 : Archive.SparseRat.Exponent 6 := ![9,7,3,2,3,0]

private def ce1932 : Archive.SparseRat.Exponent 6 := ![9,8,3,2,3,0]

private def ce1933 : Archive.SparseRat.Exponent 6 := ![8,4,4,2,3,0]

private def ce1934 : Archive.SparseRat.Exponent 6 := ![8,5,4,2,3,0]

private def ce1935 : Archive.SparseRat.Exponent 6 := ![8,6,4,2,3,0]

private def ce1936 : Archive.SparseRat.Exponent 6 := ![8,7,4,2,3,0]

private def ce1937 : Archive.SparseRat.Exponent 6 := ![8,8,4,2,3,0]

private def ce1938 : Archive.SparseRat.Exponent 6 := ![8,9,4,2,3,0]

private def ce1939 : Archive.SparseRat.Exponent 6 := ![7,5,5,2,3,0]

private def ce1940 : Archive.SparseRat.Exponent 6 := ![7,6,5,2,3,0]

private def ce1941 : Archive.SparseRat.Exponent 6 := ![7,7,5,2,3,0]

private def ce1942 : Archive.SparseRat.Exponent 6 := ![7,8,5,2,3,0]

private def ce1943 : Archive.SparseRat.Exponent 6 := ![7,9,5,2,3,0]

private def ce1944 : Archive.SparseRat.Exponent 6 := ![7,10,5,2,3,0]

private def ce1945 : Archive.SparseRat.Exponent 6 := ![6,6,6,2,3,0]

private def ce1946 : Archive.SparseRat.Exponent 6 := ![6,7,6,2,3,0]

private def ce1947 : Archive.SparseRat.Exponent 6 := ![6,8,6,2,3,0]

private def ce1948 : Archive.SparseRat.Exponent 6 := ![6,9,6,2,3,0]

private def ce1949 : Archive.SparseRat.Exponent 6 := ![6,10,6,2,3,0]

private def ce1950 : Archive.SparseRat.Exponent 6 := ![6,11,6,2,3,0]

private def ce1951 : Archive.SparseRat.Exponent 6 := ![5,7,7,2,3,0]

private def ce1952 : Archive.SparseRat.Exponent 6 := ![5,8,7,2,3,0]

private def ce1953 : Archive.SparseRat.Exponent 6 := ![5,9,7,2,3,0]

private def ce1954 : Archive.SparseRat.Exponent 6 := ![5,10,7,2,3,0]

private def ce1955 : Archive.SparseRat.Exponent 6 := ![5,11,7,2,3,0]

private def ce1956 : Archive.SparseRat.Exponent 6 := ![5,12,7,2,3,0]

private def ce1957 : Archive.SparseRat.Exponent 6 := ![4,8,8,2,3,0]

private def ce1958 : Archive.SparseRat.Exponent 6 := ![4,9,8,2,3,0]

private def ce1959 : Archive.SparseRat.Exponent 6 := ![4,10,8,2,3,0]

private def ce1960 : Archive.SparseRat.Exponent 6 := ![4,11,8,2,3,0]

private def ce1961 : Archive.SparseRat.Exponent 6 := ![4,12,8,2,3,0]

private def ce1962 : Archive.SparseRat.Exponent 6 := ![3,9,9,2,3,0]

private def ce1963 : Archive.SparseRat.Exponent 6 := ![3,10,9,2,3,0]

private def ce1964 : Archive.SparseRat.Exponent 6 := ![3,11,9,2,3,0]

private def ce1965 : Archive.SparseRat.Exponent 6 := ![3,12,9,2,3,0]

private def ce1966 : Archive.SparseRat.Exponent 6 := ![2,10,10,2,3,0]

private def ce1967 : Archive.SparseRat.Exponent 6 := ![2,11,10,2,3,0]

private def ce1968 : Archive.SparseRat.Exponent 6 := ![2,12,10,2,3,0]

private def ce1969 : Archive.SparseRat.Exponent 6 := ![9,2,4,2,4,0]

private def ce1970 : Archive.SparseRat.Exponent 6 := ![9,3,4,2,4,0]

private def ce1971 : Archive.SparseRat.Exponent 6 := ![9,4,4,2,4,0]

private def ce1972 : Archive.SparseRat.Exponent 6 := ![9,5,4,2,4,0]

private def ce1973 : Archive.SparseRat.Exponent 6 := ![9,6,4,2,4,0]

private def ce1974 : Archive.SparseRat.Exponent 6 := ![9,7,4,2,4,0]

private def ce1975 : Archive.SparseRat.Exponent 6 := ![8,3,5,2,4,0]

private def ce1976 : Archive.SparseRat.Exponent 6 := ![8,4,5,2,4,0]

private def ce1977 : Archive.SparseRat.Exponent 6 := ![8,5,5,2,4,0]

private def ce1978 : Archive.SparseRat.Exponent 6 := ![8,6,5,2,4,0]

private def ce1979 : Archive.SparseRat.Exponent 6 := ![8,7,5,2,4,0]

private def ce1980 : Archive.SparseRat.Exponent 6 := ![8,8,5,2,4,0]

private def ce1981 : Archive.SparseRat.Exponent 6 := ![7,4,6,2,4,0]

private def ce1982 : Archive.SparseRat.Exponent 6 := ![7,5,6,2,4,0]

private def ce1983 : Archive.SparseRat.Exponent 6 := ![7,6,6,2,4,0]

private def ce1984 : Archive.SparseRat.Exponent 6 := ![7,7,6,2,4,0]

private def ce1985 : Archive.SparseRat.Exponent 6 := ![7,8,6,2,4,0]

private def ce1986 : Archive.SparseRat.Exponent 6 := ![7,9,6,2,4,0]

private def ce1987 : Archive.SparseRat.Exponent 6 := ![6,5,7,2,4,0]

private def ce1988 : Archive.SparseRat.Exponent 6 := ![6,6,7,2,4,0]

private def ce1989 : Archive.SparseRat.Exponent 6 := ![6,7,7,2,4,0]

private def ce1990 : Archive.SparseRat.Exponent 6 := ![6,8,7,2,4,0]

private def ce1991 : Archive.SparseRat.Exponent 6 := ![6,9,7,2,4,0]

private def ce1992 : Archive.SparseRat.Exponent 6 := ![6,10,7,2,4,0]

private def ce1993 : Archive.SparseRat.Exponent 6 := ![5,6,8,2,4,0]

private def ce1994 : Archive.SparseRat.Exponent 6 := ![5,7,8,2,4,0]

private def ce1995 : Archive.SparseRat.Exponent 6 := ![5,8,8,2,4,0]

private def ce1996 : Archive.SparseRat.Exponent 6 := ![5,9,8,2,4,0]

private def ce1997 : Archive.SparseRat.Exponent 6 := ![5,10,8,2,4,0]

private def ce1998 : Archive.SparseRat.Exponent 6 := ![5,11,8,2,4,0]

private def ce1999 : Archive.SparseRat.Exponent 6 := ![4,7,9,2,4,0]

private def ce2000 : Archive.SparseRat.Exponent 6 := ![4,8,9,2,4,0]

private def ce2001 : Archive.SparseRat.Exponent 6 := ![4,9,9,2,4,0]

private def ce2002 : Archive.SparseRat.Exponent 6 := ![4,10,9,2,4,0]

private def ce2003 : Archive.SparseRat.Exponent 6 := ![4,11,9,2,4,0]

private def ce2004 : Archive.SparseRat.Exponent 6 := ![3,8,10,2,4,0]

private def ce2005 : Archive.SparseRat.Exponent 6 := ![3,9,10,2,4,0]

private def ce2006 : Archive.SparseRat.Exponent 6 := ![3,10,10,2,4,0]

private def ce2007 : Archive.SparseRat.Exponent 6 := ![3,11,10,2,4,0]

private def ce2008 : Archive.SparseRat.Exponent 6 := ![2,9,11,2,4,0]

private def ce2009 : Archive.SparseRat.Exponent 6 := ![2,10,11,2,4,0]

private def ce2010 : Archive.SparseRat.Exponent 6 := ![2,11,11,2,4,0]

private def ce2011 : Archive.SparseRat.Exponent 6 := ![1,10,12,2,4,0]

private def ce2012 : Archive.SparseRat.Exponent 6 := ![1,11,12,2,4,0]

private def ce2013 : Archive.SparseRat.Exponent 6 := ![9,1,5,2,5,0]

private def ce2014 : Archive.SparseRat.Exponent 6 := ![9,2,5,2,5,0]

private def ce2015 : Archive.SparseRat.Exponent 6 := ![9,3,5,2,5,0]

private def ce2016 : Archive.SparseRat.Exponent 6 := ![9,4,5,2,5,0]

private def ce2017 : Archive.SparseRat.Exponent 6 := ![9,5,5,2,5,0]

private def ce2018 : Archive.SparseRat.Exponent 6 := ![9,6,5,2,5,0]

private def ce2019 : Archive.SparseRat.Exponent 6 := ![8,2,6,2,5,0]

private def ce2020 : Archive.SparseRat.Exponent 6 := ![8,3,6,2,5,0]

private def ce2021 : Archive.SparseRat.Exponent 6 := ![8,4,6,2,5,0]

private def ce2022 : Archive.SparseRat.Exponent 6 := ![8,5,6,2,5,0]

private def ce2023 : Archive.SparseRat.Exponent 6 := ![8,6,6,2,5,0]

private def ce2024 : Archive.SparseRat.Exponent 6 := ![8,7,6,2,5,0]

private def ce2025 : Archive.SparseRat.Exponent 6 := ![7,3,7,2,5,0]

private def ce2026 : Archive.SparseRat.Exponent 6 := ![7,4,7,2,5,0]

private def ce2027 : Archive.SparseRat.Exponent 6 := ![7,5,7,2,5,0]

private def ce2028 : Archive.SparseRat.Exponent 6 := ![7,6,7,2,5,0]

private def ce2029 : Archive.SparseRat.Exponent 6 := ![7,7,7,2,5,0]

private def ce2030 : Archive.SparseRat.Exponent 6 := ![7,8,7,2,5,0]

private def ce2031 : Archive.SparseRat.Exponent 6 := ![6,4,8,2,5,0]

private def ce2032 : Archive.SparseRat.Exponent 6 := ![6,5,8,2,5,0]

private def ce2033 : Archive.SparseRat.Exponent 6 := ![6,6,8,2,5,0]

private def ce2034 : Archive.SparseRat.Exponent 6 := ![6,7,8,2,5,0]

private def ce2035 : Archive.SparseRat.Exponent 6 := ![6,8,8,2,5,0]

private def ce2036 : Archive.SparseRat.Exponent 6 := ![6,9,8,2,5,0]

private def ce2037 : Archive.SparseRat.Exponent 6 := ![5,5,9,2,5,0]

private def ce2038 : Archive.SparseRat.Exponent 6 := ![5,6,9,2,5,0]

private def ce2039 : Archive.SparseRat.Exponent 6 := ![5,7,9,2,5,0]

private def ce2040 : Archive.SparseRat.Exponent 6 := ![5,8,9,2,5,0]

private def ce2041 : Archive.SparseRat.Exponent 6 := ![5,9,9,2,5,0]

private def ce2042 : Archive.SparseRat.Exponent 6 := ![5,10,9,2,5,0]

private def ce2043 : Archive.SparseRat.Exponent 6 := ![4,6,10,2,5,0]

private def ce2044 : Archive.SparseRat.Exponent 6 := ![4,7,10,2,5,0]

private def ce2045 : Archive.SparseRat.Exponent 6 := ![4,8,10,2,5,0]

private def ce2046 : Archive.SparseRat.Exponent 6 := ![4,9,10,2,5,0]

private def ce2047 : Archive.SparseRat.Exponent 6 := ![4,10,10,2,5,0]

private def ce2048 : Archive.SparseRat.Exponent 6 := ![3,7,11,2,5,0]

private def ce2049 : Archive.SparseRat.Exponent 6 := ![3,8,11,2,5,0]

private def ce2050 : Archive.SparseRat.Exponent 6 := ![3,9,11,2,5,0]

private def ce2051 : Archive.SparseRat.Exponent 6 := ![3,10,11,2,5,0]

private def ce2052 : Archive.SparseRat.Exponent 6 := ![2,8,12,2,5,0]

private def ce2053 : Archive.SparseRat.Exponent 6 := ![2,9,12,2,5,0]

private def ce2054 : Archive.SparseRat.Exponent 6 := ![2,10,12,2,5,0]

private def ce2055 : Archive.SparseRat.Exponent 6 := ![1,9,13,2,5,0]

private def ce2056 : Archive.SparseRat.Exponent 6 := ![1,10,13,2,5,0]

private def ce2057 : Archive.SparseRat.Exponent 6 := ![8,5,1,2,1,0]

private def ce2058 : Archive.SparseRat.Exponent 6 := ![8,6,1,2,1,0]

private def ce2059 : Archive.SparseRat.Exponent 6 := ![8,7,1,2,1,0]

private def ce2060 : Archive.SparseRat.Exponent 6 := ![8,8,1,2,1,0]

private def ce2061 : Archive.SparseRat.Exponent 6 := ![8,9,1,2,1,0]

private def ce2062 : Archive.SparseRat.Exponent 6 := ![8,10,1,2,1,0]

private def ce2063 : Archive.SparseRat.Exponent 6 := ![7,6,2,2,1,0]

private def ce2064 : Archive.SparseRat.Exponent 6 := ![7,7,2,2,1,0]

private def ce2065 : Archive.SparseRat.Exponent 6 := ![7,8,2,2,1,0]

private def ce2066 : Archive.SparseRat.Exponent 6 := ![7,9,2,2,1,0]

private def ce2067 : Archive.SparseRat.Exponent 6 := ![7,10,2,2,1,0]

private def ce2068 : Archive.SparseRat.Exponent 6 := ![7,11,2,2,1,0]

private def ce2069 : Archive.SparseRat.Exponent 6 := ![6,7,3,2,1,0]

private def ce2070 : Archive.SparseRat.Exponent 6 := ![6,8,3,2,1,0]

private def ce2071 : Archive.SparseRat.Exponent 6 := ![6,9,3,2,1,0]

private def ce2072 : Archive.SparseRat.Exponent 6 := ![6,10,3,2,1,0]

private def ce2073 : Archive.SparseRat.Exponent 6 := ![6,11,3,2,1,0]

private def ce2074 : Archive.SparseRat.Exponent 6 := ![6,12,3,2,1,0]

private def ce2075 : Archive.SparseRat.Exponent 6 := ![5,8,4,2,1,0]

private def ce2076 : Archive.SparseRat.Exponent 6 := ![5,9,4,2,1,0]

private def ce2077 : Archive.SparseRat.Exponent 6 := ![5,10,4,2,1,0]

private def ce2078 : Archive.SparseRat.Exponent 6 := ![5,11,4,2,1,0]

private def ce2079 : Archive.SparseRat.Exponent 6 := ![5,12,4,2,1,0]

private def ce2080 : Archive.SparseRat.Exponent 6 := ![5,13,4,2,1,0]

private def ce2081 : Archive.SparseRat.Exponent 6 := ![4,9,5,2,1,0]

private def ce2082 : Archive.SparseRat.Exponent 6 := ![4,10,5,2,1,0]

private def ce2083 : Archive.SparseRat.Exponent 6 := ![4,11,5,2,1,0]

private def ce2084 : Archive.SparseRat.Exponent 6 := ![4,12,5,2,1,0]

private def ce2085 : Archive.SparseRat.Exponent 6 := ![4,13,5,2,1,0]

private def ce2086 : Archive.SparseRat.Exponent 6 := ![4,14,5,2,1,0]

private def ce2087 : Archive.SparseRat.Exponent 6 := ![8,4,2,2,2,0]

private def ce2088 : Archive.SparseRat.Exponent 6 := ![8,5,2,2,2,0]

private def ce2089 : Archive.SparseRat.Exponent 6 := ![8,6,2,2,2,0]

private def ce2090 : Archive.SparseRat.Exponent 6 := ![8,7,2,2,2,0]

private def ce2091 : Archive.SparseRat.Exponent 6 := ![8,8,2,2,2,0]

private def ce2092 : Archive.SparseRat.Exponent 6 := ![8,9,2,2,2,0]

private def ce2093 : Archive.SparseRat.Exponent 6 := ![7,5,3,2,2,0]

private def ce2094 : Archive.SparseRat.Exponent 6 := ![7,6,3,2,2,0]

private def ce2095 : Archive.SparseRat.Exponent 6 := ![7,7,3,2,2,0]

private def ce2096 : Archive.SparseRat.Exponent 6 := ![7,8,3,2,2,0]

private def ce2097 : Archive.SparseRat.Exponent 6 := ![7,9,3,2,2,0]

private def ce2098 : Archive.SparseRat.Exponent 6 := ![7,10,3,2,2,0]

private def ce2099 : Archive.SparseRat.Exponent 6 := ![6,6,4,2,2,0]

private def ce2100 : Archive.SparseRat.Exponent 6 := ![6,7,4,2,2,0]

private def ce2101 : Archive.SparseRat.Exponent 6 := ![6,8,4,2,2,0]

private def ce2102 : Archive.SparseRat.Exponent 6 := ![6,9,4,2,2,0]

private def ce2103 : Archive.SparseRat.Exponent 6 := ![6,10,4,2,2,0]

private def ce2104 : Archive.SparseRat.Exponent 6 := ![6,11,4,2,2,0]

private def ce2105 : Archive.SparseRat.Exponent 6 := ![5,7,5,2,2,0]

private def ce2106 : Archive.SparseRat.Exponent 6 := ![5,8,5,2,2,0]

private def ce2107 : Archive.SparseRat.Exponent 6 := ![5,9,5,2,2,0]

private def ce2108 : Archive.SparseRat.Exponent 6 := ![5,10,5,2,2,0]

private def ce2109 : Archive.SparseRat.Exponent 6 := ![5,11,5,2,2,0]

private def ce2110 : Archive.SparseRat.Exponent 6 := ![5,12,5,2,2,0]

private def ce2111 : Archive.SparseRat.Exponent 6 := ![4,8,6,2,2,0]

private def ce2112 : Archive.SparseRat.Exponent 6 := ![4,9,6,2,2,0]

private def ce2113 : Archive.SparseRat.Exponent 6 := ![4,10,6,2,2,0]

private def ce2114 : Archive.SparseRat.Exponent 6 := ![4,11,6,2,2,0]

private def ce2115 : Archive.SparseRat.Exponent 6 := ![4,12,6,2,2,0]

private def ce2116 : Archive.SparseRat.Exponent 6 := ![4,13,6,2,2,0]

private def ce2117 : Archive.SparseRat.Exponent 6 := ![3,9,7,2,2,0]

private def ce2118 : Archive.SparseRat.Exponent 6 := ![3,10,7,2,2,0]

private def ce2119 : Archive.SparseRat.Exponent 6 := ![3,11,7,2,2,0]

private def ce2120 : Archive.SparseRat.Exponent 6 := ![3,12,7,2,2,0]

private def ce2121 : Archive.SparseRat.Exponent 6 := ![3,13,7,2,2,0]

private def ce2122 : Archive.SparseRat.Exponent 6 := ![8,3,3,2,3,0]

private def ce2123 : Archive.SparseRat.Exponent 6 := ![8,4,3,2,3,0]

private def ce2124 : Archive.SparseRat.Exponent 6 := ![8,5,3,2,3,0]

private def ce2125 : Archive.SparseRat.Exponent 6 := ![8,6,3,2,3,0]

private def ce2126 : Archive.SparseRat.Exponent 6 := ![8,7,3,2,3,0]

private def ce2127 : Archive.SparseRat.Exponent 6 := ![8,8,3,2,3,0]

private def ce2128 : Archive.SparseRat.Exponent 6 := ![7,4,4,2,3,0]

private def ce2129 : Archive.SparseRat.Exponent 6 := ![7,5,4,2,3,0]

private def ce2130 : Archive.SparseRat.Exponent 6 := ![7,6,4,2,3,0]

private def ce2131 : Archive.SparseRat.Exponent 6 := ![7,7,4,2,3,0]

private def ce2132 : Archive.SparseRat.Exponent 6 := ![7,8,4,2,3,0]

private def ce2133 : Archive.SparseRat.Exponent 6 := ![7,9,4,2,3,0]

private def ce2134 : Archive.SparseRat.Exponent 6 := ![6,5,5,2,3,0]

private def ce2135 : Archive.SparseRat.Exponent 6 := ![6,6,5,2,3,0]

private def ce2136 : Archive.SparseRat.Exponent 6 := ![6,7,5,2,3,0]

private def ce2137 : Archive.SparseRat.Exponent 6 := ![6,8,5,2,3,0]

private def ce2138 : Archive.SparseRat.Exponent 6 := ![6,9,5,2,3,0]

private def ce2139 : Archive.SparseRat.Exponent 6 := ![6,10,5,2,3,0]

private def ce2140 : Archive.SparseRat.Exponent 6 := ![5,6,6,2,3,0]

private def ce2141 : Archive.SparseRat.Exponent 6 := ![5,7,6,2,3,0]

private def ce2142 : Archive.SparseRat.Exponent 6 := ![5,8,6,2,3,0]

private def ce2143 : Archive.SparseRat.Exponent 6 := ![5,9,6,2,3,0]

private def ce2144 : Archive.SparseRat.Exponent 6 := ![5,10,6,2,3,0]

private def ce2145 : Archive.SparseRat.Exponent 6 := ![5,11,6,2,3,0]

private def ce2146 : Archive.SparseRat.Exponent 6 := ![4,7,7,2,3,0]

private def ce2147 : Archive.SparseRat.Exponent 6 := ![4,8,7,2,3,0]

private def ce2148 : Archive.SparseRat.Exponent 6 := ![4,9,7,2,3,0]

private def ce2149 : Archive.SparseRat.Exponent 6 := ![4,10,7,2,3,0]

private def ce2150 : Archive.SparseRat.Exponent 6 := ![4,11,7,2,3,0]

private def ce2151 : Archive.SparseRat.Exponent 6 := ![4,12,7,2,3,0]

private def ce2152 : Archive.SparseRat.Exponent 6 := ![3,8,8,2,3,0]

private def ce2153 : Archive.SparseRat.Exponent 6 := ![3,9,8,2,3,0]

private def ce2154 : Archive.SparseRat.Exponent 6 := ![3,10,8,2,3,0]

private def ce2155 : Archive.SparseRat.Exponent 6 := ![3,11,8,2,3,0]

private def ce2156 : Archive.SparseRat.Exponent 6 := ![3,12,8,2,3,0]

private def ce2157 : Archive.SparseRat.Exponent 6 := ![2,9,9,2,3,0]

private def ce2158 : Archive.SparseRat.Exponent 6 := ![2,10,9,2,3,0]

private def ce2159 : Archive.SparseRat.Exponent 6 := ![2,11,9,2,3,0]

private def ce2160 : Archive.SparseRat.Exponent 6 := ![2,12,9,2,3,0]

private def ce2161 : Archive.SparseRat.Exponent 6 := ![8,2,4,2,4,0]

private def ce2162 : Archive.SparseRat.Exponent 6 := ![8,3,4,2,4,0]

private def ce2163 : Archive.SparseRat.Exponent 6 := ![8,4,4,2,4,0]

private def ce2164 : Archive.SparseRat.Exponent 6 := ![8,5,4,2,4,0]

private def ce2165 : Archive.SparseRat.Exponent 6 := ![8,6,4,2,4,0]

private def ce2166 : Archive.SparseRat.Exponent 6 := ![8,7,4,2,4,0]

private def ce2167 : Archive.SparseRat.Exponent 6 := ![7,3,5,2,4,0]

private def ce2168 : Archive.SparseRat.Exponent 6 := ![7,4,5,2,4,0]

private def ce2169 : Archive.SparseRat.Exponent 6 := ![7,5,5,2,4,0]

private def ce2170 : Archive.SparseRat.Exponent 6 := ![7,6,5,2,4,0]

private def ce2171 : Archive.SparseRat.Exponent 6 := ![7,7,5,2,4,0]

private def ce2172 : Archive.SparseRat.Exponent 6 := ![7,8,5,2,4,0]

private def ce2173 : Archive.SparseRat.Exponent 6 := ![6,4,6,2,4,0]

private def ce2174 : Archive.SparseRat.Exponent 6 := ![6,5,6,2,4,0]

private def ce2175 : Archive.SparseRat.Exponent 6 := ![6,6,6,2,4,0]

private def ce2176 : Archive.SparseRat.Exponent 6 := ![6,7,6,2,4,0]

private def ce2177 : Archive.SparseRat.Exponent 6 := ![6,8,6,2,4,0]

private def ce2178 : Archive.SparseRat.Exponent 6 := ![6,9,6,2,4,0]

private def ce2179 : Archive.SparseRat.Exponent 6 := ![5,5,7,2,4,0]

private def ce2180 : Archive.SparseRat.Exponent 6 := ![5,6,7,2,4,0]

private def ce2181 : Archive.SparseRat.Exponent 6 := ![5,7,7,2,4,0]

private def ce2182 : Archive.SparseRat.Exponent 6 := ![5,8,7,2,4,0]

private def ce2183 : Archive.SparseRat.Exponent 6 := ![5,9,7,2,4,0]

private def ce2184 : Archive.SparseRat.Exponent 6 := ![5,10,7,2,4,0]

private def ce2185 : Archive.SparseRat.Exponent 6 := ![4,6,8,2,4,0]

private def ce2186 : Archive.SparseRat.Exponent 6 := ![4,7,8,2,4,0]

private def ce2187 : Archive.SparseRat.Exponent 6 := ![4,8,8,2,4,0]

private def ce2188 : Archive.SparseRat.Exponent 6 := ![4,9,8,2,4,0]

private def ce2189 : Archive.SparseRat.Exponent 6 := ![4,10,8,2,4,0]

private def ce2190 : Archive.SparseRat.Exponent 6 := ![4,11,8,2,4,0]

private def ce2191 : Archive.SparseRat.Exponent 6 := ![3,7,9,2,4,0]

private def ce2192 : Archive.SparseRat.Exponent 6 := ![3,8,9,2,4,0]

private def ce2193 : Archive.SparseRat.Exponent 6 := ![3,9,9,2,4,0]

private def ce2194 : Archive.SparseRat.Exponent 6 := ![3,10,9,2,4,0]

private def ce2195 : Archive.SparseRat.Exponent 6 := ![3,11,9,2,4,0]

private def ce2196 : Archive.SparseRat.Exponent 6 := ![2,8,10,2,4,0]

private def ce2197 : Archive.SparseRat.Exponent 6 := ![2,9,10,2,4,0]

private def ce2198 : Archive.SparseRat.Exponent 6 := ![2,10,10,2,4,0]

private def ce2199 : Archive.SparseRat.Exponent 6 := ![2,11,10,2,4,0]

private def ce2200 : Archive.SparseRat.Exponent 6 := ![1,9,11,2,4,0]

private def ce2201 : Archive.SparseRat.Exponent 6 := ![1,10,11,2,4,0]

private def ce2202 : Archive.SparseRat.Exponent 6 := ![1,11,11,2,4,0]

private def ce2203 : Archive.SparseRat.Exponent 6 := ![8,1,5,2,5,0]

private def ce2204 : Archive.SparseRat.Exponent 6 := ![8,2,5,2,5,0]

private def ce2205 : Archive.SparseRat.Exponent 6 := ![8,3,5,2,5,0]

private def ce2206 : Archive.SparseRat.Exponent 6 := ![8,4,5,2,5,0]

private def ce2207 : Archive.SparseRat.Exponent 6 := ![8,5,5,2,5,0]

private def ce2208 : Archive.SparseRat.Exponent 6 := ![8,6,5,2,5,0]

private def ce2209 : Archive.SparseRat.Exponent 6 := ![7,2,6,2,5,0]

private def ce2210 : Archive.SparseRat.Exponent 6 := ![7,3,6,2,5,0]

private def ce2211 : Archive.SparseRat.Exponent 6 := ![7,4,6,2,5,0]

private def ce2212 : Archive.SparseRat.Exponent 6 := ![7,5,6,2,5,0]

private def ce2213 : Archive.SparseRat.Exponent 6 := ![7,6,6,2,5,0]

private def ce2214 : Archive.SparseRat.Exponent 6 := ![7,7,6,2,5,0]

private def ce2215 : Archive.SparseRat.Exponent 6 := ![6,3,7,2,5,0]

private def ce2216 : Archive.SparseRat.Exponent 6 := ![6,4,7,2,5,0]

private def ce2217 : Archive.SparseRat.Exponent 6 := ![6,5,7,2,5,0]

private def ce2218 : Archive.SparseRat.Exponent 6 := ![6,6,7,2,5,0]

private def ce2219 : Archive.SparseRat.Exponent 6 := ![6,7,7,2,5,0]

private def ce2220 : Archive.SparseRat.Exponent 6 := ![6,8,7,2,5,0]

private def ce2221 : Archive.SparseRat.Exponent 6 := ![5,4,8,2,5,0]

private def ce2222 : Archive.SparseRat.Exponent 6 := ![5,5,8,2,5,0]

private def ce2223 : Archive.SparseRat.Exponent 6 := ![5,6,8,2,5,0]

private def ce2224 : Archive.SparseRat.Exponent 6 := ![5,7,8,2,5,0]

private def ce2225 : Archive.SparseRat.Exponent 6 := ![5,8,8,2,5,0]

private def ce2226 : Archive.SparseRat.Exponent 6 := ![5,9,8,2,5,0]

private def ce2227 : Archive.SparseRat.Exponent 6 := ![4,5,9,2,5,0]

private def ce2228 : Archive.SparseRat.Exponent 6 := ![4,6,9,2,5,0]

private def ce2229 : Archive.SparseRat.Exponent 6 := ![4,7,9,2,5,0]

private def ce2230 : Archive.SparseRat.Exponent 6 := ![4,8,9,2,5,0]

private def ce2231 : Archive.SparseRat.Exponent 6 := ![4,9,9,2,5,0]

private def ce2232 : Archive.SparseRat.Exponent 6 := ![4,10,9,2,5,0]

private def ce2233 : Archive.SparseRat.Exponent 6 := ![3,6,10,2,5,0]

private def ce2234 : Archive.SparseRat.Exponent 6 := ![3,7,10,2,5,0]

private def ce2235 : Archive.SparseRat.Exponent 6 := ![3,8,10,2,5,0]

private def ce2236 : Archive.SparseRat.Exponent 6 := ![3,9,10,2,5,0]

private def ce2237 : Archive.SparseRat.Exponent 6 := ![3,10,10,2,5,0]

private def ce2238 : Archive.SparseRat.Exponent 6 := ![2,7,11,2,5,0]

private def ce2239 : Archive.SparseRat.Exponent 6 := ![2,8,11,2,5,0]

private def ce2240 : Archive.SparseRat.Exponent 6 := ![2,9,11,2,5,0]

private def ce2241 : Archive.SparseRat.Exponent 6 := ![2,10,11,2,5,0]

private def ce2242 : Archive.SparseRat.Exponent 6 := ![1,8,12,2,5,0]

private def ce2243 : Archive.SparseRat.Exponent 6 := ![1,9,12,2,5,0]

private def ce2244 : Archive.SparseRat.Exponent 6 := ![1,10,12,2,5,0]

private def ce2245 : Archive.SparseRat.Exponent 6 := ![0,9,13,2,5,0]

private def ce2246 : Archive.SparseRat.Exponent 6 := ![0,10,13,2,5,0]

private def ce2247 : Archive.SparseRat.Exponent 6 := ![9,5,0,1,0,0]

private def ce2248 : Archive.SparseRat.Exponent 6 := ![9,6,0,1,0,0]

private def ce2249 : Archive.SparseRat.Exponent 6 := ![9,7,0,1,0,0]

private def ce2250 : Archive.SparseRat.Exponent 6 := ![9,8,0,1,0,0]

private def ce2251 : Archive.SparseRat.Exponent 6 := ![9,9,0,1,0,0]

private def ce2252 : Archive.SparseRat.Exponent 6 := ![9,10,0,1,0,0]

private def ce2253 : Archive.SparseRat.Exponent 6 := ![9,11,0,1,0,0]

private def ce2254 : Archive.SparseRat.Exponent 6 := ![8,6,1,1,0,0]

private def ce2255 : Archive.SparseRat.Exponent 6 := ![8,7,1,1,0,0]

private def ce2256 : Archive.SparseRat.Exponent 6 := ![8,8,1,1,0,0]

private def ce2257 : Archive.SparseRat.Exponent 6 := ![8,9,1,1,0,0]

private def ce2258 : Archive.SparseRat.Exponent 6 := ![8,10,1,1,0,0]

private def ce2259 : Archive.SparseRat.Exponent 6 := ![8,11,1,1,0,0]

private def ce2260 : Archive.SparseRat.Exponent 6 := ![8,12,1,1,0,0]

private def ce2261 : Archive.SparseRat.Exponent 6 := ![7,7,2,1,0,0]

private def ce2262 : Archive.SparseRat.Exponent 6 := ![7,8,2,1,0,0]

private def ce2263 : Archive.SparseRat.Exponent 6 := ![7,9,2,1,0,0]

private def ce2264 : Archive.SparseRat.Exponent 6 := ![7,10,2,1,0,0]

private def ce2265 : Archive.SparseRat.Exponent 6 := ![7,11,2,1,0,0]

private def ce2266 : Archive.SparseRat.Exponent 6 := ![7,12,2,1,0,0]

private def ce2267 : Archive.SparseRat.Exponent 6 := ![7,13,2,1,0,0]

private def ce2268 : Archive.SparseRat.Exponent 6 := ![6,8,3,1,0,0]

private def ce2269 : Archive.SparseRat.Exponent 6 := ![6,9,3,1,0,0]

private def ce2270 : Archive.SparseRat.Exponent 6 := ![6,10,3,1,0,0]

private def ce2271 : Archive.SparseRat.Exponent 6 := ![6,11,3,1,0,0]

private def ce2272 : Archive.SparseRat.Exponent 6 := ![6,12,3,1,0,0]

private def ce2273 : Archive.SparseRat.Exponent 6 := ![6,13,3,1,0,0]

private def ce2274 : Archive.SparseRat.Exponent 6 := ![6,14,3,1,0,0]

private def ce2275 : Archive.SparseRat.Exponent 6 := ![5,9,4,1,0,0]

private def ce2276 : Archive.SparseRat.Exponent 6 := ![5,10,4,1,0,0]

private def ce2277 : Archive.SparseRat.Exponent 6 := ![5,11,4,1,0,0]

private def ce2278 : Archive.SparseRat.Exponent 6 := ![5,12,4,1,0,0]

private def ce2279 : Archive.SparseRat.Exponent 6 := ![5,13,4,1,0,0]

private def ce2280 : Archive.SparseRat.Exponent 6 := ![5,14,4,1,0,0]

private def ce2281 : Archive.SparseRat.Exponent 6 := ![5,15,4,1,0,0]

private def ce2282 : Archive.SparseRat.Exponent 6 := ![9,4,1,1,1,0]

private def ce2283 : Archive.SparseRat.Exponent 6 := ![8,5,1,1,1,0]

private def ce2284 : Archive.SparseRat.Exponent 6 := ![9,5,1,1,1,0]

private def ce2285 : Archive.SparseRat.Exponent 6 := ![8,6,1,1,1,0]

private def ce2286 : Archive.SparseRat.Exponent 6 := ![9,6,1,1,1,0]

private def ce2287 : Archive.SparseRat.Exponent 6 := ![8,7,1,1,1,0]

private def ce2288 : Archive.SparseRat.Exponent 6 := ![9,7,1,1,1,0]

private def ce2289 : Archive.SparseRat.Exponent 6 := ![8,8,1,1,1,0]

private def ce2290 : Archive.SparseRat.Exponent 6 := ![9,8,1,1,1,0]

private def ce2291 : Archive.SparseRat.Exponent 6 := ![8,9,1,1,1,0]

private def ce2292 : Archive.SparseRat.Exponent 6 := ![9,9,1,1,1,0]

private def ce2293 : Archive.SparseRat.Exponent 6 := ![8,10,1,1,1,0]

private def ce2294 : Archive.SparseRat.Exponent 6 := ![9,10,1,1,1,0]

private def ce2295 : Archive.SparseRat.Exponent 6 := ![8,5,2,1,1,0]

private def ce2296 : Archive.SparseRat.Exponent 6 := ![7,6,2,1,1,0]

private def ce2297 : Archive.SparseRat.Exponent 6 := ![8,6,2,1,1,0]

private def ce2298 : Archive.SparseRat.Exponent 6 := ![7,7,2,1,1,0]

private def ce2299 : Archive.SparseRat.Exponent 6 := ![8,7,2,1,1,0]

private def ce2300 : Archive.SparseRat.Exponent 6 := ![7,8,2,1,1,0]

private def ce2301 : Archive.SparseRat.Exponent 6 := ![8,8,2,1,1,0]

private def ce2302 : Archive.SparseRat.Exponent 6 := ![7,9,2,1,1,0]

private def ce2303 : Archive.SparseRat.Exponent 6 := ![8,9,2,1,1,0]

private def ce2304 : Archive.SparseRat.Exponent 6 := ![7,10,2,1,1,0]

private def ce2305 : Archive.SparseRat.Exponent 6 := ![8,10,2,1,1,0]

private def ce2306 : Archive.SparseRat.Exponent 6 := ![7,11,2,1,1,0]

private def ce2307 : Archive.SparseRat.Exponent 6 := ![8,11,2,1,1,0]

private def ce2308 : Archive.SparseRat.Exponent 6 := ![7,6,3,1,1,0]

private def ce2309 : Archive.SparseRat.Exponent 6 := ![7,7,3,1,1,0]

private def ce2310 : Archive.SparseRat.Exponent 6 := ![6,8,3,1,1,0]

private def ce2311 : Archive.SparseRat.Exponent 6 := ![7,8,3,1,1,0]

private def ce2312 : Archive.SparseRat.Exponent 6 := ![6,9,3,1,1,0]

private def ce2313 : Archive.SparseRat.Exponent 6 := ![7,9,3,1,1,0]

private def ce2314 : Archive.SparseRat.Exponent 6 := ![6,10,3,1,1,0]

private def ce2315 : Archive.SparseRat.Exponent 6 := ![7,10,3,1,1,0]

private def ce2316 : Archive.SparseRat.Exponent 6 := ![6,11,3,1,1,0]

private def ce2317 : Archive.SparseRat.Exponent 6 := ![7,11,3,1,1,0]

private def ce2318 : Archive.SparseRat.Exponent 6 := ![6,12,3,1,1,0]

private def ce2319 : Archive.SparseRat.Exponent 6 := ![7,12,3,1,1,0]

private def ce2320 : Archive.SparseRat.Exponent 6 := ![6,7,4,1,1,0]

private def ce2321 : Archive.SparseRat.Exponent 6 := ![6,8,4,1,1,0]

private def ce2322 : Archive.SparseRat.Exponent 6 := ![5,9,4,1,1,0]

private def ce2323 : Archive.SparseRat.Exponent 6 := ![6,9,4,1,1,0]

private def ce2324 : Archive.SparseRat.Exponent 6 := ![5,10,4,1,1,0]

private def ce2325 : Archive.SparseRat.Exponent 6 := ![6,10,4,1,1,0]

private def ce2326 : Archive.SparseRat.Exponent 6 := ![5,11,4,1,1,0]

private def ce2327 : Archive.SparseRat.Exponent 6 := ![6,11,4,1,1,0]

private def ce2328 : Archive.SparseRat.Exponent 6 := ![5,12,4,1,1,0]

private def ce2329 : Archive.SparseRat.Exponent 6 := ![6,12,4,1,1,0]

private def ce2330 : Archive.SparseRat.Exponent 6 := ![5,13,4,1,1,0]

private def ce2331 : Archive.SparseRat.Exponent 6 := ![6,13,4,1,1,0]

private def ce2332 : Archive.SparseRat.Exponent 6 := ![5,8,5,1,1,0]

private def ce2333 : Archive.SparseRat.Exponent 6 := ![5,9,5,1,1,0]

private def ce2334 : Archive.SparseRat.Exponent 6 := ![4,10,5,1,1,0]

private def ce2335 : Archive.SparseRat.Exponent 6 := ![5,10,5,1,1,0]

private def ce2336 : Archive.SparseRat.Exponent 6 := ![4,11,5,1,1,0]

private def ce2337 : Archive.SparseRat.Exponent 6 := ![5,11,5,1,1,0]

private def ce2338 : Archive.SparseRat.Exponent 6 := ![4,12,5,1,1,0]

private def ce2339 : Archive.SparseRat.Exponent 6 := ![5,12,5,1,1,0]

private def ce2340 : Archive.SparseRat.Exponent 6 := ![4,13,5,1,1,0]

private def ce2341 : Archive.SparseRat.Exponent 6 := ![5,13,5,1,1,0]

private def ce2342 : Archive.SparseRat.Exponent 6 := ![4,14,5,1,1,0]

private def ce2343 : Archive.SparseRat.Exponent 6 := ![5,14,5,1,1,0]

private def ce2344 : Archive.SparseRat.Exponent 6 := ![4,9,6,1,1,0]

private def ce2345 : Archive.SparseRat.Exponent 6 := ![4,10,6,1,1,0]

private def ce2346 : Archive.SparseRat.Exponent 6 := ![4,11,6,1,1,0]

private def ce2347 : Archive.SparseRat.Exponent 6 := ![4,12,6,1,1,0]

private def ce2348 : Archive.SparseRat.Exponent 6 := ![4,13,6,1,1,0]

private def ce2349 : Archive.SparseRat.Exponent 6 := ![4,14,6,1,1,0]

private def ce2350 : Archive.SparseRat.Exponent 6 := ![9,3,2,1,2,0]

private def ce2351 : Archive.SparseRat.Exponent 6 := ![8,4,2,1,2,0]

private def ce2352 : Archive.SparseRat.Exponent 6 := ![9,4,2,1,2,0]

private def ce2353 : Archive.SparseRat.Exponent 6 := ![8,5,2,1,2,0]

private def ce2354 : Archive.SparseRat.Exponent 6 := ![9,5,2,1,2,0]

private def ce2355 : Archive.SparseRat.Exponent 6 := ![8,6,2,1,2,0]

private def ce2356 : Archive.SparseRat.Exponent 6 := ![9,6,2,1,2,0]

private def ce2357 : Archive.SparseRat.Exponent 6 := ![8,7,2,1,2,0]

private def ce2358 : Archive.SparseRat.Exponent 6 := ![9,7,2,1,2,0]

private def ce2359 : Archive.SparseRat.Exponent 6 := ![8,8,2,1,2,0]

private def ce2360 : Archive.SparseRat.Exponent 6 := ![9,8,2,1,2,0]

private def ce2361 : Archive.SparseRat.Exponent 6 := ![8,9,2,1,2,0]

private def ce2362 : Archive.SparseRat.Exponent 6 := ![9,9,2,1,2,0]

private def ce2363 : Archive.SparseRat.Exponent 6 := ![8,4,3,1,2,0]

private def ce2364 : Archive.SparseRat.Exponent 6 := ![7,5,3,1,2,0]

private def ce2365 : Archive.SparseRat.Exponent 6 := ![8,5,3,1,2,0]

private def ce2366 : Archive.SparseRat.Exponent 6 := ![7,6,3,1,2,0]

private def ce2367 : Archive.SparseRat.Exponent 6 := ![8,6,3,1,2,0]

private def ce2368 : Archive.SparseRat.Exponent 6 := ![7,7,3,1,2,0]

private def ce2369 : Archive.SparseRat.Exponent 6 := ![8,7,3,1,2,0]

private def ce2370 : Archive.SparseRat.Exponent 6 := ![7,8,3,1,2,0]

private def ce2371 : Archive.SparseRat.Exponent 6 := ![8,8,3,1,2,0]

private def ce2372 : Archive.SparseRat.Exponent 6 := ![7,9,3,1,2,0]

private def ce2373 : Archive.SparseRat.Exponent 6 := ![8,9,3,1,2,0]

private def ce2374 : Archive.SparseRat.Exponent 6 := ![7,10,3,1,2,0]

private def ce2375 : Archive.SparseRat.Exponent 6 := ![8,10,3,1,2,0]

private def ce2376 : Archive.SparseRat.Exponent 6 := ![7,5,4,1,2,0]

private def ce2377 : Archive.SparseRat.Exponent 6 := ![7,6,4,1,2,0]

private def ce2378 : Archive.SparseRat.Exponent 6 := ![7,7,4,1,2,0]

private def ce2379 : Archive.SparseRat.Exponent 6 := ![6,8,4,1,2,0]

private def ce2380 : Archive.SparseRat.Exponent 6 := ![7,8,4,1,2,0]

private def ce2381 : Archive.SparseRat.Exponent 6 := ![6,9,4,1,2,0]

private def ce2382 : Archive.SparseRat.Exponent 6 := ![7,9,4,1,2,0]

private def ce2383 : Archive.SparseRat.Exponent 6 := ![6,10,4,1,2,0]

private def ce2384 : Archive.SparseRat.Exponent 6 := ![7,10,4,1,2,0]

private def ce2385 : Archive.SparseRat.Exponent 6 := ![6,11,4,1,2,0]

private def ce2386 : Archive.SparseRat.Exponent 6 := ![7,11,4,1,2,0]

private def ce2387 : Archive.SparseRat.Exponent 6 := ![6,6,5,1,2,0]

private def ce2388 : Archive.SparseRat.Exponent 6 := ![6,7,5,1,2,0]

private def ce2389 : Archive.SparseRat.Exponent 6 := ![6,8,5,1,2,0]

private def ce2390 : Archive.SparseRat.Exponent 6 := ![5,9,5,1,2,0]

private def ce2391 : Archive.SparseRat.Exponent 6 := ![6,9,5,1,2,0]

private def ce2392 : Archive.SparseRat.Exponent 6 := ![5,10,5,1,2,0]

private def ce2393 : Archive.SparseRat.Exponent 6 := ![6,10,5,1,2,0]

private def ce2394 : Archive.SparseRat.Exponent 6 := ![5,11,5,1,2,0]

private def ce2395 : Archive.SparseRat.Exponent 6 := ![6,11,5,1,2,0]

private def ce2396 : Archive.SparseRat.Exponent 6 := ![5,12,5,1,2,0]

private def ce2397 : Archive.SparseRat.Exponent 6 := ![6,12,5,1,2,0]

private def ce2398 : Archive.SparseRat.Exponent 6 := ![5,7,6,1,2,0]

private def ce2399 : Archive.SparseRat.Exponent 6 := ![5,8,6,1,2,0]

private def ce2400 : Archive.SparseRat.Exponent 6 := ![5,9,6,1,2,0]

private def ce2401 : Archive.SparseRat.Exponent 6 := ![4,10,6,1,2,0]

private def ce2402 : Archive.SparseRat.Exponent 6 := ![5,10,6,1,2,0]

private def ce2403 : Archive.SparseRat.Exponent 6 := ![4,11,6,1,2,0]

private def ce2404 : Archive.SparseRat.Exponent 6 := ![5,11,6,1,2,0]

private def ce2405 : Archive.SparseRat.Exponent 6 := ![4,12,6,1,2,0]

private def ce2406 : Archive.SparseRat.Exponent 6 := ![5,12,6,1,2,0]

private def ce2407 : Archive.SparseRat.Exponent 6 := ![4,13,6,1,2,0]

private def ce2408 : Archive.SparseRat.Exponent 6 := ![5,13,6,1,2,0]

private def ce2409 : Archive.SparseRat.Exponent 6 := ![4,8,7,1,2,0]

private def ce2410 : Archive.SparseRat.Exponent 6 := ![3,9,7,1,2,0]

private def ce2411 : Archive.SparseRat.Exponent 6 := ![4,9,7,1,2,0]

private def ce2412 : Archive.SparseRat.Exponent 6 := ![3,10,7,1,2,0]

private def ce2413 : Archive.SparseRat.Exponent 6 := ![4,10,7,1,2,0]

private def ce2414 : Archive.SparseRat.Exponent 6 := ![3,11,7,1,2,0]

private def ce2415 : Archive.SparseRat.Exponent 6 := ![4,11,7,1,2,0]

private def ce2416 : Archive.SparseRat.Exponent 6 := ![3,12,7,1,2,0]

private def ce2417 : Archive.SparseRat.Exponent 6 := ![4,12,7,1,2,0]

private def ce2418 : Archive.SparseRat.Exponent 6 := ![3,13,7,1,2,0]

private def ce2419 : Archive.SparseRat.Exponent 6 := ![4,13,7,1,2,0]

private def ce2420 : Archive.SparseRat.Exponent 6 := ![3,9,8,1,2,0]

private def ce2421 : Archive.SparseRat.Exponent 6 := ![3,10,8,1,2,0]

private def ce2422 : Archive.SparseRat.Exponent 6 := ![3,11,8,1,2,0]

private def ce2423 : Archive.SparseRat.Exponent 6 := ![3,12,8,1,2,0]

private def ce2424 : Archive.SparseRat.Exponent 6 := ![3,13,8,1,2,0]

private def ce2425 : Archive.SparseRat.Exponent 6 := ![9,2,3,1,3,0]

private def ce2426 : Archive.SparseRat.Exponent 6 := ![8,3,3,1,3,0]

private def ce2427 : Archive.SparseRat.Exponent 6 := ![9,3,3,1,3,0]

private def ce2428 : Archive.SparseRat.Exponent 6 := ![8,4,3,1,3,0]

private def ce2429 : Archive.SparseRat.Exponent 6 := ![9,4,3,1,3,0]

private def ce2430 : Archive.SparseRat.Exponent 6 := ![8,5,3,1,3,0]

private def ce2431 : Archive.SparseRat.Exponent 6 := ![9,5,3,1,3,0]

private def ce2432 : Archive.SparseRat.Exponent 6 := ![8,6,3,1,3,0]

private def ce2433 : Archive.SparseRat.Exponent 6 := ![9,6,3,1,3,0]

private def ce2434 : Archive.SparseRat.Exponent 6 := ![8,7,3,1,3,0]

private def ce2435 : Archive.SparseRat.Exponent 6 := ![9,7,3,1,3,0]

private def ce2436 : Archive.SparseRat.Exponent 6 := ![8,8,3,1,3,0]

private def ce2437 : Archive.SparseRat.Exponent 6 := ![9,8,3,1,3,0]

private def ce2438 : Archive.SparseRat.Exponent 6 := ![8,3,4,1,3,0]

private def ce2439 : Archive.SparseRat.Exponent 6 := ![7,4,4,1,3,0]

private def ce2440 : Archive.SparseRat.Exponent 6 := ![8,4,4,1,3,0]

private def ce2441 : Archive.SparseRat.Exponent 6 := ![7,5,4,1,3,0]

private def ce2442 : Archive.SparseRat.Exponent 6 := ![8,5,4,1,3,0]

private def ce2443 : Archive.SparseRat.Exponent 6 := ![7,6,4,1,3,0]

private def ce2444 : Archive.SparseRat.Exponent 6 := ![8,6,4,1,3,0]

private def ce2445 : Archive.SparseRat.Exponent 6 := ![7,7,4,1,3,0]

private def ce2446 : Archive.SparseRat.Exponent 6 := ![8,7,4,1,3,0]

private def ce2447 : Archive.SparseRat.Exponent 6 := ![7,8,4,1,3,0]

private def ce2448 : Archive.SparseRat.Exponent 6 := ![8,8,4,1,3,0]

private def ce2449 : Archive.SparseRat.Exponent 6 := ![7,9,4,1,3,0]

private def ce2450 : Archive.SparseRat.Exponent 6 := ![8,9,4,1,3,0]

private def ce2451 : Archive.SparseRat.Exponent 6 := ![7,4,5,1,3,0]

private def ce2452 : Archive.SparseRat.Exponent 6 := ![7,5,5,1,3,0]

private def ce2453 : Archive.SparseRat.Exponent 6 := ![7,6,5,1,3,0]

private def ce2454 : Archive.SparseRat.Exponent 6 := ![6,7,5,1,3,0]

private def ce2455 : Archive.SparseRat.Exponent 6 := ![7,7,5,1,3,0]

private def ce2456 : Archive.SparseRat.Exponent 6 := ![6,8,5,1,3,0]

private def ce2457 : Archive.SparseRat.Exponent 6 := ![7,8,5,1,3,0]

private def ce2458 : Archive.SparseRat.Exponent 6 := ![6,9,5,1,3,0]

private def ce2459 : Archive.SparseRat.Exponent 6 := ![7,9,5,1,3,0]

private def ce2460 : Archive.SparseRat.Exponent 6 := ![6,10,5,1,3,0]

private def ce2461 : Archive.SparseRat.Exponent 6 := ![7,10,5,1,3,0]

private def ce2462 : Archive.SparseRat.Exponent 6 := ![6,5,6,1,3,0]

private def ce2463 : Archive.SparseRat.Exponent 6 := ![6,6,6,1,3,0]

private def ce2464 : Archive.SparseRat.Exponent 6 := ![6,7,6,1,3,0]

private def ce2465 : Archive.SparseRat.Exponent 6 := ![5,8,6,1,3,0]

private def ce2466 : Archive.SparseRat.Exponent 6 := ![6,8,6,1,3,0]

private def ce2467 : Archive.SparseRat.Exponent 6 := ![5,9,6,1,3,0]

private def ce2468 : Archive.SparseRat.Exponent 6 := ![6,9,6,1,3,0]

private def ce2469 : Archive.SparseRat.Exponent 6 := ![5,10,6,1,3,0]

private def ce2470 : Archive.SparseRat.Exponent 6 := ![6,10,6,1,3,0]

private def ce2471 : Archive.SparseRat.Exponent 6 := ![5,11,6,1,3,0]

private def ce2472 : Archive.SparseRat.Exponent 6 := ![6,11,6,1,3,0]

private def ce2473 : Archive.SparseRat.Exponent 6 := ![5,6,7,1,3,0]

private def ce2474 : Archive.SparseRat.Exponent 6 := ![5,7,7,1,3,0]

private def ce2475 : Archive.SparseRat.Exponent 6 := ![5,8,7,1,3,0]

private def ce2476 : Archive.SparseRat.Exponent 6 := ![4,9,7,1,3,0]

private def ce2477 : Archive.SparseRat.Exponent 6 := ![5,9,7,1,3,0]

private def ce2478 : Archive.SparseRat.Exponent 6 := ![4,10,7,1,3,0]

private def ce2479 : Archive.SparseRat.Exponent 6 := ![5,10,7,1,3,0]

private def ce2480 : Archive.SparseRat.Exponent 6 := ![4,11,7,1,3,0]

private def ce2481 : Archive.SparseRat.Exponent 6 := ![5,11,7,1,3,0]

private def ce2482 : Archive.SparseRat.Exponent 6 := ![4,12,7,1,3,0]

private def ce2483 : Archive.SparseRat.Exponent 6 := ![5,12,7,1,3,0]

private def ce2484 : Archive.SparseRat.Exponent 6 := ![4,7,8,1,3,0]

private def ce2485 : Archive.SparseRat.Exponent 6 := ![4,8,8,1,3,0]

private def ce2486 : Archive.SparseRat.Exponent 6 := ![3,9,8,1,3,0]

private def ce2487 : Archive.SparseRat.Exponent 6 := ![4,9,8,1,3,0]

private def ce2488 : Archive.SparseRat.Exponent 6 := ![3,10,8,1,3,0]

private def ce2489 : Archive.SparseRat.Exponent 6 := ![4,10,8,1,3,0]

private def ce2490 : Archive.SparseRat.Exponent 6 := ![3,11,8,1,3,0]

private def ce2491 : Archive.SparseRat.Exponent 6 := ![4,11,8,1,3,0]

private def ce2492 : Archive.SparseRat.Exponent 6 := ![3,12,8,1,3,0]

private def ce2493 : Archive.SparseRat.Exponent 6 := ![4,12,8,1,3,0]

private def ce2494 : Archive.SparseRat.Exponent 6 := ![3,8,9,1,3,0]

private def ce2495 : Archive.SparseRat.Exponent 6 := ![2,9,9,1,3,0]

private def ce2496 : Archive.SparseRat.Exponent 6 := ![3,9,9,1,3,0]

private def ce2497 : Archive.SparseRat.Exponent 6 := ![2,10,9,1,3,0]

private def ce2498 : Archive.SparseRat.Exponent 6 := ![3,10,9,1,3,0]

private def ce2499 : Archive.SparseRat.Exponent 6 := ![2,11,9,1,3,0]

private def ce2500 : Archive.SparseRat.Exponent 6 := ![3,11,9,1,3,0]

private def ce2501 : Archive.SparseRat.Exponent 6 := ![2,12,9,1,3,0]

private def ce2502 : Archive.SparseRat.Exponent 6 := ![3,12,9,1,3,0]

private def ce2503 : Archive.SparseRat.Exponent 6 := ![2,9,10,1,3,0]

private def ce2504 : Archive.SparseRat.Exponent 6 := ![2,10,10,1,3,0]

private def ce2505 : Archive.SparseRat.Exponent 6 := ![2,11,10,1,3,0]

private def ce2506 : Archive.SparseRat.Exponent 6 := ![2,12,10,1,3,0]

private def ce2507 : Archive.SparseRat.Exponent 6 := ![9,1,4,1,4,0]

private def ce2508 : Archive.SparseRat.Exponent 6 := ![8,2,4,1,4,0]

private def ce2509 : Archive.SparseRat.Exponent 6 := ![9,2,4,1,4,0]

private def ce2510 : Archive.SparseRat.Exponent 6 := ![8,3,4,1,4,0]

private def ce2511 : Archive.SparseRat.Exponent 6 := ![9,3,4,1,4,0]

private def ce2512 : Archive.SparseRat.Exponent 6 := ![8,4,4,1,4,0]

private def ce2513 : Archive.SparseRat.Exponent 6 := ![9,4,4,1,4,0]

private def ce2514 : Archive.SparseRat.Exponent 6 := ![8,5,4,1,4,0]

private def ce2515 : Archive.SparseRat.Exponent 6 := ![9,5,4,1,4,0]

private def ce2516 : Archive.SparseRat.Exponent 6 := ![8,6,4,1,4,0]

private def ce2517 : Archive.SparseRat.Exponent 6 := ![9,6,4,1,4,0]

private def ce2518 : Archive.SparseRat.Exponent 6 := ![8,7,4,1,4,0]

private def ce2519 : Archive.SparseRat.Exponent 6 := ![9,7,4,1,4,0]

private def ce2520 : Archive.SparseRat.Exponent 6 := ![8,2,5,1,4,0]

private def ce2521 : Archive.SparseRat.Exponent 6 := ![7,3,5,1,4,0]

private def ce2522 : Archive.SparseRat.Exponent 6 := ![8,3,5,1,4,0]

private def ce2523 : Archive.SparseRat.Exponent 6 := ![7,4,5,1,4,0]

private def ce2524 : Archive.SparseRat.Exponent 6 := ![8,4,5,1,4,0]

private def ce2525 : Archive.SparseRat.Exponent 6 := ![7,5,5,1,4,0]

private def ce2526 : Archive.SparseRat.Exponent 6 := ![8,5,5,1,4,0]

private def ce2527 : Archive.SparseRat.Exponent 6 := ![7,6,5,1,4,0]

private def ce2528 : Archive.SparseRat.Exponent 6 := ![8,6,5,1,4,0]

private def ce2529 : Archive.SparseRat.Exponent 6 := ![7,7,5,1,4,0]

private def ce2530 : Archive.SparseRat.Exponent 6 := ![8,7,5,1,4,0]

private def ce2531 : Archive.SparseRat.Exponent 6 := ![7,8,5,1,4,0]

private def ce2532 : Archive.SparseRat.Exponent 6 := ![8,8,5,1,4,0]

private def ce2533 : Archive.SparseRat.Exponent 6 := ![7,3,6,1,4,0]

private def ce2534 : Archive.SparseRat.Exponent 6 := ![7,4,6,1,4,0]

private def ce2535 : Archive.SparseRat.Exponent 6 := ![7,5,6,1,4,0]

private def ce2536 : Archive.SparseRat.Exponent 6 := ![6,6,6,1,4,0]

private def ce2537 : Archive.SparseRat.Exponent 6 := ![7,6,6,1,4,0]

private def ce2538 : Archive.SparseRat.Exponent 6 := ![6,7,6,1,4,0]

private def ce2539 : Archive.SparseRat.Exponent 6 := ![7,7,6,1,4,0]

private def ce2540 : Archive.SparseRat.Exponent 6 := ![6,8,6,1,4,0]

private def ce2541 : Archive.SparseRat.Exponent 6 := ![7,8,6,1,4,0]

private def ce2542 : Archive.SparseRat.Exponent 6 := ![6,9,6,1,4,0]

private def ce2543 : Archive.SparseRat.Exponent 6 := ![7,9,6,1,4,0]

private def ce2544 : Archive.SparseRat.Exponent 6 := ![6,4,7,1,4,0]

private def ce2545 : Archive.SparseRat.Exponent 6 := ![6,5,7,1,4,0]

private def ce2546 : Archive.SparseRat.Exponent 6 := ![6,6,7,1,4,0]

private def ce2547 : Archive.SparseRat.Exponent 6 := ![5,7,7,1,4,0]

private def ce2548 : Archive.SparseRat.Exponent 6 := ![6,7,7,1,4,0]

private def ce2549 : Archive.SparseRat.Exponent 6 := ![5,8,7,1,4,0]

private def ce2550 : Archive.SparseRat.Exponent 6 := ![6,8,7,1,4,0]

private def ce2551 : Archive.SparseRat.Exponent 6 := ![5,9,7,1,4,0]

private def ce2552 : Archive.SparseRat.Exponent 6 := ![6,9,7,1,4,0]

private def ce2553 : Archive.SparseRat.Exponent 6 := ![5,10,7,1,4,0]

private def ce2554 : Archive.SparseRat.Exponent 6 := ![6,10,7,1,4,0]

private def ce2555 : Archive.SparseRat.Exponent 6 := ![5,5,8,1,4,0]

private def ce2556 : Archive.SparseRat.Exponent 6 := ![5,6,8,1,4,0]

private def ce2557 : Archive.SparseRat.Exponent 6 := ![5,7,8,1,4,0]

private def ce2558 : Archive.SparseRat.Exponent 6 := ![4,8,8,1,4,0]

private def ce2559 : Archive.SparseRat.Exponent 6 := ![5,8,8,1,4,0]

private def ce2560 : Archive.SparseRat.Exponent 6 := ![4,9,8,1,4,0]

private def ce2561 : Archive.SparseRat.Exponent 6 := ![5,9,8,1,4,0]

private def ce2562 : Archive.SparseRat.Exponent 6 := ![4,10,8,1,4,0]

private def ce2563 : Archive.SparseRat.Exponent 6 := ![5,10,8,1,4,0]

private def ce2564 : Archive.SparseRat.Exponent 6 := ![4,11,8,1,4,0]

private def ce2565 : Archive.SparseRat.Exponent 6 := ![5,11,8,1,4,0]

private def ce2566 : Archive.SparseRat.Exponent 6 := ![4,6,9,1,4,0]

private def ce2567 : Archive.SparseRat.Exponent 6 := ![4,7,9,1,4,0]

private def ce2568 : Archive.SparseRat.Exponent 6 := ![3,8,9,1,4,0]

private def ce2569 : Archive.SparseRat.Exponent 6 := ![4,8,9,1,4,0]

private def ce2570 : Archive.SparseRat.Exponent 6 := ![3,9,9,1,4,0]

private def ce2571 : Archive.SparseRat.Exponent 6 := ![4,9,9,1,4,0]

private def ce2572 : Archive.SparseRat.Exponent 6 := ![3,10,9,1,4,0]

private def ce2573 : Archive.SparseRat.Exponent 6 := ![4,10,9,1,4,0]

private def ce2574 : Archive.SparseRat.Exponent 6 := ![3,11,9,1,4,0]

private def ce2575 : Archive.SparseRat.Exponent 6 := ![4,11,9,1,4,0]

private def ce2576 : Archive.SparseRat.Exponent 6 := ![3,7,10,1,4,0]

private def ce2577 : Archive.SparseRat.Exponent 6 := ![2,8,10,1,4,0]

private def ce2578 : Archive.SparseRat.Exponent 6 := ![3,8,10,1,4,0]

private def ce2579 : Archive.SparseRat.Exponent 6 := ![2,9,10,1,4,0]

private def ce2580 : Archive.SparseRat.Exponent 6 := ![3,9,10,1,4,0]

private def ce2581 : Archive.SparseRat.Exponent 6 := ![2,10,10,1,4,0]

private def ce2582 : Archive.SparseRat.Exponent 6 := ![3,10,10,1,4,0]

private def ce2583 : Archive.SparseRat.Exponent 6 := ![2,11,10,1,4,0]

private def ce2584 : Archive.SparseRat.Exponent 6 := ![3,11,10,1,4,0]

private def ce2585 : Archive.SparseRat.Exponent 6 := ![2,8,11,1,4,0]

private def ce2586 : Archive.SparseRat.Exponent 6 := ![1,9,11,1,4,0]

private def ce2587 : Archive.SparseRat.Exponent 6 := ![2,9,11,1,4,0]

private def ce2588 : Archive.SparseRat.Exponent 6 := ![1,10,11,1,4,0]

private def ce2589 : Archive.SparseRat.Exponent 6 := ![2,10,11,1,4,0]

private def ce2590 : Archive.SparseRat.Exponent 6 := ![1,11,11,1,4,0]

private def ce2591 : Archive.SparseRat.Exponent 6 := ![2,11,11,1,4,0]

private def ce2592 : Archive.SparseRat.Exponent 6 := ![1,9,12,1,4,0]

private def ce2593 : Archive.SparseRat.Exponent 6 := ![1,10,12,1,4,0]

private def ce2594 : Archive.SparseRat.Exponent 6 := ![1,11,12,1,4,0]

private def ce2595 : Archive.SparseRat.Exponent 6 := ![9,0,5,1,5,0]

private def ce2596 : Archive.SparseRat.Exponent 6 := ![8,1,5,1,5,0]

private def ce2597 : Archive.SparseRat.Exponent 6 := ![9,1,5,1,5,0]

private def ce2598 : Archive.SparseRat.Exponent 6 := ![8,2,5,1,5,0]

private def ce2599 : Archive.SparseRat.Exponent 6 := ![9,2,5,1,5,0]

private def ce2600 : Archive.SparseRat.Exponent 6 := ![8,3,5,1,5,0]

private def ce2601 : Archive.SparseRat.Exponent 6 := ![9,3,5,1,5,0]

private def ce2602 : Archive.SparseRat.Exponent 6 := ![8,4,5,1,5,0]

private def ce2603 : Archive.SparseRat.Exponent 6 := ![9,4,5,1,5,0]

private def ce2604 : Archive.SparseRat.Exponent 6 := ![8,5,5,1,5,0]

private def ce2605 : Archive.SparseRat.Exponent 6 := ![9,5,5,1,5,0]

private def ce2606 : Archive.SparseRat.Exponent 6 := ![8,6,5,1,5,0]

private def ce2607 : Archive.SparseRat.Exponent 6 := ![9,6,5,1,5,0]

private def ce2608 : Archive.SparseRat.Exponent 6 := ![8,1,6,1,5,0]

private def ce2609 : Archive.SparseRat.Exponent 6 := ![7,2,6,1,5,0]

private def ce2610 : Archive.SparseRat.Exponent 6 := ![8,2,6,1,5,0]

private def ce2611 : Archive.SparseRat.Exponent 6 := ![7,3,6,1,5,0]

private def ce2612 : Archive.SparseRat.Exponent 6 := ![8,3,6,1,5,0]

private def ce2613 : Archive.SparseRat.Exponent 6 := ![7,4,6,1,5,0]

private def ce2614 : Archive.SparseRat.Exponent 6 := ![8,4,6,1,5,0]

private def ce2615 : Archive.SparseRat.Exponent 6 := ![7,5,6,1,5,0]

private def ce2616 : Archive.SparseRat.Exponent 6 := ![8,5,6,1,5,0]

private def ce2617 : Archive.SparseRat.Exponent 6 := ![7,6,6,1,5,0]

private def ce2618 : Archive.SparseRat.Exponent 6 := ![8,6,6,1,5,0]

private def ce2619 : Archive.SparseRat.Exponent 6 := ![7,7,6,1,5,0]

private def ce2620 : Archive.SparseRat.Exponent 6 := ![8,7,6,1,5,0]

private def ce2621 : Archive.SparseRat.Exponent 6 := ![7,2,7,1,5,0]

private def ce2622 : Archive.SparseRat.Exponent 6 := ![7,3,7,1,5,0]

private def ce2623 : Archive.SparseRat.Exponent 6 := ![7,4,7,1,5,0]

private def ce2624 : Archive.SparseRat.Exponent 6 := ![6,5,7,1,5,0]

private def ce2625 : Archive.SparseRat.Exponent 6 := ![7,5,7,1,5,0]

private def ce2626 : Archive.SparseRat.Exponent 6 := ![6,6,7,1,5,0]

private def ce2627 : Archive.SparseRat.Exponent 6 := ![7,6,7,1,5,0]

private def ce2628 : Archive.SparseRat.Exponent 6 := ![6,7,7,1,5,0]

private def ce2629 : Archive.SparseRat.Exponent 6 := ![7,7,7,1,5,0]

private def ce2630 : Archive.SparseRat.Exponent 6 := ![6,8,7,1,5,0]

private def ce2631 : Archive.SparseRat.Exponent 6 := ![7,8,7,1,5,0]

private def ce2632 : Archive.SparseRat.Exponent 6 := ![6,3,8,1,5,0]

private def ce2633 : Archive.SparseRat.Exponent 6 := ![6,4,8,1,5,0]

private def ce2634 : Archive.SparseRat.Exponent 6 := ![6,5,8,1,5,0]

private def ce2635 : Archive.SparseRat.Exponent 6 := ![5,6,8,1,5,0]

private def ce2636 : Archive.SparseRat.Exponent 6 := ![6,6,8,1,5,0]

private def ce2637 : Archive.SparseRat.Exponent 6 := ![5,7,8,1,5,0]

private def ce2638 : Archive.SparseRat.Exponent 6 := ![6,7,8,1,5,0]

private def ce2639 : Archive.SparseRat.Exponent 6 := ![5,8,8,1,5,0]

private def ce2640 : Archive.SparseRat.Exponent 6 := ![6,8,8,1,5,0]

private def ce2641 : Archive.SparseRat.Exponent 6 := ![5,9,8,1,5,0]

private def ce2642 : Archive.SparseRat.Exponent 6 := ![6,9,8,1,5,0]

private def ce2643 : Archive.SparseRat.Exponent 6 := ![5,4,9,1,5,0]

private def ce2644 : Archive.SparseRat.Exponent 6 := ![5,5,9,1,5,0]

private def ce2645 : Archive.SparseRat.Exponent 6 := ![5,6,9,1,5,0]

private def ce2646 : Archive.SparseRat.Exponent 6 := ![4,7,9,1,5,0]

private def ce2647 : Archive.SparseRat.Exponent 6 := ![5,7,9,1,5,0]

private def ce2648 : Archive.SparseRat.Exponent 6 := ![4,8,9,1,5,0]

private def ce2649 : Archive.SparseRat.Exponent 6 := ![5,8,9,1,5,0]

private def ce2650 : Archive.SparseRat.Exponent 6 := ![4,9,9,1,5,0]

private def ce2651 : Archive.SparseRat.Exponent 6 := ![5,9,9,1,5,0]

private def ce2652 : Archive.SparseRat.Exponent 6 := ![4,10,9,1,5,0]

private def ce2653 : Archive.SparseRat.Exponent 6 := ![5,10,9,1,5,0]

private def ce2654 : Archive.SparseRat.Exponent 6 := ![4,5,10,1,5,0]

private def ce2655 : Archive.SparseRat.Exponent 6 := ![4,6,10,1,5,0]

private def ce2656 : Archive.SparseRat.Exponent 6 := ![3,7,10,1,5,0]

private def ce2657 : Archive.SparseRat.Exponent 6 := ![4,7,10,1,5,0]

private def ce2658 : Archive.SparseRat.Exponent 6 := ![3,8,10,1,5,0]

private def ce2659 : Archive.SparseRat.Exponent 6 := ![4,8,10,1,5,0]

private def ce2660 : Archive.SparseRat.Exponent 6 := ![3,9,10,1,5,0]

private def ce2661 : Archive.SparseRat.Exponent 6 := ![4,9,10,1,5,0]

private def ce2662 : Archive.SparseRat.Exponent 6 := ![3,10,10,1,5,0]

private def ce2663 : Archive.SparseRat.Exponent 6 := ![4,10,10,1,5,0]

private def ce2664 : Archive.SparseRat.Exponent 6 := ![3,6,11,1,5,0]

private def ce2665 : Archive.SparseRat.Exponent 6 := ![2,7,11,1,5,0]

private def ce2666 : Archive.SparseRat.Exponent 6 := ![3,7,11,1,5,0]

private def ce2667 : Archive.SparseRat.Exponent 6 := ![2,8,11,1,5,0]

private def ce2668 : Archive.SparseRat.Exponent 6 := ![3,8,11,1,5,0]

private def ce2669 : Archive.SparseRat.Exponent 6 := ![2,9,11,1,5,0]

private def ce2670 : Archive.SparseRat.Exponent 6 := ![3,9,11,1,5,0]

private def ce2671 : Archive.SparseRat.Exponent 6 := ![2,10,11,1,5,0]

private def ce2672 : Archive.SparseRat.Exponent 6 := ![3,10,11,1,5,0]

private def ce2673 : Archive.SparseRat.Exponent 6 := ![2,7,12,1,5,0]

private def ce2674 : Archive.SparseRat.Exponent 6 := ![1,8,12,1,5,0]

private def ce2675 : Archive.SparseRat.Exponent 6 := ![2,8,12,1,5,0]

private def ce2676 : Archive.SparseRat.Exponent 6 := ![1,9,12,1,5,0]

private def ce2677 : Archive.SparseRat.Exponent 6 := ![2,9,12,1,5,0]

private def ce2678 : Archive.SparseRat.Exponent 6 := ![1,10,12,1,5,0]

private def ce2679 : Archive.SparseRat.Exponent 6 := ![2,10,12,1,5,0]

private def ce2680 : Archive.SparseRat.Exponent 6 := ![1,8,13,1,5,0]

private def ce2681 : Archive.SparseRat.Exponent 6 := ![0,9,13,1,5,0]

private def ce2682 : Archive.SparseRat.Exponent 6 := ![1,9,13,1,5,0]

private def ce2683 : Archive.SparseRat.Exponent 6 := ![0,10,13,1,5,0]

private def ce2684 : Archive.SparseRat.Exponent 6 := ![1,10,13,1,5,0]

private def ce2685 : Archive.SparseRat.Exponent 6 := ![9,6,0,0,0,0]

private def ce2686 : Archive.SparseRat.Exponent 6 := ![9,7,0,0,0,0]

private def ce2687 : Archive.SparseRat.Exponent 6 := ![9,8,0,0,0,0]

private def ce2688 : Archive.SparseRat.Exponent 6 := ![9,9,0,0,0,0]

private def ce2689 : Archive.SparseRat.Exponent 6 := ![9,10,0,0,0,0]

private def ce2690 : Archive.SparseRat.Exponent 6 := ![9,11,0,0,0,0]

private def ce2691 : Archive.SparseRat.Exponent 6 := ![8,7,1,0,0,0]

private def ce2692 : Archive.SparseRat.Exponent 6 := ![8,8,1,0,0,0]

private def ce2693 : Archive.SparseRat.Exponent 6 := ![8,9,1,0,0,0]

private def ce2694 : Archive.SparseRat.Exponent 6 := ![8,10,1,0,0,0]

private def ce2695 : Archive.SparseRat.Exponent 6 := ![8,11,1,0,0,0]

private def ce2696 : Archive.SparseRat.Exponent 6 := ![8,12,1,0,0,0]

private def ce2697 : Archive.SparseRat.Exponent 6 := ![7,8,2,0,0,0]

private def ce2698 : Archive.SparseRat.Exponent 6 := ![7,9,2,0,0,0]

private def ce2699 : Archive.SparseRat.Exponent 6 := ![7,10,2,0,0,0]

private def ce2700 : Archive.SparseRat.Exponent 6 := ![7,11,2,0,0,0]

private def ce2701 : Archive.SparseRat.Exponent 6 := ![7,12,2,0,0,0]

private def ce2702 : Archive.SparseRat.Exponent 6 := ![7,13,2,0,0,0]

private def ce2703 : Archive.SparseRat.Exponent 6 := ![6,9,3,0,0,0]

private def ce2704 : Archive.SparseRat.Exponent 6 := ![6,10,3,0,0,0]

private def ce2705 : Archive.SparseRat.Exponent 6 := ![6,11,3,0,0,0]

private def ce2706 : Archive.SparseRat.Exponent 6 := ![6,12,3,0,0,0]

private def ce2707 : Archive.SparseRat.Exponent 6 := ![6,13,3,0,0,0]

private def ce2708 : Archive.SparseRat.Exponent 6 := ![6,14,3,0,0,0]

private def ce2709 : Archive.SparseRat.Exponent 6 := ![5,10,4,0,0,0]

private def ce2710 : Archive.SparseRat.Exponent 6 := ![5,11,4,0,0,0]

private def ce2711 : Archive.SparseRat.Exponent 6 := ![5,12,4,0,0,0]

private def ce2712 : Archive.SparseRat.Exponent 6 := ![5,13,4,0,0,0]

private def ce2713 : Archive.SparseRat.Exponent 6 := ![5,14,4,0,0,0]

private def ce2714 : Archive.SparseRat.Exponent 6 := ![5,15,4,0,0,0]

private def ce2715 : Archive.SparseRat.Exponent 6 := ![9,5,1,0,1,0]

private def ce2716 : Archive.SparseRat.Exponent 6 := ![9,6,1,0,1,0]

private def ce2717 : Archive.SparseRat.Exponent 6 := ![9,7,1,0,1,0]

private def ce2718 : Archive.SparseRat.Exponent 6 := ![9,8,1,0,1,0]

private def ce2719 : Archive.SparseRat.Exponent 6 := ![9,9,1,0,1,0]

private def ce2720 : Archive.SparseRat.Exponent 6 := ![9,10,1,0,1,0]

private def ce2721 : Archive.SparseRat.Exponent 6 := ![8,6,2,0,1,0]

private def ce2722 : Archive.SparseRat.Exponent 6 := ![8,7,2,0,1,0]

private def ce2723 : Archive.SparseRat.Exponent 6 := ![8,8,2,0,1,0]

private def ce2724 : Archive.SparseRat.Exponent 6 := ![8,9,2,0,1,0]

private def ce2725 : Archive.SparseRat.Exponent 6 := ![8,10,2,0,1,0]

private def ce2726 : Archive.SparseRat.Exponent 6 := ![8,11,2,0,1,0]

private def ce2727 : Archive.SparseRat.Exponent 6 := ![7,7,3,0,1,0]

private def ce2728 : Archive.SparseRat.Exponent 6 := ![7,8,3,0,1,0]

private def ce2729 : Archive.SparseRat.Exponent 6 := ![7,9,3,0,1,0]

private def ce2730 : Archive.SparseRat.Exponent 6 := ![7,10,3,0,1,0]

private def ce2731 : Archive.SparseRat.Exponent 6 := ![7,11,3,0,1,0]

private def ce2732 : Archive.SparseRat.Exponent 6 := ![7,12,3,0,1,0]

private def ce2733 : Archive.SparseRat.Exponent 6 := ![6,8,4,0,1,0]

private def ce2734 : Archive.SparseRat.Exponent 6 := ![6,9,4,0,1,0]

private def ce2735 : Archive.SparseRat.Exponent 6 := ![6,10,4,0,1,0]

private def ce2736 : Archive.SparseRat.Exponent 6 := ![6,11,4,0,1,0]

private def ce2737 : Archive.SparseRat.Exponent 6 := ![6,12,4,0,1,0]

private def ce2738 : Archive.SparseRat.Exponent 6 := ![6,13,4,0,1,0]

private def ce2739 : Archive.SparseRat.Exponent 6 := ![5,9,5,0,1,0]

private def ce2740 : Archive.SparseRat.Exponent 6 := ![5,10,5,0,1,0]

private def ce2741 : Archive.SparseRat.Exponent 6 := ![5,11,5,0,1,0]

private def ce2742 : Archive.SparseRat.Exponent 6 := ![5,12,5,0,1,0]

private def ce2743 : Archive.SparseRat.Exponent 6 := ![5,13,5,0,1,0]

private def ce2744 : Archive.SparseRat.Exponent 6 := ![5,14,5,0,1,0]

private def ce2745 : Archive.SparseRat.Exponent 6 := ![4,10,6,0,1,0]

private def ce2746 : Archive.SparseRat.Exponent 6 := ![4,11,6,0,1,0]

private def ce2747 : Archive.SparseRat.Exponent 6 := ![4,12,6,0,1,0]

private def ce2748 : Archive.SparseRat.Exponent 6 := ![4,13,6,0,1,0]

private def ce2749 : Archive.SparseRat.Exponent 6 := ![4,14,6,0,1,0]

private def ce2750 : Archive.SparseRat.Exponent 6 := ![9,4,2,0,2,0]

private def ce2751 : Archive.SparseRat.Exponent 6 := ![9,5,2,0,2,0]

private def ce2752 : Archive.SparseRat.Exponent 6 := ![9,6,2,0,2,0]

private def ce2753 : Archive.SparseRat.Exponent 6 := ![9,7,2,0,2,0]

private def ce2754 : Archive.SparseRat.Exponent 6 := ![9,8,2,0,2,0]

private def ce2755 : Archive.SparseRat.Exponent 6 := ![9,9,2,0,2,0]

private def ce2756 : Archive.SparseRat.Exponent 6 := ![8,5,3,0,2,0]

private def ce2757 : Archive.SparseRat.Exponent 6 := ![8,6,3,0,2,0]

private def ce2758 : Archive.SparseRat.Exponent 6 := ![8,7,3,0,2,0]

private def ce2759 : Archive.SparseRat.Exponent 6 := ![8,8,3,0,2,0]

private def ce2760 : Archive.SparseRat.Exponent 6 := ![8,9,3,0,2,0]

private def ce2761 : Archive.SparseRat.Exponent 6 := ![8,10,3,0,2,0]

private def ce2762 : Archive.SparseRat.Exponent 6 := ![7,6,4,0,2,0]

private def ce2763 : Archive.SparseRat.Exponent 6 := ![7,7,4,0,2,0]

private def ce2764 : Archive.SparseRat.Exponent 6 := ![7,8,4,0,2,0]

private def ce2765 : Archive.SparseRat.Exponent 6 := ![7,9,4,0,2,0]

private def ce2766 : Archive.SparseRat.Exponent 6 := ![7,10,4,0,2,0]

private def ce2767 : Archive.SparseRat.Exponent 6 := ![7,11,4,0,2,0]

private def ce2768 : Archive.SparseRat.Exponent 6 := ![6,7,5,0,2,0]

private def ce2769 : Archive.SparseRat.Exponent 6 := ![6,8,5,0,2,0]

private def ce2770 : Archive.SparseRat.Exponent 6 := ![6,9,5,0,2,0]

private def ce2771 : Archive.SparseRat.Exponent 6 := ![6,10,5,0,2,0]

private def ce2772 : Archive.SparseRat.Exponent 6 := ![6,11,5,0,2,0]

private def ce2773 : Archive.SparseRat.Exponent 6 := ![6,12,5,0,2,0]

private def ce2774 : Archive.SparseRat.Exponent 6 := ![5,8,6,0,2,0]

private def ce2775 : Archive.SparseRat.Exponent 6 := ![5,9,6,0,2,0]

private def ce2776 : Archive.SparseRat.Exponent 6 := ![5,10,6,0,2,0]

private def ce2777 : Archive.SparseRat.Exponent 6 := ![5,11,6,0,2,0]

private def ce2778 : Archive.SparseRat.Exponent 6 := ![5,12,6,0,2,0]

private def ce2779 : Archive.SparseRat.Exponent 6 := ![5,13,6,0,2,0]

private def ce2780 : Archive.SparseRat.Exponent 6 := ![4,9,7,0,2,0]

private def ce2781 : Archive.SparseRat.Exponent 6 := ![4,10,7,0,2,0]

private def ce2782 : Archive.SparseRat.Exponent 6 := ![4,11,7,0,2,0]

private def ce2783 : Archive.SparseRat.Exponent 6 := ![4,12,7,0,2,0]

private def ce2784 : Archive.SparseRat.Exponent 6 := ![4,13,7,0,2,0]

private def ce2785 : Archive.SparseRat.Exponent 6 := ![3,10,8,0,2,0]

private def ce2786 : Archive.SparseRat.Exponent 6 := ![3,11,8,0,2,0]

private def ce2787 : Archive.SparseRat.Exponent 6 := ![3,12,8,0,2,0]

private def ce2788 : Archive.SparseRat.Exponent 6 := ![3,13,8,0,2,0]

private def ce2789 : Archive.SparseRat.Exponent 6 := ![9,3,3,0,3,0]

private def ce2790 : Archive.SparseRat.Exponent 6 := ![9,4,3,0,3,0]

private def ce2791 : Archive.SparseRat.Exponent 6 := ![9,5,3,0,3,0]

private def ce2792 : Archive.SparseRat.Exponent 6 := ![9,6,3,0,3,0]

private def ce2793 : Archive.SparseRat.Exponent 6 := ![9,7,3,0,3,0]

private def ce2794 : Archive.SparseRat.Exponent 6 := ![9,8,3,0,3,0]

private def ce2795 : Archive.SparseRat.Exponent 6 := ![8,4,4,0,3,0]

private def ce2796 : Archive.SparseRat.Exponent 6 := ![8,5,4,0,3,0]

private def ce2797 : Archive.SparseRat.Exponent 6 := ![8,6,4,0,3,0]

private def ce2798 : Archive.SparseRat.Exponent 6 := ![8,7,4,0,3,0]

private def ce2799 : Archive.SparseRat.Exponent 6 := ![8,8,4,0,3,0]

private def ce2800 : Archive.SparseRat.Exponent 6 := ![8,9,4,0,3,0]

private def ce2801 : Archive.SparseRat.Exponent 6 := ![7,5,5,0,3,0]

private def ce2802 : Archive.SparseRat.Exponent 6 := ![7,6,5,0,3,0]

private def ce2803 : Archive.SparseRat.Exponent 6 := ![7,7,5,0,3,0]

private def ce2804 : Archive.SparseRat.Exponent 6 := ![7,8,5,0,3,0]

private def ce2805 : Archive.SparseRat.Exponent 6 := ![7,9,5,0,3,0]

private def ce2806 : Archive.SparseRat.Exponent 6 := ![7,10,5,0,3,0]

private def ce2807 : Archive.SparseRat.Exponent 6 := ![6,6,6,0,3,0]

private def ce2808 : Archive.SparseRat.Exponent 6 := ![6,7,6,0,3,0]

private def ce2809 : Archive.SparseRat.Exponent 6 := ![6,8,6,0,3,0]

private def ce2810 : Archive.SparseRat.Exponent 6 := ![6,9,6,0,3,0]

private def ce2811 : Archive.SparseRat.Exponent 6 := ![6,10,6,0,3,0]

private def ce2812 : Archive.SparseRat.Exponent 6 := ![6,11,6,0,3,0]

private def ce2813 : Archive.SparseRat.Exponent 6 := ![5,7,7,0,3,0]

private def ce2814 : Archive.SparseRat.Exponent 6 := ![5,8,7,0,3,0]

private def ce2815 : Archive.SparseRat.Exponent 6 := ![5,9,7,0,3,0]

private def ce2816 : Archive.SparseRat.Exponent 6 := ![5,10,7,0,3,0]

private def ce2817 : Archive.SparseRat.Exponent 6 := ![5,11,7,0,3,0]

private def ce2818 : Archive.SparseRat.Exponent 6 := ![5,12,7,0,3,0]

private def ce2819 : Archive.SparseRat.Exponent 6 := ![4,8,8,0,3,0]

private def ce2820 : Archive.SparseRat.Exponent 6 := ![4,9,8,0,3,0]

private def ce2821 : Archive.SparseRat.Exponent 6 := ![4,10,8,0,3,0]

private def ce2822 : Archive.SparseRat.Exponent 6 := ![4,11,8,0,3,0]

private def ce2823 : Archive.SparseRat.Exponent 6 := ![4,12,8,0,3,0]

private def ce2824 : Archive.SparseRat.Exponent 6 := ![3,9,9,0,3,0]

private def ce2825 : Archive.SparseRat.Exponent 6 := ![3,10,9,0,3,0]

private def ce2826 : Archive.SparseRat.Exponent 6 := ![3,11,9,0,3,0]

private def ce2827 : Archive.SparseRat.Exponent 6 := ![3,12,9,0,3,0]

private def ce2828 : Archive.SparseRat.Exponent 6 := ![2,10,10,0,3,0]

private def ce2829 : Archive.SparseRat.Exponent 6 := ![2,11,10,0,3,0]

private def ce2830 : Archive.SparseRat.Exponent 6 := ![2,12,10,0,3,0]

private def ce2831 : Archive.SparseRat.Exponent 6 := ![9,2,4,0,4,0]

private def ce2832 : Archive.SparseRat.Exponent 6 := ![9,3,4,0,4,0]

private def ce2833 : Archive.SparseRat.Exponent 6 := ![9,4,4,0,4,0]

private def ce2834 : Archive.SparseRat.Exponent 6 := ![9,5,4,0,4,0]

private def ce2835 : Archive.SparseRat.Exponent 6 := ![9,6,4,0,4,0]

private def ce2836 : Archive.SparseRat.Exponent 6 := ![9,7,4,0,4,0]

private def ce2837 : Archive.SparseRat.Exponent 6 := ![8,3,5,0,4,0]

private def ce2838 : Archive.SparseRat.Exponent 6 := ![8,4,5,0,4,0]

private def ce2839 : Archive.SparseRat.Exponent 6 := ![8,5,5,0,4,0]

private def ce2840 : Archive.SparseRat.Exponent 6 := ![8,6,5,0,4,0]

private def ce2841 : Archive.SparseRat.Exponent 6 := ![8,7,5,0,4,0]

private def ce2842 : Archive.SparseRat.Exponent 6 := ![8,8,5,0,4,0]

private def ce2843 : Archive.SparseRat.Exponent 6 := ![7,4,6,0,4,0]

private def ce2844 : Archive.SparseRat.Exponent 6 := ![7,5,6,0,4,0]

private def ce2845 : Archive.SparseRat.Exponent 6 := ![7,6,6,0,4,0]

private def ce2846 : Archive.SparseRat.Exponent 6 := ![7,7,6,0,4,0]

private def ce2847 : Archive.SparseRat.Exponent 6 := ![7,8,6,0,4,0]

private def ce2848 : Archive.SparseRat.Exponent 6 := ![7,9,6,0,4,0]

private def ce2849 : Archive.SparseRat.Exponent 6 := ![6,5,7,0,4,0]

private def ce2850 : Archive.SparseRat.Exponent 6 := ![6,6,7,0,4,0]

private def ce2851 : Archive.SparseRat.Exponent 6 := ![6,7,7,0,4,0]

private def ce2852 : Archive.SparseRat.Exponent 6 := ![6,8,7,0,4,0]

private def ce2853 : Archive.SparseRat.Exponent 6 := ![6,9,7,0,4,0]

private def ce2854 : Archive.SparseRat.Exponent 6 := ![6,10,7,0,4,0]

private def ce2855 : Archive.SparseRat.Exponent 6 := ![5,6,8,0,4,0]

private def ce2856 : Archive.SparseRat.Exponent 6 := ![5,7,8,0,4,0]

private def ce2857 : Archive.SparseRat.Exponent 6 := ![5,8,8,0,4,0]

private def ce2858 : Archive.SparseRat.Exponent 6 := ![5,9,8,0,4,0]

private def ce2859 : Archive.SparseRat.Exponent 6 := ![5,10,8,0,4,0]

private def ce2860 : Archive.SparseRat.Exponent 6 := ![5,11,8,0,4,0]

private def ce2861 : Archive.SparseRat.Exponent 6 := ![4,7,9,0,4,0]

private def ce2862 : Archive.SparseRat.Exponent 6 := ![4,8,9,0,4,0]

private def ce2863 : Archive.SparseRat.Exponent 6 := ![4,9,9,0,4,0]

private def ce2864 : Archive.SparseRat.Exponent 6 := ![4,10,9,0,4,0]

private def ce2865 : Archive.SparseRat.Exponent 6 := ![4,11,9,0,4,0]

private def ce2866 : Archive.SparseRat.Exponent 6 := ![3,8,10,0,4,0]

private def ce2867 : Archive.SparseRat.Exponent 6 := ![3,9,10,0,4,0]

private def ce2868 : Archive.SparseRat.Exponent 6 := ![3,10,10,0,4,0]

private def ce2869 : Archive.SparseRat.Exponent 6 := ![3,11,10,0,4,0]

private def ce2870 : Archive.SparseRat.Exponent 6 := ![2,9,11,0,4,0]

private def ce2871 : Archive.SparseRat.Exponent 6 := ![2,10,11,0,4,0]

private def ce2872 : Archive.SparseRat.Exponent 6 := ![2,11,11,0,4,0]

private def ce2873 : Archive.SparseRat.Exponent 6 := ![1,10,12,0,4,0]

private def ce2874 : Archive.SparseRat.Exponent 6 := ![1,11,12,0,4,0]

private def ce2875 : Archive.SparseRat.Exponent 6 := ![9,1,5,0,5,0]

private def ce2876 : Archive.SparseRat.Exponent 6 := ![9,2,5,0,5,0]

private def ce2877 : Archive.SparseRat.Exponent 6 := ![9,3,5,0,5,0]

private def ce2878 : Archive.SparseRat.Exponent 6 := ![9,4,5,0,5,0]

private def ce2879 : Archive.SparseRat.Exponent 6 := ![9,5,5,0,5,0]

private def ce2880 : Archive.SparseRat.Exponent 6 := ![9,6,5,0,5,0]

private def ce2881 : Archive.SparseRat.Exponent 6 := ![8,2,6,0,5,0]

private def ce2882 : Archive.SparseRat.Exponent 6 := ![8,3,6,0,5,0]

private def ce2883 : Archive.SparseRat.Exponent 6 := ![8,4,6,0,5,0]

private def ce2884 : Archive.SparseRat.Exponent 6 := ![8,5,6,0,5,0]

private def ce2885 : Archive.SparseRat.Exponent 6 := ![8,6,6,0,5,0]

private def ce2886 : Archive.SparseRat.Exponent 6 := ![8,7,6,0,5,0]

private def ce2887 : Archive.SparseRat.Exponent 6 := ![7,3,7,0,5,0]

private def ce2888 : Archive.SparseRat.Exponent 6 := ![7,4,7,0,5,0]

private def ce2889 : Archive.SparseRat.Exponent 6 := ![7,5,7,0,5,0]

private def ce2890 : Archive.SparseRat.Exponent 6 := ![7,6,7,0,5,0]

private def ce2891 : Archive.SparseRat.Exponent 6 := ![7,7,7,0,5,0]

private def ce2892 : Archive.SparseRat.Exponent 6 := ![7,8,7,0,5,0]

private def ce2893 : Archive.SparseRat.Exponent 6 := ![6,4,8,0,5,0]

private def ce2894 : Archive.SparseRat.Exponent 6 := ![6,5,8,0,5,0]

private def ce2895 : Archive.SparseRat.Exponent 6 := ![6,6,8,0,5,0]

private def ce2896 : Archive.SparseRat.Exponent 6 := ![6,7,8,0,5,0]

private def ce2897 : Archive.SparseRat.Exponent 6 := ![6,8,8,0,5,0]

private def ce2898 : Archive.SparseRat.Exponent 6 := ![6,9,8,0,5,0]

private def ce2899 : Archive.SparseRat.Exponent 6 := ![5,5,9,0,5,0]

private def ce2900 : Archive.SparseRat.Exponent 6 := ![5,6,9,0,5,0]

private def ce2901 : Archive.SparseRat.Exponent 6 := ![5,7,9,0,5,0]

private def ce2902 : Archive.SparseRat.Exponent 6 := ![5,8,9,0,5,0]

private def ce2903 : Archive.SparseRat.Exponent 6 := ![5,9,9,0,5,0]

private def ce2904 : Archive.SparseRat.Exponent 6 := ![5,10,9,0,5,0]

private def ce2905 : Archive.SparseRat.Exponent 6 := ![4,6,10,0,5,0]

private def ce2906 : Archive.SparseRat.Exponent 6 := ![4,7,10,0,5,0]

private def ce2907 : Archive.SparseRat.Exponent 6 := ![4,8,10,0,5,0]

private def ce2908 : Archive.SparseRat.Exponent 6 := ![4,9,10,0,5,0]

private def ce2909 : Archive.SparseRat.Exponent 6 := ![4,10,10,0,5,0]

private def ce2910 : Archive.SparseRat.Exponent 6 := ![3,7,11,0,5,0]

private def ce2911 : Archive.SparseRat.Exponent 6 := ![3,8,11,0,5,0]

private def ce2912 : Archive.SparseRat.Exponent 6 := ![3,9,11,0,5,0]

private def ce2913 : Archive.SparseRat.Exponent 6 := ![3,10,11,0,5,0]

private def ce2914 : Archive.SparseRat.Exponent 6 := ![2,8,12,0,5,0]

private def ce2915 : Archive.SparseRat.Exponent 6 := ![2,9,12,0,5,0]

private def ce2916 : Archive.SparseRat.Exponent 6 := ![2,10,12,0,5,0]

private def ce2917 : Archive.SparseRat.Exponent 6 := ![1,9,13,0,5,0]

private def ce2918 : Archive.SparseRat.Exponent 6 := ![1,10,13,0,5,0]

private def ce2919 : Archive.SparseRat.Exponent 6 := ![9,5,0,2,0,0]

private def ce2920 : Archive.SparseRat.Exponent 6 := ![8,6,1,2,0,0]

private def ce2921 : Archive.SparseRat.Exponent 6 := ![7,7,2,2,0,0]

private def ce2922 : Archive.SparseRat.Exponent 6 := ![6,8,3,2,0,0]

private def ce2923 : Archive.SparseRat.Exponent 6 := ![5,9,4,2,0,0]

private def ce2924 : Archive.SparseRat.Exponent 6 := ![9,4,1,2,1,0]

private def ce2925 : Archive.SparseRat.Exponent 6 := ![8,5,2,2,1,0]

private def ce2926 : Archive.SparseRat.Exponent 6 := ![7,6,3,2,1,0]

private def ce2927 : Archive.SparseRat.Exponent 6 := ![6,7,4,2,1,0]

private def ce2928 : Archive.SparseRat.Exponent 6 := ![5,8,5,2,1,0]

private def ce2929 : Archive.SparseRat.Exponent 6 := ![4,9,6,2,1,0]

private def ce2930 : Archive.SparseRat.Exponent 6 := ![9,3,2,2,2,0]

private def ce2931 : Archive.SparseRat.Exponent 6 := ![8,4,3,2,2,0]

private def ce2932 : Archive.SparseRat.Exponent 6 := ![7,5,4,2,2,0]

private def ce2933 : Archive.SparseRat.Exponent 6 := ![6,6,5,2,2,0]

private def ce2934 : Archive.SparseRat.Exponent 6 := ![5,7,6,2,2,0]

private def ce2935 : Archive.SparseRat.Exponent 6 := ![4,8,7,2,2,0]

private def ce2936 : Archive.SparseRat.Exponent 6 := ![3,9,8,2,2,0]

private def ce2937 : Archive.SparseRat.Exponent 6 := ![9,2,3,2,3,0]

private def ce2938 : Archive.SparseRat.Exponent 6 := ![8,3,4,2,3,0]

private def ce2939 : Archive.SparseRat.Exponent 6 := ![7,4,5,2,3,0]

private def ce2940 : Archive.SparseRat.Exponent 6 := ![6,5,6,2,3,0]

private def ce2941 : Archive.SparseRat.Exponent 6 := ![5,6,7,2,3,0]

private def ce2942 : Archive.SparseRat.Exponent 6 := ![4,7,8,2,3,0]

private def ce2943 : Archive.SparseRat.Exponent 6 := ![3,8,9,2,3,0]

private def ce2944 : Archive.SparseRat.Exponent 6 := ![2,9,10,2,3,0]

private def ce2945 : Archive.SparseRat.Exponent 6 := ![9,1,4,2,4,0]

private def ce2946 : Archive.SparseRat.Exponent 6 := ![8,2,5,2,4,0]

private def ce2947 : Archive.SparseRat.Exponent 6 := ![7,3,6,2,4,0]

private def ce2948 : Archive.SparseRat.Exponent 6 := ![6,4,7,2,4,0]

private def ce2949 : Archive.SparseRat.Exponent 6 := ![5,5,8,2,4,0]

private def ce2950 : Archive.SparseRat.Exponent 6 := ![4,6,9,2,4,0]

private def ce2951 : Archive.SparseRat.Exponent 6 := ![3,7,10,2,4,0]

private def ce2952 : Archive.SparseRat.Exponent 6 := ![2,8,11,2,4,0]

private def ce2953 : Archive.SparseRat.Exponent 6 := ![1,9,12,2,4,0]

private def ce2954 : Archive.SparseRat.Exponent 6 := ![9,0,5,2,5,0]

private def ce2955 : Archive.SparseRat.Exponent 6 := ![8,1,6,2,5,0]

private def ce2956 : Archive.SparseRat.Exponent 6 := ![7,2,7,2,5,0]

private def ce2957 : Archive.SparseRat.Exponent 6 := ![6,3,8,2,5,0]

private def ce2958 : Archive.SparseRat.Exponent 6 := ![5,4,9,2,5,0]

private def ce2959 : Archive.SparseRat.Exponent 6 := ![4,5,10,2,5,0]

private def ce2960 : Archive.SparseRat.Exponent 6 := ![3,6,11,2,5,0]

private def ce2961 : Archive.SparseRat.Exponent 6 := ![2,7,12,2,5,0]

private def ce2962 : Archive.SparseRat.Exponent 6 := ![1,8,13,2,5,0]

private def ce2963 : Archive.SparseRat.Exponent 6 := ![9,6,0,3,0,0]

private def ce2964 : Archive.SparseRat.Exponent 6 := ![9,7,0,3,0,0]

private def ce2965 : Archive.SparseRat.Exponent 6 := ![9,8,0,3,0,0]

private def ce2966 : Archive.SparseRat.Exponent 6 := ![9,9,0,3,0,0]

private def ce2967 : Archive.SparseRat.Exponent 6 := ![9,10,0,3,0,0]

private def ce2968 : Archive.SparseRat.Exponent 6 := ![9,11,0,3,0,0]

private def ce2969 : Archive.SparseRat.Exponent 6 := ![8,7,1,3,0,0]

private def ce2970 : Archive.SparseRat.Exponent 6 := ![8,8,1,3,0,0]

private def ce2971 : Archive.SparseRat.Exponent 6 := ![8,9,1,3,0,0]

private def ce2972 : Archive.SparseRat.Exponent 6 := ![8,10,1,3,0,0]

private def ce2973 : Archive.SparseRat.Exponent 6 := ![8,11,1,3,0,0]

private def ce2974 : Archive.SparseRat.Exponent 6 := ![8,12,1,3,0,0]

private def ce2975 : Archive.SparseRat.Exponent 6 := ![7,8,2,3,0,0]

private def ce2976 : Archive.SparseRat.Exponent 6 := ![7,9,2,3,0,0]

private def ce2977 : Archive.SparseRat.Exponent 6 := ![7,10,2,3,0,0]

private def ce2978 : Archive.SparseRat.Exponent 6 := ![7,11,2,3,0,0]

private def ce2979 : Archive.SparseRat.Exponent 6 := ![7,12,2,3,0,0]

private def ce2980 : Archive.SparseRat.Exponent 6 := ![7,13,2,3,0,0]

private def ce2981 : Archive.SparseRat.Exponent 6 := ![6,9,3,3,0,0]

private def ce2982 : Archive.SparseRat.Exponent 6 := ![6,10,3,3,0,0]

private def ce2983 : Archive.SparseRat.Exponent 6 := ![6,11,3,3,0,0]

private def ce2984 : Archive.SparseRat.Exponent 6 := ![6,12,3,3,0,0]

private def ce2985 : Archive.SparseRat.Exponent 6 := ![6,13,3,3,0,0]

private def ce2986 : Archive.SparseRat.Exponent 6 := ![6,14,3,3,0,0]

private def ce2987 : Archive.SparseRat.Exponent 6 := ![5,10,4,3,0,0]

private def ce2988 : Archive.SparseRat.Exponent 6 := ![5,11,4,3,0,0]

private def ce2989 : Archive.SparseRat.Exponent 6 := ![5,12,4,3,0,0]

private def ce2990 : Archive.SparseRat.Exponent 6 := ![5,13,4,3,0,0]

private def ce2991 : Archive.SparseRat.Exponent 6 := ![5,14,4,3,0,0]

private def ce2992 : Archive.SparseRat.Exponent 6 := ![5,15,4,3,0,0]

private def ce2993 : Archive.SparseRat.Exponent 6 := ![9,5,1,3,1,0]

private def ce2994 : Archive.SparseRat.Exponent 6 := ![9,6,1,3,1,0]

private def ce2995 : Archive.SparseRat.Exponent 6 := ![9,7,1,3,1,0]

private def ce2996 : Archive.SparseRat.Exponent 6 := ![9,8,1,3,1,0]

private def ce2997 : Archive.SparseRat.Exponent 6 := ![9,9,1,3,1,0]

private def ce2998 : Archive.SparseRat.Exponent 6 := ![9,10,1,3,1,0]

private def ce2999 : Archive.SparseRat.Exponent 6 := ![8,6,2,3,1,0]

private def ce3000 : Archive.SparseRat.Exponent 6 := ![8,7,2,3,1,0]

private def ce3001 : Archive.SparseRat.Exponent 6 := ![8,8,2,3,1,0]

private def ce3002 : Archive.SparseRat.Exponent 6 := ![8,9,2,3,1,0]

private def ce3003 : Archive.SparseRat.Exponent 6 := ![8,10,2,3,1,0]

private def ce3004 : Archive.SparseRat.Exponent 6 := ![8,11,2,3,1,0]

private def ce3005 : Archive.SparseRat.Exponent 6 := ![7,7,3,3,1,0]

private def ce3006 : Archive.SparseRat.Exponent 6 := ![7,8,3,3,1,0]

private def ce3007 : Archive.SparseRat.Exponent 6 := ![7,9,3,3,1,0]

private def ce3008 : Archive.SparseRat.Exponent 6 := ![7,10,3,3,1,0]

private def ce3009 : Archive.SparseRat.Exponent 6 := ![7,11,3,3,1,0]

private def ce3010 : Archive.SparseRat.Exponent 6 := ![7,12,3,3,1,0]

private def ce3011 : Archive.SparseRat.Exponent 6 := ![6,8,4,3,1,0]

private def ce3012 : Archive.SparseRat.Exponent 6 := ![6,9,4,3,1,0]

private def ce3013 : Archive.SparseRat.Exponent 6 := ![6,10,4,3,1,0]

private def ce3014 : Archive.SparseRat.Exponent 6 := ![6,11,4,3,1,0]

private def ce3015 : Archive.SparseRat.Exponent 6 := ![6,12,4,3,1,0]

private def ce3016 : Archive.SparseRat.Exponent 6 := ![6,13,4,3,1,0]

private def ce3017 : Archive.SparseRat.Exponent 6 := ![5,9,5,3,1,0]

private def ce3018 : Archive.SparseRat.Exponent 6 := ![5,10,5,3,1,0]

private def ce3019 : Archive.SparseRat.Exponent 6 := ![5,11,5,3,1,0]

private def ce3020 : Archive.SparseRat.Exponent 6 := ![5,12,5,3,1,0]

private def ce3021 : Archive.SparseRat.Exponent 6 := ![5,13,5,3,1,0]

private def ce3022 : Archive.SparseRat.Exponent 6 := ![5,14,5,3,1,0]

private def ce3023 : Archive.SparseRat.Exponent 6 := ![4,10,6,3,1,0]

private def ce3024 : Archive.SparseRat.Exponent 6 := ![4,11,6,3,1,0]

private def ce3025 : Archive.SparseRat.Exponent 6 := ![4,12,6,3,1,0]

private def ce3026 : Archive.SparseRat.Exponent 6 := ![4,13,6,3,1,0]

private def ce3027 : Archive.SparseRat.Exponent 6 := ![4,14,6,3,1,0]

private def ce3028 : Archive.SparseRat.Exponent 6 := ![9,4,2,3,2,0]

private def ce3029 : Archive.SparseRat.Exponent 6 := ![9,5,2,3,2,0]

private def ce3030 : Archive.SparseRat.Exponent 6 := ![9,6,2,3,2,0]

private def ce3031 : Archive.SparseRat.Exponent 6 := ![9,7,2,3,2,0]

private def ce3032 : Archive.SparseRat.Exponent 6 := ![9,8,2,3,2,0]

private def ce3033 : Archive.SparseRat.Exponent 6 := ![9,9,2,3,2,0]

private def ce3034 : Archive.SparseRat.Exponent 6 := ![8,5,3,3,2,0]

private def ce3035 : Archive.SparseRat.Exponent 6 := ![8,6,3,3,2,0]

private def ce3036 : Archive.SparseRat.Exponent 6 := ![8,7,3,3,2,0]

private def ce3037 : Archive.SparseRat.Exponent 6 := ![8,8,3,3,2,0]

private def ce3038 : Archive.SparseRat.Exponent 6 := ![8,9,3,3,2,0]

private def ce3039 : Archive.SparseRat.Exponent 6 := ![8,10,3,3,2,0]

private def ce3040 : Archive.SparseRat.Exponent 6 := ![7,6,4,3,2,0]

private def ce3041 : Archive.SparseRat.Exponent 6 := ![7,7,4,3,2,0]

private def ce3042 : Archive.SparseRat.Exponent 6 := ![7,8,4,3,2,0]

private def ce3043 : Archive.SparseRat.Exponent 6 := ![7,9,4,3,2,0]

private def ce3044 : Archive.SparseRat.Exponent 6 := ![7,10,4,3,2,0]

private def ce3045 : Archive.SparseRat.Exponent 6 := ![7,11,4,3,2,0]

private def ce3046 : Archive.SparseRat.Exponent 6 := ![6,7,5,3,2,0]

private def ce3047 : Archive.SparseRat.Exponent 6 := ![6,8,5,3,2,0]

private def ce3048 : Archive.SparseRat.Exponent 6 := ![6,9,5,3,2,0]

private def ce3049 : Archive.SparseRat.Exponent 6 := ![6,10,5,3,2,0]

private def ce3050 : Archive.SparseRat.Exponent 6 := ![6,11,5,3,2,0]

private def ce3051 : Archive.SparseRat.Exponent 6 := ![6,12,5,3,2,0]

private def ce3052 : Archive.SparseRat.Exponent 6 := ![5,8,6,3,2,0]

private def ce3053 : Archive.SparseRat.Exponent 6 := ![5,9,6,3,2,0]

private def ce3054 : Archive.SparseRat.Exponent 6 := ![5,10,6,3,2,0]

private def ce3055 : Archive.SparseRat.Exponent 6 := ![5,11,6,3,2,0]

private def ce3056 : Archive.SparseRat.Exponent 6 := ![5,12,6,3,2,0]

private def ce3057 : Archive.SparseRat.Exponent 6 := ![5,13,6,3,2,0]

private def ce3058 : Archive.SparseRat.Exponent 6 := ![4,9,7,3,2,0]

private def ce3059 : Archive.SparseRat.Exponent 6 := ![4,10,7,3,2,0]

private def ce3060 : Archive.SparseRat.Exponent 6 := ![4,11,7,3,2,0]

private def ce3061 : Archive.SparseRat.Exponent 6 := ![4,12,7,3,2,0]

private def ce3062 : Archive.SparseRat.Exponent 6 := ![4,13,7,3,2,0]

private def ce3063 : Archive.SparseRat.Exponent 6 := ![3,10,8,3,2,0]

private def ce3064 : Archive.SparseRat.Exponent 6 := ![3,11,8,3,2,0]

private def ce3065 : Archive.SparseRat.Exponent 6 := ![3,12,8,3,2,0]

private def ce3066 : Archive.SparseRat.Exponent 6 := ![3,13,8,3,2,0]

private def ce3067 : Archive.SparseRat.Exponent 6 := ![9,3,3,3,3,0]

private def ce3068 : Archive.SparseRat.Exponent 6 := ![9,4,3,3,3,0]

private def ce3069 : Archive.SparseRat.Exponent 6 := ![9,5,3,3,3,0]

private def ce3070 : Archive.SparseRat.Exponent 6 := ![9,6,3,3,3,0]

private def ce3071 : Archive.SparseRat.Exponent 6 := ![9,7,3,3,3,0]

private def ce3072 : Archive.SparseRat.Exponent 6 := ![9,8,3,3,3,0]

private def ce3073 : Archive.SparseRat.Exponent 6 := ![8,4,4,3,3,0]

private def ce3074 : Archive.SparseRat.Exponent 6 := ![8,5,4,3,3,0]

private def ce3075 : Archive.SparseRat.Exponent 6 := ![8,6,4,3,3,0]

private def ce3076 : Archive.SparseRat.Exponent 6 := ![8,7,4,3,3,0]

private def ce3077 : Archive.SparseRat.Exponent 6 := ![8,8,4,3,3,0]

private def ce3078 : Archive.SparseRat.Exponent 6 := ![8,9,4,3,3,0]

private def ce3079 : Archive.SparseRat.Exponent 6 := ![7,5,5,3,3,0]

private def ce3080 : Archive.SparseRat.Exponent 6 := ![7,6,5,3,3,0]

private def ce3081 : Archive.SparseRat.Exponent 6 := ![7,7,5,3,3,0]

private def ce3082 : Archive.SparseRat.Exponent 6 := ![7,8,5,3,3,0]

private def ce3083 : Archive.SparseRat.Exponent 6 := ![7,9,5,3,3,0]

private def ce3084 : Archive.SparseRat.Exponent 6 := ![7,10,5,3,3,0]

private def ce3085 : Archive.SparseRat.Exponent 6 := ![6,6,6,3,3,0]

private def ce3086 : Archive.SparseRat.Exponent 6 := ![6,7,6,3,3,0]

private def ce3087 : Archive.SparseRat.Exponent 6 := ![6,8,6,3,3,0]

private def ce3088 : Archive.SparseRat.Exponent 6 := ![6,9,6,3,3,0]

private def ce3089 : Archive.SparseRat.Exponent 6 := ![6,10,6,3,3,0]

private def ce3090 : Archive.SparseRat.Exponent 6 := ![6,11,6,3,3,0]

private def ce3091 : Archive.SparseRat.Exponent 6 := ![5,7,7,3,3,0]

private def ce3092 : Archive.SparseRat.Exponent 6 := ![5,8,7,3,3,0]

private def ce3093 : Archive.SparseRat.Exponent 6 := ![5,9,7,3,3,0]

private def ce3094 : Archive.SparseRat.Exponent 6 := ![5,10,7,3,3,0]

private def ce3095 : Archive.SparseRat.Exponent 6 := ![5,11,7,3,3,0]

private def ce3096 : Archive.SparseRat.Exponent 6 := ![5,12,7,3,3,0]

private def ce3097 : Archive.SparseRat.Exponent 6 := ![4,8,8,3,3,0]

private def ce3098 : Archive.SparseRat.Exponent 6 := ![4,9,8,3,3,0]

private def ce3099 : Archive.SparseRat.Exponent 6 := ![4,10,8,3,3,0]

private def ce3100 : Archive.SparseRat.Exponent 6 := ![4,11,8,3,3,0]

private def ce3101 : Archive.SparseRat.Exponent 6 := ![4,12,8,3,3,0]

private def ce3102 : Archive.SparseRat.Exponent 6 := ![3,9,9,3,3,0]

private def ce3103 : Archive.SparseRat.Exponent 6 := ![3,10,9,3,3,0]

private def ce3104 : Archive.SparseRat.Exponent 6 := ![3,11,9,3,3,0]

private def ce3105 : Archive.SparseRat.Exponent 6 := ![3,12,9,3,3,0]

private def ce3106 : Archive.SparseRat.Exponent 6 := ![2,10,10,3,3,0]

private def ce3107 : Archive.SparseRat.Exponent 6 := ![2,11,10,3,3,0]

private def ce3108 : Archive.SparseRat.Exponent 6 := ![2,12,10,3,3,0]

private def ce3109 : Archive.SparseRat.Exponent 6 := ![9,2,4,3,4,0]

private def ce3110 : Archive.SparseRat.Exponent 6 := ![9,3,4,3,4,0]

private def ce3111 : Archive.SparseRat.Exponent 6 := ![9,4,4,3,4,0]

private def ce3112 : Archive.SparseRat.Exponent 6 := ![9,5,4,3,4,0]

private def ce3113 : Archive.SparseRat.Exponent 6 := ![9,6,4,3,4,0]

private def ce3114 : Archive.SparseRat.Exponent 6 := ![9,7,4,3,4,0]

private def ce3115 : Archive.SparseRat.Exponent 6 := ![8,3,5,3,4,0]

private def ce3116 : Archive.SparseRat.Exponent 6 := ![8,4,5,3,4,0]

private def ce3117 : Archive.SparseRat.Exponent 6 := ![8,5,5,3,4,0]

private def ce3118 : Archive.SparseRat.Exponent 6 := ![8,6,5,3,4,0]

private def ce3119 : Archive.SparseRat.Exponent 6 := ![8,7,5,3,4,0]

private def ce3120 : Archive.SparseRat.Exponent 6 := ![8,8,5,3,4,0]

private def ce3121 : Archive.SparseRat.Exponent 6 := ![7,4,6,3,4,0]

private def ce3122 : Archive.SparseRat.Exponent 6 := ![7,5,6,3,4,0]

private def ce3123 : Archive.SparseRat.Exponent 6 := ![7,6,6,3,4,0]

private def ce3124 : Archive.SparseRat.Exponent 6 := ![7,7,6,3,4,0]

private def ce3125 : Archive.SparseRat.Exponent 6 := ![7,8,6,3,4,0]

private def ce3126 : Archive.SparseRat.Exponent 6 := ![7,9,6,3,4,0]

private def ce3127 : Archive.SparseRat.Exponent 6 := ![6,5,7,3,4,0]

private def ce3128 : Archive.SparseRat.Exponent 6 := ![6,6,7,3,4,0]

private def ce3129 : Archive.SparseRat.Exponent 6 := ![6,7,7,3,4,0]

private def ce3130 : Archive.SparseRat.Exponent 6 := ![6,8,7,3,4,0]

private def ce3131 : Archive.SparseRat.Exponent 6 := ![6,9,7,3,4,0]

private def ce3132 : Archive.SparseRat.Exponent 6 := ![6,10,7,3,4,0]

private def ce3133 : Archive.SparseRat.Exponent 6 := ![5,6,8,3,4,0]

private def ce3134 : Archive.SparseRat.Exponent 6 := ![5,7,8,3,4,0]

private def ce3135 : Archive.SparseRat.Exponent 6 := ![5,8,8,3,4,0]

private def ce3136 : Archive.SparseRat.Exponent 6 := ![5,9,8,3,4,0]

private def ce3137 : Archive.SparseRat.Exponent 6 := ![5,10,8,3,4,0]

private def ce3138 : Archive.SparseRat.Exponent 6 := ![5,11,8,3,4,0]

private def ce3139 : Archive.SparseRat.Exponent 6 := ![4,7,9,3,4,0]

private def ce3140 : Archive.SparseRat.Exponent 6 := ![4,8,9,3,4,0]

private def ce3141 : Archive.SparseRat.Exponent 6 := ![4,9,9,3,4,0]

private def ce3142 : Archive.SparseRat.Exponent 6 := ![4,10,9,3,4,0]

private def ce3143 : Archive.SparseRat.Exponent 6 := ![4,11,9,3,4,0]

private def ce3144 : Archive.SparseRat.Exponent 6 := ![3,8,10,3,4,0]

private def ce3145 : Archive.SparseRat.Exponent 6 := ![3,9,10,3,4,0]

private def ce3146 : Archive.SparseRat.Exponent 6 := ![3,10,10,3,4,0]

private def ce3147 : Archive.SparseRat.Exponent 6 := ![3,11,10,3,4,0]

private def ce3148 : Archive.SparseRat.Exponent 6 := ![2,9,11,3,4,0]

private def ce3149 : Archive.SparseRat.Exponent 6 := ![2,10,11,3,4,0]

private def ce3150 : Archive.SparseRat.Exponent 6 := ![2,11,11,3,4,0]

private def ce3151 : Archive.SparseRat.Exponent 6 := ![1,10,12,3,4,0]

private def ce3152 : Archive.SparseRat.Exponent 6 := ![1,11,12,3,4,0]

private def ce3153 : Archive.SparseRat.Exponent 6 := ![9,1,5,3,5,0]

private def ce3154 : Archive.SparseRat.Exponent 6 := ![9,2,5,3,5,0]

private def ce3155 : Archive.SparseRat.Exponent 6 := ![9,3,5,3,5,0]

private def ce3156 : Archive.SparseRat.Exponent 6 := ![9,4,5,3,5,0]

private def ce3157 : Archive.SparseRat.Exponent 6 := ![9,5,5,3,5,0]

private def ce3158 : Archive.SparseRat.Exponent 6 := ![9,6,5,3,5,0]

private def ce3159 : Archive.SparseRat.Exponent 6 := ![8,2,6,3,5,0]

private def ce3160 : Archive.SparseRat.Exponent 6 := ![8,3,6,3,5,0]

private def ce3161 : Archive.SparseRat.Exponent 6 := ![8,4,6,3,5,0]

private def ce3162 : Archive.SparseRat.Exponent 6 := ![8,5,6,3,5,0]

private def ce3163 : Archive.SparseRat.Exponent 6 := ![8,6,6,3,5,0]

private def ce3164 : Archive.SparseRat.Exponent 6 := ![8,7,6,3,5,0]

private def ce3165 : Archive.SparseRat.Exponent 6 := ![7,3,7,3,5,0]

private def ce3166 : Archive.SparseRat.Exponent 6 := ![7,4,7,3,5,0]

private def ce3167 : Archive.SparseRat.Exponent 6 := ![7,5,7,3,5,0]

private def ce3168 : Archive.SparseRat.Exponent 6 := ![7,6,7,3,5,0]

private def ce3169 : Archive.SparseRat.Exponent 6 := ![7,7,7,3,5,0]

private def ce3170 : Archive.SparseRat.Exponent 6 := ![7,8,7,3,5,0]

private def ce3171 : Archive.SparseRat.Exponent 6 := ![6,4,8,3,5,0]

private def ce3172 : Archive.SparseRat.Exponent 6 := ![6,5,8,3,5,0]

private def ce3173 : Archive.SparseRat.Exponent 6 := ![6,6,8,3,5,0]

private def ce3174 : Archive.SparseRat.Exponent 6 := ![6,7,8,3,5,0]

private def ce3175 : Archive.SparseRat.Exponent 6 := ![6,8,8,3,5,0]

private def ce3176 : Archive.SparseRat.Exponent 6 := ![6,9,8,3,5,0]

private def ce3177 : Archive.SparseRat.Exponent 6 := ![5,5,9,3,5,0]

private def ce3178 : Archive.SparseRat.Exponent 6 := ![5,6,9,3,5,0]

private def ce3179 : Archive.SparseRat.Exponent 6 := ![5,7,9,3,5,0]

private def ce3180 : Archive.SparseRat.Exponent 6 := ![5,8,9,3,5,0]

private def ce3181 : Archive.SparseRat.Exponent 6 := ![5,9,9,3,5,0]

private def ce3182 : Archive.SparseRat.Exponent 6 := ![5,10,9,3,5,0]

private def ce3183 : Archive.SparseRat.Exponent 6 := ![4,6,10,3,5,0]

private def ce3184 : Archive.SparseRat.Exponent 6 := ![4,7,10,3,5,0]

private def ce3185 : Archive.SparseRat.Exponent 6 := ![4,8,10,3,5,0]

private def ce3186 : Archive.SparseRat.Exponent 6 := ![4,9,10,3,5,0]

private def ce3187 : Archive.SparseRat.Exponent 6 := ![4,10,10,3,5,0]

private def ce3188 : Archive.SparseRat.Exponent 6 := ![3,7,11,3,5,0]

private def ce3189 : Archive.SparseRat.Exponent 6 := ![3,8,11,3,5,0]

private def ce3190 : Archive.SparseRat.Exponent 6 := ![3,9,11,3,5,0]

private def ce3191 : Archive.SparseRat.Exponent 6 := ![3,10,11,3,5,0]

private def ce3192 : Archive.SparseRat.Exponent 6 := ![2,8,12,3,5,0]

private def ce3193 : Archive.SparseRat.Exponent 6 := ![2,9,12,3,5,0]

private def ce3194 : Archive.SparseRat.Exponent 6 := ![2,10,12,3,5,0]

private def ce3195 : Archive.SparseRat.Exponent 6 := ![1,9,13,3,5,0]

private def ce3196 : Archive.SparseRat.Exponent 6 := ![1,10,13,3,5,0]

private def ce3197 : Archive.SparseRat.Exponent 6 := ![4,3,2,3,0,0]

private def ce3198 : Archive.SparseRat.Exponent 6 := ![3,4,3,3,0,0]

private def ce3199 : Archive.SparseRat.Exponent 6 := ![2,5,4,3,0,0]

private def ce3200 : Archive.SparseRat.Exponent 6 := ![1,6,5,3,0,0]

private def ce3201 : Archive.SparseRat.Exponent 6 := ![0,7,6,3,0,0]

private def ce3202 : Archive.SparseRat.Exponent 6 := ![4,2,3,3,1,0]

private def ce3203 : Archive.SparseRat.Exponent 6 := ![3,3,4,3,1,0]

private def ce3204 : Archive.SparseRat.Exponent 6 := ![2,4,5,3,1,0]

private def ce3205 : Archive.SparseRat.Exponent 6 := ![1,5,6,3,1,0]

private def ce3206 : Archive.SparseRat.Exponent 6 := ![0,6,7,3,1,0]

private def ce3207 : Archive.SparseRat.Exponent 6 := ![4,1,4,3,2,0]

private def ce3208 : Archive.SparseRat.Exponent 6 := ![3,2,5,3,2,0]

private def ce3209 : Archive.SparseRat.Exponent 6 := ![2,3,6,3,2,0]

private def ce3210 : Archive.SparseRat.Exponent 6 := ![1,4,7,3,2,0]

private def ce3211 : Archive.SparseRat.Exponent 6 := ![0,5,8,3,2,0]

private def ce3212 : Archive.SparseRat.Exponent 6 := ![4,3,2,2,0,0]

private def ce3213 : Archive.SparseRat.Exponent 6 := ![3,4,3,2,0,0]

private def ce3214 : Archive.SparseRat.Exponent 6 := ![2,5,4,2,0,0]

private def ce3215 : Archive.SparseRat.Exponent 6 := ![1,6,5,2,0,0]

private def ce3216 : Archive.SparseRat.Exponent 6 := ![0,7,6,2,0,0]

private def ce3217 : Archive.SparseRat.Exponent 6 := ![4,2,3,2,1,0]

private def ce3218 : Archive.SparseRat.Exponent 6 := ![3,3,4,2,1,0]

private def ce3219 : Archive.SparseRat.Exponent 6 := ![2,4,5,2,1,0]

private def ce3220 : Archive.SparseRat.Exponent 6 := ![1,5,6,2,1,0]

private def ce3221 : Archive.SparseRat.Exponent 6 := ![0,6,7,2,1,0]

private def ce3222 : Archive.SparseRat.Exponent 6 := ![4,1,4,2,2,0]

private def ce3223 : Archive.SparseRat.Exponent 6 := ![3,2,5,2,2,0]

private def ce3224 : Archive.SparseRat.Exponent 6 := ![2,3,6,2,2,0]

private def ce3225 : Archive.SparseRat.Exponent 6 := ![1,4,7,2,2,0]

private def ce3226 : Archive.SparseRat.Exponent 6 := ![0,5,8,2,2,0]

private def ce3227 : Archive.SparseRat.Exponent 6 := ![4,0,5,3,3,0]

private def ce3228 : Archive.SparseRat.Exponent 6 := ![3,1,6,3,3,0]

private def ce3229 : Archive.SparseRat.Exponent 6 := ![2,2,7,3,3,0]

private def ce3230 : Archive.SparseRat.Exponent 6 := ![1,3,8,3,3,0]

private def ce3231 : Archive.SparseRat.Exponent 6 := ![0,4,9,3,3,0]

private def ce3232 : Archive.SparseRat.Exponent 6 := ![4,3,2,1,0,0]

private def ce3233 : Archive.SparseRat.Exponent 6 := ![3,4,3,1,0,0]

private def ce3234 : Archive.SparseRat.Exponent 6 := ![2,5,4,1,0,0]

private def ce3235 : Archive.SparseRat.Exponent 6 := ![1,6,5,1,0,0]

private def ce3236 : Archive.SparseRat.Exponent 6 := ![0,7,6,1,0,0]

private def ce3237 : Archive.SparseRat.Exponent 6 := ![4,2,3,1,1,0]

private def ce3238 : Archive.SparseRat.Exponent 6 := ![3,3,4,1,1,0]

private def ce3239 : Archive.SparseRat.Exponent 6 := ![2,4,5,1,1,0]

private def ce3240 : Archive.SparseRat.Exponent 6 := ![1,5,6,1,1,0]

private def ce3241 : Archive.SparseRat.Exponent 6 := ![0,6,7,1,1,0]

private def ce3242 : Archive.SparseRat.Exponent 6 := ![4,1,4,1,2,0]

private def ce3243 : Archive.SparseRat.Exponent 6 := ![3,2,5,1,2,0]

private def ce3244 : Archive.SparseRat.Exponent 6 := ![2,3,6,1,2,0]

private def ce3245 : Archive.SparseRat.Exponent 6 := ![1,4,7,1,2,0]

private def ce3246 : Archive.SparseRat.Exponent 6 := ![0,5,8,1,2,0]

private def ce3247 : Archive.SparseRat.Exponent 6 := ![4,0,5,2,3,0]

private def ce3248 : Archive.SparseRat.Exponent 6 := ![3,1,6,2,3,0]

private def ce3249 : Archive.SparseRat.Exponent 6 := ![2,2,7,2,3,0]

private def ce3250 : Archive.SparseRat.Exponent 6 := ![1,3,8,2,3,0]

private def ce3251 : Archive.SparseRat.Exponent 6 := ![0,4,9,2,3,0]

private def ce3252 : Archive.SparseRat.Exponent 6 := ![4,4,1,0,0,0]

private def ce3253 : Archive.SparseRat.Exponent 6 := ![3,5,2,0,0,0]

private def ce3254 : Archive.SparseRat.Exponent 6 := ![2,6,3,0,0,0]

private def ce3255 : Archive.SparseRat.Exponent 6 := ![1,7,4,0,0,0]

private def ce3256 : Archive.SparseRat.Exponent 6 := ![0,8,5,0,0,0]

private def ce3257 : Archive.SparseRat.Exponent 6 := ![4,4,1,1,0,0]

private def ce3258 : Archive.SparseRat.Exponent 6 := ![3,5,2,1,0,0]

private def ce3259 : Archive.SparseRat.Exponent 6 := ![2,6,3,1,0,0]

private def ce3260 : Archive.SparseRat.Exponent 6 := ![1,7,4,1,0,0]

private def ce3261 : Archive.SparseRat.Exponent 6 := ![0,8,5,1,0,0]

private def ce3262 : Archive.SparseRat.Exponent 6 := ![4,4,1,2,0,0]

private def ce3263 : Archive.SparseRat.Exponent 6 := ![3,5,2,2,0,0]

private def ce3264 : Archive.SparseRat.Exponent 6 := ![2,6,3,2,0,0]

private def ce3265 : Archive.SparseRat.Exponent 6 := ![1,7,4,2,0,0]

private def ce3266 : Archive.SparseRat.Exponent 6 := ![0,8,5,2,0,0]

private def ce3267 : Archive.SparseRat.Exponent 6 := ![4,3,2,0,1,0]

private def ce3268 : Archive.SparseRat.Exponent 6 := ![3,4,3,0,1,0]

private def ce3269 : Archive.SparseRat.Exponent 6 := ![2,5,4,0,1,0]

private def ce3270 : Archive.SparseRat.Exponent 6 := ![1,6,5,0,1,0]

private def ce3271 : Archive.SparseRat.Exponent 6 := ![0,7,6,0,1,0]

private def ce3272 : Archive.SparseRat.Exponent 6 := ![4,3,2,1,1,0]

private def ce3273 : Archive.SparseRat.Exponent 6 := ![3,4,3,1,1,0]

private def ce3274 : Archive.SparseRat.Exponent 6 := ![2,5,4,1,1,0]

private def ce3275 : Archive.SparseRat.Exponent 6 := ![1,6,5,1,1,0]

private def ce3276 : Archive.SparseRat.Exponent 6 := ![0,7,6,1,1,0]

private def ce3277 : Archive.SparseRat.Exponent 6 := ![4,3,2,2,1,0]

private def ce3278 : Archive.SparseRat.Exponent 6 := ![3,4,3,2,1,0]

private def ce3279 : Archive.SparseRat.Exponent 6 := ![2,5,4,2,1,0]

private def ce3280 : Archive.SparseRat.Exponent 6 := ![1,6,5,2,1,0]

private def ce3281 : Archive.SparseRat.Exponent 6 := ![0,7,6,2,1,0]

private def ce3282 : Archive.SparseRat.Exponent 6 := ![4,2,3,0,2,0]

private def ce3283 : Archive.SparseRat.Exponent 6 := ![3,3,4,0,2,0]

private def ce3284 : Archive.SparseRat.Exponent 6 := ![2,4,5,0,2,0]

private def ce3285 : Archive.SparseRat.Exponent 6 := ![1,5,6,0,2,0]

private def ce3286 : Archive.SparseRat.Exponent 6 := ![0,6,7,0,2,0]

private def ce3287 : Archive.SparseRat.Exponent 6 := ![4,2,3,1,2,0]

private def ce3288 : Archive.SparseRat.Exponent 6 := ![3,3,4,1,2,0]

private def ce3289 : Archive.SparseRat.Exponent 6 := ![2,4,5,1,2,0]

private def ce3290 : Archive.SparseRat.Exponent 6 := ![1,5,6,1,2,0]

private def ce3291 : Archive.SparseRat.Exponent 6 := ![0,6,7,1,2,0]

private def ce3292 : Archive.SparseRat.Exponent 6 := ![4,2,3,2,2,0]

private def ce3293 : Archive.SparseRat.Exponent 6 := ![3,3,4,2,2,0]

private def ce3294 : Archive.SparseRat.Exponent 6 := ![2,4,5,2,2,0]

private def ce3295 : Archive.SparseRat.Exponent 6 := ![1,5,6,2,2,0]

private def ce3296 : Archive.SparseRat.Exponent 6 := ![0,6,7,2,2,0]

private def ce3297 : Archive.SparseRat.Exponent 6 := ![4,1,4,1,3,0]

private def ce3298 : Archive.SparseRat.Exponent 6 := ![3,2,5,1,3,0]

private def ce3299 : Archive.SparseRat.Exponent 6 := ![2,3,6,1,3,0]

private def ce3300 : Archive.SparseRat.Exponent 6 := ![1,4,7,1,3,0]

private def ce3301 : Archive.SparseRat.Exponent 6 := ![0,5,8,1,3,0]

private def ce3302 : Archive.SparseRat.Exponent 6 := ![4,1,4,2,3,0]

private def ce3303 : Archive.SparseRat.Exponent 6 := ![3,2,5,2,3,0]

private def ce3304 : Archive.SparseRat.Exponent 6 := ![2,3,6,2,3,0]

private def ce3305 : Archive.SparseRat.Exponent 6 := ![1,4,7,2,3,0]

private def ce3306 : Archive.SparseRat.Exponent 6 := ![0,5,8,2,3,0]

private def ce3307 : Archive.SparseRat.Exponent 6 := ![4,3,2,3,1,0]

private def ce3308 : Archive.SparseRat.Exponent 6 := ![3,4,3,3,1,0]

private def ce3309 : Archive.SparseRat.Exponent 6 := ![2,5,4,3,1,0]

private def ce3310 : Archive.SparseRat.Exponent 6 := ![1,6,5,3,1,0]

private def ce3311 : Archive.SparseRat.Exponent 6 := ![0,7,6,3,1,0]

private def ce3312 : Archive.SparseRat.Exponent 6 := ![4,2,3,3,2,0]

private def ce3313 : Archive.SparseRat.Exponent 6 := ![3,3,4,3,2,0]

private def ce3314 : Archive.SparseRat.Exponent 6 := ![2,4,5,3,2,0]

private def ce3315 : Archive.SparseRat.Exponent 6 := ![1,5,6,3,2,0]

private def ce3316 : Archive.SparseRat.Exponent 6 := ![0,6,7,3,2,0]

private def ce3317 : Archive.SparseRat.Exponent 6 := ![4,1,4,3,3,0]

private def ce3318 : Archive.SparseRat.Exponent 6 := ![3,2,5,3,3,0]

private def ce3319 : Archive.SparseRat.Exponent 6 := ![2,3,6,3,3,0]

private def ce3320 : Archive.SparseRat.Exponent 6 := ![1,4,7,3,3,0]

private def ce3321 : Archive.SparseRat.Exponent 6 := ![0,5,8,3,3,0]

private def ce3322 : Archive.SparseRat.Exponent 6 := ![4,4,1,3,0,0]

private def ce3323 : Archive.SparseRat.Exponent 6 := ![3,5,2,3,0,0]

private def ce3324 : Archive.SparseRat.Exponent 6 := ![2,6,3,3,0,0]

private def ce3325 : Archive.SparseRat.Exponent 6 := ![1,7,4,3,0,0]

private def ce3326 : Archive.SparseRat.Exponent 6 := ![0,8,5,3,0,0]

private def ce3327 : Archive.SparseRat.Exponent 6 := ![4,5,0,0,0,0]

private def ce3328 : Archive.SparseRat.Exponent 6 := ![3,6,1,0,0,0]

private def ce3329 : Archive.SparseRat.Exponent 6 := ![2,7,2,0,0,0]

private def ce3330 : Archive.SparseRat.Exponent 6 := ![1,8,3,0,0,0]

private def ce3331 : Archive.SparseRat.Exponent 6 := ![0,9,4,0,0,0]

private def ce3332 : Archive.SparseRat.Exponent 6 := ![4,5,0,1,0,0]

private def ce3333 : Archive.SparseRat.Exponent 6 := ![3,6,1,1,0,0]

private def ce3334 : Archive.SparseRat.Exponent 6 := ![2,7,2,1,0,0]

private def ce3335 : Archive.SparseRat.Exponent 6 := ![1,8,3,1,0,0]

private def ce3336 : Archive.SparseRat.Exponent 6 := ![0,9,4,1,0,0]

private def ce3337 : Archive.SparseRat.Exponent 6 := ![4,5,0,2,0,0]

private def ce3338 : Archive.SparseRat.Exponent 6 := ![3,6,1,2,0,0]

private def ce3339 : Archive.SparseRat.Exponent 6 := ![2,7,2,2,0,0]

private def ce3340 : Archive.SparseRat.Exponent 6 := ![1,8,3,2,0,0]

private def ce3341 : Archive.SparseRat.Exponent 6 := ![0,9,4,2,0,0]

private def ce3342 : Archive.SparseRat.Exponent 6 := ![4,4,1,0,1,0]

private def ce3343 : Archive.SparseRat.Exponent 6 := ![3,5,2,0,1,0]

private def ce3344 : Archive.SparseRat.Exponent 6 := ![2,6,3,0,1,0]

private def ce3345 : Archive.SparseRat.Exponent 6 := ![1,7,4,0,1,0]

private def ce3346 : Archive.SparseRat.Exponent 6 := ![0,8,5,0,1,0]

private def ce3347 : Archive.SparseRat.Exponent 6 := ![4,4,1,1,1,0]

private def ce3348 : Archive.SparseRat.Exponent 6 := ![3,5,2,1,1,0]

private def ce3349 : Archive.SparseRat.Exponent 6 := ![2,6,3,1,1,0]

private def ce3350 : Archive.SparseRat.Exponent 6 := ![1,7,4,1,1,0]

private def ce3351 : Archive.SparseRat.Exponent 6 := ![0,8,5,1,1,0]

private def ce3352 : Archive.SparseRat.Exponent 6 := ![4,4,1,2,1,0]

private def ce3353 : Archive.SparseRat.Exponent 6 := ![3,5,2,2,1,0]

private def ce3354 : Archive.SparseRat.Exponent 6 := ![2,6,3,2,1,0]

private def ce3355 : Archive.SparseRat.Exponent 6 := ![1,7,4,2,1,0]

private def ce3356 : Archive.SparseRat.Exponent 6 := ![0,8,5,2,1,0]

private def ce3357 : Archive.SparseRat.Exponent 6 := ![4,3,2,0,2,0]

private def ce3358 : Archive.SparseRat.Exponent 6 := ![3,4,3,0,2,0]

private def ce3359 : Archive.SparseRat.Exponent 6 := ![2,5,4,0,2,0]

private def ce3360 : Archive.SparseRat.Exponent 6 := ![1,6,5,0,2,0]

private def ce3361 : Archive.SparseRat.Exponent 6 := ![0,7,6,0,2,0]

private def ce3362 : Archive.SparseRat.Exponent 6 := ![4,3,2,1,2,0]

private def ce3363 : Archive.SparseRat.Exponent 6 := ![3,4,3,1,2,0]

private def ce3364 : Archive.SparseRat.Exponent 6 := ![2,5,4,1,2,0]

private def ce3365 : Archive.SparseRat.Exponent 6 := ![1,6,5,1,2,0]

private def ce3366 : Archive.SparseRat.Exponent 6 := ![0,7,6,1,2,0]

private def ce3367 : Archive.SparseRat.Exponent 6 := ![4,3,2,2,2,0]

private def ce3368 : Archive.SparseRat.Exponent 6 := ![3,4,3,2,2,0]

private def ce3369 : Archive.SparseRat.Exponent 6 := ![2,5,4,2,2,0]

private def ce3370 : Archive.SparseRat.Exponent 6 := ![1,6,5,2,2,0]

private def ce3371 : Archive.SparseRat.Exponent 6 := ![0,7,6,2,2,0]

private def ce3372 : Archive.SparseRat.Exponent 6 := ![4,2,3,1,3,0]

private def ce3373 : Archive.SparseRat.Exponent 6 := ![3,3,4,1,3,0]

private def ce3374 : Archive.SparseRat.Exponent 6 := ![2,4,5,1,3,0]

private def ce3375 : Archive.SparseRat.Exponent 6 := ![1,5,6,1,3,0]

private def ce3376 : Archive.SparseRat.Exponent 6 := ![0,6,7,1,3,0]

private def ce3377 : Archive.SparseRat.Exponent 6 := ![4,2,3,2,3,0]

private def ce3378 : Archive.SparseRat.Exponent 6 := ![3,3,4,2,3,0]

private def ce3379 : Archive.SparseRat.Exponent 6 := ![2,4,5,2,3,0]

private def ce3380 : Archive.SparseRat.Exponent 6 := ![1,5,6,2,3,0]

private def ce3381 : Archive.SparseRat.Exponent 6 := ![0,6,7,2,3,0]

private def ce3382 : Archive.SparseRat.Exponent 6 := ![7,6,3,0,2,0]

private def ce3383 : Archive.SparseRat.Exponent 6 := ![7,7,3,0,2,0]

private def ce3384 : Archive.SparseRat.Exponent 6 := ![7,8,3,0,2,0]

private def ce3385 : Archive.SparseRat.Exponent 6 := ![7,9,3,0,2,0]

private def ce3386 : Archive.SparseRat.Exponent 6 := ![6,8,4,0,2,0]

private def ce3387 : Archive.SparseRat.Exponent 6 := ![6,9,4,0,2,0]

private def ce3388 : Archive.SparseRat.Exponent 6 := ![6,10,4,0,2,0]

private def ce3389 : Archive.SparseRat.Exponent 6 := ![5,9,5,0,2,0]

private def ce3390 : Archive.SparseRat.Exponent 6 := ![5,10,5,0,2,0]

private def ce3391 : Archive.SparseRat.Exponent 6 := ![5,11,5,0,2,0]

private def ce3392 : Archive.SparseRat.Exponent 6 := ![4,10,6,0,2,0]

private def ce3393 : Archive.SparseRat.Exponent 6 := ![4,11,6,0,2,0]

private def ce3394 : Archive.SparseRat.Exponent 6 := ![4,12,6,0,2,0]

private def ce3395 : Archive.SparseRat.Exponent 6 := ![3,10,7,0,2,0]

private def ce3396 : Archive.SparseRat.Exponent 6 := ![3,11,7,0,2,0]

private def ce3397 : Archive.SparseRat.Exponent 6 := ![3,12,7,0,2,0]

private def ce3398 : Archive.SparseRat.Exponent 6 := ![3,13,7,0,2,0]

private def ce3399 : Archive.SparseRat.Exponent 6 := ![7,5,3,0,3,0]

private def ce3400 : Archive.SparseRat.Exponent 6 := ![7,6,3,0,3,0]

private def ce3401 : Archive.SparseRat.Exponent 6 := ![7,7,3,0,3,0]

private def ce3402 : Archive.SparseRat.Exponent 6 := ![7,8,3,0,3,0]

private def ce3403 : Archive.SparseRat.Exponent 6 := ![7,5,4,0,3,0]

private def ce3404 : Archive.SparseRat.Exponent 6 := ![7,6,4,0,3,0]

private def ce3405 : Archive.SparseRat.Exponent 6 := ![7,7,4,0,3,0]

private def ce3406 : Archive.SparseRat.Exponent 6 := ![6,8,4,0,3,0]

private def ce3407 : Archive.SparseRat.Exponent 6 := ![7,8,4,0,3,0]

private def ce3408 : Archive.SparseRat.Exponent 6 := ![6,9,4,0,3,0]

private def ce3409 : Archive.SparseRat.Exponent 6 := ![6,7,5,0,3,0]

private def ce3410 : Archive.SparseRat.Exponent 6 := ![6,8,5,0,3,0]

private def ce3411 : Archive.SparseRat.Exponent 6 := ![5,9,5,0,3,0]

private def ce3412 : Archive.SparseRat.Exponent 6 := ![6,9,5,0,3,0]

private def ce3413 : Archive.SparseRat.Exponent 6 := ![5,10,5,0,3,0]

private def ce3414 : Archive.SparseRat.Exponent 6 := ![5,8,6,0,3,0]

private def ce3415 : Archive.SparseRat.Exponent 6 := ![5,9,6,0,3,0]

private def ce3416 : Archive.SparseRat.Exponent 6 := ![4,10,6,0,3,0]

private def ce3417 : Archive.SparseRat.Exponent 6 := ![5,10,6,0,3,0]

private def ce3418 : Archive.SparseRat.Exponent 6 := ![4,11,6,0,3,0]

private def ce3419 : Archive.SparseRat.Exponent 6 := ![4,9,7,0,3,0]

private def ce3420 : Archive.SparseRat.Exponent 6 := ![3,10,7,0,3,0]

private def ce3421 : Archive.SparseRat.Exponent 6 := ![4,10,7,0,3,0]

private def ce3422 : Archive.SparseRat.Exponent 6 := ![3,11,7,0,3,0]

private def ce3423 : Archive.SparseRat.Exponent 6 := ![4,11,7,0,3,0]

private def ce3424 : Archive.SparseRat.Exponent 6 := ![3,12,7,0,3,0]

private def ce3425 : Archive.SparseRat.Exponent 6 := ![3,9,8,0,3,0]

private def ce3426 : Archive.SparseRat.Exponent 6 := ![3,10,8,0,3,0]

private def ce3427 : Archive.SparseRat.Exponent 6 := ![3,11,8,0,3,0]

private def ce3428 : Archive.SparseRat.Exponent 6 := ![3,12,8,0,3,0]

private def ce3429 : Archive.SparseRat.Exponent 6 := ![2,10,9,0,3,0]

private def ce3430 : Archive.SparseRat.Exponent 6 := ![2,11,9,0,3,0]

private def ce3431 : Archive.SparseRat.Exponent 6 := ![2,12,9,0,3,0]

private def ce3432 : Archive.SparseRat.Exponent 6 := ![7,5,3,1,3,0]

private def ce3433 : Archive.SparseRat.Exponent 6 := ![7,6,3,1,3,0]

private def ce3434 : Archive.SparseRat.Exponent 6 := ![7,7,3,1,3,0]

private def ce3435 : Archive.SparseRat.Exponent 6 := ![7,8,3,1,3,0]

private def ce3436 : Archive.SparseRat.Exponent 6 := ![6,8,4,1,3,0]

private def ce3437 : Archive.SparseRat.Exponent 6 := ![6,9,4,1,3,0]

private def ce3438 : Archive.SparseRat.Exponent 6 := ![5,9,5,1,3,0]

private def ce3439 : Archive.SparseRat.Exponent 6 := ![5,10,5,1,3,0]

private def ce3440 : Archive.SparseRat.Exponent 6 := ![4,10,6,1,3,0]

private def ce3441 : Archive.SparseRat.Exponent 6 := ![4,11,6,1,3,0]

private def ce3442 : Archive.SparseRat.Exponent 6 := ![3,10,7,1,3,0]

private def ce3443 : Archive.SparseRat.Exponent 6 := ![3,11,7,1,3,0]

private def ce3444 : Archive.SparseRat.Exponent 6 := ![3,12,7,1,3,0]

private def ce3445 : Archive.SparseRat.Exponent 6 := ![7,4,3,0,4,0]

private def ce3446 : Archive.SparseRat.Exponent 6 := ![7,5,3,0,4,0]

private def ce3447 : Archive.SparseRat.Exponent 6 := ![7,6,3,0,4,0]

private def ce3448 : Archive.SparseRat.Exponent 6 := ![7,7,3,0,4,0]

private def ce3449 : Archive.SparseRat.Exponent 6 := ![7,4,4,0,4,0]

private def ce3450 : Archive.SparseRat.Exponent 6 := ![7,5,4,0,4,0]

private def ce3451 : Archive.SparseRat.Exponent 6 := ![7,6,4,0,4,0]

private def ce3452 : Archive.SparseRat.Exponent 6 := ![6,7,4,0,4,0]

private def ce3453 : Archive.SparseRat.Exponent 6 := ![7,7,4,0,4,0]

private def ce3454 : Archive.SparseRat.Exponent 6 := ![6,8,4,0,4,0]

private def ce3455 : Archive.SparseRat.Exponent 6 := ![7,4,5,0,4,0]

private def ce3456 : Archive.SparseRat.Exponent 6 := ![7,5,5,0,4,0]

private def ce3457 : Archive.SparseRat.Exponent 6 := ![7,6,5,0,4,0]

private def ce3458 : Archive.SparseRat.Exponent 6 := ![6,7,5,0,4,0]

private def ce3459 : Archive.SparseRat.Exponent 6 := ![7,7,5,0,4,0]

private def ce3460 : Archive.SparseRat.Exponent 6 := ![5,8,5,0,4,0]

private def ce3461 : Archive.SparseRat.Exponent 6 := ![6,8,5,0,4,0]

private def ce3462 : Archive.SparseRat.Exponent 6 := ![5,9,5,0,4,0]

private def ce3463 : Archive.SparseRat.Exponent 6 := ![6,6,6,0,4,0]

private def ce3464 : Archive.SparseRat.Exponent 6 := ![6,7,6,0,4,0]

private def ce3465 : Archive.SparseRat.Exponent 6 := ![5,8,6,0,4,0]

private def ce3466 : Archive.SparseRat.Exponent 6 := ![6,8,6,0,4,0]

private def ce3467 : Archive.SparseRat.Exponent 6 := ![4,9,6,0,4,0]

private def ce3468 : Archive.SparseRat.Exponent 6 := ![5,9,6,0,4,0]

private def ce3469 : Archive.SparseRat.Exponent 6 := ![4,10,6,0,4,0]

private def ce3470 : Archive.SparseRat.Exponent 6 := ![5,7,7,0,4,0]

private def ce3471 : Archive.SparseRat.Exponent 6 := ![5,8,7,0,4,0]

private def ce3472 : Archive.SparseRat.Exponent 6 := ![3,9,7,0,4,0]

private def ce3473 : Archive.SparseRat.Exponent 6 := ![4,9,7,0,4,0]

private def ce3474 : Archive.SparseRat.Exponent 6 := ![5,9,7,0,4,0]

private def ce3475 : Archive.SparseRat.Exponent 6 := ![3,10,7,0,4,0]

private def ce3476 : Archive.SparseRat.Exponent 6 := ![4,10,7,0,4,0]

private def ce3477 : Archive.SparseRat.Exponent 6 := ![3,11,7,0,4,0]

private def ce3478 : Archive.SparseRat.Exponent 6 := ![4,8,8,0,4,0]

private def ce3479 : Archive.SparseRat.Exponent 6 := ![3,9,8,0,4,0]

private def ce3480 : Archive.SparseRat.Exponent 6 := ![4,9,8,0,4,0]

private def ce3481 : Archive.SparseRat.Exponent 6 := ![3,10,8,0,4,0]

private def ce3482 : Archive.SparseRat.Exponent 6 := ![4,10,8,0,4,0]

private def ce3483 : Archive.SparseRat.Exponent 6 := ![3,11,8,0,4,0]

private def ce3484 : Archive.SparseRat.Exponent 6 := ![3,8,9,0,4,0]

private def ce3485 : Archive.SparseRat.Exponent 6 := ![2,9,9,0,4,0]

private def ce3486 : Archive.SparseRat.Exponent 6 := ![3,9,9,0,4,0]

private def ce3487 : Archive.SparseRat.Exponent 6 := ![2,10,9,0,4,0]

private def ce3488 : Archive.SparseRat.Exponent 6 := ![3,10,9,0,4,0]

private def ce3489 : Archive.SparseRat.Exponent 6 := ![2,11,9,0,4,0]

private def ce3490 : Archive.SparseRat.Exponent 6 := ![3,11,9,0,4,0]

private def ce3491 : Archive.SparseRat.Exponent 6 := ![2,9,10,0,4,0]

private def ce3492 : Archive.SparseRat.Exponent 6 := ![2,10,10,0,4,0]

private def ce3493 : Archive.SparseRat.Exponent 6 := ![2,11,10,0,4,0]

private def ce3494 : Archive.SparseRat.Exponent 6 := ![1,10,11,0,4,0]

private def ce3495 : Archive.SparseRat.Exponent 6 := ![1,11,11,0,4,0]

private def ce3496 : Archive.SparseRat.Exponent 6 := ![7,4,3,1,4,0]

private def ce3497 : Archive.SparseRat.Exponent 6 := ![7,5,3,1,4,0]

private def ce3498 : Archive.SparseRat.Exponent 6 := ![7,6,3,1,4,0]

private def ce3499 : Archive.SparseRat.Exponent 6 := ![7,7,3,1,4,0]

private def ce3500 : Archive.SparseRat.Exponent 6 := ![7,4,4,1,4,0]

private def ce3501 : Archive.SparseRat.Exponent 6 := ![7,5,4,1,4,0]

private def ce3502 : Archive.SparseRat.Exponent 6 := ![7,6,4,1,4,0]

private def ce3503 : Archive.SparseRat.Exponent 6 := ![6,7,4,1,4,0]

private def ce3504 : Archive.SparseRat.Exponent 6 := ![7,7,4,1,4,0]

private def ce3505 : Archive.SparseRat.Exponent 6 := ![6,8,4,1,4,0]

private def ce3506 : Archive.SparseRat.Exponent 6 := ![6,7,5,1,4,0]

private def ce3507 : Archive.SparseRat.Exponent 6 := ![5,8,5,1,4,0]

private def ce3508 : Archive.SparseRat.Exponent 6 := ![6,8,5,1,4,0]

private def ce3509 : Archive.SparseRat.Exponent 6 := ![5,9,5,1,4,0]

private def ce3510 : Archive.SparseRat.Exponent 6 := ![5,8,6,1,4,0]

private def ce3511 : Archive.SparseRat.Exponent 6 := ![4,9,6,1,4,0]

private def ce3512 : Archive.SparseRat.Exponent 6 := ![5,9,6,1,4,0]

private def ce3513 : Archive.SparseRat.Exponent 6 := ![4,10,6,1,4,0]

private def ce3514 : Archive.SparseRat.Exponent 6 := ![3,9,7,1,4,0]

private def ce3515 : Archive.SparseRat.Exponent 6 := ![4,9,7,1,4,0]

private def ce3516 : Archive.SparseRat.Exponent 6 := ![3,10,7,1,4,0]

private def ce3517 : Archive.SparseRat.Exponent 6 := ![4,10,7,1,4,0]

private def ce3518 : Archive.SparseRat.Exponent 6 := ![3,11,7,1,4,0]

private def ce3519 : Archive.SparseRat.Exponent 6 := ![3,9,8,1,4,0]

private def ce3520 : Archive.SparseRat.Exponent 6 := ![3,10,8,1,4,0]

private def ce3521 : Archive.SparseRat.Exponent 6 := ![3,11,8,1,4,0]

private def ce3522 : Archive.SparseRat.Exponent 6 := ![2,9,9,1,4,0]

private def ce3523 : Archive.SparseRat.Exponent 6 := ![2,10,9,1,4,0]

private def ce3524 : Archive.SparseRat.Exponent 6 := ![2,11,9,1,4,0]

private def ce3525 : Archive.SparseRat.Exponent 6 := ![7,3,4,0,5,0]

private def ce3526 : Archive.SparseRat.Exponent 6 := ![7,4,4,0,5,0]

private def ce3527 : Archive.SparseRat.Exponent 6 := ![7,5,4,0,5,0]

private def ce3528 : Archive.SparseRat.Exponent 6 := ![7,6,4,0,5,0]

private def ce3529 : Archive.SparseRat.Exponent 6 := ![7,3,5,0,5,0]

private def ce3530 : Archive.SparseRat.Exponent 6 := ![7,4,5,0,5,0]

private def ce3531 : Archive.SparseRat.Exponent 6 := ![7,5,5,0,5,0]

private def ce3532 : Archive.SparseRat.Exponent 6 := ![6,6,5,0,5,0]

private def ce3533 : Archive.SparseRat.Exponent 6 := ![7,6,5,0,5,0]

private def ce3534 : Archive.SparseRat.Exponent 6 := ![6,7,5,0,5,0]

private def ce3535 : Archive.SparseRat.Exponent 6 := ![7,3,6,0,5,0]

private def ce3536 : Archive.SparseRat.Exponent 6 := ![7,4,6,0,5,0]

private def ce3537 : Archive.SparseRat.Exponent 6 := ![6,5,6,0,5,0]

private def ce3538 : Archive.SparseRat.Exponent 6 := ![7,5,6,0,5,0]

private def ce3539 : Archive.SparseRat.Exponent 6 := ![6,6,6,0,5,0]

private def ce3540 : Archive.SparseRat.Exponent 6 := ![7,6,6,0,5,0]

private def ce3541 : Archive.SparseRat.Exponent 6 := ![5,7,6,0,5,0]

private def ce3542 : Archive.SparseRat.Exponent 6 := ![6,7,6,0,5,0]

private def ce3543 : Archive.SparseRat.Exponent 6 := ![5,8,6,0,5,0]

private def ce3544 : Archive.SparseRat.Exponent 6 := ![6,4,7,0,5,0]

private def ce3545 : Archive.SparseRat.Exponent 6 := ![6,5,7,0,5,0]

private def ce3546 : Archive.SparseRat.Exponent 6 := ![5,6,7,0,5,0]

private def ce3547 : Archive.SparseRat.Exponent 6 := ![6,6,7,0,5,0]

private def ce3548 : Archive.SparseRat.Exponent 6 := ![5,7,7,0,5,0]

private def ce3549 : Archive.SparseRat.Exponent 6 := ![6,7,7,0,5,0]

private def ce3550 : Archive.SparseRat.Exponent 6 := ![4,8,7,0,5,0]

private def ce3551 : Archive.SparseRat.Exponent 6 := ![5,8,7,0,5,0]

private def ce3552 : Archive.SparseRat.Exponent 6 := ![4,9,7,0,5,0]

private def ce3553 : Archive.SparseRat.Exponent 6 := ![5,5,8,0,5,0]

private def ce3554 : Archive.SparseRat.Exponent 6 := ![5,6,8,0,5,0]

private def ce3555 : Archive.SparseRat.Exponent 6 := ![4,7,8,0,5,0]

private def ce3556 : Archive.SparseRat.Exponent 6 := ![5,7,8,0,5,0]

private def ce3557 : Archive.SparseRat.Exponent 6 := ![3,8,8,0,5,0]

private def ce3558 : Archive.SparseRat.Exponent 6 := ![4,8,8,0,5,0]

private def ce3559 : Archive.SparseRat.Exponent 6 := ![5,8,8,0,5,0]

private def ce3560 : Archive.SparseRat.Exponent 6 := ![3,9,8,0,5,0]

private def ce3561 : Archive.SparseRat.Exponent 6 := ![4,9,8,0,5,0]

private def ce3562 : Archive.SparseRat.Exponent 6 := ![3,10,8,0,5,0]

private def ce3563 : Archive.SparseRat.Exponent 6 := ![4,6,9,0,5,0]

private def ce3564 : Archive.SparseRat.Exponent 6 := ![3,7,9,0,5,0]

private def ce3565 : Archive.SparseRat.Exponent 6 := ![4,7,9,0,5,0]

private def ce3566 : Archive.SparseRat.Exponent 6 := ![2,8,9,0,5,0]

private def ce3567 : Archive.SparseRat.Exponent 6 := ![3,8,9,0,5,0]

private def ce3568 : Archive.SparseRat.Exponent 6 := ![4,8,9,0,5,0]

private def ce3569 : Archive.SparseRat.Exponent 6 := ![2,9,9,0,5,0]

private def ce3570 : Archive.SparseRat.Exponent 6 := ![3,9,9,0,5,0]

private def ce3571 : Archive.SparseRat.Exponent 6 := ![4,9,9,0,5,0]

private def ce3572 : Archive.SparseRat.Exponent 6 := ![2,10,9,0,5,0]

private def ce3573 : Archive.SparseRat.Exponent 6 := ![3,10,9,0,5,0]

private def ce3574 : Archive.SparseRat.Exponent 6 := ![3,7,10,0,5,0]

private def ce3575 : Archive.SparseRat.Exponent 6 := ![2,8,10,0,5,0]

private def ce3576 : Archive.SparseRat.Exponent 6 := ![3,8,10,0,5,0]

private def ce3577 : Archive.SparseRat.Exponent 6 := ![2,9,10,0,5,0]

private def ce3578 : Archive.SparseRat.Exponent 6 := ![3,9,10,0,5,0]

private def ce3579 : Archive.SparseRat.Exponent 6 := ![2,10,10,0,5,0]

private def ce3580 : Archive.SparseRat.Exponent 6 := ![3,10,10,0,5,0]

private def ce3581 : Archive.SparseRat.Exponent 6 := ![2,8,11,0,5,0]

private def ce3582 : Archive.SparseRat.Exponent 6 := ![1,9,11,0,5,0]

private def ce3583 : Archive.SparseRat.Exponent 6 := ![2,9,11,0,5,0]

private def ce3584 : Archive.SparseRat.Exponent 6 := ![1,10,11,0,5,0]

private def ce3585 : Archive.SparseRat.Exponent 6 := ![2,10,11,0,5,0]

private def ce3586 : Archive.SparseRat.Exponent 6 := ![1,9,12,0,5,0]

private def ce3587 : Archive.SparseRat.Exponent 6 := ![1,10,12,0,5,0]

private def ce3588 : Archive.SparseRat.Exponent 6 := ![7,3,4,1,5,0]

private def ce3589 : Archive.SparseRat.Exponent 6 := ![7,4,4,1,5,0]

private def ce3590 : Archive.SparseRat.Exponent 6 := ![7,5,4,1,5,0]

private def ce3591 : Archive.SparseRat.Exponent 6 := ![7,6,4,1,5,0]

private def ce3592 : Archive.SparseRat.Exponent 6 := ![7,3,5,1,5,0]

private def ce3593 : Archive.SparseRat.Exponent 6 := ![7,4,5,1,5,0]

private def ce3594 : Archive.SparseRat.Exponent 6 := ![7,5,5,1,5,0]

private def ce3595 : Archive.SparseRat.Exponent 6 := ![6,6,5,1,5,0]

private def ce3596 : Archive.SparseRat.Exponent 6 := ![7,6,5,1,5,0]

private def ce3597 : Archive.SparseRat.Exponent 6 := ![6,7,5,1,5,0]

private def ce3598 : Archive.SparseRat.Exponent 6 := ![6,6,6,1,5,0]

private def ce3599 : Archive.SparseRat.Exponent 6 := ![5,7,6,1,5,0]

private def ce3600 : Archive.SparseRat.Exponent 6 := ![6,7,6,1,5,0]

private def ce3601 : Archive.SparseRat.Exponent 6 := ![5,8,6,1,5,0]

private def ce3602 : Archive.SparseRat.Exponent 6 := ![5,7,7,1,5,0]

private def ce3603 : Archive.SparseRat.Exponent 6 := ![4,8,7,1,5,0]

private def ce3604 : Archive.SparseRat.Exponent 6 := ![5,8,7,1,5,0]

private def ce3605 : Archive.SparseRat.Exponent 6 := ![4,9,7,1,5,0]

private def ce3606 : Archive.SparseRat.Exponent 6 := ![3,8,8,1,5,0]

private def ce3607 : Archive.SparseRat.Exponent 6 := ![4,8,8,1,5,0]

private def ce3608 : Archive.SparseRat.Exponent 6 := ![3,9,8,1,5,0]

private def ce3609 : Archive.SparseRat.Exponent 6 := ![4,9,8,1,5,0]

private def ce3610 : Archive.SparseRat.Exponent 6 := ![3,10,8,1,5,0]

private def ce3611 : Archive.SparseRat.Exponent 6 := ![2,8,9,1,5,0]

private def ce3612 : Archive.SparseRat.Exponent 6 := ![3,8,9,1,5,0]

private def ce3613 : Archive.SparseRat.Exponent 6 := ![2,9,9,1,5,0]

private def ce3614 : Archive.SparseRat.Exponent 6 := ![3,9,9,1,5,0]

private def ce3615 : Archive.SparseRat.Exponent 6 := ![2,10,9,1,5,0]

private def ce3616 : Archive.SparseRat.Exponent 6 := ![3,10,9,1,5,0]

private def ce3617 : Archive.SparseRat.Exponent 6 := ![2,8,10,1,5,0]

private def ce3618 : Archive.SparseRat.Exponent 6 := ![2,9,10,1,5,0]

private def ce3619 : Archive.SparseRat.Exponent 6 := ![2,10,10,1,5,0]

private def ce3620 : Archive.SparseRat.Exponent 6 := ![1,9,11,1,5,0]

private def ce3621 : Archive.SparseRat.Exponent 6 := ![1,10,11,1,5,0]

private def ce3622 : Archive.SparseRat.Exponent 6 := ![7,2,5,0,6,0]

private def ce3623 : Archive.SparseRat.Exponent 6 := ![7,3,5,0,6,0]

private def ce3624 : Archive.SparseRat.Exponent 6 := ![7,4,5,0,6,0]

private def ce3625 : Archive.SparseRat.Exponent 6 := ![7,5,5,0,6,0]

private def ce3626 : Archive.SparseRat.Exponent 6 := ![7,2,6,0,6,0]

private def ce3627 : Archive.SparseRat.Exponent 6 := ![6,3,6,0,6,0]

private def ce3628 : Archive.SparseRat.Exponent 6 := ![7,3,6,0,6,0]

private def ce3629 : Archive.SparseRat.Exponent 6 := ![6,4,6,0,6,0]

private def ce3630 : Archive.SparseRat.Exponent 6 := ![7,4,6,0,6,0]

private def ce3631 : Archive.SparseRat.Exponent 6 := ![6,5,6,0,6,0]

private def ce3632 : Archive.SparseRat.Exponent 6 := ![7,5,6,0,6,0]

private def ce3633 : Archive.SparseRat.Exponent 6 := ![6,6,6,0,6,0]

private def ce3634 : Archive.SparseRat.Exponent 6 := ![6,3,7,0,6,0]

private def ce3635 : Archive.SparseRat.Exponent 6 := ![5,4,7,0,6,0]

private def ce3636 : Archive.SparseRat.Exponent 6 := ![6,4,7,0,6,0]

private def ce3637 : Archive.SparseRat.Exponent 6 := ![5,5,7,0,6,0]

private def ce3638 : Archive.SparseRat.Exponent 6 := ![6,5,7,0,6,0]

private def ce3639 : Archive.SparseRat.Exponent 6 := ![5,6,7,0,6,0]

private def ce3640 : Archive.SparseRat.Exponent 6 := ![6,6,7,0,6,0]

private def ce3641 : Archive.SparseRat.Exponent 6 := ![5,7,7,0,6,0]

private def ce3642 : Archive.SparseRat.Exponent 6 := ![5,4,8,0,6,0]

private def ce3643 : Archive.SparseRat.Exponent 6 := ![4,5,8,0,6,0]

private def ce3644 : Archive.SparseRat.Exponent 6 := ![5,5,8,0,6,0]

private def ce3645 : Archive.SparseRat.Exponent 6 := ![4,6,8,0,6,0]

private def ce3646 : Archive.SparseRat.Exponent 6 := ![5,6,8,0,6,0]

private def ce3647 : Archive.SparseRat.Exponent 6 := ![4,7,8,0,6,0]

private def ce3648 : Archive.SparseRat.Exponent 6 := ![5,7,8,0,6,0]

private def ce3649 : Archive.SparseRat.Exponent 6 := ![4,8,8,0,6,0]

private def ce3650 : Archive.SparseRat.Exponent 6 := ![4,5,9,0,6,0]

private def ce3651 : Archive.SparseRat.Exponent 6 := ![3,6,9,0,6,0]

private def ce3652 : Archive.SparseRat.Exponent 6 := ![4,6,9,0,6,0]

private def ce3653 : Archive.SparseRat.Exponent 6 := ![3,7,9,0,6,0]

private def ce3654 : Archive.SparseRat.Exponent 6 := ![4,7,9,0,6,0]

private def ce3655 : Archive.SparseRat.Exponent 6 := ![3,8,9,0,6,0]

private def ce3656 : Archive.SparseRat.Exponent 6 := ![4,8,9,0,6,0]

private def ce3657 : Archive.SparseRat.Exponent 6 := ![3,9,9,0,6,0]

private def ce3658 : Archive.SparseRat.Exponent 6 := ![3,6,10,0,6,0]

private def ce3659 : Archive.SparseRat.Exponent 6 := ![2,7,10,0,6,0]

private def ce3660 : Archive.SparseRat.Exponent 6 := ![3,7,10,0,6,0]

private def ce3661 : Archive.SparseRat.Exponent 6 := ![2,8,10,0,6,0]

private def ce3662 : Archive.SparseRat.Exponent 6 := ![3,8,10,0,6,0]

private def ce3663 : Archive.SparseRat.Exponent 6 := ![2,9,10,0,6,0]

private def ce3664 : Archive.SparseRat.Exponent 6 := ![3,9,10,0,6,0]

private def ce3665 : Archive.SparseRat.Exponent 6 := ![2,7,11,0,6,0]

private def ce3666 : Archive.SparseRat.Exponent 6 := ![1,8,11,0,6,0]

private def ce3667 : Archive.SparseRat.Exponent 6 := ![2,8,11,0,6,0]

private def ce3668 : Archive.SparseRat.Exponent 6 := ![1,9,11,0,6,0]

private def ce3669 : Archive.SparseRat.Exponent 6 := ![2,9,11,0,6,0]

private def ce3670 : Archive.SparseRat.Exponent 6 := ![1,8,12,0,6,0]

private def ce3671 : Archive.SparseRat.Exponent 6 := ![1,9,12,0,6,0]

private def ce3672 : Archive.SparseRat.Exponent 6 := ![7,2,5,1,6,0]

private def ce3673 : Archive.SparseRat.Exponent 6 := ![7,3,5,1,6,0]

private def ce3674 : Archive.SparseRat.Exponent 6 := ![7,4,5,1,6,0]

private def ce3675 : Archive.SparseRat.Exponent 6 := ![7,5,5,1,6,0]

private def ce3676 : Archive.SparseRat.Exponent 6 := ![7,2,6,1,6,0]

private def ce3677 : Archive.SparseRat.Exponent 6 := ![7,3,6,1,6,0]

private def ce3678 : Archive.SparseRat.Exponent 6 := ![7,4,6,1,6,0]

private def ce3679 : Archive.SparseRat.Exponent 6 := ![6,5,6,1,6,0]

private def ce3680 : Archive.SparseRat.Exponent 6 := ![7,5,6,1,6,0]

private def ce3681 : Archive.SparseRat.Exponent 6 := ![6,6,6,1,6,0]

private def ce3682 : Archive.SparseRat.Exponent 6 := ![7,2,7,1,6,0]

private def ce3683 : Archive.SparseRat.Exponent 6 := ![7,3,7,1,6,0]

private def ce3684 : Archive.SparseRat.Exponent 6 := ![6,4,7,1,6,0]

private def ce3685 : Archive.SparseRat.Exponent 6 := ![7,4,7,1,6,0]

private def ce3686 : Archive.SparseRat.Exponent 6 := ![6,5,7,1,6,0]

private def ce3687 : Archive.SparseRat.Exponent 6 := ![7,5,7,1,6,0]

private def ce3688 : Archive.SparseRat.Exponent 6 := ![5,6,7,1,6,0]

private def ce3689 : Archive.SparseRat.Exponent 6 := ![6,6,7,1,6,0]

private def ce3690 : Archive.SparseRat.Exponent 6 := ![5,7,7,1,6,0]

private def ce3691 : Archive.SparseRat.Exponent 6 := ![6,3,8,1,6,0]

private def ce3692 : Archive.SparseRat.Exponent 6 := ![6,4,8,1,6,0]

private def ce3693 : Archive.SparseRat.Exponent 6 := ![5,5,8,1,6,0]

private def ce3694 : Archive.SparseRat.Exponent 6 := ![6,5,8,1,6,0]

private def ce3695 : Archive.SparseRat.Exponent 6 := ![5,6,8,1,6,0]

private def ce3696 : Archive.SparseRat.Exponent 6 := ![6,6,8,1,6,0]

private def ce3697 : Archive.SparseRat.Exponent 6 := ![4,7,8,1,6,0]

private def ce3698 : Archive.SparseRat.Exponent 6 := ![5,7,8,1,6,0]

private def ce3699 : Archive.SparseRat.Exponent 6 := ![4,8,8,1,6,0]

private def ce3700 : Archive.SparseRat.Exponent 6 := ![5,4,9,1,6,0]

private def ce3701 : Archive.SparseRat.Exponent 6 := ![5,5,9,1,6,0]

private def ce3702 : Archive.SparseRat.Exponent 6 := ![4,6,9,1,6,0]

private def ce3703 : Archive.SparseRat.Exponent 6 := ![5,6,9,1,6,0]

private def ce3704 : Archive.SparseRat.Exponent 6 := ![3,7,9,1,6,0]

private def ce3705 : Archive.SparseRat.Exponent 6 := ![4,7,9,1,6,0]

private def ce3706 : Archive.SparseRat.Exponent 6 := ![5,7,9,1,6,0]

private def ce3707 : Archive.SparseRat.Exponent 6 := ![3,8,9,1,6,0]

private def ce3708 : Archive.SparseRat.Exponent 6 := ![4,8,9,1,6,0]

private def ce3709 : Archive.SparseRat.Exponent 6 := ![3,9,9,1,6,0]

private def ce3710 : Archive.SparseRat.Exponent 6 := ![4,5,10,1,6,0]

private def ce3711 : Archive.SparseRat.Exponent 6 := ![3,6,10,1,6,0]

private def ce3712 : Archive.SparseRat.Exponent 6 := ![4,6,10,1,6,0]

private def ce3713 : Archive.SparseRat.Exponent 6 := ![2,7,10,1,6,0]

private def ce3714 : Archive.SparseRat.Exponent 6 := ![3,7,10,1,6,0]

private def ce3715 : Archive.SparseRat.Exponent 6 := ![4,7,10,1,6,0]

private def ce3716 : Archive.SparseRat.Exponent 6 := ![2,8,10,1,6,0]

private def ce3717 : Archive.SparseRat.Exponent 6 := ![3,8,10,1,6,0]

private def ce3718 : Archive.SparseRat.Exponent 6 := ![4,8,10,1,6,0]

private def ce3719 : Archive.SparseRat.Exponent 6 := ![2,9,10,1,6,0]

private def ce3720 : Archive.SparseRat.Exponent 6 := ![3,9,10,1,6,0]

private def ce3721 : Archive.SparseRat.Exponent 6 := ![3,6,11,1,6,0]

private def ce3722 : Archive.SparseRat.Exponent 6 := ![2,7,11,1,6,0]

private def ce3723 : Archive.SparseRat.Exponent 6 := ![3,7,11,1,6,0]

private def ce3724 : Archive.SparseRat.Exponent 6 := ![1,8,11,1,6,0]

private def ce3725 : Archive.SparseRat.Exponent 6 := ![2,8,11,1,6,0]

private def ce3726 : Archive.SparseRat.Exponent 6 := ![3,8,11,1,6,0]

private def ce3727 : Archive.SparseRat.Exponent 6 := ![1,9,11,1,6,0]

private def ce3728 : Archive.SparseRat.Exponent 6 := ![2,9,11,1,6,0]

private def ce3729 : Archive.SparseRat.Exponent 6 := ![3,9,11,1,6,0]

private def ce3730 : Archive.SparseRat.Exponent 6 := ![2,7,12,1,6,0]

private def ce3731 : Archive.SparseRat.Exponent 6 := ![1,8,12,1,6,0]

private def ce3732 : Archive.SparseRat.Exponent 6 := ![2,8,12,1,6,0]

private def ce3733 : Archive.SparseRat.Exponent 6 := ![1,9,12,1,6,0]

private def ce3734 : Archive.SparseRat.Exponent 6 := ![2,9,12,1,6,0]

private def ce3735 : Archive.SparseRat.Exponent 6 := ![1,8,13,1,6,0]

private def ce3736 : Archive.SparseRat.Exponent 6 := ![1,9,13,1,6,0]

private def ce3737 : Archive.SparseRat.Exponent 6 := ![7,1,6,0,7,0]

private def ce3738 : Archive.SparseRat.Exponent 6 := ![7,2,6,0,7,0]

private def ce3739 : Archive.SparseRat.Exponent 6 := ![7,3,6,0,7,0]

private def ce3740 : Archive.SparseRat.Exponent 6 := ![7,4,6,0,7,0]

private def ce3741 : Archive.SparseRat.Exponent 6 := ![6,2,7,0,7,0]

private def ce3742 : Archive.SparseRat.Exponent 6 := ![6,3,7,0,7,0]

private def ce3743 : Archive.SparseRat.Exponent 6 := ![6,4,7,0,7,0]

private def ce3744 : Archive.SparseRat.Exponent 6 := ![6,5,7,0,7,0]

private def ce3745 : Archive.SparseRat.Exponent 6 := ![5,3,8,0,7,0]

private def ce3746 : Archive.SparseRat.Exponent 6 := ![5,4,8,0,7,0]

private def ce3747 : Archive.SparseRat.Exponent 6 := ![5,5,8,0,7,0]

private def ce3748 : Archive.SparseRat.Exponent 6 := ![5,6,8,0,7,0]

private def ce3749 : Archive.SparseRat.Exponent 6 := ![4,4,9,0,7,0]

private def ce3750 : Archive.SparseRat.Exponent 6 := ![4,5,9,0,7,0]

private def ce3751 : Archive.SparseRat.Exponent 6 := ![4,6,9,0,7,0]

private def ce3752 : Archive.SparseRat.Exponent 6 := ![4,7,9,0,7,0]

private def ce3753 : Archive.SparseRat.Exponent 6 := ![3,5,10,0,7,0]

private def ce3754 : Archive.SparseRat.Exponent 6 := ![3,6,10,0,7,0]

private def ce3755 : Archive.SparseRat.Exponent 6 := ![3,7,10,0,7,0]

private def ce3756 : Archive.SparseRat.Exponent 6 := ![3,8,10,0,7,0]

private def ce3757 : Archive.SparseRat.Exponent 6 := ![2,6,11,0,7,0]

private def ce3758 : Archive.SparseRat.Exponent 6 := ![2,7,11,0,7,0]

private def ce3759 : Archive.SparseRat.Exponent 6 := ![2,8,11,0,7,0]

private def ce3760 : Archive.SparseRat.Exponent 6 := ![1,7,12,0,7,0]

private def ce3761 : Archive.SparseRat.Exponent 6 := ![1,8,12,0,7,0]

private def ce3762 : Archive.SparseRat.Exponent 6 := ![7,1,6,1,7,0]

private def ce3763 : Archive.SparseRat.Exponent 6 := ![7,2,6,1,7,0]

private def ce3764 : Archive.SparseRat.Exponent 6 := ![7,3,6,1,7,0]

private def ce3765 : Archive.SparseRat.Exponent 6 := ![7,4,6,1,7,0]

private def ce3766 : Archive.SparseRat.Exponent 6 := ![7,1,7,1,7,0]

private def ce3767 : Archive.SparseRat.Exponent 6 := ![6,2,7,1,7,0]

private def ce3768 : Archive.SparseRat.Exponent 6 := ![7,2,7,1,7,0]

private def ce3769 : Archive.SparseRat.Exponent 6 := ![6,3,7,1,7,0]

private def ce3770 : Archive.SparseRat.Exponent 6 := ![7,3,7,1,7,0]

private def ce3771 : Archive.SparseRat.Exponent 6 := ![6,4,7,1,7,0]

private def ce3772 : Archive.SparseRat.Exponent 6 := ![7,4,7,1,7,0]

private def ce3773 : Archive.SparseRat.Exponent 6 := ![6,5,7,1,7,0]

private def ce3774 : Archive.SparseRat.Exponent 6 := ![6,2,8,1,7,0]

private def ce3775 : Archive.SparseRat.Exponent 6 := ![5,3,8,1,7,0]

private def ce3776 : Archive.SparseRat.Exponent 6 := ![6,3,8,1,7,0]

private def ce3777 : Archive.SparseRat.Exponent 6 := ![5,4,8,1,7,0]

private def ce3778 : Archive.SparseRat.Exponent 6 := ![6,4,8,1,7,0]

private def ce3779 : Archive.SparseRat.Exponent 6 := ![5,5,8,1,7,0]

private def ce3780 : Archive.SparseRat.Exponent 6 := ![6,5,8,1,7,0]

private def ce3781 : Archive.SparseRat.Exponent 6 := ![5,6,8,1,7,0]

private def ce3782 : Archive.SparseRat.Exponent 6 := ![5,3,9,1,7,0]

private def ce3783 : Archive.SparseRat.Exponent 6 := ![4,4,9,1,7,0]

private def ce3784 : Archive.SparseRat.Exponent 6 := ![5,4,9,1,7,0]

private def ce3785 : Archive.SparseRat.Exponent 6 := ![4,5,9,1,7,0]

private def ce3786 : Archive.SparseRat.Exponent 6 := ![5,5,9,1,7,0]

private def ce3787 : Archive.SparseRat.Exponent 6 := ![4,6,9,1,7,0]

private def ce3788 : Archive.SparseRat.Exponent 6 := ![5,6,9,1,7,0]

private def ce3789 : Archive.SparseRat.Exponent 6 := ![4,7,9,1,7,0]

private def ce3790 : Archive.SparseRat.Exponent 6 := ![4,4,10,1,7,0]

private def ce3791 : Archive.SparseRat.Exponent 6 := ![3,5,10,1,7,0]

private def ce3792 : Archive.SparseRat.Exponent 6 := ![4,5,10,1,7,0]

private def ce3793 : Archive.SparseRat.Exponent 6 := ![3,6,10,1,7,0]

private def ce3794 : Archive.SparseRat.Exponent 6 := ![4,6,10,1,7,0]

private def ce3795 : Archive.SparseRat.Exponent 6 := ![3,7,10,1,7,0]

private def ce3796 : Archive.SparseRat.Exponent 6 := ![4,7,10,1,7,0]

private def ce3797 : Archive.SparseRat.Exponent 6 := ![3,8,10,1,7,0]

private def ce3798 : Archive.SparseRat.Exponent 6 := ![3,5,11,1,7,0]

private def ce3799 : Archive.SparseRat.Exponent 6 := ![2,6,11,1,7,0]

private def ce3800 : Archive.SparseRat.Exponent 6 := ![3,6,11,1,7,0]

private def ce3801 : Archive.SparseRat.Exponent 6 := ![2,7,11,1,7,0]

private def ce3802 : Archive.SparseRat.Exponent 6 := ![3,7,11,1,7,0]

private def ce3803 : Archive.SparseRat.Exponent 6 := ![2,8,11,1,7,0]

private def ce3804 : Archive.SparseRat.Exponent 6 := ![3,8,11,1,7,0]

private def ce3805 : Archive.SparseRat.Exponent 6 := ![2,6,12,1,7,0]

private def ce3806 : Archive.SparseRat.Exponent 6 := ![1,7,12,1,7,0]

private def ce3807 : Archive.SparseRat.Exponent 6 := ![2,7,12,1,7,0]

private def ce3808 : Archive.SparseRat.Exponent 6 := ![1,8,12,1,7,0]

private def ce3809 : Archive.SparseRat.Exponent 6 := ![2,8,12,1,7,0]

private def ce3810 : Archive.SparseRat.Exponent 6 := ![1,7,13,1,7,0]

private def ce3811 : Archive.SparseRat.Exponent 6 := ![1,8,13,1,7,0]

private def ce3812 : Archive.SparseRat.Exponent 6 := ![7,0,7,1,8,0]

private def ce3813 : Archive.SparseRat.Exponent 6 := ![7,1,7,1,8,0]

private def ce3814 : Archive.SparseRat.Exponent 6 := ![7,2,7,1,8,0]

private def ce3815 : Archive.SparseRat.Exponent 6 := ![7,3,7,1,8,0]

private def ce3816 : Archive.SparseRat.Exponent 6 := ![6,1,8,1,8,0]

private def ce3817 : Archive.SparseRat.Exponent 6 := ![6,2,8,1,8,0]

private def ce3818 : Archive.SparseRat.Exponent 6 := ![6,3,8,1,8,0]

private def ce3819 : Archive.SparseRat.Exponent 6 := ![6,4,8,1,8,0]

private def ce3820 : Archive.SparseRat.Exponent 6 := ![5,2,9,1,8,0]

private def ce3821 : Archive.SparseRat.Exponent 6 := ![5,3,9,1,8,0]

private def ce3822 : Archive.SparseRat.Exponent 6 := ![5,4,9,1,8,0]

private def ce3823 : Archive.SparseRat.Exponent 6 := ![5,5,9,1,8,0]

private def ce3824 : Archive.SparseRat.Exponent 6 := ![4,3,10,1,8,0]

private def ce3825 : Archive.SparseRat.Exponent 6 := ![4,4,10,1,8,0]

private def ce3826 : Archive.SparseRat.Exponent 6 := ![4,5,10,1,8,0]

private def ce3827 : Archive.SparseRat.Exponent 6 := ![4,6,10,1,8,0]

private def ce3828 : Archive.SparseRat.Exponent 6 := ![3,4,11,1,8,0]

private def ce3829 : Archive.SparseRat.Exponent 6 := ![3,5,11,1,8,0]

private def ce3830 : Archive.SparseRat.Exponent 6 := ![3,6,11,1,8,0]

private def ce3831 : Archive.SparseRat.Exponent 6 := ![3,7,11,1,8,0]

private def ce3832 : Archive.SparseRat.Exponent 6 := ![2,5,12,1,8,0]

private def ce3833 : Archive.SparseRat.Exponent 6 := ![2,6,12,1,8,0]

private def ce3834 : Archive.SparseRat.Exponent 6 := ![2,7,12,1,8,0]

private def ce3835 : Archive.SparseRat.Exponent 6 := ![1,6,13,1,8,0]

private def ce3836 : Archive.SparseRat.Exponent 6 := ![1,7,13,1,8,0]

private def ce3837 : Archive.SparseRat.Exponent 6 := ![3,14,7,1,2,0]

private def ce3838 : Archive.SparseRat.Exponent 6 := ![7,9,3,1,3,0]

private def ce3839 : Archive.SparseRat.Exponent 6 := ![6,10,4,1,3,0]

private def ce3840 : Archive.SparseRat.Exponent 6 := ![5,11,5,1,3,0]

private def ce3841 : Archive.SparseRat.Exponent 6 := ![4,12,6,1,3,0]

private def ce3842 : Archive.SparseRat.Exponent 6 := ![3,13,7,1,3,0]

private def ce3843 : Archive.SparseRat.Exponent 6 := ![3,13,8,1,3,0]

private def ce3844 : Archive.SparseRat.Exponent 6 := ![2,13,9,1,3,0]

private def ce3845 : Archive.SparseRat.Exponent 6 := ![7,8,3,1,4,0]

private def ce3846 : Archive.SparseRat.Exponent 6 := ![7,8,4,1,4,0]

private def ce3847 : Archive.SparseRat.Exponent 6 := ![6,9,4,1,4,0]

private def ce3848 : Archive.SparseRat.Exponent 6 := ![6,9,5,1,4,0]

private def ce3849 : Archive.SparseRat.Exponent 6 := ![5,10,5,1,4,0]

private def ce3850 : Archive.SparseRat.Exponent 6 := ![5,10,6,1,4,0]

private def ce3851 : Archive.SparseRat.Exponent 6 := ![4,11,6,1,4,0]

private def ce3852 : Archive.SparseRat.Exponent 6 := ![4,11,7,1,4,0]

private def ce3853 : Archive.SparseRat.Exponent 6 := ![3,12,7,1,4,0]

private def ce3854 : Archive.SparseRat.Exponent 6 := ![3,12,8,1,4,0]

private def ce3855 : Archive.SparseRat.Exponent 6 := ![2,12,9,1,4,0]

private def ce3856 : Archive.SparseRat.Exponent 6 := ![3,12,9,1,4,0]

private def ce3857 : Archive.SparseRat.Exponent 6 := ![2,12,10,1,4,0]

private def ce3858 : Archive.SparseRat.Exponent 6 := ![1,12,11,1,4,0]

private def ce3859 : Archive.SparseRat.Exponent 6 := ![7,7,4,1,5,0]

private def ce3860 : Archive.SparseRat.Exponent 6 := ![7,7,5,1,5,0]

private def ce3861 : Archive.SparseRat.Exponent 6 := ![6,8,5,1,5,0]

private def ce3862 : Archive.SparseRat.Exponent 6 := ![6,8,6,1,5,0]

private def ce3863 : Archive.SparseRat.Exponent 6 := ![5,9,6,1,5,0]

private def ce3864 : Archive.SparseRat.Exponent 6 := ![5,9,7,1,5,0]

private def ce3865 : Archive.SparseRat.Exponent 6 := ![4,10,7,1,5,0]

private def ce3866 : Archive.SparseRat.Exponent 6 := ![4,10,8,1,5,0]

private def ce3867 : Archive.SparseRat.Exponent 6 := ![3,11,8,1,5,0]

private def ce3868 : Archive.SparseRat.Exponent 6 := ![2,11,9,1,5,0]

private def ce3869 : Archive.SparseRat.Exponent 6 := ![3,11,9,1,5,0]

private def ce3870 : Archive.SparseRat.Exponent 6 := ![2,11,10,1,5,0]

private def ce3871 : Archive.SparseRat.Exponent 6 := ![3,11,10,1,5,0]

private def ce3872 : Archive.SparseRat.Exponent 6 := ![1,11,11,1,5,0]

private def ce3873 : Archive.SparseRat.Exponent 6 := ![2,11,11,1,5,0]

private def ce3874 : Archive.SparseRat.Exponent 6 := ![1,11,12,1,5,0]

private def ce3875 : Archive.SparseRat.Exponent 6 := ![7,6,5,1,6,0]

private def ce3876 : Archive.SparseRat.Exponent 6 := ![7,6,6,1,6,0]

private def ce3877 : Archive.SparseRat.Exponent 6 := ![6,7,6,1,6,0]

private def ce3878 : Archive.SparseRat.Exponent 6 := ![7,6,7,1,6,0]

private def ce3879 : Archive.SparseRat.Exponent 6 := ![6,7,7,1,6,0]

private def ce3880 : Archive.SparseRat.Exponent 6 := ![5,8,7,1,6,0]

private def ce3881 : Archive.SparseRat.Exponent 6 := ![6,7,8,1,6,0]

private def ce3882 : Archive.SparseRat.Exponent 6 := ![5,8,8,1,6,0]

private def ce3883 : Archive.SparseRat.Exponent 6 := ![4,9,8,1,6,0]

private def ce3884 : Archive.SparseRat.Exponent 6 := ![5,8,9,1,6,0]

private def ce3885 : Archive.SparseRat.Exponent 6 := ![4,9,9,1,6,0]

private def ce3886 : Archive.SparseRat.Exponent 6 := ![3,10,9,1,6,0]

private def ce3887 : Archive.SparseRat.Exponent 6 := ![4,9,10,1,6,0]

private def ce3888 : Archive.SparseRat.Exponent 6 := ![2,10,10,1,6,0]

private def ce3889 : Archive.SparseRat.Exponent 6 := ![3,10,10,1,6,0]

private def ce3890 : Archive.SparseRat.Exponent 6 := ![1,10,11,1,6,0]

private def ce3891 : Archive.SparseRat.Exponent 6 := ![2,10,11,1,6,0]

private def ce3892 : Archive.SparseRat.Exponent 6 := ![3,10,11,1,6,0]

private def ce3893 : Archive.SparseRat.Exponent 6 := ![1,10,12,1,6,0]

private def ce3894 : Archive.SparseRat.Exponent 6 := ![2,10,12,1,6,0]

private def ce3895 : Archive.SparseRat.Exponent 6 := ![1,10,13,1,6,0]

private def ce3896 : Archive.SparseRat.Exponent 6 := ![7,5,6,1,7,0]

private def ce3897 : Archive.SparseRat.Exponent 6 := ![7,5,7,1,7,0]

private def ce3898 : Archive.SparseRat.Exponent 6 := ![6,6,7,1,7,0]

private def ce3899 : Archive.SparseRat.Exponent 6 := ![6,6,8,1,7,0]

private def ce3900 : Archive.SparseRat.Exponent 6 := ![5,7,8,1,7,0]

private def ce3901 : Archive.SparseRat.Exponent 6 := ![5,7,9,1,7,0]

private def ce3902 : Archive.SparseRat.Exponent 6 := ![4,8,9,1,7,0]

private def ce3903 : Archive.SparseRat.Exponent 6 := ![4,8,10,1,7,0]

private def ce3904 : Archive.SparseRat.Exponent 6 := ![3,9,10,1,7,0]

private def ce3905 : Archive.SparseRat.Exponent 6 := ![2,9,11,1,7,0]

private def ce3906 : Archive.SparseRat.Exponent 6 := ![3,9,11,1,7,0]

private def ce3907 : Archive.SparseRat.Exponent 6 := ![1,9,12,1,7,0]

private def ce3908 : Archive.SparseRat.Exponent 6 := ![2,9,12,1,7,0]

private def ce3909 : Archive.SparseRat.Exponent 6 := ![1,9,13,1,7,0]

private def ce3910 : Archive.SparseRat.Exponent 6 := ![7,4,7,1,8,0]

private def ce3911 : Archive.SparseRat.Exponent 6 := ![6,5,8,1,8,0]

private def ce3912 : Archive.SparseRat.Exponent 6 := ![5,6,9,1,8,0]

private def ce3913 : Archive.SparseRat.Exponent 6 := ![4,7,10,1,8,0]

private def ce3914 : Archive.SparseRat.Exponent 6 := ![3,8,11,1,8,0]

private def ce3915 : Archive.SparseRat.Exponent 6 := ![2,8,12,1,8,0]

private def ce3916 : Archive.SparseRat.Exponent 6 := ![1,8,13,1,8,0]

private def ce3917 : Archive.SparseRat.Exponent 6 := ![3,12,6,1,1,0]

private def ce3918 : Archive.SparseRat.Exponent 6 := ![3,13,6,1,1,0]

private def ce3919 : Archive.SparseRat.Exponent 6 := ![3,14,6,1,1,0]

private def ce3920 : Archive.SparseRat.Exponent 6 := ![7,7,2,1,2,0]

private def ce3921 : Archive.SparseRat.Exponent 6 := ![7,8,2,1,2,0]

private def ce3922 : Archive.SparseRat.Exponent 6 := ![7,9,2,1,2,0]

private def ce3923 : Archive.SparseRat.Exponent 6 := ![6,9,3,1,2,0]

private def ce3924 : Archive.SparseRat.Exponent 6 := ![6,10,3,1,2,0]

private def ce3925 : Archive.SparseRat.Exponent 6 := ![5,10,4,1,2,0]

private def ce3926 : Archive.SparseRat.Exponent 6 := ![5,11,4,1,2,0]

private def ce3927 : Archive.SparseRat.Exponent 6 := ![4,11,5,1,2,0]

private def ce3928 : Archive.SparseRat.Exponent 6 := ![4,12,5,1,2,0]

private def ce3929 : Archive.SparseRat.Exponent 6 := ![3,11,6,1,2,0]

private def ce3930 : Archive.SparseRat.Exponent 6 := ![3,12,6,1,2,0]

private def ce3931 : Archive.SparseRat.Exponent 6 := ![3,13,6,1,2,0]

private def ce3932 : Archive.SparseRat.Exponent 6 := ![2,12,8,1,2,0]

private def ce3933 : Archive.SparseRat.Exponent 6 := ![2,13,8,1,2,0]

private def ce3934 : Archive.SparseRat.Exponent 6 := ![7,6,2,1,3,0]

private def ce3935 : Archive.SparseRat.Exponent 6 := ![7,7,2,1,3,0]

private def ce3936 : Archive.SparseRat.Exponent 6 := ![7,8,2,1,3,0]

private def ce3937 : Archive.SparseRat.Exponent 6 := ![6,8,3,1,3,0]

private def ce3938 : Archive.SparseRat.Exponent 6 := ![6,9,3,1,3,0]

private def ce3939 : Archive.SparseRat.Exponent 6 := ![5,9,4,1,3,0]

private def ce3940 : Archive.SparseRat.Exponent 6 := ![5,10,4,1,3,0]

private def ce3941 : Archive.SparseRat.Exponent 6 := ![4,10,5,1,3,0]

private def ce3942 : Archive.SparseRat.Exponent 6 := ![4,11,5,1,3,0]

private def ce3943 : Archive.SparseRat.Exponent 6 := ![3,10,6,1,3,0]

private def ce3944 : Archive.SparseRat.Exponent 6 := ![3,11,6,1,3,0]

private def ce3945 : Archive.SparseRat.Exponent 6 := ![3,12,6,1,3,0]

private def ce3946 : Archive.SparseRat.Exponent 6 := ![2,11,8,1,3,0]

private def ce3947 : Archive.SparseRat.Exponent 6 := ![2,12,8,1,3,0]

private def ce3948 : Archive.SparseRat.Exponent 6 := ![1,12,10,1,3,0]

private def ce3949 : Archive.SparseRat.Exponent 6 := ![2,10,8,1,4,0]

private def ce3950 : Archive.SparseRat.Exponent 6 := ![2,11,8,1,4,0]

private def ce3951 : Archive.SparseRat.Exponent 6 := ![1,11,10,1,4,0]

private def ce3952 : Archive.SparseRat.Exponent 6 := ![1,10,10,1,5,0]

private def ce3953 : Archive.SparseRat.Exponent 6 := ![3,11,6,1,1,0]

private def ce3954 : Archive.SparseRat.Exponent 6 := ![7,6,2,1,2,0]

private def ce3955 : Archive.SparseRat.Exponent 6 := ![2,11,7,1,2,0]

private def ce3956 : Archive.SparseRat.Exponent 6 := ![2,12,7,1,2,0]

private def ce3957 : Archive.SparseRat.Exponent 6 := ![2,13,7,1,2,0]

private def ce3958 : Archive.SparseRat.Exponent 6 := ![2,11,8,1,2,0]

private def ce3959 : Archive.SparseRat.Exponent 6 := ![7,5,2,1,3,0]

private def ce3960 : Archive.SparseRat.Exponent 6 := ![2,10,7,1,3,0]

private def ce3961 : Archive.SparseRat.Exponent 6 := ![2,11,7,1,3,0]

private def ce3962 : Archive.SparseRat.Exponent 6 := ![2,12,7,1,3,0]

private def ce3963 : Archive.SparseRat.Exponent 6 := ![2,10,8,1,3,0]

private def ce3964 : Archive.SparseRat.Exponent 6 := ![1,11,9,1,3,0]

private def ce3965 : Archive.SparseRat.Exponent 6 := ![1,12,9,1,3,0]

private def ce3966 : Archive.SparseRat.Exponent 6 := ![1,11,10,1,3,0]

private def ce3967 : Archive.SparseRat.Exponent 6 := ![6,7,3,1,4,0]

private def ce3968 : Archive.SparseRat.Exponent 6 := ![5,8,4,1,4,0]

private def ce3969 : Archive.SparseRat.Exponent 6 := ![4,9,5,1,4,0]

private def ce3970 : Archive.SparseRat.Exponent 6 := ![3,10,6,1,4,0]

private def ce3971 : Archive.SparseRat.Exponent 6 := ![2,10,7,1,4,0]

private def ce3972 : Archive.SparseRat.Exponent 6 := ![2,11,7,1,4,0]

private def ce3973 : Archive.SparseRat.Exponent 6 := ![2,9,8,1,4,0]

private def ce3974 : Archive.SparseRat.Exponent 6 := ![1,10,9,1,4,0]

private def ce3975 : Archive.SparseRat.Exponent 6 := ![1,11,9,1,4,0]

private def ce3976 : Archive.SparseRat.Exponent 6 := ![1,10,10,1,4,0]

private def ce3977 : Archive.SparseRat.Exponent 6 := ![0,11,11,1,4,0]

private def ce3978 : Archive.SparseRat.Exponent 6 := ![6,6,4,1,5,0]

private def ce3979 : Archive.SparseRat.Exponent 6 := ![5,7,5,1,5,0]

private def ce3980 : Archive.SparseRat.Exponent 6 := ![4,8,6,1,5,0]

private def ce3981 : Archive.SparseRat.Exponent 6 := ![3,9,7,1,5,0]

private def ce3982 : Archive.SparseRat.Exponent 6 := ![2,9,8,1,5,0]

private def ce3983 : Archive.SparseRat.Exponent 6 := ![2,10,8,1,5,0]

private def ce3984 : Archive.SparseRat.Exponent 6 := ![1,9,9,1,5,0]

private def ce3985 : Archive.SparseRat.Exponent 6 := ![1,10,9,1,5,0]

private def ce3986 : Archive.SparseRat.Exponent 6 := ![1,9,10,1,5,0]

private def ce3987 : Archive.SparseRat.Exponent 6 := ![0,10,11,1,5,0]

private def ce3988 : Archive.SparseRat.Exponent 6 := ![0,10,12,1,5,0]

private def ce3989 : Archive.SparseRat.Exponent 6 := ![6,5,5,1,6,0]

private def ce3990 : Archive.SparseRat.Exponent 6 := ![5,6,6,1,6,0]

private def ce3991 : Archive.SparseRat.Exponent 6 := ![4,7,7,1,6,0]

private def ce3992 : Archive.SparseRat.Exponent 6 := ![3,8,8,1,6,0]

private def ce3993 : Archive.SparseRat.Exponent 6 := ![2,8,9,1,6,0]

private def ce3994 : Archive.SparseRat.Exponent 6 := ![2,9,9,1,6,0]

private def ce3995 : Archive.SparseRat.Exponent 6 := ![1,8,10,1,6,0]

private def ce3996 : Archive.SparseRat.Exponent 6 := ![1,9,10,1,6,0]

private def ce3997 : Archive.SparseRat.Exponent 6 := ![0,9,11,1,6,0]

private def ce3998 : Archive.SparseRat.Exponent 6 := ![0,9,12,1,6,0]

private def ce3999 : Archive.SparseRat.Exponent 6 := ![6,2,6,1,7,0]

private def ce4000 : Archive.SparseRat.Exponent 6 := ![6,3,6,1,7,0]

private def ce4001 : Archive.SparseRat.Exponent 6 := ![6,4,6,1,7,0]

private def ce4002 : Archive.SparseRat.Exponent 6 := ![5,4,7,1,7,0]

private def ce4003 : Archive.SparseRat.Exponent 6 := ![5,5,7,1,7,0]

private def ce4004 : Archive.SparseRat.Exponent 6 := ![4,5,8,1,7,0]

private def ce4005 : Archive.SparseRat.Exponent 6 := ![4,6,8,1,7,0]

private def ce4006 : Archive.SparseRat.Exponent 6 := ![3,6,9,1,7,0]

private def ce4007 : Archive.SparseRat.Exponent 6 := ![3,7,9,1,7,0]

private def ce4008 : Archive.SparseRat.Exponent 6 := ![2,6,10,1,7,0]

private def ce4009 : Archive.SparseRat.Exponent 6 := ![2,7,10,1,7,0]

private def ce4010 : Archive.SparseRat.Exponent 6 := ![2,8,10,1,7,0]

private def ce4011 : Archive.SparseRat.Exponent 6 := ![1,7,11,1,7,0]

private def ce4012 : Archive.SparseRat.Exponent 6 := ![1,8,11,1,7,0]

private def ce4013 : Archive.SparseRat.Exponent 6 := ![0,8,12,1,7,0]

private def ce4014 : Archive.SparseRat.Exponent 6 := ![7,9,0,1,0,0]

private def ce4015 : Archive.SparseRat.Exponent 6 := ![7,10,0,1,0,0]

private def ce4016 : Archive.SparseRat.Exponent 6 := ![7,11,0,1,0,0]

private def ce4017 : Archive.SparseRat.Exponent 6 := ![6,10,1,1,0,0]

private def ce4018 : Archive.SparseRat.Exponent 6 := ![6,11,1,1,0,0]

private def ce4019 : Archive.SparseRat.Exponent 6 := ![6,12,1,1,0,0]

private def ce4020 : Archive.SparseRat.Exponent 6 := ![5,11,2,1,0,0]

private def ce4021 : Archive.SparseRat.Exponent 6 := ![5,12,2,1,0,0]

private def ce4022 : Archive.SparseRat.Exponent 6 := ![5,13,2,1,0,0]

private def ce4023 : Archive.SparseRat.Exponent 6 := ![4,12,3,1,0,0]

private def ce4024 : Archive.SparseRat.Exponent 6 := ![4,13,3,1,0,0]

private def ce4025 : Archive.SparseRat.Exponent 6 := ![4,14,3,1,0,0]

private def ce4026 : Archive.SparseRat.Exponent 6 := ![3,13,4,1,0,0]

private def ce4027 : Archive.SparseRat.Exponent 6 := ![3,14,4,1,0,0]

private def ce4028 : Archive.SparseRat.Exponent 6 := ![3,15,4,1,0,0]

private def ce4029 : Archive.SparseRat.Exponent 6 := ![7,8,0,1,1,0]

private def ce4030 : Archive.SparseRat.Exponent 6 := ![7,9,0,1,1,0]

private def ce4031 : Archive.SparseRat.Exponent 6 := ![7,10,0,1,1,0]

private def ce4032 : Archive.SparseRat.Exponent 6 := ![7,8,1,1,1,0]

private def ce4033 : Archive.SparseRat.Exponent 6 := ![7,9,1,1,1,0]

private def ce4034 : Archive.SparseRat.Exponent 6 := ![6,10,1,1,1,0]

private def ce4035 : Archive.SparseRat.Exponent 6 := ![7,10,1,1,1,0]

private def ce4036 : Archive.SparseRat.Exponent 6 := ![6,11,1,1,1,0]

private def ce4037 : Archive.SparseRat.Exponent 6 := ![6,10,2,1,1,0]

private def ce4038 : Archive.SparseRat.Exponent 6 := ![5,11,2,1,1,0]

private def ce4039 : Archive.SparseRat.Exponent 6 := ![6,11,2,1,1,0]

private def ce4040 : Archive.SparseRat.Exponent 6 := ![5,12,2,1,1,0]

private def ce4041 : Archive.SparseRat.Exponent 6 := ![5,11,3,1,1,0]

private def ce4042 : Archive.SparseRat.Exponent 6 := ![4,12,3,1,1,0]

private def ce4043 : Archive.SparseRat.Exponent 6 := ![5,12,3,1,1,0]

private def ce4044 : Archive.SparseRat.Exponent 6 := ![4,13,3,1,1,0]

private def ce4045 : Archive.SparseRat.Exponent 6 := ![3,12,4,1,1,0]

private def ce4046 : Archive.SparseRat.Exponent 6 := ![4,12,4,1,1,0]

private def ce4047 : Archive.SparseRat.Exponent 6 := ![3,13,4,1,1,0]

private def ce4048 : Archive.SparseRat.Exponent 6 := ![4,13,4,1,1,0]

private def ce4049 : Archive.SparseRat.Exponent 6 := ![3,14,4,1,1,0]

private def ce4050 : Archive.SparseRat.Exponent 6 := ![3,11,5,1,1,0]

private def ce4051 : Archive.SparseRat.Exponent 6 := ![3,12,5,1,1,0]

private def ce4052 : Archive.SparseRat.Exponent 6 := ![3,13,5,1,1,0]

private def ce4053 : Archive.SparseRat.Exponent 6 := ![3,14,5,1,1,0]

private def ce4054 : Archive.SparseRat.Exponent 6 := ![2,12,6,1,1,0]

private def ce4055 : Archive.SparseRat.Exponent 6 := ![2,13,6,1,1,0]

private def ce4056 : Archive.SparseRat.Exponent 6 := ![2,14,6,1,1,0]

private def ce4057 : Archive.SparseRat.Exponent 6 := ![7,7,0,1,2,0]

private def ce4058 : Archive.SparseRat.Exponent 6 := ![7,8,0,1,2,0]

private def ce4059 : Archive.SparseRat.Exponent 6 := ![7,9,0,1,2,0]

private def ce4060 : Archive.SparseRat.Exponent 6 := ![7,7,1,1,2,0]

private def ce4061 : Archive.SparseRat.Exponent 6 := ![7,8,1,1,2,0]

private def ce4062 : Archive.SparseRat.Exponent 6 := ![6,9,1,1,2,0]

private def ce4063 : Archive.SparseRat.Exponent 6 := ![7,9,1,1,2,0]

private def ce4064 : Archive.SparseRat.Exponent 6 := ![6,10,1,1,2,0]

private def ce4065 : Archive.SparseRat.Exponent 6 := ![6,9,2,1,2,0]

private def ce4066 : Archive.SparseRat.Exponent 6 := ![5,10,2,1,2,0]

private def ce4067 : Archive.SparseRat.Exponent 6 := ![6,10,2,1,2,0]

private def ce4068 : Archive.SparseRat.Exponent 6 := ![5,11,2,1,2,0]

private def ce4069 : Archive.SparseRat.Exponent 6 := ![5,10,3,1,2,0]

private def ce4070 : Archive.SparseRat.Exponent 6 := ![4,11,3,1,2,0]

private def ce4071 : Archive.SparseRat.Exponent 6 := ![5,11,3,1,2,0]

private def ce4072 : Archive.SparseRat.Exponent 6 := ![4,12,3,1,2,0]

private def ce4073 : Archive.SparseRat.Exponent 6 := ![4,11,4,1,2,0]

private def ce4074 : Archive.SparseRat.Exponent 6 := ![3,12,4,1,2,0]

private def ce4075 : Archive.SparseRat.Exponent 6 := ![4,12,4,1,2,0]

private def ce4076 : Archive.SparseRat.Exponent 6 := ![3,13,4,1,2,0]

private def ce4077 : Archive.SparseRat.Exponent 6 := ![3,11,5,1,2,0]

private def ce4078 : Archive.SparseRat.Exponent 6 := ![3,12,5,1,2,0]

private def ce4079 : Archive.SparseRat.Exponent 6 := ![3,13,5,1,2,0]

private def ce4080 : Archive.SparseRat.Exponent 6 := ![2,11,6,1,2,0]

private def ce4081 : Archive.SparseRat.Exponent 6 := ![2,12,6,1,2,0]

private def ce4082 : Archive.SparseRat.Exponent 6 := ![2,13,6,1,2,0]

private def ce4083 : Archive.SparseRat.Exponent 6 := ![1,12,8,1,2,0]

private def ce4084 : Archive.SparseRat.Exponent 6 := ![1,13,8,1,2,0]

private def ce4085 : Archive.SparseRat.Exponent 6 := ![7,6,1,1,3,0]

private def ce4086 : Archive.SparseRat.Exponent 6 := ![7,7,1,1,3,0]

private def ce4087 : Archive.SparseRat.Exponent 6 := ![7,8,1,1,3,0]

private def ce4088 : Archive.SparseRat.Exponent 6 := ![6,8,2,1,3,0]

private def ce4089 : Archive.SparseRat.Exponent 6 := ![6,9,2,1,3,0]

private def ce4090 : Archive.SparseRat.Exponent 6 := ![5,9,3,1,3,0]

private def ce4091 : Archive.SparseRat.Exponent 6 := ![5,10,3,1,3,0]

private def ce4092 : Archive.SparseRat.Exponent 6 := ![4,10,4,1,3,0]

private def ce4093 : Archive.SparseRat.Exponent 6 := ![4,11,4,1,3,0]

private def ce4094 : Archive.SparseRat.Exponent 6 := ![3,11,5,1,3,0]

private def ce4095 : Archive.SparseRat.Exponent 6 := ![3,12,5,1,3,0]

private def ce4096 : Archive.SparseRat.Exponent 6 := ![2,11,6,1,3,0]

private def ce4097 : Archive.SparseRat.Exponent 6 := ![2,12,6,1,3,0]

private def ce4098 : Archive.SparseRat.Exponent 6 := ![1,11,8,1,3,0]

private def ce4099 : Archive.SparseRat.Exponent 6 := ![1,12,8,1,3,0]

private def ce4100 : Archive.SparseRat.Exponent 6 := ![0,12,10,1,3,0]

private def ce4101 : Archive.SparseRat.Exponent 6 := ![7,5,2,1,4,0]

private def ce4102 : Archive.SparseRat.Exponent 6 := ![7,6,2,1,4,0]

private def ce4103 : Archive.SparseRat.Exponent 6 := ![7,7,2,1,4,0]

private def ce4104 : Archive.SparseRat.Exponent 6 := ![6,8,3,1,4,0]

private def ce4105 : Archive.SparseRat.Exponent 6 := ![5,9,4,1,4,0]

private def ce4106 : Archive.SparseRat.Exponent 6 := ![4,10,5,1,4,0]

private def ce4107 : Archive.SparseRat.Exponent 6 := ![3,11,6,1,4,0]

private def ce4108 : Archive.SparseRat.Exponent 6 := ![1,10,8,1,4,0]

private def ce4109 : Archive.SparseRat.Exponent 6 := ![1,11,8,1,4,0]

private def ce4110 : Archive.SparseRat.Exponent 6 := ![0,11,10,1,4,0]

private def ce4111 : Archive.SparseRat.Exponent 6 := ![7,4,3,1,5,0]

private def ce4112 : Archive.SparseRat.Exponent 6 := ![7,5,3,1,5,0]

private def ce4113 : Archive.SparseRat.Exponent 6 := ![7,6,3,1,5,0]

private def ce4114 : Archive.SparseRat.Exponent 6 := ![6,7,4,1,5,0]

private def ce4115 : Archive.SparseRat.Exponent 6 := ![5,8,5,1,5,0]

private def ce4116 : Archive.SparseRat.Exponent 6 := ![4,9,6,1,5,0]

private def ce4117 : Archive.SparseRat.Exponent 6 := ![3,10,7,1,5,0]

private def ce4118 : Archive.SparseRat.Exponent 6 := ![0,10,10,1,5,0]

private def ce4119 : Archive.SparseRat.Exponent 6 := ![7,3,4,1,6,0]

private def ce4120 : Archive.SparseRat.Exponent 6 := ![7,4,4,1,6,0]

private def ce4121 : Archive.SparseRat.Exponent 6 := ![7,5,4,1,6,0]

private def ce4122 : Archive.SparseRat.Exponent 6 := ![6,6,5,1,6,0]

private def ce4123 : Archive.SparseRat.Exponent 6 := ![5,7,6,1,6,0]

private def ce4124 : Archive.SparseRat.Exponent 6 := ![4,8,7,1,6,0]

private def ce4125 : Archive.SparseRat.Exponent 6 := ![3,9,8,1,6,0]

private def ce4126 : Archive.SparseRat.Exponent 6 := ![7,2,5,1,7,0]

private def ce4127 : Archive.SparseRat.Exponent 6 := ![7,3,5,1,7,0]

private def ce4128 : Archive.SparseRat.Exponent 6 := ![7,4,5,1,7,0]

private def ce4129 : Archive.SparseRat.Exponent 6 := ![6,5,6,1,7,0]

private def ce4130 : Archive.SparseRat.Exponent 6 := ![5,6,7,1,7,0]

private def ce4131 : Archive.SparseRat.Exponent 6 := ![4,7,8,1,7,0]

private def ce4132 : Archive.SparseRat.Exponent 6 := ![3,8,9,1,7,0]

private def ce4133 : Archive.SparseRat.Exponent 6 := ![7,8,1,1,0,0]

private def ce4134 : Archive.SparseRat.Exponent 6 := ![7,9,1,1,0,0]

private def ce4135 : Archive.SparseRat.Exponent 6 := ![7,10,1,1,0,0]

private def ce4136 : Archive.SparseRat.Exponent 6 := ![6,9,2,1,0,0]

private def ce4137 : Archive.SparseRat.Exponent 6 := ![6,10,2,1,0,0]

private def ce4138 : Archive.SparseRat.Exponent 6 := ![6,11,2,1,0,0]

private def ce4139 : Archive.SparseRat.Exponent 6 := ![5,10,3,1,0,0]

private def ce4140 : Archive.SparseRat.Exponent 6 := ![5,11,3,1,0,0]

private def ce4141 : Archive.SparseRat.Exponent 6 := ![5,12,3,1,0,0]

private def ce4142 : Archive.SparseRat.Exponent 6 := ![4,11,4,1,0,0]

private def ce4143 : Archive.SparseRat.Exponent 6 := ![4,12,4,1,0,0]

private def ce4144 : Archive.SparseRat.Exponent 6 := ![4,13,4,1,0,0]

private def ce4145 : Archive.SparseRat.Exponent 6 := ![3,12,5,1,0,0]

private def ce4146 : Archive.SparseRat.Exponent 6 := ![3,13,5,1,0,0]

private def ce4147 : Archive.SparseRat.Exponent 6 := ![3,14,5,1,0,0]

private def ce4148 : Archive.SparseRat.Exponent 6 := ![7,7,1,1,1,0]

private def ce4149 : Archive.SparseRat.Exponent 6 := ![2,12,7,1,1,0]

private def ce4150 : Archive.SparseRat.Exponent 6 := ![2,13,7,1,1,0]

private def ce4151 : Archive.SparseRat.Exponent 6 := ![7,6,1,1,2,0]

private def ce4152 : Archive.SparseRat.Exponent 6 := ![1,12,9,1,2,0]

private def ce4153 : Archive.SparseRat.Exponent 6 := ![3,10,7,1,1,0]

private def ce4154 : Archive.SparseRat.Exponent 6 := ![3,11,7,1,1,0]

private def ce4155 : Archive.SparseRat.Exponent 6 := ![3,12,7,1,1,0]

private def ce4156 : Archive.SparseRat.Exponent 6 := ![3,13,7,1,1,0]

private def ce4157 : Archive.SparseRat.Exponent 6 := ![2,10,9,1,2,0]

private def ce4158 : Archive.SparseRat.Exponent 6 := ![2,11,9,1,2,0]

private def ce4159 : Archive.SparseRat.Exponent 6 := ![2,12,9,1,2,0]

private def ce4160 : Archive.SparseRat.Exponent 6 := ![7,4,3,1,3,0]

private def ce4161 : Archive.SparseRat.Exponent 6 := ![1,10,11,1,3,0]

private def ce4162 : Archive.SparseRat.Exponent 6 := ![1,11,11,1,3,0]

private def ce4163 : Archive.SparseRat.Exponent 6 := ![7,3,4,1,4,0]

private def ce4164 : Archive.SparseRat.Exponent 6 := ![7,2,5,1,5,0]

private def ce4165 : Archive.SparseRat.Exponent 6 := ![1,8,11,1,5,0]

private def ce4166 : Archive.SparseRat.Exponent 6 := ![7,1,6,1,6,0]

private def ce4167 : Archive.SparseRat.Exponent 6 := ![7,1,7,1,6,0]

private def ce4168 : Archive.SparseRat.Exponent 6 := ![6,2,8,1,6,0]

private def ce4169 : Archive.SparseRat.Exponent 6 := ![5,3,9,1,6,0]

private def ce4170 : Archive.SparseRat.Exponent 6 := ![4,4,10,1,6,0]

private def ce4171 : Archive.SparseRat.Exponent 6 := ![3,5,11,1,6,0]

private def ce4172 : Archive.SparseRat.Exponent 6 := ![2,6,11,1,6,0]

private def ce4173 : Archive.SparseRat.Exponent 6 := ![2,6,12,1,6,0]

private def ce4174 : Archive.SparseRat.Exponent 6 := ![1,7,12,1,6,0]

private def ce4175 : Archive.SparseRat.Exponent 6 := ![1,7,13,1,6,0]

private def ce4176 : Archive.SparseRat.Exponent 6 := ![7,0,7,1,7,0]

private def ce4177 : Archive.SparseRat.Exponent 6 := ![6,1,8,1,7,0]

private def ce4178 : Archive.SparseRat.Exponent 6 := ![5,2,9,1,7,0]

private def ce4179 : Archive.SparseRat.Exponent 6 := ![4,3,10,1,7,0]

private def ce4180 : Archive.SparseRat.Exponent 6 := ![3,4,11,1,7,0]

private def ce4181 : Archive.SparseRat.Exponent 6 := ![2,5,12,1,7,0]

private def ce4182 : Archive.SparseRat.Exponent 6 := ![1,6,13,1,7,0]

private def ce4183 : Archive.SparseRat.Exponent 6 := ![1,7,11,1,6,0]

private def ce4184 : Archive.SparseRat.Exponent 6 := ![0,8,13,1,6,0]

private def ce4185 : Archive.SparseRat.Exponent 6 := ![6,1,7,1,7,0]

private def ce4186 : Archive.SparseRat.Exponent 6 := ![5,2,8,1,7,0]

private def ce4187 : Archive.SparseRat.Exponent 6 := ![4,3,9,1,7,0]

private def ce4188 : Archive.SparseRat.Exponent 6 := ![3,4,10,1,7,0]

private def ce4189 : Archive.SparseRat.Exponent 6 := ![2,5,11,1,7,0]

private def ce4190 : Archive.SparseRat.Exponent 6 := ![1,6,12,1,7,0]

private def ce4191 : Archive.SparseRat.Exponent 6 := ![0,7,13,1,7,0]

private def cq0000 : Rat := (1 : Rat)

private def cq0001 : Rat := (2 : Rat)

private def cq0002 : Rat := (-2 : Rat)

private def cq0003 : Rat := (-1 : Rat)

private def cq0004 : Rat := (4 : Rat)

private def cq0005 : Rat := (-4 : Rat)

private def cq0006 : Rat := (-8 : Rat)

private def cq0007 : Rat := (8 : Rat)

private def cq0008 : Rat := (6 : Rat)

private def cq0009 : Rat := (-3 : Rat)

private def cq0010 : Rat := (-6 : Rat)

private def cq0011 : Rat := (3 : Rat)

private def cq0012 : Rat := (-16 : Rat)

private def cq0013 : Rat := (24 : Rat)

private def cq0014 : Rat := (-12 : Rat)

private def cq0015 : Rat := (-32 : Rat)

private def cq0016 : Rat := (48 : Rat)

private def cq0017 : Rat := (-24 : Rat)

private def cq0018 : Rat := (-48 : Rat)

private def cq0019 : Rat := (72 : Rat)

private def cq0020 : Rat := (-36 : Rat)

private def cq0021 : Rat := (-128 : Rat)

private def cq0022 : Rat := (176 : Rat)

private def cq0023 : Rat := (-80 : Rat)

private def cq0024 : Rat := (12 : Rat)

private def cq0025 : Rat := (-112 : Rat)

private def cq0026 : Rat := (136 : Rat)

private def cq0027 : Rat := (-52 : Rat)

private def cq0028 : Rat := (32 : Rat)

private def cq0029 : Rat := (-160 : Rat)

private def cq0030 : Rat := (208 : Rat)

private def cq0031 : Rat := (-88 : Rat)

private def cq0032 : Rat := (-192 : Rat)

private def cq0033 : Rat := (-68 : Rat)

private def cq0034 : Rat := (-96 : Rat)

private def cq0035 : Rat := (80 : Rat)

private def cq0036 : Rat := (-64 : Rat)

private def cq0037 : Rat := (96 : Rat)

private def cq0038 : Rat := (-28 : Rat)

private def cq0039 : Rat := (16 : Rat)

private def cq0040 : Rat := (52 : Rat)

private def cq0041 : Rat := (64 : Rat)

private def cq0042 : Rat := (-72 : Rat)

private def cq0043 : Rat := (36 : Rat)

private def cq0044 : Rat := (144 : Rat)

private def cq0045 : Rat := (84 : Rat)

private def cq0046 : Rat := (152 : Rat)

private def cq0047 : Rat := (-172 : Rat)

private def cq0048 : Rat := (60 : Rat)

private def cq0049 : Rat := (-56 : Rat)

private def cq0050 : Rat := (112 : Rat)

private def cq0051 : Rat := (-144 : Rat)

private def cq0052 : Rat := (-152 : Rat)

private def cq0053 : Rat := (-40 : Rat)

private def cq0054 : Rat := (14 : Rat)

private def cq0055 : Rat := (160 : Rat)

private def cq0056 : Rat := (-304 : Rat)

private def cq0057 : Rat := (216 : Rat)

private def cq0058 : Rat := (128 : Rat)

private def cq0059 : Rat := (-224 : Rat)

private def cq0060 : Rat := (288 : Rat)

private def cq0061 : Rat := (-528 : Rat)

private def cq0062 : Rat := (360 : Rat)

private def cq0063 : Rat := (-108 : Rat)

private def cq0064 : Rat := (304 : Rat)

private def cq0065 : Rat := (-496 : Rat)

private def cq0066 : Rat := (292 : Rat)

private def cq0067 : Rat := (-176 : Rat)

private def cq0068 : Rat := (-136 : Rat)

private def cq0069 : Rat := (224 : Rat)

private def cq0070 : Rat := (-400 : Rat)

private def cq0071 : Rat := (264 : Rat)

private def cq0072 : Rat := (-76 : Rat)

private def cq0073 : Rat := (-448 : Rat)

private def cq0074 : Rat := (248 : Rat)

private def cq0075 : Rat := (-208 : Rat)

private def cq0076 : Rat := (88 : Rat)

private def cq0077 : Rat := (192 : Rat)

private def cq0078 : Rat := (68 : Rat)

private def cq0079 : Rat := (-20 : Rat)

private def cq0080 : Rat := (76 : Rat)

private def cq0081 : Rat := (28 : Rat)

private def cq0082 : Rat := (-104 : Rat)

private def cq0083 : Rat := (-288 : Rat)

private def cq0084 : Rat := (384 : Rat)

private def cq0085 : Rat := (-168 : Rat)

private def cq0086 : Rat := (344 : Rat)

private def cq0087 : Rat := (-120 : Rat)

private def cq0088 : Rat := (104 : Rat)

private def cq0089 : Rat := (-384 : Rat)

private def cq0090 : Rat := (168 : Rat)

private def cq0091 : Rat := (-344 : Rat)

private def cq0092 : Rat := (120 : Rat)

private def cq0093 : Rat := (-18 : Rat)

private def cq0094 : Rat := (-26 : Rat)

private def cq0095 : Rat := (-44 : Rat)

private def cq0096 : Rat := (-34 : Rat)

private def cq0097 : Rat := (40 : Rat)

private def cq0098 : Rat := (-14 : Rat)

private def cq0099 : Rat := (18 : Rat)

private def cq0100 : Rat := (56 : Rat)

private def cq0101 : Rat := (26 : Rat)

private def cq0102 : Rat := (44 : Rat)

private def cq0103 : Rat := (34 : Rat)

private def cq0104 : Rat := (240 : Rat)

private def cq0105 : Rat := (20 : Rat)

private def cq0106 : Rat := (10 : Rat)

private def cq0107 : Rat := (30 : Rat)

private def cq0108 : Rat := (-256 : Rat)

private def cq0109 : Rat := (416 : Rat)

private def cq0110 : Rat := (-248 : Rat)

private def cq0111 : Rat := (328 : Rat)

private def cq0112 : Rat := (38 : Rat)

private def cq0113 : Rat := (-320 : Rat)

private def cq0114 : Rat := (496 : Rat)

private def cq0115 : Rat := (-280 : Rat)

private def cq0116 : Rat := (512 : Rat)

private def cq0117 : Rat := (-240 : Rat)

private def cq0118 : Rat := (46 : Rat)

private def cq0119 : Rat := (92 : Rat)

private def cq0120 : Rat := (124 : Rat)

private def cq0121 : Rat := (256 : Rat)

private def cq0122 : Rat := (-352 : Rat)

private def cq0123 : Rat := (-272 : Rat)

private def cq0124 : Rat := (320 : Rat)

private def cq0125 : Rat := (-416 : Rat)

private def cq0126 : Rat := (352 : Rat)

private def cq0127 : Rat := (272 : Rat)

private def cq0128 : Rat := (-60 : Rat)

private def cq0129 : Rat := (-92 : Rat)

private def cq0130 : Rat := (-124 : Rat)

private def cq0131 : Rat := (22 : Rat)

private def cq0132 : Rat := (-184 : Rat)

private def cq0133 : Rat := (232 : Rat)

private def cq0134 : Rat := (-156 : Rat)

private def cq0135 : Rat := (-368 : Rat)

private def cq0136 : Rat := (296 : Rat)

private def cq0137 : Rat := (-100 : Rat)

private def cq0138 : Rat := (-312 : Rat)

private def cq0139 : Rat := (236 : Rat)

private def cq0140 : Rat := (-116 : Rat)

private def cq0141 : Rat := (-84 : Rat)

private def cq0142 : Rat := (312 : Rat)

private def cq0143 : Rat := (172 : Rat)

private def cq0144 : Rat := (-488 : Rat)

private def cq0145 : Rat := (-22 : Rat)

private def cq0146 : Rat := (-10 : Rat)

private def cq0147 : Rat := (464 : Rat)

private def cq0148 : Rat := (480 : Rat)

private def cq0149 : Rat := (-232 : Rat)

private def cq0150 : Rat := (116 : Rat)

private def cq0151 : Rat := (-50 : Rat)

private def cq0152 : Rat := (-132 : Rat)

private def cq0153 : Rat := (-30 : Rat)

private def cq0154 : Rat := (108 : Rat)

private def cq0155 : Rat := (-42 : Rat)

private def cq0156 : Rat := (280 : Rat)

private def cq0157 : Rat := (-46 : Rat)

private def cq0158 : Rat := (244 : Rat)

private def cq0159 : Rat := (-74 : Rat)

private def cq0160 : Rat := (448 : Rat)

private def cq0161 : Rat := (-440 : Rat)

private def cq0162 : Rat := (528 : Rat)

private def cq0163 : Rat := (376 : Rat)

private def cq0164 : Rat := (-360 : Rat)

private def cq0165 : Rat := (-216 : Rat)

private def cq0166 : Rat := (-62 : Rat)

private def cq0167 : Rat := (196 : Rat)

private def cq0168 : Rat := (-38 : Rat)

private def cq0169 : Rat := (-264 : Rat)

private def cq0170 : Rat := (640 : Rat)

private def cq0171 : Rat := (400 : Rat)

private def cq0172 : Rat := (-200 : Rat)

private def cq0173 : Rat := (432 : Rat)

private def cq0174 : Rat := (42 : Rat)

private def cq0175 : Rat := (5 : Rat)

private def cq0176 : Rat := (66 : Rat)

private def cq0177 : Rat := (180 : Rat)

private def cq0178 : Rat := (50 : Rat)

private def cq0179 : Rat := (268 : Rat)

private def cq0180 : Rat := (184 : Rat)

private def cq0181 : Rat := (140 : Rat)

private def cq0182 : Rat := (100 : Rat)

private def cq0183 : Rat := (-432 : Rat)

private def cq0184 : Rat := (-464 : Rat)

private def cq0185 : Rat := (-480 : Rat)

private def cq0186 : Rat := (-512 : Rat)

private def cq0187 : Rat := (368 : Rat)

private def cq0188 : Rat := (200 : Rat)

private def cq0189 : Rat := (-768 : Rat)

private def cq0190 : Rat := (1856 : Rat)

private def cq0191 : Rat := (-1792 : Rat)

private def cq0192 : Rat := (864 : Rat)

private def cq0193 : Rat := (-1472 : Rat)

private def cq0194 : Rat := (3424 : Rat)

private def cq0195 : Rat := (-3168 : Rat)

private def cq0196 : Rat := (1456 : Rat)

private def cq0197 : Rat := (-332 : Rat)

private def cq0198 : Rat := (-1408 : Rat)

private def cq0199 : Rat := (3136 : Rat)

private def cq0200 : Rat := (-2752 : Rat)

private def cq0201 : Rat := (1184 : Rat)

private def cq0202 : Rat := (-672 : Rat)

private def cq0203 : Rat := (1424 : Rat)

private def cq0204 : Rat := (-1168 : Rat)

private def cq0205 : Rat := (456 : Rat)

private def cq0206 : Rat := (-82 : Rat)

private def cq0207 : Rat := (800 : Rat)

private def cq0208 : Rat := (-800 : Rat)

private def cq0209 : Rat := (4224 : Rat)

private def cq0210 : Rat := (-3968 : Rat)

private def cq0211 : Rat := (-4160 : Rat)

private def cq0212 : Rat := (9184 : Rat)

private def cq0213 : Rat := (-8016 : Rat)

private def cq0214 : Rat := (3448 : Rat)

private def cq0215 : Rat := (-728 : Rat)

private def cq0216 : Rat := (-5120 : Rat)

private def cq0217 : Rat := (10496 : Rat)

private def cq0218 : Rat := (-8384 : Rat)

private def cq0219 : Rat := (3232 : Rat)

private def cq0220 : Rat := (-592 : Rat)

private def cq0221 : Rat := (-3520 : Rat)

private def cq0222 : Rat := (6624 : Rat)

private def cq0223 : Rat := (-4736 : Rat)

private def cq0224 : Rat := (1568 : Rat)

private def cq0225 : Rat := (-228 : Rat)

private def cq0226 : Rat := (-1280 : Rat)

private def cq0227 : Rat := (2176 : Rat)

private def cq0228 : Rat := (-1344 : Rat)

private def cq0229 : Rat := (-2048 : Rat)

private def cq0230 : Rat := (4736 : Rat)

private def cq0231 : Rat := (-4352 : Rat)

private def cq0232 : Rat := (1984 : Rat)

private def cq0233 : Rat := (-5568 : Rat)

private def cq0234 : Rat := (11808 : Rat)

private def cq0235 : Rat := (-9840 : Rat)

private def cq0236 : Rat := (4008 : Rat)

private def cq0237 : Rat := (-792 : Rat)

private def cq0238 : Rat := (-8320 : Rat)

private def cq0239 : Rat := (16000 : Rat)

private def cq0240 : Rat := (-11872 : Rat)

private def cq0241 : Rat := (4192 : Rat)

private def cq0242 : Rat := (-688 : Rat)

private def cq0243 : Rat := (-7360 : Rat)

private def cq0244 : Rat := (12640 : Rat)

private def cq0245 : Rat := (-8128 : Rat)

private def cq0246 : Rat := (2368 : Rat)

private def cq0247 : Rat := (-292 : Rat)

private def cq0248 : Rat := (-3840 : Rat)

private def cq0249 : Rat := (5760 : Rat)

private def cq0250 : Rat := (-3072 : Rat)

private def cq0251 : Rat := (672 : Rat)

private def cq0252 : Rat := (-1088 : Rat)

private def cq0253 : Rat := (1376 : Rat)

private def cq0254 : Rat := (-560 : Rat)

private def cq0255 : Rat := (-1152 : Rat)

private def cq0256 : Rat := (2624 : Rat)

private def cq0257 : Rat := (-2368 : Rat)

private def cq0258 : Rat := (1056 : Rat)

private def cq0259 : Rat := (-3584 : Rat)

private def cq0260 : Rat := (7360 : Rat)

private def cq0261 : Rat := (-5904 : Rat)

private def cq0262 : Rat := (2296 : Rat)

private def cq0263 : Rat := (-428 : Rat)

private def cq0264 : Rat := (-6272 : Rat)

private def cq0265 : Rat := (11456 : Rat)

private def cq0266 : Rat := (-8000 : Rat)

private def cq0267 : Rat := (-392 : Rat)

private def cq0268 : Rat := (-6720 : Rat)

private def cq0269 : Rat := (10720 : Rat)

private def cq0270 : Rat := (-6320 : Rat)

private def cq0271 : Rat := (1656 : Rat)

private def cq0272 : Rat := (-178 : Rat)

private def cq0273 : Rat := (-4480 : Rat)

private def cq0274 : Rat := (6080 : Rat)

private def cq0275 : Rat := (-2880 : Rat)

private def cq0276 : Rat := (544 : Rat)

private def cq0277 : Rat := (576 : Rat)

private def cq0278 : Rat := (-896 : Rat)

private def cq0279 : Rat := (1792 : Rat)

private def cq0280 : Rat := (-1392 : Rat)

private def cq0281 : Rat := (520 : Rat)

private def cq0282 : Rat := (-2080 : Rat)

private def cq0283 : Rat := (-2240 : Rat)

private def cq0284 : Rat := (3360 : Rat)

private def cq0285 : Rat := (-1840 : Rat)

private def cq0286 : Rat := (440 : Rat)

private def cq0287 : Rat := (2240 : Rat)

private def cq0288 : Rat := (-960 : Rat)

private def cq0289 : Rat := (896 : Rat)

private def cq0290 : Rat := (-640 : Rat)

private def cq0291 : Rat := (960 : Rat)

private def cq0292 : Rat := (1280 : Rat)

private def cq0293 : Rat := (2944 : Rat)

private def cq0294 : Rat := (336 : Rat)

private def cq0295 : Rat := (2560 : Rat)

private def cq0296 : Rat := (-5888 : Rat)

private def cq0297 : Rat := (5376 : Rat)

private def cq0298 : Rat := (-2432 : Rat)

private def cq0299 : Rat := (-5632 : Rat)

private def cq0300 : Rat := (4864 : Rat)

private def cq0301 : Rat := (-2688 : Rat)

private def cq0302 : Rat := (-832 : Rat)

private def cq0303 : Rat := (2304 : Rat)

private def cq0304 : Rat := (-5376 : Rat)

private def cq0305 : Rat := (4992 : Rat)

private def cq0306 : Rat := (-2304 : Rat)

private def cq0307 : Rat := (-12480 : Rat)

private def cq0308 : Rat := (10656 : Rat)

private def cq0309 : Rat := (-4464 : Rat)

private def cq0310 : Rat := (912 : Rat)

private def cq0311 : Rat := (7680 : Rat)

private def cq0312 : Rat := (-15360 : Rat)

private def cq0313 : Rat := (11904 : Rat)

private def cq0314 : Rat := (-4416 : Rat)

private def cq0315 : Rat := (768 : Rat)

private def cq0316 : Rat := (-10560 : Rat)

private def cq0317 : Rat := (7296 : Rat)

private def cq0318 : Rat := (-576 : Rat)

private def cq0319 : Rat := (-4096 : Rat)

private def cq0320 : Rat := (3712 : Rat)

private def cq0321 : Rat := (-1664 : Rat)

private def cq0322 : Rat := (-11136 : Rat)

private def cq0323 : Rat := (9024 : Rat)

private def cq0324 : Rat := (-3552 : Rat)

private def cq0325 : Rat := (8960 : Rat)

private def cq0326 : Rat := (-16640 : Rat)

private def cq0327 : Rat := (11840 : Rat)

private def cq0328 : Rat := (608 : Rat)

private def cq0329 : Rat := (-14720 : Rat)

private def cq0330 : Rat := (-7680 : Rat)

private def cq0331 : Rat := (3840 : Rat)

private def cq0332 : Rat := (-2176 : Rat)

private def cq0333 : Rat := (832 : Rat)

private def cq0334 : Rat := (1024 : Rat)

private def cq0335 : Rat := (2784 : Rat)

private def cq0336 : Rat := (-1040 : Rat)

private def cq0337 : Rat := (3584 : Rat)

private def cq0338 : Rat := (4160 : Rat)

private def cq0339 : Rat := (4480 : Rat)

private def cq0340 : Rat := (3680 : Rat)

private def cq0341 : Rat := (-880 : Rat)

private def cq0342 : Rat := (1920 : Rat)

private def cq0343 : Rat := (-1440 : Rat)

private def cq0344 : Rat := (600 : Rat)

private def cq0345 : Rat := (-1120 : Rat)

private def cq0346 : Rat := (1600 : Rat)

private def cq0347 : Rat := (-1200 : Rat)

private def cq0348 : Rat := (500 : Rat)

private def cq0349 : Rat := (-110 : Rat)

private def cq0350 : Rat := (1536 : Rat)

private def cq0351 : Rat := (-5248 : Rat)

private def cq0352 : Rat := (-5312 : Rat)

private def cq0353 : Rat := (2144 : Rat)

private def cq0354 : Rat := (-456 : Rat)

private def cq0355 : Rat := (-9792 : Rat)

private def cq0356 : Rat := (13184 : Rat)

private def cq0357 : Rat := (-9248 : Rat)

private def cq0358 : Rat := (3576 : Rat)

private def cq0359 : Rat := (-724 : Rat)

private def cq0360 : Rat := (2816 : Rat)

private def cq0361 : Rat := (-9088 : Rat)

private def cq0362 : Rat := (11776 : Rat)

private def cq0363 : Rat := (-7872 : Rat)

private def cq0364 : Rat := (2864 : Rat)

private def cq0365 : Rat := (-536 : Rat)

private def cq0366 : Rat := (1344 : Rat)

private def cq0367 : Rat := (-4192 : Rat)

private def cq0368 : Rat := (5184 : Rat)

private def cq0369 : Rat := (-3248 : Rat)

private def cq0370 : Rat := (1076 : Rat)

private def cq0371 : Rat := (-174 : Rat)

private def cq0372 : Rat := (3200 : Rat)

private def cq0373 : Rat := (-2400 : Rat)

private def cq0374 : Rat := (1000 : Rat)

private def cq0375 : Rat := (-220 : Rat)

private def cq0376 : Rat := (-12032 : Rat)

private def cq0377 : Rat := (3072 : Rat)

private def cq0378 : Rat := (16384 : Rat)

private def cq0379 : Rat := (-2944 : Rat)

private def cq0380 : Rat := (-11648 : Rat)

private def cq0381 : Rat := (1408 : Rat)

private def cq0382 : Rat := (4576 : Rat)

private def cq0383 : Rat := (-336 : Rat)

private def cq0384 : Rat := (-944 : Rat)

private def cq0385 : Rat := (8320 : Rat)

private def cq0386 : Rat := (-2560 : Rat)

private def cq0387 : Rat := (-26688 : Rat)

private def cq0388 : Rat := (5888 : Rat)

private def cq0389 : Rat := (34400 : Rat)

private def cq0390 : Rat := (-22928 : Rat)

private def cq0391 : Rat := (2432 : Rat)

private def cq0392 : Rat := (8352 : Rat)

private def cq0393 : Rat := (-544 : Rat)

private def cq0394 : Rat := (-1576 : Rat)

private def cq0395 : Rat := (10240 : Rat)

private def cq0396 : Rat := (-31232 : Rat)

private def cq0397 : Rat := (5632 : Rat)

private def cq0398 : Rat := (37760 : Rat)

private def cq0399 : Rat := (-4864 : Rat)

private def cq0400 : Rat := (-23232 : Rat)

private def cq0401 : Rat := (2048 : Rat)

private def cq0402 : Rat := (7648 : Rat)

private def cq0403 : Rat := (-1264 : Rat)

private def cq0404 : Rat := (7040 : Rat)

private def cq0405 : Rat := (-20288 : Rat)

private def cq0406 : Rat := (2688 : Rat)

private def cq0407 : Rat := (22720 : Rat)

private def cq0408 : Rat := (-12608 : Rat)

private def cq0409 : Rat := (3592 : Rat)

private def cq0410 : Rat := (-476 : Rat)

private def cq0411 : Rat := (-6912 : Rat)

private def cq0412 : Rat := (-3392 : Rat)

private def cq0413 : Rat := (4096 : Rat)

private def cq0414 : Rat := (-13568 : Rat)

private def cq0415 : Rat := (18176 : Rat)

private def cq0416 : Rat := (-4992 : Rat)

private def cq0417 : Rat := (-12672 : Rat)

private def cq0418 : Rat := (-976 : Rat)

private def cq0419 : Rat := (11136 : Rat)

private def cq0420 : Rat := (-5760 : Rat)

private def cq0421 : Rat := (-34752 : Rat)

private def cq0422 : Rat := (12480 : Rat)

private def cq0423 : Rat := (43296 : Rat)

private def cq0424 : Rat := (-10656 : Rat)

private def cq0425 : Rat := (-27696 : Rat)

private def cq0426 : Rat := (4464 : Rat)

private def cq0427 : Rat := (9600 : Rat)

private def cq0428 : Rat := (-912 : Rat)

private def cq0429 : Rat := (-1704 : Rat)

private def cq0430 : Rat := (16640 : Rat)

private def cq0431 : Rat := (-48640 : Rat)

private def cq0432 : Rat := (15360 : Rat)

private def cq0433 : Rat := (55744 : Rat)

private def cq0434 : Rat := (-11904 : Rat)

private def cq0435 : Rat := (-32128 : Rat)

private def cq0436 : Rat := (4416 : Rat)

private def cq0437 : Rat := (9760 : Rat)

private def cq0438 : Rat := (-1456 : Rat)

private def cq0439 : Rat := (14720 : Rat)

private def cq0440 : Rat := (-40000 : Rat)

private def cq0441 : Rat := (10560 : Rat)

private def cq0442 : Rat := (41536 : Rat)

private def cq0443 : Rat := (-7296 : Rat)

private def cq0444 : Rat := (-20992 : Rat)

private def cq0445 : Rat := (5320 : Rat)

private def cq0446 : Rat := (-604 : Rat)

private def cq0447 : Rat := (-19200 : Rat)

private def cq0448 : Rat := (17664 : Rat)

private def cq0449 : Rat := (-7488 : Rat)

private def cq0450 : Rat := (1440 : Rat)

private def cq0451 : Rat := (-4928 : Rat)

private def cq0452 : Rat := (3872 : Rat)

private def cq0453 : Rat := (-7552 : Rat)

private def cq0454 : Rat := (9984 : Rat)

private def cq0455 : Rat := (-3712 : Rat)

private def cq0456 : Rat := (-6848 : Rat)

private def cq0457 : Rat := (1664 : Rat)

private def cq0458 : Rat := (2576 : Rat)

private def cq0459 : Rat := (-504 : Rat)

private def cq0460 : Rat := (7168 : Rat)

private def cq0461 : Rat := (-21888 : Rat)

private def cq0462 : Rat := (26528 : Rat)

private def cq0463 : Rat := (-9024 : Rat)

private def cq0464 : Rat := (-16400 : Rat)

private def cq0465 : Rat := (3552 : Rat)

private def cq0466 : Rat := (5448 : Rat)

private def cq0467 : Rat := (-916 : Rat)

private def cq0468 : Rat := (12544 : Rat)

private def cq0469 : Rat := (-8960 : Rat)

private def cq0470 : Rat := (-35456 : Rat)

private def cq0471 : Rat := (38912 : Rat)

private def cq0472 : Rat := (-11840 : Rat)

private def cq0473 : Rat := (-21248 : Rat)

private def cq0474 : Rat := (3968 : Rat)

private def cq0475 : Rat := (6032 : Rat)

private def cq0476 : Rat := (-608 : Rat)

private def cq0477 : Rat := (-824 : Rat)

private def cq0478 : Rat := (13440 : Rat)

private def cq0479 : Rat := (-34880 : Rat)

private def cq0480 : Rat := (34080 : Rat)

private def cq0481 : Rat := (-15952 : Rat)

private def cq0482 : Rat := (3668 : Rat)

private def cq0483 : Rat := (-366 : Rat)

private def cq0484 : Rat := (-21120 : Rat)

private def cq0485 : Rat := (17920 : Rat)

private def cq0486 : Rat := (1152 : Rat)

private def cq0487 : Rat := (5344 : Rat)

private def cq0488 : Rat := (-1520 : Rat)

private def cq0489 : Rat := (-1024 : Rat)

private def cq0490 : Rat := (6368 : Rat)

private def cq0491 : Rat := (-2784 : Rat)

private def cq0492 : Rat := (-3824 : Rat)

private def cq0493 : Rat := (1040 : Rat)

private def cq0494 : Rat := (1224 : Rat)

private def cq0495 : Rat := (-196 : Rat)

private def cq0496 : Rat := (-9856 : Rat)

private def cq0497 : Rat := (6272 : Rat)

private def cq0498 : Rat := (10432 : Rat)

private def cq0499 : Rat := (-5440 : Rat)

private def cq0500 : Rat := (-11200 : Rat)

private def cq0501 : Rat := (6720 : Rat)

private def cq0502 : Rat := (10400 : Rat)

private def cq0503 : Rat := (-3680 : Rat)

private def cq0504 : Rat := (-4560 : Rat)

private def cq0505 : Rat := (880 : Rat)

private def cq0506 : Rat := (964 : Rat)

private def cq0507 : Rat := (-86 : Rat)

private def cq0508 : Rat := (-8064 : Rat)

private def cq0509 : Rat := (6400 : Rat)

private def cq0510 : Rat := (-1920 : Rat)

private def cq0511 : Rat := (2336 : Rat)

private def cq0512 : Rat := (-5 : Rat)

private def cq0513 : Rat := (-1856 : Rat)

private def cq0514 : Rat := (-864 : Rat)

private def cq0515 : Rat := (1472 : Rat)

private def cq0516 : Rat := (-3424 : Rat)

private def cq0517 : Rat := (3168 : Rat)

private def cq0518 : Rat := (332 : Rat)

private def cq0519 : Rat := (-3136 : Rat)

private def cq0520 : Rat := (2752 : Rat)

private def cq0521 : Rat := (-1184 : Rat)

private def cq0522 : Rat := (-1424 : Rat)

private def cq0523 : Rat := (1168 : Rat)

private def cq0524 : Rat := (82 : Rat)

private def cq0525 : Rat := (-4224 : Rat)

private def cq0526 : Rat := (-9184 : Rat)

private def cq0527 : Rat := (8016 : Rat)

private def cq0528 : Rat := (-3448 : Rat)

private def cq0529 : Rat := (728 : Rat)

private def cq0530 : Rat := (5120 : Rat)

private def cq0531 : Rat := (-10496 : Rat)

private def cq0532 : Rat := (8384 : Rat)

private def cq0533 : Rat := (-3232 : Rat)

private def cq0534 : Rat := (592 : Rat)

private def cq0535 : Rat := (3520 : Rat)

private def cq0536 : Rat := (-6624 : Rat)

private def cq0537 : Rat := (-1568 : Rat)

private def cq0538 : Rat := (228 : Rat)

private def cq0539 : Rat := (4352 : Rat)

private def cq0540 : Rat := (-1984 : Rat)

private def cq0541 : Rat := (5568 : Rat)

private def cq0542 : Rat := (-11808 : Rat)

private def cq0543 : Rat := (9840 : Rat)

private def cq0544 : Rat := (-4008 : Rat)

private def cq0545 : Rat := (792 : Rat)

private def cq0546 : Rat := (-16000 : Rat)

private def cq0547 : Rat := (11872 : Rat)

private def cq0548 : Rat := (688 : Rat)

private def cq0549 : Rat := (-12640 : Rat)

private def cq0550 : Rat := (8128 : Rat)

private def cq0551 : Rat := (1088 : Rat)

private def cq0552 : Rat := (-1376 : Rat)

private def cq0553 : Rat := (560 : Rat)

private def cq0554 : Rat := (-2624 : Rat)

private def cq0555 : Rat := (-1056 : Rat)

private def cq0556 : Rat := (5904 : Rat)

private def cq0557 : Rat := (-2296 : Rat)

private def cq0558 : Rat := (428 : Rat)

private def cq0559 : Rat := (-11456 : Rat)

private def cq0560 : Rat := (8000 : Rat)

private def cq0561 : Rat := (392 : Rat)

private def cq0562 : Rat := (-10720 : Rat)

private def cq0563 : Rat := (6320 : Rat)

private def cq0564 : Rat := (-1656 : Rat)

private def cq0565 : Rat := (178 : Rat)

private def cq0566 : Rat := (-6080 : Rat)

private def cq0567 : Rat := (2880 : Rat)

private def cq0568 : Rat := (1392 : Rat)

private def cq0569 : Rat := (-520 : Rat)

private def cq0570 : Rat := (2080 : Rat)

private def cq0571 : Rat := (-3360 : Rat)

private def cq0572 : Rat := (1840 : Rat)

private def cq0573 : Rat := (-600 : Rat)

private def cq0574 : Rat := (132 : Rat)

private def cq0575 : Rat := (1120 : Rat)

private def cq0576 : Rat := (-1600 : Rat)

private def cq0577 : Rat := (1200 : Rat)

private def cq0578 : Rat := (-500 : Rat)

private def cq0579 : Rat := (110 : Rat)

private def cq0580 : Rat := (-1536 : Rat)

private def cq0581 : Rat := (5248 : Rat)

private def cq0582 : Rat := (5312 : Rat)

private def cq0583 : Rat := (-2144 : Rat)

private def cq0584 : Rat := (9792 : Rat)

private def cq0585 : Rat := (-13184 : Rat)

private def cq0586 : Rat := (9248 : Rat)

private def cq0587 : Rat := (-3576 : Rat)

private def cq0588 : Rat := (724 : Rat)

private def cq0589 : Rat := (-2816 : Rat)

private def cq0590 : Rat := (9088 : Rat)

private def cq0591 : Rat := (-11776 : Rat)

private def cq0592 : Rat := (7872 : Rat)

private def cq0593 : Rat := (-2864 : Rat)

private def cq0594 : Rat := (536 : Rat)

private def cq0595 : Rat := (-5184 : Rat)

private def cq0596 : Rat := (3248 : Rat)

private def cq0597 : Rat := (-1076 : Rat)

private def cq0598 : Rat := (174 : Rat)

private def cq0599 : Rat := (-3200 : Rat)

private def cq0600 : Rat := (2400 : Rat)

private def cq0601 : Rat := (-1000 : Rat)

private def cq0602 : Rat := (220 : Rat)

private def cq0603 : Rat := (12032 : Rat)

private def cq0604 : Rat := (-16384 : Rat)

private def cq0605 : Rat := (11648 : Rat)

private def cq0606 : Rat := (-4576 : Rat)

private def cq0607 : Rat := (944 : Rat)

private def cq0608 : Rat := (26688 : Rat)

private def cq0609 : Rat := (-34400 : Rat)

private def cq0610 : Rat := (22928 : Rat)

private def cq0611 : Rat := (-8352 : Rat)

private def cq0612 : Rat := (1576 : Rat)

private def cq0613 : Rat := (-10240 : Rat)

private def cq0614 : Rat := (31232 : Rat)

private def cq0615 : Rat := (-37760 : Rat)

private def cq0616 : Rat := (23232 : Rat)

private def cq0617 : Rat := (-7648 : Rat)

private def cq0618 : Rat := (1264 : Rat)

private def cq0619 : Rat := (-7040 : Rat)

private def cq0620 : Rat := (20288 : Rat)

private def cq0621 : Rat := (-22720 : Rat)

private def cq0622 : Rat := (12608 : Rat)

private def cq0623 : Rat := (-3592 : Rat)

private def cq0624 : Rat := (476 : Rat)

private def cq0625 : Rat := (6912 : Rat)

private def cq0626 : Rat := (3392 : Rat)

private def cq0627 : Rat := (13568 : Rat)

private def cq0628 : Rat := (-18176 : Rat)

private def cq0629 : Rat := (12672 : Rat)

private def cq0630 : Rat := (976 : Rat)

private def cq0631 : Rat := (34752 : Rat)

private def cq0632 : Rat := (-43296 : Rat)

private def cq0633 : Rat := (27696 : Rat)

private def cq0634 : Rat := (-9600 : Rat)

private def cq0635 : Rat := (1704 : Rat)

private def cq0636 : Rat := (48640 : Rat)

private def cq0637 : Rat := (-55744 : Rat)

private def cq0638 : Rat := (32128 : Rat)

private def cq0639 : Rat := (-9760 : Rat)

private def cq0640 : Rat := (40000 : Rat)

private def cq0641 : Rat := (-41536 : Rat)

private def cq0642 : Rat := (20992 : Rat)

private def cq0643 : Rat := (-5320 : Rat)

private def cq0644 : Rat := (604 : Rat)

private def cq0645 : Rat := (19200 : Rat)

private def cq0646 : Rat := (-17664 : Rat)

private def cq0647 : Rat := (7488 : Rat)

private def cq0648 : Rat := (4928 : Rat)

private def cq0649 : Rat := (-3872 : Rat)

private def cq0650 : Rat := (7552 : Rat)

private def cq0651 : Rat := (-9984 : Rat)

private def cq0652 : Rat := (6848 : Rat)

private def cq0653 : Rat := (-2576 : Rat)

private def cq0654 : Rat := (504 : Rat)

private def cq0655 : Rat := (-7168 : Rat)

private def cq0656 : Rat := (21888 : Rat)

private def cq0657 : Rat := (-26528 : Rat)

private def cq0658 : Rat := (16400 : Rat)

private def cq0659 : Rat := (-5448 : Rat)

private def cq0660 : Rat := (916 : Rat)

private def cq0661 : Rat := (-12544 : Rat)

private def cq0662 : Rat := (35456 : Rat)

private def cq0663 : Rat := (-38912 : Rat)

private def cq0664 : Rat := (21248 : Rat)

private def cq0665 : Rat := (-6032 : Rat)

private def cq0666 : Rat := (824 : Rat)

private def cq0667 : Rat := (-13440 : Rat)

private def cq0668 : Rat := (34880 : Rat)

private def cq0669 : Rat := (-34080 : Rat)

private def cq0670 : Rat := (15952 : Rat)

private def cq0671 : Rat := (-3668 : Rat)

private def cq0672 : Rat := (366 : Rat)

private def cq0673 : Rat := (21120 : Rat)

private def cq0674 : Rat := (-17920 : Rat)

private def cq0675 : Rat := (-5344 : Rat)

private def cq0676 : Rat := (1520 : Rat)

private def cq0677 : Rat := (-6368 : Rat)

private def cq0678 : Rat := (3824 : Rat)

private def cq0679 : Rat := (-1224 : Rat)

private def cq0680 : Rat := (9856 : Rat)

private def cq0681 : Rat := (-10432 : Rat)

private def cq0682 : Rat := (5440 : Rat)

private def cq0683 : Rat := (11200 : Rat)

private def cq0684 : Rat := (-10400 : Rat)

private def cq0685 : Rat := (4560 : Rat)

private def cq0686 : Rat := (-964 : Rat)

private def cq0687 : Rat := (86 : Rat)

private def cq0688 : Rat := (8064 : Rat)

private def cq0689 : Rat := (-6400 : Rat)

private def cq0690 : Rat := (-2336 : Rat)

private def cq0691 : Rat := (-1216 : Rat)

private def cq0692 : Rat := (1216 : Rat)

private def cq0693 : Rat := (-2112 : Rat)

private def cq0694 : Rat := (-4800 : Rat)

private def cq0695 : Rat := (2928 : Rat)

private def cq0696 : Rat := (1728 : Rat)

private def cq0697 : Rat := (2112 : Rat)

private def cq0698 : Rat := (4800 : Rat)

private def cq0699 : Rat := (-2928 : Rat)

private def cq0700 : Rat := (-1728 : Rat)

private def cq0701 : Rat := (-2496 : Rat)

private def cq0702 : Rat := (2496 : Rat)

private def cq0703 : Rat := (720 : Rat)

private def cq0704 : Rat := (-720 : Rat)

private def cq0705 : Rat := (300 : Rat)

private def cq0706 : Rat := (2120 : Rat)

private def cq0707 : Rat := (8640 : Rat)

private def cq0708 : Rat := (1680 : Rat)

private def cq0709 : Rat := (3760 : Rat)

private def cq0710 : Rat := (620 : Rat)

private def cq0711 : Rat := (12160 : Rat)

private def cq0712 : Rat := (2720 : Rat)

private def cq0713 : Rat := (-22528 : Rat)

private def cq0714 : Rat := (25216 : Rat)

private def cq0715 : Rat := (-14912 : Rat)

private def cq0716 : Rat := (4904 : Rat)

private def cq0717 : Rat := (-848 : Rat)

private def cq0718 : Rat := (-26112 : Rat)

private def cq0719 : Rat := (27264 : Rat)

private def cq0720 : Rat := (-14848 : Rat)

private def cq0721 : Rat := (-16768 : Rat)

private def cq0722 : Rat := (16096 : Rat)

private def cq0723 : Rat := (2024 : Rat)

private def cq0724 : Rat := (-11520 : Rat)

private def cq0725 : Rat := (-29184 : Rat)

private def cq0726 : Rat := (31488 : Rat)

private def cq0727 : Rat := (-17856 : Rat)

private def cq0728 : Rat := (5592 : Rat)

private def cq0729 : Rat := (-40320 : Rat)

private def cq0730 : Rat := (39744 : Rat)

private def cq0731 : Rat := (-20256 : Rat)

private def cq0732 : Rat := (-32640 : Rat)

private def cq0733 : Rat := (28896 : Rat)

private def cq0734 : Rat := (-12864 : Rat)

private def cq0735 : Rat := (2952 : Rat)

private def cq0736 : Rat := (-704 : Rat)

private def cq0737 : Rat := (-18304 : Rat)

private def cq0738 : Rat := (19168 : Rat)

private def cq0739 : Rat := (3152 : Rat)

private def cq0740 : Rat := (27456 : Rat)

private def cq0741 : Rat := (-13248 : Rat)

private def cq0742 : Rat := (3408 : Rat)

private def cq0743 : Rat := (-28160 : Rat)

private def cq0744 : Rat := (23360 : Rat)

private def cq0745 : Rat := (-9632 : Rat)

private def cq0746 : Rat := (2012 : Rat)

private def cq0747 : Rat := (-188 : Rat)

private def cq0748 : Rat := (704 : Rat)

private def cq0749 : Rat := (816 : Rat)

private def cq0750 : Rat := (-2720 : Rat)

private def cq0751 : Rat := (524 : Rat)

private def cq0752 : Rat := (6144 : Rat)

private def cq0753 : Rat := (-10752 : Rat)

private def cq0754 : Rat := (11264 : Rat)

private def cq0755 : Rat := (-9728 : Rat)

private def cq0756 : Rat := (-4608 : Rat)

private def cq0757 : Rat := (10752 : Rat)

private def cq0758 : Rat := (4608 : Rat)

private def cq0759 : Rat := (24960 : Rat)

private def cq0760 : Rat := (-21312 : Rat)

private def cq0761 : Rat := (8928 : Rat)

private def cq0762 : Rat := (-1824 : Rat)

private def cq0763 : Rat := (30720 : Rat)

private def cq0764 : Rat := (-23808 : Rat)

private def cq0765 : Rat := (8832 : Rat)

private def cq0766 : Rat := (-14592 : Rat)

private def cq0767 : Rat := (-624 : Rat)

private def cq0768 : Rat := (8192 : Rat)

private def cq0769 : Rat := (-7424 : Rat)

private def cq0770 : Rat := (3328 : Rat)

private def cq0771 : Rat := (-736 : Rat)

private def cq0772 : Rat := (22272 : Rat)

private def cq0773 : Rat := (-18048 : Rat)

private def cq0774 : Rat := (7104 : Rat)

private def cq0775 : Rat := (33280 : Rat)

private def cq0776 : Rat := (-23680 : Rat)

private def cq0777 : Rat := (7936 : Rat)

private def cq0778 : Rat := (29440 : Rat)

private def cq0779 : Rat := (1760 : Rat)

private def cq0780 : Rat := (6336 : Rat)

private def cq0781 : Rat := (-2912 : Rat)

private def cq0782 : Rat := (664 : Rat)

private def cq0783 : Rat := (5504 : Rat)

private def cq0784 : Rat := (-2848 : Rat)

private def cq0785 : Rat := (164 : Rat)

private def cq0786 : Rat := (-8448 : Rat)

private def cq0787 : Rat := (-18368 : Rat)

private def cq0788 : Rat := (16032 : Rat)

private def cq0789 : Rat := (-6896 : Rat)

private def cq0790 : Rat := (16768 : Rat)

private def cq0791 : Rat := (-6464 : Rat)

private def cq0792 : Rat := (9472 : Rat)

private def cq0793 : Rat := (-9472 : Rat)

private def cq0794 : Rat := (8704 : Rat)

private def cq0795 : Rat := (-23616 : Rat)

private def cq0796 : Rat := (19680 : Rat)

private def cq0797 : Rat := (1584 : Rat)

private def cq0798 : Rat := (-32000 : Rat)

private def cq0799 : Rat := (23744 : Rat)

private def cq0800 : Rat := (-25280 : Rat)

private def cq0801 : Rat := (16256 : Rat)

private def cq0802 : Rat := (584 : Rat)

private def cq0803 : Rat := (-4592 : Rat)

private def cq0804 : Rat := (856 : Rat)

private def cq0805 : Rat := (-22912 : Rat)

private def cq0806 : Rat := (784 : Rat)

private def cq0807 : Rat := (-21440 : Rat)

private def cq0808 : Rat := (-3312 : Rat)

private def cq0809 : Rat := (356 : Rat)

private def cq0810 : Rat := (-12160 : Rat)

private def cq0811 : Rat := (-300 : Rat)

private def cq0812 : Rat := (-2120 : Rat)

private def cq0813 : Rat := (-8640 : Rat)

private def cq0814 : Rat := (-1680 : Rat)

private def cq0815 : Rat := (-3760 : Rat)

private def cq0816 : Rat := (-620 : Rat)

private def cq0817 : Rat := (22528 : Rat)

private def cq0818 : Rat := (-25216 : Rat)

private def cq0819 : Rat := (14912 : Rat)

private def cq0820 : Rat := (-4904 : Rat)

private def cq0821 : Rat := (848 : Rat)

private def cq0822 : Rat := (26112 : Rat)

private def cq0823 : Rat := (-27264 : Rat)

private def cq0824 : Rat := (14848 : Rat)

private def cq0825 : Rat := (-16096 : Rat)

private def cq0826 : Rat := (-2024 : Rat)

private def cq0827 : Rat := (11520 : Rat)

private def cq0828 : Rat := (29184 : Rat)

private def cq0829 : Rat := (-31488 : Rat)

private def cq0830 : Rat := (17856 : Rat)

private def cq0831 : Rat := (-5592 : Rat)

private def cq0832 : Rat := (40320 : Rat)

private def cq0833 : Rat := (-39744 : Rat)

private def cq0834 : Rat := (20256 : Rat)

private def cq0835 : Rat := (32640 : Rat)

private def cq0836 : Rat := (-28896 : Rat)

private def cq0837 : Rat := (12864 : Rat)

private def cq0838 : Rat := (-2952 : Rat)

private def cq0839 : Rat := (18304 : Rat)

private def cq0840 : Rat := (-19168 : Rat)

private def cq0841 : Rat := (-3152 : Rat)

private def cq0842 : Rat := (488 : Rat)

private def cq0843 : Rat := (-27456 : Rat)

private def cq0844 : Rat := (13248 : Rat)

private def cq0845 : Rat := (-3408 : Rat)

private def cq0846 : Rat := (28160 : Rat)

private def cq0847 : Rat := (-23360 : Rat)

private def cq0848 : Rat := (9632 : Rat)

private def cq0849 : Rat := (-2012 : Rat)

private def cq0850 : Rat := (188 : Rat)

private def cq0851 : Rat := (-816 : Rat)

private def cq0852 : Rat := (-524 : Rat)

private def cq0853 : Rat := (5856 : Rat)

private def cq0854 : Rat := (3456 : Rat)

private def cq0855 : Rat := (-5856 : Rat)

private def cq0856 : Rat := (-6144 : Rat)

private def cq0857 : Rat := (-3456 : Rat)

private def cq0858 : Rat := (8448 : Rat)

private def cq0859 : Rat := (-6336 : Rat)

private def cq0860 : Rat := (2912 : Rat)

private def cq0861 : Rat := (-664 : Rat)

private def cq0862 : Rat := (-5504 : Rat)

private def cq0863 : Rat := (2848 : Rat)

private def cq0864 : Rat := (-164 : Rat)

private def cq0865 : Rat := (-7936 : Rat)

private def cq0866 : Rat := (18368 : Rat)

private def cq0867 : Rat := (-16032 : Rat)

private def cq0868 : Rat := (6896 : Rat)

private def cq0869 : Rat := (6464 : Rat)

private def cq0870 : Rat := (-8704 : Rat)

private def cq0871 : Rat := (23616 : Rat)

private def cq0872 : Rat := (-19680 : Rat)

private def cq0873 : Rat := (-1584 : Rat)

private def cq0874 : Rat := (32000 : Rat)

private def cq0875 : Rat := (-23744 : Rat)

private def cq0876 : Rat := (25280 : Rat)

private def cq0877 : Rat := (-16256 : Rat)

private def cq0878 : Rat := (-584 : Rat)

private def cq0879 : Rat := (4592 : Rat)

private def cq0880 : Rat := (-856 : Rat)

private def cq0881 : Rat := (22912 : Rat)

private def cq0882 : Rat := (-784 : Rat)

private def cq0883 : Rat := (21440 : Rat)

private def cq0884 : Rat := (3312 : Rat)

private def cq0885 : Rat := (-356 : Rat)

private def cq0886 : Rat := (736 : Rat)

private def cq0887 : Rat := (2232 : Rat)

private def cq0888 : Rat := (2208 : Rat)

private def cq0889 : Rat := (1248 : Rat)

private def cq0890 : Rat := (-4512 : Rat)

private def cq0891 : Rat := (2664 : Rat)

private def cq0892 : Rat := (-5920 : Rat)

private def cq0893 : Rat := (2976 : Rat)

private def cq0894 : Rat := (1824 : Rat)

private def cq0895 : Rat := (1560 : Rat)

private def cq0896 : Rat := (1320 : Rat)

private def cq0897 : Rat := (-5328 : Rat)

private def cq0898 : Rat := (-5952 : Rat)

private def cq0899 : Rat := (-3648 : Rat)

private def cq0900 : Rat := (-3120 : Rat)

private def cq0901 : Rat := (-2640 : Rat)

private def cq0902 : Rat := (-696 : Rat)

private def cq0903 : Rat := (-376 : Rat)

private def cq0904 : Rat := (1256 : Rat)

private def cq0905 : Rat := (-752 : Rat)

private def cq0906 : Rat := (-1952 : Rat)

private def cq0907 : Rat := (2512 : Rat)

private def cq0908 : Rat := (1952 : Rat)

private def cq0909 : Rat := (628 : Rat)

private def cq0910 : Rat := (-244 : Rat)

private def cq0911 : Rat := (-180 : Rat)

private def cq0912 : Rat := (-1696 : Rat)

private def cq0913 : Rat := (1312 : Rat)

private def cq0914 : Rat := (-1488 : Rat)

private def cq0915 : Rat := (928 : Rat)

private def cq0916 : Rat := (-1504 : Rat)

private def cq0917 : Rat := (1072 : Rat)

private def cq0918 : Rat := (-508 : Rat)

private def cq0919 : Rat := (-1016 : Rat)

private def cq0920 : Rat := (-660 : Rat)

private def cq0921 : Rat := (-1320 : Rat)

private def cq0922 : Rat := (-412 : Rat)

private def cq0923 : Rat := (-1760 : Rat)

private def cq0924 : Rat := (752 : Rat)

private def cq0925 : Rat := (-492 : Rat)

private def cq0926 : Rat := (-984 : Rat)

private def cq0927 : Rat := (-140 : Rat)

private def cq0928 : Rat := (408 : Rat)

private def cq0929 : Rat := (-744 : Rat)

private def cq0930 : Rat := (656 : Rat)

private def cq0931 : Rat := (-148 : Rat)

private def cq0932 : Rat := (-1248 : Rat)

private def cq0933 : Rat := (-888 : Rat)

private def cq0934 : Rat := (54 : Rat)

private def cq0935 : Rat := (-992 : Rat)

private def cq0936 : Rat := (1192 : Rat)

private def cq0937 : Rat := (-78 : Rat)

private def cq0938 : Rat := (696 : Rat)

private def cq0939 : Rat := (-1160 : Rat)

private def cq0940 : Rat := (624 : Rat)

private def cq0941 : Rat := (-424 : Rat)

private def cq0942 : Rat := (-58 : Rat)

private def cq0943 : Rat := (-90 : Rat)

private def cq0944 : Rat := (-840 : Rat)

private def cq0945 : Rat := (170 : Rat)

private def cq0946 : Rat := (340 : Rat)

private def cq0947 : Rat := (380 : Rat)

private def cq0948 : Rat := (-1104 : Rat)

private def cq0949 : Rat := (680 : Rat)

private def cq0950 : Rat := (-928 : Rat)

private def cq0951 : Rat := (760 : Rat)

private def cq0952 : Rat := (-2208 : Rat)

private def cq0953 : Rat := (1360 : Rat)

private def cq0954 : Rat := (-1888 : Rat)

private def cq0955 : Rat := (-712 : Rat)

private def cq0956 : Rat := (1504 : Rat)

private def cq0957 : Rat := (-2096 : Rat)

private def cq0958 : Rat := (1008 : Rat)

private def cq0959 : Rat := (636 : Rat)

private def cq0960 : Rat := (-2704 : Rat)

private def cq0961 : Rat := (1104 : Rat)

private def cq0962 : Rat := (2320 : Rat)

private def cq0963 : Rat := (-2656 : Rat)

private def cq0964 : Rat := (936 : Rat)

private def cq0965 : Rat := (-1232 : Rat)

private def cq0966 : Rat := (156 : Rat)

private def cq0967 : Rat := (-628 : Rat)

private def cq0968 : Rat := (-1256 : Rat)

private def cq0969 : Rat := (-2512 : Rat)

private def cq0970 : Rat := (-1072 : Rat)

private def cq0971 : Rat := (-656 : Rat)

private def cq0972 : Rat := (776 : Rat)

private def cq0973 : Rat := (-1896 : Rat)

private def cq0974 : Rat := (1268 : Rat)

private def cq0975 : Rat := (872 : Rat)

private def cq0976 : Rat := (-204 : Rat)

private def cq0977 : Rat := (1544 : Rat)

private def cq0978 : Rat := (-1008 : Rat)

private def cq0979 : Rat := (-2056 : Rat)

private def cq0980 : Rat := (-2072 : Rat)

private def cq0981 : Rat := (908 : Rat)

private def cq0982 : Rat := (744 : Rat)

private def cq0983 : Rat := (-1272 : Rat)

private def cq0984 : Rat := (388 : Rat)

private def clearedChunk0000 : Poly :=
  [(ce0000,cq0000)]

private def clearedChunk0001 : Poly :=
  [(ce0000,cq0001)]

private def clearedChunk0002 : Poly :=
  [(ce0001,cq0002)]

private def clearedChunk0003 : Poly :=
  [(ce0002,cq0001)]

private def clearedChunk0004 : Poly :=
  [(ce0003,cq0000),(ce0004,cq0000)]

private def clearedChunk0005 : Poly :=
  [(ce0005,cq0002),(ce0002,cq0002)]

private def clearedChunk0006 : Poly :=
  [(ce0005,cq0000),(ce0002,cq0000)]

private def clearedChunk0007 : Poly :=
  [(ce0003,cq0003),(ce0004,cq0003)]

private def clearedChunk0008 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0000)]

private def clearedChunk0009 : Poly :=
  [(ce0000,cq0004),(ce0005,cq0002)]

private def clearedChunk0010 : Poly :=
  [(ce0000,cq0002)]

private def clearedChunk0011 : Poly :=
  [(ce0005,cq0001)]

private def clearedChunk0012 : Poly :=
  [(ce0005,cq0002),(ce0006,cq0000)]

private def clearedChunk0013 : Poly :=
  [(ce0007,cq0000)]

private def clearedChunk0014 : Poly :=
  [(ce0007,cq0001)]

private def clearedChunk0015 : Poly :=
  [(ce0005,cq0001),(ce0007,cq0005)]

private def clearedChunk0016 : Poly :=
  [(ce0006,cq0000),(ce0008,cq0002)]

private def clearedChunk0017 : Poly :=
  [(ce0007,cq0002),(ce0008,cq0000)]

private def clearedChunk0018 : Poly :=
  [(ce0006,cq0003),(ce0008,cq0001)]

private def clearedChunk0019 : Poly :=
  [(ce0009,cq0000)]

private def clearedChunk0020 : Poly :=
  [(ce0009,cq0000),(ce0010,cq0000)]

private def clearedChunk0021 : Poly :=
  [(ce0002,cq0002)]

private def clearedChunk0022 : Poly :=
  [(ce0007,cq0002)]

private def clearedChunk0023 : Poly :=
  [(ce0003,cq0002),(ce0011,cq0000),(ce0004,cq0002),(ce0012,cq0000)]

private def clearedChunk0024 : Poly :=
  [(ce0013,cq0005),(ce0014,cq0001)]

private def clearedChunk0025 : Poly :=
  [(ce0013,cq0001)]

private def clearedChunk0026 : Poly :=
  [(ce0011,cq0000),(ce0012,cq0000)]

private def clearedChunk0027 : Poly :=
  [(ce0015,cq0000)]

private def clearedChunk0028 : Poly :=
  [(ce0015,cq0003)]

private def clearedChunk0029 : Poly :=
  [(ce0003,cq0001),(ce0004,cq0001)]

private def clearedChunk0030 : Poly :=
  [(ce0016,cq0002),(ce0017,cq0002),(ce0018,cq0001)]

private def clearedChunk0031 : Poly :=
  [(ce0002,cq0000)]

private def clearedChunk0032 : Poly :=
  [(ce0005,cq0003),(ce0002,cq0003)]

private def clearedChunk0033 : Poly :=
  [(ce0016,cq0000),(ce0017,cq0000),(ce0018,cq0003)]

private def clearedChunk0034 : Poly :=
  [(ce0019,cq0000),(ce0020,cq0000)]

private def clearedChunk0035 : Poly :=
  [(ce0012,cq0000)]

private def clearedChunk0036 : Poly :=
  [(ce0019,cq0003),(ce0020,cq0003),(ce0012,cq0000)]

private def clearedChunk0037 : Poly :=
  [(ce0001,cq0002),(ce0009,cq0000)]

private def clearedChunk0038 : Poly :=
  [(ce0021,cq0000),(ce0022,cq0002),(ce0023,cq0000),(ce0024,cq0002)]

private def clearedChunk0039 : Poly :=
  [(ce0025,cq0002),(ce0026,cq0002)]

private def clearedChunk0040 : Poly :=
  [(ce0027,cq0001),(ce0026,cq0005)]

private def clearedChunk0041 : Poly :=
  [(ce0028,cq0003),(ce0025,cq0001),(ce0027,cq0003),(ce0026,cq0001)]

private def clearedChunk0042 : Poly :=
  [(ce0005,cq0001),(ce0006,cq0003)]

private def clearedChunk0043 : Poly :=
  [(ce0006,cq0002),(ce0029,cq0000)]

private def clearedChunk0044 : Poly :=
  [(ce0005,cq0002)]

private def clearedChunk0045 : Poly :=
  [(ce0007,cq0001),(ce0008,cq0003)]

private def clearedChunk0046 : Poly :=
  [(ce0006,cq0003)]

private def clearedChunk0047 : Poly :=
  [(ce0005,cq0000)]

private def clearedChunk0048 : Poly :=
  [(ce0005,cq0000),(ce0007,cq0002)]

private def clearedChunk0049 : Poly :=
  [(ce0007,cq0003)]

private def clearedChunk0050 : Poly :=
  [(ce0005,cq0003),(ce0007,cq0001)]

private def clearedChunk0051 : Poly :=
  [(ce0003,cq0005),(ce0011,cq0001),(ce0004,cq0005),(ce0012,cq0001)]

private def clearedChunk0052 : Poly :=
  [(ce0013,cq0005)]

private def clearedChunk0053 : Poly :=
  [(ce0016,cq0004),(ce0030,cq0002),(ce0017,cq0004),(ce0018,cq0005),(ce0031,cq0002),(ce0023,cq0001)]

private def clearedChunk0054 : Poly :=
  [(ce0008,cq0000)]

private def clearedChunk0055 : Poly :=
  [(ce0008,cq0001)]

private def clearedChunk0056 : Poly :=
  [(ce0032,cq0001)]

private def clearedChunk0057 : Poly :=
  [(ce0006,cq0000),(ce0013,cq0000)]

private def clearedChunk0058 : Poly :=
  [(ce0033,cq0002),(ce0034,cq0000)]

private def clearedChunk0059 : Poly :=
  [(ce0002,cq0004)]

private def clearedChunk0060 : Poly :=
  [(ce0012,cq0001),(ce0035,cq0001),(ce0036,cq0002)]

private def clearedChunk0061 : Poly :=
  [(ce0037,cq0003),(ce0038,cq0003)]

private def clearedChunk0062 : Poly :=
  [(ce0012,cq0002),(ce0035,cq0002)]

private def clearedChunk0063 : Poly :=
  [(ce0011,cq0000),(ce0012,cq0001),(ce0014,cq0003),(ce0035,cq0000),(ce0036,cq0003)]

private def clearedChunk0064 : Poly :=
  [(ce0011,cq0001),(ce0012,cq0001)]

private def clearedChunk0065 : Poly :=
  [(ce0014,cq0000),(ce0036,cq0000)]

private def clearedChunk0066 : Poly :=
  [(ce0006,cq0003),(ce0013,cq0003)]

private def clearedChunk0067 : Poly :=
  [(ce0008,cq0000),(ce0032,cq0000)]

private def clearedChunk0068 : Poly :=
  [(ce0003,cq0000),(ce0004,cq0000),(ce0013,cq0003)]

private def clearedChunk0069 : Poly :=
  [(ce0003,cq0001),(ce0004,cq0001),(ce0013,cq0002)]

private def clearedChunk0070 : Poly :=
  [(ce0011,cq0003),(ce0012,cq0003)]

private def clearedChunk0071 : Poly :=
  [(ce0005,cq0001),(ce0002,cq0001)]

private def clearedChunk0072 : Poly :=
  [(ce0005,cq0004)]

private def clearedChunk0073 : Poly :=
  [(ce0039,cq0000),(ce0040,cq0000)]

private def clearedChunk0074 : Poly :=
  [(ce0041,cq0001)]

private def clearedChunk0075 : Poly :=
  [(ce0039,cq0002),(ce0040,cq0002)]

private def clearedChunk0076 : Poly :=
  [(ce0014,cq0001)]

private def clearedChunk0077 : Poly :=
  [(ce0034,cq0001),(ce0042,cq0001)]

private def clearedChunk0078 : Poly :=
  [(ce0027,cq0002)]

private def clearedChunk0079 : Poly :=
  [(ce0043,cq0000),(ce0037,cq0000)]

private def clearedChunk0080 : Poly :=
  [(ce0002,cq0001),(ce0013,cq0003)]

private def clearedChunk0081 : Poly :=
  [(ce0003,cq0004),(ce0011,cq0002),(ce0004,cq0004),(ce0012,cq0002)]

private def clearedChunk0082 : Poly :=
  [(ce0003,cq0004),(ce0011,cq0005),(ce0004,cq0004),(ce0012,cq0005)]

private def clearedChunk0083 : Poly :=
  [(ce0005,cq0003),(ce0009,cq0000),(ce0010,cq0000)]

private def clearedChunk0084 : Poly :=
  [(ce0005,cq0003),(ce0009,cq0000)]

private def clearedChunk0085 : Poly :=
  [(ce0005,cq0003)]

private def clearedChunk0086 : Poly :=
  [(ce0044,cq0001)]

private def clearedChunk0087 : Poly :=
  [(ce0043,cq0002),(ce0045,cq0000),(ce0046,cq0001),(ce0047,cq0003),(ce0037,cq0002),(ce0048,cq0000),(ce0049,cq0004),(ce0050,cq0002),(ce0051,cq0001),(ce0052,cq0003)]

private def clearedChunk0088 : Poly :=
  [(ce0040,cq0006),(ce0053,cq0004),(ce0054,cq0007),(ce0055,cq0005),(ce0056,cq0007),(ce0057,cq0005)]

private def clearedChunk0089 : Poly :=
  [(ce0043,cq0004),(ce0045,cq0002),(ce0046,cq0005),(ce0047,cq0001),(ce0037,cq0004),(ce0048,cq0002),(ce0049,cq0006),(ce0050,cq0004),(ce0051,cq0005),(ce0052,cq0001)]

private def clearedChunk0090 : Poly :=
  [(ce0040,cq0004),(ce0053,cq0002),(ce0054,cq0005),(ce0055,cq0001),(ce0056,cq0005),(ce0057,cq0001)]

private def clearedChunk0091 : Poly :=
  [(ce0041,cq0002),(ce0058,cq0001),(ce0059,cq0001)]

private def clearedChunk0092 : Poly :=
  [(ce0001,cq0000)]

private def clearedChunk0093 : Poly :=
  [(ce0005,cq0000),(ce0009,cq0003)]

private def clearedChunk0094 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0000),(ce0001,cq0001),(ce0009,cq0003)]

private def clearedChunk0095 : Poly :=
  [(ce0000,cq0001),(ce0001,cq0002)]

private def clearedChunk0096 : Poly :=
  [(ce0000,cq0002),(ce0001,cq0001)]

private def clearedChunk0097 : Poly :=
  [(ce0000,cq0001),(ce0005,cq0003)]

private def clearedChunk0098 : Poly :=
  [(ce0005,cq0002),(ce0009,cq0001)]

private def clearedChunk0099 : Poly :=
  [(ce0060,cq0000),(ce0018,cq0000)]

private def clearedChunk0100 : Poly :=
  [(ce0060,cq0001),(ce0018,cq0001)]

private def clearedChunk0101 : Poly :=
  [(ce0061,cq0004)]

private def clearedChunk0102 : Poly :=
  [(ce0013,cq0001),(ce0061,cq0005)]

private def clearedChunk0103 : Poly :=
  [(ce0009,cq0001),(ce0062,cq0002)]

private def clearedChunk0104 : Poly :=
  [(ce0009,cq0003)]

private def clearedChunk0105 : Poly :=
  [(ce0009,cq0003),(ce0062,cq0001)]

private def clearedChunk0106 : Poly :=
  [(ce0000,cq0001),(ce0005,cq0003),(ce0001,cq0002),(ce0009,cq0000)]

private def clearedChunk0107 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0001),(ce0001,cq0004),(ce0009,cq0002)]

private def clearedChunk0108 : Poly :=
  [(ce0002,cq0005),(ce0013,cq0001)]

private def clearedChunk0109 : Poly :=
  [(ce0063,cq0001),(ce0064,cq0003),(ce0065,cq0001),(ce0066,cq0003)]

private def clearedChunk0110 : Poly :=
  [(ce0002,cq0004),(ce0013,cq0002)]

private def clearedChunk0111 : Poly :=
  [(ce0064,cq0000),(ce0066,cq0000)]

private def clearedChunk0112 : Poly :=
  [(ce0000,cq0001),(ce0001,cq0005),(ce0009,cq0000)]

private def clearedChunk0113 : Poly :=
  [(ce0013,cq0000),(ce0067,cq0000)]

private def clearedChunk0114 : Poly :=
  [(ce0013,cq0002),(ce0067,cq0002)]

private def clearedChunk0115 : Poly :=
  [(ce0006,cq0001),(ce0013,cq0001)]

private def clearedChunk0116 : Poly :=
  [(ce0030,cq0000),(ce0031,cq0000)]

private def clearedChunk0117 : Poly :=
  [(ce0013,cq0005),(ce0018,cq0007),(ce0023,cq0002)]

private def clearedChunk0118 : Poly :=
  [(ce0012,cq0005),(ce0031,cq0007),(ce0049,cq0002),(ce0035,cq0005),(ce0068,cq0007),(ce0051,cq0002)]

private def clearedChunk0119 : Poly :=
  [(ce0012,cq0001),(ce0031,cq0005),(ce0049,cq0000),(ce0035,cq0001),(ce0068,cq0005),(ce0051,cq0000)]

private def clearedChunk0120 : Poly :=
  [(ce0003,cq0002),(ce0004,cq0002)]

private def clearedChunk0121 : Poly :=
  [(ce0002,cq0003)]

private def clearedChunk0122 : Poly :=
  [(ce0002,cq0003),(ce0010,cq0000)]

private def clearedChunk0123 : Poly :=
  [(ce0009,cq0000),(ce0002,cq0003),(ce0010,cq0000)]

private def clearedChunk0124 : Poly :=
  [(ce0024,cq0001)]

private def clearedChunk0125 : Poly :=
  [(ce0027,cq0004)]

private def clearedChunk0126 : Poly :=
  [(ce0011,cq0002),(ce0043,cq0000),(ce0012,cq0002),(ce0037,cq0000)]

private def clearedChunk0127 : Poly :=
  [(ce0042,cq0005),(ce0040,cq0004)]

private def clearedChunk0128 : Poly :=
  [(ce0011,cq0001),(ce0043,cq0002),(ce0012,cq0001),(ce0037,cq0002)]

private def clearedChunk0129 : Poly :=
  [(ce0036,cq0001)]

private def clearedChunk0130 : Poly :=
  [(ce0042,cq0004),(ce0040,cq0002)]

private def clearedChunk0131 : Poly :=
  [(ce0003,cq0002),(ce0011,cq0000),(ce0004,cq0002),(ce0013,cq0001),(ce0012,cq0000),(ce0014,cq0003),(ce0018,cq0002),(ce0023,cq0000)]

private def clearedChunk0132 : Poly :=
  [(ce0003,cq0005),(ce0011,cq0001),(ce0004,cq0005),(ce0013,cq0004),(ce0012,cq0001),(ce0014,cq0002),(ce0018,cq0005),(ce0023,cq0001)]

private def clearedChunk0133 : Poly :=
  [(ce0003,cq0004),(ce0011,cq0002),(ce0004,cq0004),(ce0013,cq0005),(ce0012,cq0002),(ce0014,cq0001)]

private def clearedChunk0134 : Poly :=
  [(ce0003,cq0004),(ce0011,cq0005),(ce0004,cq0004),(ce0013,cq0005),(ce0012,cq0005),(ce0014,cq0004),(ce0018,cq0007),(ce0023,cq0005)]

private def clearedChunk0135 : Poly :=
  [(ce0062,cq0002)]

private def clearedChunk0136 : Poly :=
  [(ce0062,cq0001)]

private def clearedChunk0137 : Poly :=
  [(ce0069,cq0001),(ce0070,cq0004),(ce0071,cq0002),(ce0072,cq0001),(ce0073,cq0002)]

private def clearedChunk0138 : Poly :=
  [(ce0074,cq0001),(ce0075,cq0003),(ce0076,cq0008),(ce0077,cq0002),(ce0078,cq0009),(ce0079,cq0000),(ce0080,cq0001),(ce0081,cq0003),(ce0082,cq0008),(ce0083,cq0005),(ce0084,cq0009),(ce0085,cq0001),(ce0086,cq0004),(ce0087,cq0002),(ce0088,cq0001),(ce0089,cq0002),(ce0090,cq0003),(ce0091,cq0000),(ce0092,cq0001),(ce0093,cq0003)]

private def clearedChunk0139 : Poly :=
  [(ce0094,cq0004),(ce0095,cq0002),(ce0096,cq0007),(ce0097,cq0006),(ce0098,cq0005),(ce0099,cq0004),(ce0070,cq0004),(ce0100,cq0002),(ce0101,cq0004),(ce0102,cq0006),(ce0103,cq0002),(ce0104,cq0004),(ce0105,cq0004),(ce0106,cq0002),(ce0072,cq0004),(ce0073,cq0005),(ce0107,cq0002),(ce0108,cq0001)]

private def clearedChunk0140 : Poly :=
  [(ce0074,cq0002),(ce0075,cq0000),(ce0076,cq0010),(ce0077,cq0001),(ce0078,cq0011),(ce0079,cq0003),(ce0080,cq0002),(ce0081,cq0000),(ce0082,cq0010),(ce0083,cq0004),(ce0084,cq0011),(ce0085,cq0002),(ce0086,cq0005),(ce0087,cq0001),(ce0088,cq0002),(ce0089,cq0001),(ce0090,cq0000),(ce0091,cq0003),(ce0092,cq0002),(ce0093,cq0000)]

private def clearedChunk0141 : Poly :=
  [(ce0094,cq0005),(ce0095,cq0001),(ce0096,cq0006),(ce0097,cq0007),(ce0098,cq0004),(ce0099,cq0005),(ce0070,cq0005),(ce0100,cq0001),(ce0101,cq0005),(ce0102,cq0007),(ce0103,cq0001),(ce0104,cq0005),(ce0105,cq0005),(ce0106,cq0001),(ce0072,cq0005),(ce0073,cq0004),(ce0107,cq0001),(ce0108,cq0002)]

private def clearedChunk0142 : Poly :=
  [(ce0001,cq0001)]

private def clearedChunk0143 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0001),(ce0009,cq0002)]

private def clearedChunk0144 : Poly :=
  [(ce0013,cq0000),(ce0032,cq0002)]

private def clearedChunk0145 : Poly :=
  [(ce0013,cq0003),(ce0032,cq0001)]

private def clearedChunk0146 : Poly :=
  [(ce0006,cq0000),(ce0008,cq0002),(ce0060,cq0003)]

private def clearedChunk0147 : Poly :=
  [(ce0013,cq0002)]

private def clearedChunk0148 : Poly :=
  [(ce0013,cq0001),(ce0067,cq0001)]

private def clearedChunk0149 : Poly :=
  [(ce0064,cq0003),(ce0013,cq0001),(ce0066,cq0003),(ce0067,cq0001)]

private def clearedChunk0150 : Poly :=
  [(ce0064,cq0000),(ce0013,cq0002),(ce0066,cq0000),(ce0067,cq0002)]

private def clearedChunk0151 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0001),(ce0001,cq0001),(ce0009,cq0002)]

private def clearedChunk0152 : Poly :=
  [(ce0000,cq0005),(ce0005,cq0001)]

private def clearedChunk0153 : Poly :=
  [(ce0000,cq0003),(ce0001,cq0001)]

private def clearedChunk0154 : Poly :=
  [(ce0000,cq0002),(ce0001,cq0004)]

private def clearedChunk0155 : Poly :=
  [(ce0000,cq0002),(ce0005,cq0000),(ce0001,cq0001)]

private def clearedChunk0156 : Poly :=
  [(ce0005,cq0001),(ce0009,cq0002)]

private def clearedChunk0157 : Poly :=
  [(ce0062,cq0000)]

private def clearedChunk0158 : Poly :=
  [(ce0005,cq0000),(ce0062,cq0002)]

private def clearedChunk0159 : Poly :=
  [(ce0006,cq0000),(ce0008,cq0002),(ce0013,cq0000),(ce0032,cq0002)]

private def clearedChunk0160 : Poly :=
  [(ce0032,cq0001),(ce0061,cq0005)]

private def clearedChunk0161 : Poly :=
  [(ce0008,cq0002),(ce0109,cq0004),(ce0032,cq0002),(ce0061,cq0004)]

private def clearedChunk0162 : Poly :=
  [(ce0011,cq0000),(ce0012,cq0000),(ce0014,cq0003),(ce0023,cq0000)]

private def clearedChunk0163 : Poly :=
  [(ce0011,cq0002),(ce0012,cq0002),(ce0014,cq0001),(ce0023,cq0002)]

private def clearedChunk0164 : Poly :=
  [(ce0003,cq0004),(ce0011,cq0002),(ce0004,cq0004),(ce0013,cq0005),(ce0012,cq0002),(ce0014,cq0001),(ce0018,cq0004),(ce0023,cq0002)]

private def clearedChunk0165 : Poly :=
  [(ce0013,cq0004),(ce0018,cq0005)]

private def clearedChunk0166 : Poly :=
  [(ce0018,cq0004)]

private def clearedChunk0167 : Poly :=
  [(ce0003,cq0005),(ce0011,cq0001),(ce0004,cq0005),(ce0013,cq0004),(ce0012,cq0001),(ce0014,cq0002)]

private def clearedChunk0168 : Poly :=
  [(ce0003,cq0005),(ce0011,cq0004),(ce0004,cq0005),(ce0013,cq0004),(ce0012,cq0004),(ce0014,cq0005),(ce0023,cq0004)]

private def clearedChunk0169 : Poly :=
  [(ce0005,cq0000),(ce0007,cq0002),(ce0009,cq0003)]

private def clearedChunk0170 : Poly :=
  [(ce0007,cq0002),(ce0062,cq0001)]

private def clearedChunk0171 : Poly :=
  [(ce0055,cq0001),(ce0057,cq0004),(ce0110,cq0002),(ce0111,cq0001),(ce0112,cq0002)]

private def clearedChunk0172 : Poly :=
  [(ce0094,cq0001),(ce0096,cq0004),(ce0097,cq0005),(ce0070,cq0001),(ce0101,cq0001),(ce0102,cq0005),(ce0104,cq0001),(ce0072,cq0001),(ce0073,cq0002)]

private def clearedChunk0173 : Poly :=
  [(ce0074,cq0003),(ce0076,cq0009),(ce0077,cq0000),(ce0113,cq0001),(ce0080,cq0003),(ce0082,cq0009),(ce0083,cq0001),(ce0097,cq0004),(ce0114,cq0002),(ce0086,cq0002),(ce0071,cq0001),(ce0088,cq0003),(ce0089,cq0000),(ce0102,cq0001),(ce0104,cq0002),(ce0092,cq0003),(ce0073,cq0001)]

private def clearedChunk0174 : Poly :=
  [(ce0016,cq0000),(ce0017,cq0000)]

private def clearedChunk0175 : Poly :=
  [(ce0016,cq0001),(ce0017,cq0001)]

private def clearedChunk0176 : Poly :=
  [(ce0016,cq0002),(ce0013,cq0001),(ce0017,cq0002)]

private def clearedChunk0177 : Poly :=
  [(ce0005,cq0000),(ce0009,cq0003),(ce0010,cq0003)]

private def clearedChunk0178 : Poly :=
  [(ce0009,cq0003),(ce0010,cq0003)]

private def clearedChunk0179 : Poly :=
  [(ce0007,cq0001),(ce0062,cq0002)]

private def clearedChunk0180 : Poly :=
  [(ce0007,cq0002),(ce0062,cq0004)]

private def clearedChunk0181 : Poly :=
  [(ce0034,cq0001),(ce0042,cq0001),(ce0027,cq0002)]

private def clearedChunk0182 : Poly :=
  [(ce0011,cq0001),(ce0043,cq0003),(ce0030,cq0002),(ce0046,cq0000),(ce0012,cq0001),(ce0037,cq0003),(ce0031,cq0005),(ce0049,cq0001),(ce0068,cq0002),(ce0051,cq0000)]

private def clearedChunk0183 : Poly :=
  [(ce0011,cq0005),(ce0043,cq0001),(ce0030,cq0004),(ce0046,cq0002),(ce0012,cq0005),(ce0037,cq0001),(ce0031,cq0007),(ce0049,cq0005),(ce0068,cq0004),(ce0051,cq0002)]

private def clearedChunk0184 : Poly :=
  [(ce0011,cq0002),(ce0030,cq0001),(ce0012,cq0002),(ce0014,cq0001),(ce0031,cq0004),(ce0023,cq0002),(ce0068,cq0001),(ce0115,cq0002)]

private def clearedChunk0185 : Poly :=
  [(ce0013,cq0000)]

private def clearedChunk0186 : Poly :=
  [(ce0009,cq0001),(ce0010,cq0001)]

private def clearedChunk0187 : Poly :=
  [(ce0005,cq0002),(ce0009,cq0001),(ce0002,cq0002),(ce0010,cq0001)]

private def clearedChunk0188 : Poly :=
  [(ce0005,cq0001),(ce0009,cq0005),(ce0002,cq0001),(ce0010,cq0002)]

private def clearedChunk0189 : Poly :=
  [(ce0067,cq0001)]

private def clearedChunk0190 : Poly :=
  [(ce0016,cq0001),(ce0013,cq0002),(ce0017,cq0001)]

private def clearedChunk0191 : Poly :=
  [(ce0016,cq0002),(ce0017,cq0002)]

private def clearedChunk0192 : Poly :=
  [(ce0016,cq0005),(ce0017,cq0005)]

private def clearedChunk0193 : Poly :=
  [(ce0013,cq0003)]

private def clearedChunk0194 : Poly :=
  [(ce0013,cq0003),(ce0018,cq0000)]

private def clearedChunk0195 : Poly :=
  [(ce0060,cq0000),(ce0013,cq0003),(ce0018,cq0000)]

private def clearedChunk0196 : Poly :=
  [(ce0061,cq0001)]

private def clearedChunk0197 : Poly :=
  [(ce0032,cq0002),(ce0061,cq0001)]

private def clearedChunk0198 : Poly :=
  [(ce0032,cq0001),(ce0061,cq0002)]

private def clearedChunk0199 : Poly :=
  [(ce0011,cq0001),(ce0043,cq0003),(ce0012,cq0001),(ce0037,cq0003)]

private def clearedChunk0200 : Poly :=
  [(ce0011,cq0002),(ce0043,cq0001),(ce0012,cq0002),(ce0037,cq0001)]

private def clearedChunk0201 : Poly :=
  [(ce0011,cq0000),(ce0012,cq0001),(ce0035,cq0000)]

private def clearedChunk0202 : Poly :=
  [(ce0014,cq0004)]

private def clearedChunk0203 : Poly :=
  [(ce0011,cq0005),(ce0043,cq0001),(ce0012,cq0006),(ce0037,cq0004),(ce0035,cq0005),(ce0038,cq0001)]

private def clearedChunk0204 : Poly :=
  [(ce0012,cq0006),(ce0037,cq0004),(ce0035,cq0006),(ce0038,cq0004)]

private def clearedChunk0205 : Poly :=
  [(ce0012,cq0004),(ce0035,cq0004)]

private def clearedChunk0206 : Poly :=
  [(ce0011,cq0004),(ce0043,cq0005),(ce0012,cq0007),(ce0037,cq0006),(ce0035,cq0004),(ce0038,cq0005)]

private def clearedChunk0207 : Poly :=
  [(ce0036,cq0004)]

private def clearedChunk0208 : Poly :=
  [(ce0012,cq0004),(ce0037,cq0002),(ce0035,cq0004),(ce0038,cq0002)]

private def clearedChunk0209 : Poly :=
  [(ce0036,cq0005)]

private def clearedChunk0210 : Poly :=
  [(ce0013,cq0001),(ce0018,cq0005),(ce0023,cq0000)]

private def clearedChunk0211 : Poly :=
  [(ce0011,cq0000),(ce0030,cq0003),(ce0012,cq0000),(ce0031,cq0003)]

private def clearedChunk0212 : Poly :=
  [(ce0003,cq0002),(ce0011,cq0000),(ce0016,cq0001),(ce0030,cq0003),(ce0004,cq0002),(ce0012,cq0000),(ce0017,cq0001),(ce0031,cq0003)]

private def clearedChunk0213 : Poly :=
  [(ce0018,cq0002)]

private def clearedChunk0214 : Poly :=
  [(ce0013,cq0002),(ce0018,cq0001)]

private def clearedChunk0215 : Poly :=
  [(ce0016,cq0002),(ce0030,cq0000),(ce0017,cq0002),(ce0031,cq0000)]

private def clearedChunk0216 : Poly :=
  [(ce0003,cq0001),(ce0011,cq0003),(ce0016,cq0002),(ce0030,cq0000),(ce0004,cq0001),(ce0012,cq0003),(ce0017,cq0002),(ce0031,cq0000)]

private def clearedChunk0217 : Poly :=
  [(ce0003,cq0001),(ce0011,cq0002),(ce0016,cq0002),(ce0030,cq0001),(ce0004,cq0001),(ce0013,cq0002),(ce0012,cq0002),(ce0017,cq0002),(ce0018,cq0001),(ce0031,cq0001)]

private def clearedChunk0218 : Poly :=
  [(ce0002,cq0005),(ce0010,cq0007),(ce0018,cq0002)]

private def clearedChunk0219 : Poly :=
  [(ce0116,cq0012),(ce0117,cq0013),(ce0118,cq0014),(ce0119,cq0001),(ce0120,cq0015),(ce0121,cq0016),(ce0122,cq0017),(ce0123,cq0004),(ce0124,cq0012),(ce0125,cq0013),(ce0126,cq0014),(ce0127,cq0001),(ce0128,cq0018),(ce0129,cq0019),(ce0130,cq0020),(ce0131,cq0008),(ce0132,cq0021),(ce0133,cq0022),(ce0134,cq0023),(ce0135,cq0024),(ce0136,cq0025),(ce0137,cq0026),(ce0138,cq0027),(ce0139,cq0008),(ce0140,cq0015),(ce0141,cq0028),(ce0142,cq0006),(ce0143,cq0018),(ce0144,cq0019),(ce0145,cq0020),(ce0146,cq0008),(ce0147,cq0029),(ce0148,cq0030),(ce0149,cq0031),(ce0150,cq0024),(ce0151,cq0032),(ce0152,cq0030),(ce0153,cq0033),(ce0154,cq0008),(ce0155,cq0034),(ce0156,cq0035),(ce0157,cq0012),(ce0158,cq0012),(ce0159,cq0007),(ce0160,cq0012),(ce0161,cq0013),(ce0162,cq0014),(ce0163,cq0001),(ce0164,cq0036),(ce0165,cq0035),(ce0166,cq0015),(ce0167,cq0004),(ce0168,cq0034),(ce0169,cq0037),(ce0170,cq0038),(ce0171,cq0001),(ce0172,cq0036),(ce0173,cq0016),(ce0174,cq0006),(ce0175,cq0012),(ce0176,cq0007)]

private def clearedChunk0220 : Poly :=
  [(ce0177,cq0007),(ce0178,cq0014),(ce0179,cq0008),(ce0180,cq0003),(ce0181,cq0039),(ce0182,cq0017),(ce0183,cq0024),(ce0184,cq0002),(ce0185,cq0007),(ce0186,cq0014),(ce0187,cq0008),(ce0188,cq0003),(ce0189,cq0028),(ce0190,cq0018),(ce0191,cq0013),(ce0192,cq0005),(ce0193,cq0035),(ce0194,cq0025),(ce0195,cq0040),(ce0196,cq0006),(ce0197,cq0041),(ce0198,cq0023),(ce0199,cq0028),(ce0200,cq0005),(ce0201,cq0039),(ce0202,cq0012),(ce0203,cq0004),(ce0204,cq0016),(ce0205,cq0042),(ce0206,cq0043),(ce0207,cq0010),(ce0208,cq0044),(ce0209,cq0032),(ce0210,cq0045),(ce0211,cq0014),(ce0212,cq0046),(ce0213,cq0047),(ce0214,cq0048),(ce0215,cq0010),(ce0216,cq0041),(ce0217,cq0049),(ce0218,cq0024),(ce0219,cq0007),(ce0220,cq0005),(ce0221,cq0028),(ce0222,cq0018),(ce0223,cq0013),(ce0224,cq0005),(ce0225,cq0050),(ce0226,cq0051),(ce0227,cq0048),(ce0228,cq0006),(ce0229,cq0044),(ce0230,cq0052),(ce0231,cq0016),(ce0232,cq0005),(ce0233,cq0035),(ce0234,cq0036),(ce0235,cq0024),(ce0236,cq0039),(ce0237,cq0006),(ce0238,cq0007),(ce0239,cq0014),(ce0240,cq0008)]

private def clearedChunk0221 : Poly :=
  [(ce0241,cq0003),(ce0242,cq0028),(ce0243,cq0053),(ce0244,cq0039),(ce0245,cq0002),(ce0246,cq0016),(ce0247,cq0018),(ce0248,cq0054),(ce0249,cq0003),(ce0250,cq0028),(ce0251,cq0017),(ce0252,cq0004),(ce0253,cq0007),(ce0254,cq0005)]

private def clearedChunk0222 : Poly :=
  [(ce0255,cq0007),(ce0256,cq0014),(ce0257,cq0008),(ce0258,cq0003),(ce0259,cq0039),(ce0260,cq0017),(ce0261,cq0024),(ce0262,cq0002),(ce0263,cq0007),(ce0264,cq0014),(ce0265,cq0008),(ce0266,cq0003),(ce0267,cq0028),(ce0268,cq0018),(ce0269,cq0013),(ce0270,cq0005),(ce0271,cq0035),(ce0272,cq0025),(ce0273,cq0040),(ce0274,cq0006),(ce0275,cq0041),(ce0276,cq0023),(ce0277,cq0028),(ce0278,cq0005),(ce0279,cq0039),(ce0280,cq0012),(ce0281,cq0004),(ce0282,cq0016),(ce0283,cq0042),(ce0284,cq0043),(ce0285,cq0010),(ce0286,cq0044),(ce0287,cq0032),(ce0288,cq0045),(ce0289,cq0014),(ce0290,cq0046),(ce0291,cq0047),(ce0292,cq0048),(ce0293,cq0010),(ce0294,cq0041),(ce0295,cq0049),(ce0296,cq0024),(ce0297,cq0007),(ce0298,cq0005),(ce0299,cq0028),(ce0300,cq0018),(ce0301,cq0013),(ce0302,cq0005),(ce0303,cq0050),(ce0304,cq0051),(ce0305,cq0048),(ce0306,cq0006),(ce0307,cq0044),(ce0308,cq0052),(ce0309,cq0016),(ce0310,cq0005),(ce0311,cq0035),(ce0312,cq0036),(ce0313,cq0024),(ce0314,cq0039),(ce0315,cq0006),(ce0316,cq0007),(ce0317,cq0014),(ce0318,cq0008)]

private def clearedChunk0223 : Poly :=
  [(ce0319,cq0003),(ce0320,cq0028),(ce0321,cq0053),(ce0322,cq0039),(ce0323,cq0002),(ce0324,cq0016),(ce0325,cq0018),(ce0326,cq0054),(ce0327,cq0003),(ce0328,cq0028),(ce0329,cq0017),(ce0330,cq0004),(ce0331,cq0007),(ce0332,cq0005)]

private def clearedChunk0224 : Poly :=
  [(ce0177,cq0039),(ce0178,cq0015),(ce0179,cq0013),(ce0180,cq0006),(ce0333,cq0000),(ce0181,cq0028),(ce0182,cq0036),(ce0183,cq0016),(ce0184,cq0012),(ce0334,cq0001),(ce0185,cq0039),(ce0186,cq0015),(ce0187,cq0013),(ce0188,cq0006),(ce0335,cq0000),(ce0189,cq0041),(ce0336,cq0012),(ce0190,cq0021),(ce0337,cq0013),(ce0191,cq0037),(ce0338,cq0014),(ce0192,cq0015),(ce0339,cq0001),(ce0340,cq0004),(ce0193,cq0055),(ce0341,cq0015),(ce0194,cq0056),(ce0342,cq0016),(ce0195,cq0057),(ce0343,cq0017),(ce0196,cq0033),(ce0344,cq0004),(ce0345,cq0007),(ce0197,cq0058),(ce0346,cq0012),(ce0198,cq0059),(ce0347,cq0013),(ce0199,cq0044),(ce0348,cq0014),(ce0200,cq0053),(ce0349,cq0001),(ce0350,cq0004),(ce0201,cq0028),(ce0202,cq0018),(ce0203,cq0013),(ce0351,cq0005),(ce0117,cq0039),(ce0118,cq0017),(ce0119,cq0024),(ce0352,cq0002),(ce0121,cq0028),(ce0122,cq0018),(ce0123,cq0013),(ce0353,cq0005),(ce0125,cq0039),(ce0126,cq0017),(ce0127,cq0024),(ce0354,cq0002),(ce0204,cq0037),(ce0355,cq0018),(ce0205,cq0032),(ce0356,cq0019),(ce0206,cq0044),(ce0357,cq0020)]

private def clearedChunk0225 : Poly :=
  [(ce0207,cq0018),(ce0358,cq0008),(ce0359,cq0008),(ce0208,cq0060),(ce0360,cq0021),(ce0209,cq0061),(ce0361,cq0022),(ce0210,cq0062),(ce0362,cq0023),(ce0211,cq0063),(ce0363,cq0024),(ce0364,cq0024),(ce0212,cq0064),(ce0365,cq0025),(ce0213,cq0065),(ce0366,cq0026),(ce0214,cq0066),(ce0367,cq0027),(ce0215,cq0042),(ce0368,cq0008),(ce0369,cq0008),(ce0216,cq0058),(ce0370,cq0015),(ce0217,cq0067),(ce0371,cq0028),(ce0218,cq0035),(ce0372,cq0006),(ce0373,cq0014),(ce0219,cq0039),(ce0220,cq0012),(ce0374,cq0004),(ce0129,cq0016),(ce0130,cq0042),(ce0131,cq0043),(ce0375,cq0010),(ce0133,cq0058),(ce0134,cq0067),(ce0135,cq0035),(ce0376,cq0014),(ce0137,cq0050),(ce0138,cq0068),(ce0139,cq0040),(ce0377,cq0010),(ce0141,cq0028),(ce0142,cq0015),(ce0378,cq0007),(ce0221,cq0041),(ce0379,cq0018),(ce0222,cq0021),(ce0380,cq0019),(ce0223,cq0037),(ce0381,cq0020),(ce0224,cq0015),(ce0382,cq0008),(ce0383,cq0004),(ce0225,cq0069),(ce0384,cq0029),(ce0226,cq0070),(ce0385,cq0030),(ce0227,cq0071),(ce0386,cq0031),(ce0228,cq0072),(ce0387,cq0024),(ce0388,cq0007)]

private def clearedChunk0226 : Poly :=
  [(ce0229,cq0060),(ce0389,cq0032),(ce0230,cq0073),(ce0390,cq0030),(ce0231,cq0074),(ce0391,cq0033),(ce0232,cq0049),(ce0392,cq0008),(ce0393,cq0004),(ce0233,cq0055),(ce0394,cq0034),(ce0234,cq0075),(ce0395,cq0035),(ce0235,cq0076),(ce0396,cq0012),(ce0397,cq0014),(ce0236,cq0028),(ce0398,cq0012),(ce0237,cq0015),(ce0399,cq0007),(ce0400,cq0007),(ce0144,cq0016),(ce0145,cq0042),(ce0146,cq0043),(ce0401,cq0010),(ce0148,cq0055),(ce0149,cq0075),(ce0150,cq0076),(ce0402,cq0014),(ce0152,cq0077),(ce0153,cq0075),(ce0154,cq0078),(ce0403,cq0010),(ce0156,cq0037),(ce0157,cq0023),(ce0404,cq0039),(ce0159,cq0039),(ce0405,cq0006),(ce0238,cq0039),(ce0406,cq0012),(ce0239,cq0015),(ce0407,cq0013),(ce0240,cq0013),(ce0408,cq0014),(ce0241,cq0006),(ce0409,cq0001),(ce0410,cq0000),(ce0242,cq0041),(ce0411,cq0036),(ce0243,cq0025),(ce0412,cq0035),(ce0244,cq0019),(ce0413,cq0015),(ce0245,cq0079),(ce0414,cq0004),(ce0415,cq0001),(ce0246,cq0037),(ce0416,cq0034),(ce0247,cq0051),(ce0417,cq0037),(ce0248,cq0080),(ce0418,cq0038),(ce0249,cq0012),(ce0419,cq0001)]

private def clearedChunk0227 : Poly :=
  [(ce0420,cq0000),(ce0250,cq0041),(ce0421,cq0036),(ce0251,cq0023),(ce0422,cq0016),(ce0252,cq0028),(ce0423,cq0006),(ce0424,cq0005),(ce0253,cq0039),(ce0425,cq0012),(ce0254,cq0012),(ce0426,cq0007),(ce0427,cq0004),(ce0161,cq0039),(ce0162,cq0017),(ce0163,cq0024),(ce0428,cq0002),(ce0165,cq0041),(ce0166,cq0023),(ce0167,cq0028),(ce0429,cq0005),(ce0169,cq0037),(ce0170,cq0034),(ce0171,cq0081),(ce0430,cq0002),(ce0173,cq0041),(ce0174,cq0018),(ce0431,cq0007),(ce0176,cq0039),(ce0432,cq0006)]

private def clearedChunk0228 : Poly :=
  [(ce0433,cq0012),(ce0255,cq0013),(ce0256,cq0014),(ce0257,cq0001),(ce0434,cq0015),(ce0259,cq0016),(ce0260,cq0017),(ce0261,cq0004),(ce0435,cq0012),(ce0263,cq0013),(ce0264,cq0014),(ce0265,cq0001),(ce0436,cq0036),(ce0116,cq0039),(ce0267,cq0037),(ce0117,cq0017),(ce0268,cq0018),(ce0118,cq0024),(ce0269,cq0007),(ce0119,cq0002),(ce0437,cq0029),(ce0120,cq0028),(ce0271,cq0069),(ce0121,cq0018),(ce0272,cq0082),(ce0122,cq0013),(ce0273,cq0039),(ce0123,cq0005),(ce0438,cq0021),(ce0124,cq0039),(ce0275,cq0055),(ce0125,cq0017),(ce0276,cq0036),(ce0126,cq0024),(ce0277,cq0007),(ce0127,cq0002),(ce0439,cq0015),(ce0279,cq0028),(ce0280,cq0006),(ce0440,cq0012),(ce0441,cq0013),(ce0442,cq0014),(ce0443,cq0001),(ce0444,cq0015),(ce0445,cq0016),(ce0446,cq0017),(ce0447,cq0004),(ce0448,cq0012),(ce0449,cq0013),(ce0450,cq0014),(ce0451,cq0001),(ce0452,cq0034),(ce0128,cq0016),(ce0282,cq0044),(ce0129,cq0042),(ce0283,cq0042),(ce0130,cq0043),(ce0284,cq0024),(ce0131,cq0010),(ce0453,cq0083),(ce0132,cq0058),(ce0286,cq0084),(ce0133,cq0067),(ce0287,cq0085)]

private def clearedChunk0229 : Poly :=
  [(ce0134,cq0035),(ce0288,cq0013),(ce0135,cq0014),(ce0454,cq0056),(ce0136,cq0050),(ce0290,cq0086),(ce0137,cq0068),(ce0291,cq0087),(ce0138,cq0040),(ce0292,cq0024),(ce0139,cq0010),(ce0455,cq0021),(ce0140,cq0028),(ce0294,cq0050),(ce0141,cq0015),(ce0295,cq0017),(ce0142,cq0007),(ce0456,cq0012),(ce0297,cq0007),(ce0457,cq0018),(ce0458,cq0019),(ce0459,cq0020),(ce0460,cq0008),(ce0461,cq0021),(ce0462,cq0022),(ce0463,cq0023),(ce0464,cq0024),(ce0465,cq0025),(ce0466,cq0026),(ce0467,cq0027),(ce0468,cq0008),(ce0469,cq0015),(ce0470,cq0028),(ce0471,cq0006),(ce0472,cq0036),(ce0143,cq0016),(ce0299,cq0037),(ce0144,cq0042),(ce0300,cq0018),(ce0145,cq0043),(ce0301,cq0007),(ce0146,cq0010),(ce0473,cq0059),(ce0147,cq0055),(ce0303,cq0060),(ce0148,cq0075),(ce0304,cq0087),(ce0149,cq0076),(ce0305,cq0039),(ce0150,cq0014),(ce0474,cq0083),(ce0151,cq0077),(ce0307,cq0064),(ce0152,cq0075),(ce0308,cq0034),(ce0153,cq0078),(ce0309,cq0007),(ce0154,cq0010),(ce0475,cq0029),(ce0155,cq0037),(ce0311,cq0058),(ce0156,cq0023),(ce0312,cq0017),(ce0157,cq0039)]

private def clearedChunk0230 : Poly :=
  [(ce0476,cq0015),(ce0158,cq0039),(ce0314,cq0039),(ce0159,cq0006),(ce0477,cq0018),(ce0478,cq0019),(ce0479,cq0020),(ce0480,cq0008),(ce0481,cq0029),(ce0482,cq0030),(ce0483,cq0031),(ce0484,cq0024),(ce0485,cq0032),(ce0486,cq0030),(ce0487,cq0033),(ce0488,cq0008),(ce0489,cq0034),(ce0490,cq0035),(ce0491,cq0012),(ce0492,cq0012),(ce0493,cq0007),(ce0494,cq0012),(ce0160,cq0039),(ce0316,cq0013),(ce0161,cq0017),(ce0317,cq0014),(ce0162,cq0024),(ce0318,cq0001),(ce0163,cq0002),(ce0495,cq0036),(ce0164,cq0041),(ce0320,cq0035),(ce0165,cq0023),(ce0321,cq0015),(ce0166,cq0028),(ce0322,cq0004),(ce0167,cq0005),(ce0496,cq0034),(ce0168,cq0037),(ce0324,cq0037),(ce0169,cq0034),(ce0325,cq0038),(ce0170,cq0081),(ce0326,cq0001),(ce0171,cq0002),(ce0497,cq0036),(ce0172,cq0041),(ce0328,cq0016),(ce0173,cq0018),(ce0329,cq0006),(ce0174,cq0007),(ce0498,cq0012),(ce0175,cq0039),(ce0331,cq0007),(ce0176,cq0006),(ce0499,cq0012),(ce0500,cq0013),(ce0501,cq0014),(ce0502,cq0001),(ce0503,cq0036),(ce0504,cq0035),(ce0505,cq0015),(ce0506,cq0004),(ce0507,cq0034)]

private def clearedChunk0231 : Poly :=
  [(ce0508,cq0037),(ce0509,cq0038),(ce0510,cq0001),(ce0511,cq0036),(ce0512,cq0016),(ce0513,cq0006),(ce0514,cq0012),(ce0515,cq0007)]

private def clearedChunk0232 : Poly :=
  [(ce0433,cq0039),(ce0255,cq0017),(ce0256,cq0024),(ce0257,cq0002),(ce0434,cq0028),(ce0259,cq0018),(ce0260,cq0013),(ce0261,cq0005),(ce0435,cq0039),(ce0263,cq0017),(ce0264,cq0024),(ce0265,cq0002),(ce0436,cq0041),(ce0116,cq0012),(ce0267,cq0034),(ce0117,cq0013),(ce0268,cq0016),(ce0118,cq0014),(ce0269,cq0006),(ce0119,cq0001),(ce0437,cq0055),(ce0120,cq0015),(ce0271,cq0059),(ce0121,cq0016),(ce0272,cq0088),(ce0122,cq0017),(ce0273,cq0012),(ce0123,cq0004),(ce0438,cq0058),(ce0124,cq0012),(ce0275,cq0029),(ce0125,cq0013),(ce0276,cq0041),(ce0126,cq0014),(ce0277,cq0006),(ce0127,cq0001),(ce0439,cq0028),(ce0279,cq0015),(ce0280,cq0007),(ce0440,cq0039),(ce0441,cq0017),(ce0442,cq0024),(ce0443,cq0002),(ce0444,cq0028),(ce0445,cq0018),(ce0446,cq0013),(ce0447,cq0005),(ce0448,cq0039),(ce0449,cq0017),(ce0450,cq0024),(ce0451,cq0002),(ce0452,cq0037),(ce0128,cq0018),(ce0282,cq0051),(ce0129,cq0019),(ce0283,cq0019),(ce0130,cq0020),(ce0284,cq0014),(ce0131,cq0008),(ce0453,cq0060),(ce0132,cq0021),(ce0286,cq0089),(ce0133,cq0022),(ce0287,cq0090)]

private def clearedChunk0233 : Poly :=
  [(ce0134,cq0023),(ce0288,cq0017),(ce0135,cq0024),(ce0454,cq0064),(ce0136,cq0025),(ce0290,cq0091),(ce0137,cq0026),(ce0291,cq0092),(ce0138,cq0027),(ce0292,cq0014),(ce0139,cq0008),(ce0455,cq0058),(ce0140,cq0015),(ce0294,cq0025),(ce0141,cq0028),(ce0295,cq0013),(ce0142,cq0006),(ce0456,cq0039),(ce0297,cq0006),(ce0457,cq0016),(ce0458,cq0042),(ce0459,cq0043),(ce0460,cq0010),(ce0461,cq0058),(ce0462,cq0067),(ce0463,cq0035),(ce0464,cq0014),(ce0465,cq0050),(ce0466,cq0068),(ce0467,cq0040),(ce0468,cq0010),(ce0469,cq0028),(ce0470,cq0015),(ce0471,cq0007),(ce0472,cq0041),(ce0143,cq0018),(ce0299,cq0034),(ce0144,cq0019),(ce0300,cq0016),(ce0145,cq0020),(ce0301,cq0006),(ce0146,cq0008),(ce0473,cq0069),(ce0147,cq0029),(ce0303,cq0083),(ce0148,cq0030),(ce0304,cq0092),(ce0149,cq0031),(ce0305,cq0012),(ce0150,cq0024),(ce0474,cq0060),(ce0151,cq0032),(ce0307,cq0056),(ce0152,cq0030),(ce0308,cq0037),(ce0153,cq0033),(ce0309,cq0006),(ce0154,cq0008),(ce0475,cq0055),(ce0155,cq0034),(ce0311,cq0021),(ce0156,cq0035),(ce0312,cq0013),(ce0157,cq0012)]

private def clearedChunk0234 : Poly :=
  [(ce0476,cq0028),(ce0158,cq0012),(ce0314,cq0012),(ce0159,cq0007),(ce0477,cq0016),(ce0478,cq0042),(ce0479,cq0043),(ce0480,cq0010),(ce0481,cq0055),(ce0482,cq0075),(ce0483,cq0076),(ce0484,cq0014),(ce0485,cq0077),(ce0486,cq0075),(ce0487,cq0078),(ce0488,cq0010),(ce0489,cq0037),(ce0490,cq0023),(ce0491,cq0039),(ce0492,cq0039),(ce0493,cq0006),(ce0494,cq0039),(ce0160,cq0012),(ce0316,cq0017),(ce0161,cq0013),(ce0317,cq0024),(ce0162,cq0014),(ce0318,cq0002),(ce0163,cq0001),(ce0495,cq0041),(ce0164,cq0036),(ce0320,cq0023),(ce0165,cq0035),(ce0321,cq0028),(ce0166,cq0015),(ce0322,cq0005),(ce0167,cq0004),(ce0496,cq0037),(ce0168,cq0034),(ce0324,cq0034),(ce0169,cq0037),(ce0325,cq0081),(ce0170,cq0038),(ce0326,cq0002),(ce0171,cq0001),(ce0497,cq0041),(ce0172,cq0036),(ce0328,cq0018),(ce0173,cq0016),(ce0329,cq0007),(ce0174,cq0006),(ce0498,cq0039),(ce0175,cq0012),(ce0331,cq0006),(ce0176,cq0007),(ce0499,cq0039),(ce0500,cq0017),(ce0501,cq0024),(ce0502,cq0002),(ce0503,cq0041),(ce0504,cq0023),(ce0505,cq0028),(ce0506,cq0005),(ce0507,cq0037)]

private def clearedChunk0235 : Poly :=
  [(ce0508,cq0034),(ce0509,cq0081),(ce0510,cq0002),(ce0511,cq0041),(ce0512,cq0018),(ce0513,cq0007),(ce0514,cq0039),(ce0515,cq0006)]

private def clearedChunk0236 : Poly :=
  [(ce0516,cq0012),(ce0177,cq0013),(ce0178,cq0014),(ce0179,cq0001),(ce0517,cq0015),(ce0181,cq0016),(ce0182,cq0017),(ce0183,cq0004),(ce0518,cq0012),(ce0185,cq0013),(ce0186,cq0014),(ce0187,cq0001),(ce0519,cq0036),(ce0520,cq0039),(ce0189,cq0037),(ce0336,cq0017),(ce0190,cq0018),(ce0337,cq0024),(ce0191,cq0007),(ce0338,cq0002),(ce0521,cq0029),(ce0522,cq0028),(ce0193,cq0069),(ce0341,cq0018),(ce0194,cq0082),(ce0342,cq0013),(ce0195,cq0039),(ce0343,cq0005),(ce0523,cq0021),(ce0524,cq0039),(ce0197,cq0055),(ce0346,cq0017),(ce0198,cq0036),(ce0347,cq0024),(ce0199,cq0007),(ce0348,cq0002),(ce0525,cq0015),(ce0201,cq0028),(ce0202,cq0006),(ce0116,cq0012),(ce0117,cq0013),(ce0118,cq0014),(ce0119,cq0001),(ce0120,cq0015),(ce0121,cq0016),(ce0122,cq0017),(ce0123,cq0004),(ce0124,cq0012),(ce0125,cq0013),(ce0126,cq0014),(ce0127,cq0001),(ce0526,cq0034),(ce0527,cq0016),(ce0204,cq0044),(ce0355,cq0042),(ce0205,cq0042),(ce0356,cq0043),(ce0206,cq0024),(ce0357,cq0010),(ce0528,cq0083),(ce0529,cq0058),(ce0208,cq0084),(ce0360,cq0067),(ce0209,cq0085)]

private def clearedChunk0237 : Poly :=
  [(ce0361,cq0035),(ce0210,cq0013),(ce0362,cq0014),(ce0530,cq0056),(ce0531,cq0050),(ce0212,cq0086),(ce0365,cq0068),(ce0213,cq0087),(ce0366,cq0040),(ce0214,cq0024),(ce0367,cq0010),(ce0532,cq0021),(ce0533,cq0028),(ce0216,cq0050),(ce0370,cq0015),(ce0217,cq0017),(ce0371,cq0007),(ce0534,cq0012),(ce0219,cq0007),(ce0128,cq0018),(ce0129,cq0019),(ce0130,cq0020),(ce0131,cq0008),(ce0132,cq0021),(ce0133,cq0022),(ce0134,cq0023),(ce0135,cq0024),(ce0136,cq0025),(ce0137,cq0026),(ce0138,cq0027),(ce0139,cq0008),(ce0140,cq0015),(ce0141,cq0028),(ce0142,cq0006),(ce0535,cq0036),(ce0536,cq0016),(ce0221,cq0037),(ce0379,cq0042),(ce0222,cq0018),(ce0380,cq0043),(ce0223,cq0007),(ce0381,cq0010),(ce0537,cq0059),(ce0538,cq0055),(ce0225,cq0060),(ce0384,cq0075),(ce0226,cq0087),(ce0385,cq0076),(ce0227,cq0039),(ce0386,cq0014),(ce0539,cq0083),(ce0540,cq0077),(ce0229,cq0064),(ce0389,cq0075),(ce0230,cq0034),(ce0390,cq0078),(ce0231,cq0007),(ce0391,cq0010),(ce0541,cq0029),(ce0542,cq0037),(ce0233,cq0058),(ce0394,cq0023),(ce0234,cq0017),(ce0395,cq0039)]

private def clearedChunk0238 : Poly :=
  [(ce0543,cq0015),(ce0544,cq0039),(ce0236,cq0039),(ce0398,cq0006),(ce0143,cq0018),(ce0144,cq0019),(ce0145,cq0020),(ce0146,cq0008),(ce0147,cq0029),(ce0148,cq0030),(ce0149,cq0031),(ce0150,cq0024),(ce0151,cq0032),(ce0152,cq0030),(ce0153,cq0033),(ce0154,cq0008),(ce0155,cq0034),(ce0156,cq0035),(ce0157,cq0012),(ce0158,cq0012),(ce0159,cq0007),(ce0545,cq0012),(ce0546,cq0039),(ce0238,cq0013),(ce0406,cq0017),(ce0239,cq0014),(ce0407,cq0024),(ce0240,cq0001),(ce0408,cq0002),(ce0547,cq0036),(ce0548,cq0041),(ce0242,cq0035),(ce0411,cq0023),(ce0243,cq0015),(ce0412,cq0028),(ce0244,cq0004),(ce0413,cq0005),(ce0549,cq0034),(ce0550,cq0037),(ce0246,cq0037),(ce0416,cq0034),(ce0247,cq0038),(ce0417,cq0081),(ce0248,cq0001),(ce0418,cq0002),(ce0551,cq0036),(ce0552,cq0041),(ce0250,cq0016),(ce0421,cq0018),(ce0251,cq0006),(ce0422,cq0007),(ce0553,cq0012),(ce0554,cq0039),(ce0253,cq0007),(ce0425,cq0006),(ce0160,cq0012),(ce0161,cq0013),(ce0162,cq0014),(ce0163,cq0001),(ce0164,cq0036),(ce0165,cq0035),(ce0166,cq0015),(ce0167,cq0004),(ce0168,cq0034)]

private def clearedChunk0239 : Poly :=
  [(ce0169,cq0037),(ce0170,cq0038),(ce0171,cq0001),(ce0172,cq0036),(ce0173,cq0016),(ce0174,cq0006),(ce0175,cq0012),(ce0176,cq0007)]

private def clearedChunk0240 : Poly :=
  [(ce0520,cq0012),(ce0336,cq0013),(ce0337,cq0014),(ce0338,cq0001),(ce0522,cq0015),(ce0341,cq0016),(ce0342,cq0017),(ce0343,cq0004),(ce0524,cq0012),(ce0346,cq0013),(ce0347,cq0014),(ce0348,cq0001),(ce0116,cq0039),(ce0117,cq0017),(ce0118,cq0024),(ce0119,cq0002),(ce0120,cq0028),(ce0121,cq0018),(ce0122,cq0013),(ce0123,cq0005),(ce0124,cq0039),(ce0125,cq0017),(ce0126,cq0024),(ce0127,cq0002),(ce0527,cq0018),(ce0355,cq0019),(ce0356,cq0020),(ce0357,cq0008),(ce0529,cq0021),(ce0360,cq0022),(ce0361,cq0023),(ce0362,cq0024),(ce0531,cq0025),(ce0365,cq0026),(ce0366,cq0027),(ce0367,cq0008),(ce0533,cq0015),(ce0370,cq0028),(ce0371,cq0006),(ce0128,cq0016),(ce0129,cq0042),(ce0130,cq0043),(ce0131,cq0010),(ce0132,cq0058),(ce0133,cq0067),(ce0134,cq0035),(ce0135,cq0014),(ce0136,cq0050),(ce0137,cq0068),(ce0138,cq0040),(ce0139,cq0010),(ce0140,cq0028),(ce0141,cq0015),(ce0142,cq0007),(ce0536,cq0018),(ce0379,cq0019),(ce0380,cq0020),(ce0381,cq0008),(ce0538,cq0029),(ce0384,cq0030),(ce0385,cq0031),(ce0386,cq0024),(ce0540,cq0032),(ce0389,cq0030)]

private def clearedChunk0241 : Poly :=
  [(ce0390,cq0033),(ce0391,cq0008),(ce0542,cq0034),(ce0394,cq0035),(ce0395,cq0012),(ce0544,cq0012),(ce0398,cq0007),(ce0143,cq0016),(ce0144,cq0042),(ce0145,cq0043),(ce0146,cq0010),(ce0147,cq0055),(ce0148,cq0075),(ce0149,cq0076),(ce0150,cq0014),(ce0151,cq0077),(ce0152,cq0075),(ce0153,cq0078),(ce0154,cq0010),(ce0155,cq0037),(ce0156,cq0023),(ce0157,cq0039),(ce0158,cq0039),(ce0159,cq0006),(ce0546,cq0012),(ce0406,cq0013),(ce0407,cq0014),(ce0408,cq0001),(ce0548,cq0036),(ce0411,cq0035),(ce0412,cq0015),(ce0413,cq0004),(ce0550,cq0034),(ce0416,cq0037),(ce0417,cq0038),(ce0418,cq0001),(ce0552,cq0036),(ce0421,cq0016),(ce0422,cq0006),(ce0554,cq0012),(ce0425,cq0007),(ce0160,cq0039),(ce0161,cq0017),(ce0162,cq0024),(ce0163,cq0002),(ce0164,cq0041),(ce0165,cq0023),(ce0166,cq0028),(ce0167,cq0005),(ce0168,cq0037),(ce0169,cq0034),(ce0170,cq0081),(ce0171,cq0002),(ce0172,cq0041),(ce0173,cq0018),(ce0174,cq0007),(ce0175,cq0039),(ce0176,cq0006)]

private def clearedChunk0242 : Poly :=
  [(ce0440,cq0012),(ce0441,cq0013),(ce0442,cq0014),(ce0443,cq0001),(ce0444,cq0015),(ce0445,cq0016),(ce0446,cq0017),(ce0447,cq0004),(ce0448,cq0012),(ce0449,cq0013),(ce0450,cq0014),(ce0451,cq0001),(ce0457,cq0018),(ce0458,cq0019),(ce0459,cq0020),(ce0460,cq0008),(ce0461,cq0021),(ce0462,cq0022),(ce0463,cq0023),(ce0464,cq0024),(ce0465,cq0025),(ce0466,cq0026),(ce0467,cq0027),(ce0468,cq0008),(ce0469,cq0015),(ce0470,cq0028),(ce0471,cq0006),(ce0477,cq0018),(ce0478,cq0019),(ce0479,cq0020),(ce0480,cq0008),(ce0481,cq0029),(ce0482,cq0030),(ce0483,cq0031),(ce0484,cq0024),(ce0485,cq0032),(ce0486,cq0030),(ce0487,cq0033),(ce0488,cq0008),(ce0489,cq0034),(ce0490,cq0035),(ce0491,cq0012),(ce0492,cq0012),(ce0493,cq0007),(ce0499,cq0012),(ce0500,cq0013),(ce0501,cq0014),(ce0502,cq0001),(ce0503,cq0036),(ce0504,cq0035),(ce0505,cq0015),(ce0506,cq0004),(ce0507,cq0034),(ce0508,cq0037),(ce0509,cq0038),(ce0510,cq0001),(ce0511,cq0036),(ce0512,cq0016),(ce0513,cq0006),(ce0514,cq0012),(ce0515,cq0007)]

private def clearedChunk0243 : Poly :=
  [(ce0520,cq0039),(ce0336,cq0017),(ce0337,cq0024),(ce0338,cq0002),(ce0522,cq0028),(ce0341,cq0018),(ce0342,cq0013),(ce0343,cq0005),(ce0524,cq0039),(ce0346,cq0017),(ce0347,cq0024),(ce0348,cq0002),(ce0116,cq0012),(ce0117,cq0013),(ce0118,cq0014),(ce0119,cq0001),(ce0120,cq0015),(ce0121,cq0016),(ce0122,cq0017),(ce0123,cq0004),(ce0124,cq0012),(ce0125,cq0013),(ce0126,cq0014),(ce0127,cq0001),(ce0527,cq0016),(ce0355,cq0042),(ce0356,cq0043),(ce0357,cq0010),(ce0529,cq0058),(ce0360,cq0067),(ce0361,cq0035),(ce0362,cq0014),(ce0531,cq0050),(ce0365,cq0068),(ce0366,cq0040),(ce0367,cq0010),(ce0533,cq0028),(ce0370,cq0015),(ce0371,cq0007),(ce0128,cq0018),(ce0129,cq0019),(ce0130,cq0020),(ce0131,cq0008),(ce0132,cq0021),(ce0133,cq0022),(ce0134,cq0023),(ce0135,cq0024),(ce0136,cq0025),(ce0137,cq0026),(ce0138,cq0027),(ce0139,cq0008),(ce0140,cq0015),(ce0141,cq0028),(ce0142,cq0006),(ce0536,cq0016),(ce0379,cq0042),(ce0380,cq0043),(ce0381,cq0010),(ce0538,cq0055),(ce0384,cq0075),(ce0385,cq0076),(ce0386,cq0014),(ce0540,cq0077),(ce0389,cq0075)]

private def clearedChunk0244 : Poly :=
  [(ce0390,cq0078),(ce0391,cq0010),(ce0542,cq0037),(ce0394,cq0023),(ce0395,cq0039),(ce0544,cq0039),(ce0398,cq0006),(ce0143,cq0018),(ce0144,cq0019),(ce0145,cq0020),(ce0146,cq0008),(ce0147,cq0029),(ce0148,cq0030),(ce0149,cq0031),(ce0150,cq0024),(ce0151,cq0032),(ce0152,cq0030),(ce0153,cq0033),(ce0154,cq0008),(ce0155,cq0034),(ce0156,cq0035),(ce0157,cq0012),(ce0158,cq0012),(ce0159,cq0007),(ce0546,cq0039),(ce0406,cq0017),(ce0407,cq0024),(ce0408,cq0002),(ce0548,cq0041),(ce0411,cq0023),(ce0412,cq0028),(ce0413,cq0005),(ce0550,cq0037),(ce0416,cq0034),(ce0417,cq0081),(ce0418,cq0002),(ce0552,cq0041),(ce0421,cq0018),(ce0422,cq0007),(ce0554,cq0039),(ce0425,cq0006),(ce0160,cq0012),(ce0161,cq0013),(ce0162,cq0014),(ce0163,cq0001),(ce0164,cq0036),(ce0165,cq0035),(ce0166,cq0015),(ce0167,cq0004),(ce0168,cq0034),(ce0169,cq0037),(ce0170,cq0038),(ce0171,cq0001),(ce0172,cq0036),(ce0173,cq0016),(ce0174,cq0006),(ce0175,cq0012),(ce0176,cq0007)]

private def clearedChunk0245 : Poly :=
  [(ce0336,cq0006),(ce0337,cq0024),(ce0338,cq0010),(ce0339,cq0000),(ce0341,cq0012),(ce0342,cq0013),(ce0343,cq0014),(ce0344,cq0001),(ce0346,cq0006),(ce0347,cq0024),(ce0348,cq0010),(ce0349,cq0000),(ce0355,cq0017),(ce0356,cq0043),(ce0357,cq0093),(ce0358,cq0011),(ce0360,cq0036),(ce0361,cq0076),(ce0362,cq0053),(ce0363,cq0008),(ce0365,cq0049),(ce0366,cq0078),(ce0367,cq0094),(ce0368,cq0011),(ce0370,cq0012),(ce0371,cq0039),(ce0372,cq0005),(ce0379,cq0017),(ce0380,cq0043),(ce0381,cq0093),(ce0382,cq0011),(ce0384,cq0023),(ce0385,cq0088),(ce0386,cq0095),(ce0387,cq0008),(ce0389,cq0034),(ce0390,cq0088),(ce0391,cq0096),(ce0392,cq0011),(ce0394,cq0018),(ce0395,cq0097),(ce0396,cq0006),(ce0398,cq0006),(ce0399,cq0004),(ce0406,cq0006),(ce0407,cq0024),(ce0408,cq0010),(ce0409,cq0000),(ce0411,cq0015),(ce0412,cq0097),(ce0413,cq0012),(ce0414,cq0001),(ce0416,cq0018),(ce0417,cq0016),(ce0418,cq0098),(ce0419,cq0000),(ce0421,cq0015),(ce0422,cq0013),(ce0423,cq0005),(ce0425,cq0006),(ce0426,cq0004)]

private def clearedChunk0246 : Poly :=
  [(ce0117,cq0006),(ce0118,cq0024),(ce0119,cq0010),(ce0352,cq0000),(ce0121,cq0012),(ce0122,cq0013),(ce0123,cq0014),(ce0353,cq0001),(ce0125,cq0006),(ce0126,cq0024),(ce0127,cq0010),(ce0354,cq0000),(ce0129,cq0017),(ce0130,cq0043),(ce0131,cq0093),(ce0375,cq0011),(ce0133,cq0036),(ce0134,cq0076),(ce0135,cq0053),(ce0376,cq0008),(ce0137,cq0049),(ce0138,cq0078),(ce0139,cq0094),(ce0377,cq0011),(ce0141,cq0012),(ce0142,cq0039),(ce0378,cq0005),(ce0144,cq0017),(ce0145,cq0043),(ce0146,cq0093),(ce0401,cq0011),(ce0148,cq0023),(ce0149,cq0088),(ce0150,cq0095),(ce0402,cq0008),(ce0152,cq0034),(ce0153,cq0088),(ce0154,cq0096),(ce0403,cq0011),(ce0156,cq0018),(ce0157,cq0097),(ce0404,cq0006),(ce0159,cq0006),(ce0405,cq0004),(ce0161,cq0006),(ce0162,cq0024),(ce0163,cq0010),(ce0428,cq0000),(ce0165,cq0015),(ce0166,cq0097),(ce0167,cq0012),(ce0429,cq0001),(ce0169,cq0018),(ce0170,cq0016),(ce0171,cq0098),(ce0430,cq0000),(ce0173,cq0015),(ce0174,cq0013),(ce0431,cq0005),(ce0176,cq0006),(ce0432,cq0004)]

private def clearedChunk0247 : Poly :=
  [(ce0117,cq0007),(ce0118,cq0014),(ce0119,cq0008),(ce0352,cq0003),(ce0121,cq0039),(ce0122,cq0017),(ce0123,cq0024),(ce0353,cq0002),(ce0125,cq0007),(ce0126,cq0014),(ce0127,cq0008),(ce0354,cq0003),(ce0129,cq0013),(ce0130,cq0020),(ce0131,cq0099),(ce0375,cq0009),(ce0133,cq0041),(ce0134,cq0031),(ce0135,cq0097),(ce0376,cq0010),(ce0137,cq0100),(ce0138,cq0033),(ce0139,cq0101),(ce0377,cq0009),(ce0141,cq0039),(ce0142,cq0012),(ce0378,cq0004),(ce0144,cq0013),(ce0145,cq0020),(ce0146,cq0099),(ce0401,cq0009),(ce0148,cq0035),(ce0149,cq0082),(ce0150,cq0102),(ce0402,cq0010),(ce0152,cq0037),(ce0153,cq0082),(ce0154,cq0103),(ce0403,cq0009),(ce0156,cq0016),(ce0157,cq0053),(ce0404,cq0007),(ce0159,cq0007),(ce0405,cq0005),(ce0161,cq0007),(ce0162,cq0014),(ce0163,cq0008),(ce0428,cq0003),(ce0165,cq0028),(ce0166,cq0053),(ce0167,cq0039),(ce0429,cq0002),(ce0169,cq0016),(ce0170,cq0018),(ce0171,cq0054),(ce0430,cq0003),(ce0173,cq0028),(ce0174,cq0017),(ce0431,cq0004),(ce0176,cq0007),(ce0432,cq0005)]

private def clearedChunk0248 : Poly :=
  [(ce0336,cq0012),(ce0337,cq0028),(ce0338,cq0017),(ce0339,cq0007),(ce0555,cq0003),(ce0341,cq0015),(ce0342,cq0041),(ce0343,cq0018),(ce0344,cq0039),(ce0556,cq0002),(ce0346,cq0012),(ce0347,cq0028),(ce0348,cq0017),(ce0349,cq0007),(ce0557,cq0003),(ce0355,cq0018),(ce0356,cq0037),(ce0357,cq0042),(ce0358,cq0013),(ce0558,cq0009),(ce0360,cq0021),(ce0361,cq0104),(ce0362,cq0085),(ce0363,cq0040),(ce0559,cq0010),(ce0365,cq0025),(ce0366,cq0077),(ce0367,cq0087),(ce0368,cq0028),(ce0560,cq0009),(ce0370,cq0015),(ce0371,cq0016),(ce0372,cq0017),(ce0561,cq0004),(ce0379,cq0018),(ce0380,cq0037),(ce0381,cq0042),(ce0382,cq0013),(ce0562,cq0009),(ce0384,cq0029),(ce0385,cq0060),(ce0386,cq0032),(ce0387,cq0100),(ce0563,cq0010),(ce0389,cq0032),(ce0390,cq0064),(ce0391,cq0047),(ce0392,cq0097),(ce0564,cq0009),(ce0394,cq0034),(ce0395,cq0058),(ce0396,cq0049),(ce0565,cq0007),(ce0398,cq0012),(ce0399,cq0039),(ce0566,cq0005),(ce0406,cq0012),(ce0407,cq0028),(ce0408,cq0017),(ce0409,cq0007),(ce0567,cq0003),(ce0411,cq0036),(ce0412,cq0050),(ce0413,cq0042)]

private def clearedChunk0249 : Poly :=
  [(ce0414,cq0105),(ce0568,cq0002),(ce0416,cq0034),(ce0417,cq0044),(ce0418,cq0072),(ce0419,cq0039),(ce0569,cq0003),(ce0421,cq0036),(ce0422,cq0035),(ce0423,cq0015),(ce0570,cq0004),(ce0425,cq0012),(ce0426,cq0039),(ce0571,cq0005)]

private def clearedChunk0250 : Poly :=
  [(ce0520,cq0039),(ce0336,cq0017),(ce0337,cq0024),(ce0338,cq0002),(ce0522,cq0028),(ce0341,cq0018),(ce0342,cq0013),(ce0343,cq0005),(ce0524,cq0039),(ce0346,cq0017),(ce0347,cq0024),(ce0348,cq0002),(ce0116,cq0015),(ce0117,cq0100),(ce0118,cq0020),(ce0119,cq0106),(ce0352,cq0003),(ce0120,cq0036),(ce0121,cq0050),(ce0122,cq0042),(ce0123,cq0105),(ce0353,cq0002),(ce0124,cq0015),(ce0125,cq0100),(ce0126,cq0020),(ce0127,cq0106),(ce0354,cq0003),(ce0527,cq0016),(ce0355,cq0042),(ce0356,cq0043),(ce0357,cq0010),(ce0529,cq0058),(ce0360,cq0067),(ce0361,cq0035),(ce0362,cq0014),(ce0531,cq0050),(ce0365,cq0068),(ce0366,cq0040),(ce0367,cq0010),(ce0533,cq0028),(ce0370,cq0015),(ce0371,cq0007),(ce0128,cq0034),(ce0129,cq0090),(ce0130,cq0063),(ce0131,cq0107),(ce0375,cq0009),(ce0132,cq0108),(ce0133,cq0109),(ce0134,cq0110),(ce0135,cq0041),(ce0376,cq0010),(ce0136,cq0059),(ce0137,cq0111),(ce0138,cq0047),(ce0139,cq0112),(ce0377,cq0009),(ce0140,cq0036),(ce0141,cq0035),(ce0142,cq0015),(ce0378,cq0004),(ce0536,cq0016),(ce0379,cq0042),(ce0380,cq0043)]

private def clearedChunk0251 : Poly :=
  [(ce0381,cq0010),(ce0538,cq0055),(ce0384,cq0075),(ce0385,cq0076),(ce0386,cq0014),(ce0540,cq0077),(ce0389,cq0075),(ce0390,cq0078),(ce0391,cq0010),(ce0542,cq0037),(ce0394,cq0023),(ce0395,cq0039),(ce0544,cq0039),(ce0398,cq0006),(ce0143,cq0034),(ce0144,cq0090),(ce0145,cq0063),(ce0146,cq0107),(ce0401,cq0009),(ce0147,cq0113),(ce0148,cq0114),(ce0149,cq0115),(ce0150,cq0078),(ce0402,cq0010),(ce0151,cq0089),(ce0152,cq0116),(ce0153,cq0117),(ce0154,cq0118),(ce0403,cq0009),(ce0155,cq0032),(ce0156,cq0030),(ce0157,cq0042),(ce0404,cq0007),(ce0158,cq0015),(ce0159,cq0013),(ce0405,cq0005),(ce0546,cq0039),(ce0406,cq0017),(ce0407,cq0024),(ce0408,cq0002),(ce0548,cq0041),(ce0411,cq0023),(ce0412,cq0028),(ce0413,cq0005),(ce0550,cq0037),(ce0416,cq0034),(ce0417,cq0081),(ce0418,cq0002),(ce0552,cq0041),(ce0421,cq0018),(ce0422,cq0007),(ce0554,cq0039),(ce0425,cq0006),(ce0160,cq0015),(ce0161,cq0100),(ce0162,cq0020),(ce0163,cq0106),(ce0428,cq0003),(ce0164,cq0021),(ce0165,cq0077),(ce0166,cq0082),(ce0167,cq0013),(ce0429,cq0002),(ce0168,cq0032)]

private def clearedChunk0252 : Poly :=
  [(ce0169,cq0104),(ce0170,cq0082),(ce0171,cq0099),(ce0430,cq0003),(ce0172,cq0021),(ce0173,cq0058),(ce0174,cq0053),(ce0431,cq0004),(ce0175,cq0015),(ce0176,cq0013),(ce0432,cq0005)]

private def clearedChunk0253 : Poly :=
  [(ce0116,cq0039),(ce0117,cq0017),(ce0118,cq0024),(ce0119,cq0002),(ce0120,cq0028),(ce0121,cq0018),(ce0122,cq0013),(ce0123,cq0005),(ce0124,cq0039),(ce0125,cq0017),(ce0126,cq0024),(ce0127,cq0002),(ce0128,cq0016),(ce0572,cq0012),(ce0129,cq0042),(ce0573,cq0013),(ce0130,cq0043),(ce0574,cq0014),(ce0131,cq0010),(ce0575,cq0001),(ce0132,cq0058),(ce0576,cq0015),(ce0133,cq0067),(ce0577,cq0016),(ce0134,cq0035),(ce0578,cq0017),(ce0135,cq0014),(ce0579,cq0004),(ce0136,cq0050),(ce0580,cq0012),(ce0137,cq0068),(ce0581,cq0013),(ce0138,cq0040),(ce0582,cq0014),(ce0139,cq0010),(ce0583,cq0001),(ce0140,cq0028),(ce0141,cq0015),(ce0142,cq0007),(ce0143,cq0016),(ce0584,cq0015),(ce0144,cq0042),(ce0585,cq0016),(ce0145,cq0043),(ce0586,cq0017),(ce0146,cq0010),(ce0587,cq0004),(ce0147,cq0055),(ce0588,cq0034),(ce0148,cq0075),(ce0589,cq0058),(ce0149,cq0076),(ce0590,cq0049),(ce0150,cq0014),(ce0591,cq0007),(ce0151,cq0077),(ce0592,cq0034),(ce0152,cq0075),(ce0593,cq0050),(ce0153,cq0078),(ce0594,cq0053),(ce0154,cq0010),(ce0595,cq0004),(ce0155,cq0037)]

private def clearedChunk0254 : Poly :=
  [(ce0596,cq0015),(ce0156,cq0023),(ce0597,cq0028),(ce0157,cq0039),(ce0598,cq0006),(ce0158,cq0039),(ce0159,cq0006),(ce0160,cq0039),(ce0599,cq0012),(ce0161,cq0017),(ce0600,cq0013),(ce0162,cq0024),(ce0601,cq0014),(ce0163,cq0002),(ce0602,cq0001),(ce0164,cq0041),(ce0603,cq0036),(ce0165,cq0023),(ce0604,cq0035),(ce0166,cq0028),(ce0605,cq0015),(ce0167,cq0005),(ce0606,cq0004),(ce0168,cq0037),(ce0607,cq0034),(ce0169,cq0034),(ce0608,cq0037),(ce0170,cq0081),(ce0609,cq0038),(ce0171,cq0002),(ce0610,cq0001),(ce0172,cq0041),(ce0611,cq0036),(ce0173,cq0018),(ce0612,cq0016),(ce0174,cq0007),(ce0613,cq0006),(ce0175,cq0039),(ce0614,cq0012),(ce0176,cq0006),(ce0615,cq0007)]

private def clearedChunk0255 : Poly :=
  [(ce0116,cq0012),(ce0117,cq0013),(ce0118,cq0014),(ce0119,cq0001),(ce0120,cq0015),(ce0121,cq0016),(ce0122,cq0017),(ce0123,cq0004),(ce0124,cq0012),(ce0125,cq0013),(ce0126,cq0014),(ce0127,cq0001),(ce0440,cq0039),(ce0441,cq0017),(ce0442,cq0024),(ce0443,cq0002),(ce0444,cq0028),(ce0445,cq0018),(ce0446,cq0013),(ce0447,cq0005),(ce0448,cq0039),(ce0449,cq0017),(ce0450,cq0024),(ce0451,cq0002),(ce0128,cq0018),(ce0129,cq0019),(ce0130,cq0020),(ce0131,cq0008),(ce0132,cq0021),(ce0133,cq0022),(ce0134,cq0023),(ce0135,cq0024),(ce0136,cq0025),(ce0137,cq0026),(ce0138,cq0027),(ce0139,cq0008),(ce0140,cq0015),(ce0141,cq0028),(ce0142,cq0006),(ce0457,cq0016),(ce0458,cq0042),(ce0459,cq0043),(ce0460,cq0010),(ce0461,cq0058),(ce0462,cq0067),(ce0463,cq0035),(ce0464,cq0014),(ce0465,cq0050),(ce0466,cq0068),(ce0467,cq0040),(ce0468,cq0010),(ce0469,cq0028),(ce0470,cq0015),(ce0471,cq0007),(ce0143,cq0018),(ce0144,cq0019),(ce0145,cq0020),(ce0146,cq0008),(ce0147,cq0029),(ce0148,cq0030),(ce0149,cq0031),(ce0150,cq0024),(ce0151,cq0032),(ce0152,cq0030)]

private def clearedChunk0256 : Poly :=
  [(ce0153,cq0033),(ce0154,cq0008),(ce0155,cq0034),(ce0156,cq0035),(ce0157,cq0012),(ce0158,cq0012),(ce0159,cq0007),(ce0477,cq0016),(ce0478,cq0042),(ce0479,cq0043),(ce0480,cq0010),(ce0481,cq0055),(ce0482,cq0075),(ce0483,cq0076),(ce0484,cq0014),(ce0485,cq0077),(ce0486,cq0075),(ce0487,cq0078),(ce0488,cq0010),(ce0489,cq0037),(ce0490,cq0023),(ce0491,cq0039),(ce0492,cq0039),(ce0493,cq0006),(ce0160,cq0012),(ce0161,cq0013),(ce0162,cq0014),(ce0163,cq0001),(ce0164,cq0036),(ce0165,cq0035),(ce0166,cq0015),(ce0167,cq0004),(ce0168,cq0034),(ce0169,cq0037),(ce0170,cq0038),(ce0171,cq0001),(ce0172,cq0036),(ce0173,cq0016),(ce0174,cq0006),(ce0175,cq0012),(ce0176,cq0007),(ce0499,cq0039),(ce0500,cq0017),(ce0501,cq0024),(ce0502,cq0002),(ce0503,cq0041),(ce0504,cq0023),(ce0505,cq0028),(ce0506,cq0005),(ce0507,cq0037),(ce0508,cq0034),(ce0509,cq0081),(ce0510,cq0002),(ce0511,cq0041),(ce0512,cq0018),(ce0513,cq0007),(ce0514,cq0039),(ce0515,cq0006)]

private def clearedChunk0257 : Poly :=
  [(ce0520,cq0039),(ce0336,cq0017),(ce0337,cq0024),(ce0338,cq0002),(ce0522,cq0028),(ce0341,cq0018),(ce0342,cq0013),(ce0343,cq0005),(ce0524,cq0039),(ce0346,cq0017),(ce0347,cq0024),(ce0348,cq0002),(ce0527,cq0016),(ce0355,cq0042),(ce0356,cq0043),(ce0357,cq0010),(ce0529,cq0058),(ce0360,cq0067),(ce0361,cq0035),(ce0362,cq0014),(ce0531,cq0050),(ce0365,cq0068),(ce0366,cq0040),(ce0367,cq0010),(ce0533,cq0028),(ce0370,cq0015),(ce0371,cq0007),(ce0536,cq0016),(ce0379,cq0042),(ce0380,cq0043),(ce0381,cq0010),(ce0538,cq0055),(ce0384,cq0075),(ce0385,cq0076),(ce0386,cq0014),(ce0540,cq0077),(ce0389,cq0075),(ce0390,cq0078),(ce0391,cq0010),(ce0542,cq0037),(ce0394,cq0023),(ce0395,cq0039),(ce0544,cq0039),(ce0398,cq0006),(ce0546,cq0039),(ce0406,cq0017),(ce0407,cq0024),(ce0408,cq0002),(ce0548,cq0041),(ce0411,cq0023),(ce0412,cq0028),(ce0413,cq0005),(ce0550,cq0037),(ce0416,cq0034),(ce0417,cq0081),(ce0418,cq0002),(ce0552,cq0041),(ce0421,cq0018),(ce0422,cq0007),(ce0554,cq0039),(ce0425,cq0006)]

private def clearedChunk0258 : Poly :=
  [(ce0520,cq0012),(ce0336,cq0013),(ce0337,cq0014),(ce0338,cq0001),(ce0522,cq0015),(ce0341,cq0016),(ce0342,cq0017),(ce0343,cq0004),(ce0524,cq0012),(ce0346,cq0013),(ce0347,cq0014),(ce0348,cq0001),(ce0527,cq0018),(ce0355,cq0019),(ce0356,cq0020),(ce0357,cq0008),(ce0529,cq0021),(ce0360,cq0022),(ce0361,cq0023),(ce0362,cq0024),(ce0531,cq0025),(ce0365,cq0026),(ce0366,cq0027),(ce0367,cq0008),(ce0533,cq0015),(ce0370,cq0028),(ce0371,cq0006),(ce0536,cq0018),(ce0379,cq0019),(ce0380,cq0020),(ce0381,cq0008),(ce0538,cq0029),(ce0384,cq0030),(ce0385,cq0031),(ce0386,cq0024),(ce0540,cq0032),(ce0389,cq0030),(ce0390,cq0033),(ce0391,cq0008),(ce0542,cq0034),(ce0394,cq0035),(ce0395,cq0012),(ce0544,cq0012),(ce0398,cq0007),(ce0546,cq0012),(ce0406,cq0013),(ce0407,cq0014),(ce0408,cq0001),(ce0548,cq0036),(ce0411,cq0035),(ce0412,cq0015),(ce0413,cq0004),(ce0550,cq0034),(ce0416,cq0037),(ce0417,cq0038),(ce0418,cq0001),(ce0552,cq0036),(ce0421,cq0016),(ce0422,cq0006),(ce0554,cq0012),(ce0425,cq0007)]

private def clearedChunk0259 : Poly :=
  [(ce0520,cq0039),(ce0336,cq0015),(ce0337,cq0105),(ce0338,cq0005),(ce0522,cq0028),(ce0341,cq0036),(ce0342,cq0097),(ce0343,cq0006),(ce0524,cq0039),(ce0346,cq0015),(ce0347,cq0105),(ce0348,cq0005),(ce0116,cq0012),(ce0117,cq0013),(ce0118,cq0014),(ce0119,cq0001),(ce0120,cq0015),(ce0121,cq0016),(ce0122,cq0017),(ce0123,cq0004),(ce0124,cq0012),(ce0125,cq0013),(ce0126,cq0014),(ce0127,cq0001),(ce0527,cq0016),(ce0355,cq0034),(ce0356,cq0048),(ce0357,cq0014),(ce0529,cq0058),(ce0360,cq0117),(ce0361,cq0026),(ce0362,cq0017),(ce0531,cq0050),(ce0365,cq0032),(ce0366,cq0119),(ce0367,cq0014),(ce0533,cq0028),(ce0370,cq0018),(ce0371,cq0039),(ce0128,cq0018),(ce0129,cq0019),(ce0130,cq0020),(ce0131,cq0008),(ce0132,cq0021),(ce0133,cq0022),(ce0134,cq0023),(ce0135,cq0024),(ce0136,cq0025),(ce0137,cq0026),(ce0138,cq0027),(ce0139,cq0008),(ce0140,cq0015),(ce0141,cq0028),(ce0142,cq0006),(ce0536,cq0016),(ce0379,cq0034),(ce0380,cq0048),(ce0381,cq0014),(ce0538,cq0055),(ce0384,cq0083),(ce0385,cq0046),(ce0386,cq0017),(ce0540,cq0077),(ce0389,cq0056)]

private def clearedChunk0260 : Poly :=
  [(ce0390,cq0120),(ce0391,cq0014),(ce0542,cq0037),(ce0394,cq0021),(ce0395,cq0028),(ce0544,cq0039),(ce0398,cq0012),(ce0143,cq0018),(ce0144,cq0019),(ce0145,cq0020),(ce0146,cq0008),(ce0147,cq0029),(ce0148,cq0030),(ce0149,cq0031),(ce0150,cq0024),(ce0151,cq0032),(ce0152,cq0030),(ce0153,cq0033),(ce0154,cq0008),(ce0155,cq0034),(ce0156,cq0035),(ce0157,cq0012),(ce0158,cq0012),(ce0159,cq0007),(ce0546,cq0039),(ce0406,cq0015),(ce0407,cq0105),(ce0408,cq0005),(ce0548,cq0041),(ce0411,cq0025),(ce0412,cq0100),(ce0413,cq0006),(ce0550,cq0037),(ce0416,cq0051),(ce0417,cq0040),(ce0418,cq0005),(ce0552,cq0041),(ce0421,cq0023),(ce0422,cq0039),(ce0554,cq0039),(ce0425,cq0012),(ce0160,cq0012),(ce0161,cq0013),(ce0162,cq0014),(ce0163,cq0001),(ce0164,cq0036),(ce0165,cq0035),(ce0166,cq0015),(ce0167,cq0004),(ce0168,cq0034),(ce0169,cq0037),(ce0170,cq0038),(ce0171,cq0001),(ce0172,cq0036),(ce0173,cq0016),(ce0174,cq0006),(ce0175,cq0012),(ce0176,cq0007)]

private def clearedChunk0261 : Poly :=
  [(ce0117,cq0012),(ce0118,cq0013),(ce0119,cq0014),(ce0352,cq0001),(ce0121,cq0015),(ce0122,cq0016),(ce0123,cq0017),(ce0353,cq0004),(ce0125,cq0012),(ce0126,cq0013),(ce0127,cq0014),(ce0354,cq0001),(ce0129,cq0018),(ce0130,cq0019),(ce0131,cq0020),(ce0375,cq0008),(ce0133,cq0021),(ce0134,cq0022),(ce0135,cq0023),(ce0376,cq0024),(ce0137,cq0025),(ce0138,cq0026),(ce0139,cq0027),(ce0377,cq0008),(ce0141,cq0015),(ce0142,cq0028),(ce0378,cq0006),(ce0144,cq0018),(ce0145,cq0019),(ce0146,cq0020),(ce0401,cq0008),(ce0148,cq0029),(ce0149,cq0030),(ce0150,cq0031),(ce0402,cq0024),(ce0152,cq0032),(ce0153,cq0030),(ce0154,cq0033),(ce0403,cq0008),(ce0156,cq0034),(ce0157,cq0035),(ce0404,cq0012),(ce0159,cq0012),(ce0405,cq0007),(ce0161,cq0012),(ce0162,cq0013),(ce0163,cq0014),(ce0428,cq0001),(ce0165,cq0036),(ce0166,cq0035),(ce0167,cq0015),(ce0429,cq0004),(ce0169,cq0034),(ce0170,cq0037),(ce0171,cq0038),(ce0430,cq0001),(ce0173,cq0036),(ce0174,cq0016),(ce0431,cq0006),(ce0176,cq0012),(ce0432,cq0007)]

private def clearedChunk0262 : Poly :=
  [(ce0440,cq0028),(ce0441,cq0018),(ce0442,cq0013),(ce0443,cq0005),(ce0444,cq0041),(ce0445,cq0034),(ce0446,cq0016),(ce0447,cq0006),(ce0448,cq0028),(ce0449,cq0018),(ce0450,cq0013),(ce0451,cq0005),(ce0457,cq0037),(ce0458,cq0051),(ce0459,cq0019),(ce0460,cq0014),(ce0461,cq0121),(ce0462,cq0122),(ce0463,cq0055),(ce0464,cq0017),(ce0465,cq0069),(ce0466,cq0123),(ce0467,cq0088),(ce0468,cq0014),(ce0469,cq0041),(ce0470,cq0036),(ce0471,cq0039),(ce0477,cq0037),(ce0478,cq0051),(ce0479,cq0019),(ce0480,cq0014),(ce0481,cq0124),(ce0482,cq0125),(ce0483,cq0022),(ce0484,cq0017),(ce0485,cq0084),(ce0486,cq0125),(ce0487,cq0026),(ce0488,cq0014),(ce0489,cq0077),(ce0490,cq0029),(ce0491,cq0028),(ce0492,cq0028),(ce0493,cq0012),(ce0499,cq0028),(ce0500,cq0018),(ce0501,cq0013),(ce0502,cq0005),(ce0503,cq0058),(ce0504,cq0029),(ce0505,cq0041),(ce0506,cq0006),(ce0507,cq0077),(ce0508,cq0032),(ce0509,cq0100),(ce0510,cq0005),(ce0511,cq0058),(ce0512,cq0034),(ce0513,cq0039),(ce0514,cq0028),(ce0515,cq0012)]

private def clearedChunk0263 : Poly :=
  [(ce0440,cq0015),(ce0441,cq0016),(ce0442,cq0017),(ce0443,cq0004),(ce0444,cq0036),(ce0445,cq0037),(ce0446,cq0018),(ce0447,cq0007),(ce0448,cq0015),(ce0449,cq0016),(ce0450,cq0017),(ce0451,cq0004),(ce0457,cq0034),(ce0458,cq0044),(ce0459,cq0042),(ce0460,cq0024),(ce0461,cq0108),(ce0462,cq0126),(ce0463,cq0029),(ce0464,cq0013),(ce0465,cq0059),(ce0466,cq0127),(ce0467,cq0082),(ce0468,cq0024),(ce0469,cq0036),(ce0470,cq0041),(ce0471,cq0012),(ce0477,cq0034),(ce0478,cq0044),(ce0479,cq0042),(ce0480,cq0024),(ce0481,cq0113),(ce0482,cq0109),(ce0483,cq0067),(ce0484,cq0013),(ce0485,cq0089),(ce0486,cq0109),(ce0487,cq0068),(ce0488,cq0024),(ce0489,cq0032),(ce0490,cq0055),(ce0491,cq0015),(ce0492,cq0015),(ce0493,cq0039),(ce0499,cq0015),(ce0500,cq0016),(ce0501,cq0017),(ce0502,cq0004),(ce0503,cq0021),(ce0504,cq0055),(ce0505,cq0036),(ce0506,cq0007),(ce0507,cq0032),(ce0508,cq0077),(ce0509,cq0049),(ce0510,cq0004),(ce0511,cq0021),(ce0512,cq0037),(ce0513,cq0012),(ce0514,cq0015),(ce0515,cq0039)]

private def clearedChunk0264 : Poly :=
  [(ce0520,cq0012),(ce0336,cq0028),(ce0337,cq0079),(ce0338,cq0004),(ce0522,cq0015),(ce0341,cq0041),(ce0342,cq0053),(ce0343,cq0007),(ce0524,cq0012),(ce0346,cq0028),(ce0347,cq0079),(ce0348,cq0004),(ce0116,cq0028),(ce0117,cq0018),(ce0118,cq0013),(ce0119,cq0005),(ce0120,cq0041),(ce0121,cq0034),(ce0122,cq0016),(ce0123,cq0006),(ce0124,cq0028),(ce0125,cq0018),(ce0126,cq0013),(ce0127,cq0005),(ce0527,cq0018),(ce0355,cq0037),(ce0356,cq0128),(ce0357,cq0024),(ce0529,cq0021),(ce0360,cq0104),(ce0361,cq0068),(ce0362,cq0013),(ce0531,cq0025),(ce0365,cq0077),(ce0366,cq0129),(ce0367,cq0024),(ce0533,cq0015),(ce0370,cq0016),(ce0371,cq0012),(ce0128,cq0037),(ce0129,cq0051),(ce0130,cq0019),(ce0131,cq0014),(ce0132,cq0121),(ce0133,cq0122),(ce0134,cq0055),(ce0135,cq0017),(ce0136,cq0069),(ce0137,cq0123),(ce0138,cq0088),(ce0139,cq0014),(ce0140,cq0041),(ce0141,cq0036),(ce0142,cq0039),(ce0536,cq0018),(ce0379,cq0037),(ce0380,cq0128),(ce0381,cq0024),(ce0538,cq0029),(ce0384,cq0060),(ce0385,cq0052),(ce0386,cq0013),(ce0540,cq0032),(ce0389,cq0064)]

private def clearedChunk0265 : Poly :=
  [(ce0390,cq0130),(ce0391,cq0024),(ce0542,cq0034),(ce0394,cq0058),(ce0395,cq0015),(ce0544,cq0012),(ce0398,cq0039),(ce0143,cq0037),(ce0144,cq0051),(ce0145,cq0019),(ce0146,cq0014),(ce0147,cq0124),(ce0148,cq0125),(ce0149,cq0022),(ce0150,cq0017),(ce0151,cq0084),(ce0152,cq0125),(ce0153,cq0026),(ce0154,cq0014),(ce0155,cq0077),(ce0156,cq0029),(ce0157,cq0028),(ce0158,cq0028),(ce0159,cq0012),(ce0546,cq0012),(ce0406,cq0028),(ce0407,cq0079),(ce0408,cq0004),(ce0548,cq0036),(ce0411,cq0050),(ce0412,cq0049),(ce0413,cq0007),(ce0550,cq0034),(ce0416,cq0044),(ce0417,cq0027),(ce0418,cq0004),(ce0552,cq0036),(ce0421,cq0035),(ce0422,cq0012),(ce0554,cq0012),(ce0425,cq0039),(ce0160,cq0028),(ce0161,cq0018),(ce0162,cq0013),(ce0163,cq0005),(ce0164,cq0058),(ce0165,cq0029),(ce0166,cq0041),(ce0167,cq0006),(ce0168,cq0077),(ce0169,cq0032),(ce0170,cq0100),(ce0171,cq0005),(ce0172,cq0058),(ce0173,cq0034),(ce0174,cq0039),(ce0175,cq0028),(ce0176,cq0012)]

private def clearedChunk0266 : Poly :=
  [(ce0094,cq0005),(ce0616,cq0006),(ce0617,cq0005),(ce0618,cq0004),(ce0619,cq0007),(ce0620,cq0004),(ce0096,cq0005),(ce0621,cq0006),(ce0622,cq0005),(ce0623,cq0007),(ce0624,cq0039),(ce0625,cq0007),(ce0626,cq0004),(ce0627,cq0007),(ce0628,cq0004)]

private def clearedChunk0267 : Poly :=
  [(ce0094,cq0002),(ce0616,cq0005),(ce0617,cq0002),(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0096,cq0002),(ce0621,cq0005),(ce0622,cq0002),(ce0623,cq0004),(ce0624,cq0007),(ce0625,cq0004),(ce0626,cq0001),(ce0627,cq0004),(ce0628,cq0001)]

private def clearedChunk0268 : Poly :=
  [(ce0094,cq0002),(ce0616,cq0005),(ce0617,cq0002),(ce0096,cq0002),(ce0621,cq0005),(ce0622,cq0002)]

private def clearedChunk0269 : Poly :=
  [(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0623,cq0004),(ce0624,cq0007),(ce0625,cq0004),(ce0626,cq0001),(ce0627,cq0004),(ce0628,cq0001)]

private def clearedChunk0270 : Poly :=
  [(ce0629,cq0000),(ce0630,cq0001),(ce0631,cq0000),(ce0632,cq0001),(ce0100,cq0004),(ce0633,cq0001),(ce0634,cq0000),(ce0107,cq0001),(ce0635,cq0000)]

private def clearedChunk0271 : Poly :=
  [(ce0618,cq0003),(ce0619,cq0002),(ce0620,cq0003),(ce0623,cq0002),(ce0624,cq0005),(ce0625,cq0002),(ce0626,cq0003),(ce0627,cq0002),(ce0628,cq0003)]

private def clearedChunk0272 : Poly :=
  [(ce0618,cq0002),(ce0619,cq0005),(ce0620,cq0002),(ce0623,cq0005),(ce0624,cq0006),(ce0625,cq0005),(ce0626,cq0002),(ce0627,cq0005),(ce0628,cq0002)]

private def clearedChunk0273 : Poly :=
  [(ce0094,cq0002),(ce0616,cq0005),(ce0617,cq0002),(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0096,cq0002),(ce0621,cq0005),(ce0622,cq0002),(ce0623,cq0001),(ce0624,cq0004),(ce0625,cq0001)]

private def clearedChunk0274 : Poly :=
  [(ce0636,cq0003),(ce0637,cq0001),(ce0638,cq0002),(ce0639,cq0004),(ce0640,cq0003),(ce0641,cq0001),(ce0642,cq0000),(ce0643,cq0001),(ce0644,cq0000),(ce0629,cq0002),(ce0618,cq0004),(ce0630,cq0005),(ce0619,cq0007),(ce0631,cq0002),(ce0620,cq0004),(ce0645,cq0001),(ce0646,cq0004),(ce0647,cq0001),(ce0632,cq0003),(ce0623,cq0001),(ce0100,cq0002),(ce0624,cq0004),(ce0633,cq0003),(ce0625,cq0001),(ce0648,cq0000),(ce0649,cq0001),(ce0650,cq0000)]

private def clearedChunk0275 : Poly :=
  [(ce0637,cq0000),(ce0639,cq0001),(ce0641,cq0000),(ce0651,cq0003),(ce0652,cq0002),(ce0653,cq0003),(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0654,cq0002),(ce0655,cq0005),(ce0656,cq0002),(ce0623,cq0000),(ce0624,cq0001),(ce0625,cq0000),(ce0657,cq0003),(ce0658,cq0002),(ce0659,cq0003)]

private def clearedChunk0276 : Poly :=
  [(ce0637,cq0001),(ce0639,cq0004),(ce0641,cq0001),(ce0094,cq0002),(ce0616,cq0005),(ce0617,cq0002),(ce0618,cq0004),(ce0619,cq0007),(ce0620,cq0004),(ce0096,cq0002),(ce0621,cq0005),(ce0622,cq0002),(ce0623,cq0001),(ce0624,cq0004),(ce0625,cq0001)]

private def clearedChunk0277 : Poly :=
  [(ce0636,cq0003),(ce0637,cq0001),(ce0638,cq0002),(ce0639,cq0004),(ce0640,cq0003),(ce0641,cq0001),(ce0629,cq0002),(ce0618,cq0004),(ce0630,cq0005),(ce0619,cq0007),(ce0631,cq0002),(ce0620,cq0004),(ce0632,cq0003),(ce0623,cq0001),(ce0100,cq0002),(ce0624,cq0004),(ce0633,cq0003),(ce0625,cq0001)]

private def clearedChunk0278 : Poly :=
  [(ce0637,cq0000),(ce0639,cq0001),(ce0641,cq0000),(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0623,cq0000),(ce0624,cq0001),(ce0625,cq0000)]

private def clearedChunk0279 : Poly :=
  [(ce0660,cq0004),(ce0661,cq0007),(ce0662,cq0004),(ce0663,cq0004),(ce0664,cq0007),(ce0665,cq0004)]

private def clearedChunk0280 : Poly :=
  [(ce0666,cq0005),(ce0667,cq0006),(ce0668,cq0005),(ce0660,cq0004),(ce0661,cq0007),(ce0662,cq0004),(ce0669,cq0005),(ce0670,cq0006),(ce0671,cq0005),(ce0663,cq0004),(ce0664,cq0007),(ce0665,cq0004)]

private def clearedChunk0281 : Poly :=
  [(ce0672,cq0004),(ce0673,cq0007),(ce0674,cq0004),(ce0675,cq0004),(ce0676,cq0007),(ce0677,cq0004)]

private def clearedChunk0282 : Poly :=
  [(ce0618,cq0001),(ce0619,cq0004),(ce0620,cq0001),(ce0623,cq0001),(ce0624,cq0004),(ce0625,cq0001)]

private def clearedChunk0283 : Poly :=
  [(ce0666,cq0004),(ce0667,cq0007),(ce0668,cq0004),(ce0660,cq0006),(ce0661,cq0012),(ce0662,cq0006),(ce0669,cq0004),(ce0670,cq0007),(ce0671,cq0004),(ce0663,cq0005),(ce0664,cq0006),(ce0665,cq0005)]

private def clearedChunk0284 : Poly :=
  [(ce0672,cq0005),(ce0673,cq0006),(ce0674,cq0005),(ce0675,cq0005),(ce0676,cq0006),(ce0677,cq0005)]

private def clearedChunk0285 : Poly :=
  [(ce0660,cq0001),(ce0661,cq0004),(ce0662,cq0001),(ce0663,cq0001),(ce0664,cq0004),(ce0665,cq0001)]

private def clearedChunk0286 : Poly :=
  [(ce0637,cq0001),(ce0639,cq0004),(ce0641,cq0001),(ce0618,cq0004),(ce0619,cq0007),(ce0620,cq0004),(ce0623,cq0001),(ce0624,cq0004),(ce0625,cq0001)]

private def clearedChunk0287 : Poly :=
  [(ce0273,cq0005),(ce0274,cq0004),(ce0678,cq0003),(ce0679,cq0007),(ce0680,cq0006),(ce0277,cq0006),(ce0681,cq0001),(ce0278,cq0007),(ce0682,cq0002),(ce0683,cq0039),(ce0684,cq0012),(ce0281,cq0005),(ce0685,cq0004),(ce0686,cq0004),(ce0687,cq0003),(ce0688,cq0007),(ce0689,cq0006),(ce0690,cq0001),(ce0131,cq0005),(ce0375,cq0004),(ce0691,cq0003),(ce0287,cq0007),(ce0288,cq0079),(ce0135,cq0006),(ce0289,cq0054),(ce0376,cq0007),(ce0692,cq0009),(ce0693,cq0002),(ce0694,cq0013),(ce0291,cq0039),(ce0695,cq0017),(ce0292,cq0018),(ce0696,cq0008),(ce0139,cq0005),(ce0293,cq0028),(ce0377,cq0004),(ce0697,cq0010),(ce0698,cq0003),(ce0699,cq0041),(ce0295,cq0007),(ce0700,cq0049),(ce0296,cq0020),(ce0701,cq0024),(ce0702,cq0131),(ce0703,cq0009),(ce0704,cq0100),(ce0705,cq0053),(ce0706,cq0006),(ce0707,cq0008),(ce0708,cq0004),(ce0709,cq0039),(ce0710,cq0006),(ce0146,cq0014),(ce0401,cq0024),(ce0711,cq0009),(ce0304,cq0013),(ce0305,cq0020),(ce0150,cq0015),(ce0306,cq0099),(ce0402,cq0081),(ce0712,cq0009),(ce0713,cq0010),(ce0714,cq0013),(ce0308,cq0041)]

private def clearedChunk0288 : Poly :=
  [(ce0715,cq0017),(ce0309,cq0034),(ce0716,cq0008),(ce0154,cq0038),(ce0310,cq0102),(ce0403,cq0105),(ce0717,cq0010),(ce0718,cq0009),(ce0719,cq0035),(ce0312,cq0100),(ce0720,cq0036),(ce0313,cq0031),(ce0721,cq0024),(ce0404,cq0006),(ce0722,cq0103),(ce0723,cq0004),(ce0724,cq0009),(ce0725,cq0037),(ce0315,cq0039),(ce0726,cq0049),(ce0727,cq0015),(ce0728,cq0008),(ce0729,cq0007),(ce0730,cq0016),(ce0731,cq0012),(ce0732,cq0005),(ce0733,cq0007),(ce0163,cq0014),(ce0428,cq0024),(ce0734,cq0009),(ce0321,cq0013),(ce0322,cq0038),(ce0167,cq0053),(ce0323,cq0106),(ce0429,cq0028),(ce0735,cq0003),(ce0736,cq0010),(ce0737,cq0007),(ce0325,cq0035),(ce0738,cq0006),(ce0326,cq0023),(ce0739,cq0001),(ce0171,cq0018),(ce0327,cq0013),(ce0430,cq0081),(ce0740,cq0002),(ce0741,cq0009),(ce0742,cq0028),(ce0329,cq0037),(ce0743,cq0017),(ce0330,cq0023),(ce0744,cq0004),(ce0431,cq0017),(ce0745,cq0099),(ce0746,cq0007),(ce0747,cq0003),(ce0748,cq0016),(ce0332,cq0016),(ce0749,cq0017),(ce0750,cq0015),(ce0751,cq0001),(ce0752,cq0005),(ce0753,cq0004),(ce0754,cq0028)]

private def clearedChunk0289 : Poly :=
  [(ce0755,cq0007),(ce0756,cq0006),(ce0757,cq0005),(ce0758,cq0007),(ce0759,cq0005),(ce0760,cq0004),(ce0761,cq0003),(ce0762,cq0007),(ce0763,cq0006),(ce0764,cq0012),(ce0765,cq0001),(ce0766,cq0024),(ce0767,cq0002),(ce0768,cq0028),(ce0769,cq0017),(ce0770,cq0017),(ce0771,cq0004),(ce0772,cq0024),(ce0773,cq0003),(ce0774,cq0016),(ce0775,cq0017),(ce0776,cq0012),(ce0777,cq0001),(ce0778,cq0004),(ce0779,cq0028),(ce0780,cq0006),(ce0781,cq0005),(ce0782,cq0007)]

private def clearedChunk0290 : Poly :=
  [(ce0194,cq0007),(ce0195,cq0006),(ce0196,cq0001),(ce0783,cq0012),(ce0784,cq0039),(ce0198,cq0039),(ce0785,cq0005),(ce0199,cq0012),(ce0200,cq0004),(ce0786,cq0015),(ce0787,cq0028),(ce0202,cq0007),(ce0788,cq0006),(ce0203,cq0006),(ce0351,cq0001),(ce0789,cq0012),(ce0790,cq0039),(ce0791,cq0005),(ce0272,cq0006),(ce0273,cq0007),(ce0274,cq0002),(ce0792,cq0039),(ce0679,cq0012),(ce0276,cq0012),(ce0680,cq0004),(ce0277,cq0039),(ce0278,cq0005),(ce0793,cq0028),(ce0683,cq0015),(ce0280,cq0006),(ce0684,cq0007),(ce0281,cq0007),(ce0686,cq0002),(ce0794,cq0039),(ce0688,cq0012),(ce0689,cq0004),(ce0356,cq0007),(ce0357,cq0006),(ce0358,cq0001),(ce0208,cq0012),(ce0209,cq0028),(ce0361,cq0039),(ce0210,cq0079),(ce0362,cq0012),(ce0211,cq0004),(ce0363,cq0004),(ce0795,cq0015),(ce0212,cq0015),(ce0796,cq0028),(ce0213,cq0035),(ce0797,cq0006),(ce0366,cq0007),(ce0214,cq0018),(ce0367,cq0006),(ce0215,cq0007),(ce0368,cq0001),(ce0798,cq0034),(ce0216,cq0012),(ce0799,cq0035),(ce0217,cq0041),(ce0800,cq0012),(ce0218,cq0020),(ce0373,cq0004),(ce0801,cq0034)]

private def clearedChunk0291 : Poly :=
  [(ce0802,cq0041),(ce0220,cq0039),(ce0803,cq0006),(ce0374,cq0006),(ce0804,cq0015),(ce0805,cq0039),(ce0130,cq0006),(ce0131,cq0007),(ce0375,cq0002),(ce0286,cq0039),(ce0287,cq0053),(ce0134,cq0012),(ce0288,cq0081),(ce0135,cq0039),(ce0289,cq0010),(ce0376,cq0005),(ce0806,cq0016),(ce0290,cq0028),(ce0694,cq0018),(ce0291,cq0034),(ce0695,cq0024),(ce0138,cq0006),(ce0292,cq0041),(ce0139,cq0007),(ce0293,cq0014),(ce0377,cq0002),(ce0807,cq0058),(ce0294,cq0039),(ce0699,cq0025),(ce0295,cq0042),(ce0700,cq0013),(ce0296,cq0102),(ce0702,cq0010),(ce0808,cq0050),(ce0704,cq0023),(ce0298,cq0012),(ce0705,cq0024),(ce0706,cq0007),(ce0809,cq0028),(ce0709,cq0012),(ce0380,cq0039),(ce0381,cq0012),(ce0382,cq0004),(ce0225,cq0015),(ce0226,cq0097),(ce0385,cq0016),(ce0227,cq0012),(ce0386,cq0053),(ce0228,cq0001),(ce0387,cq0007),(ce0810,cq0012),(ce0229,cq0034),(ce0811,cq0039),(ce0230,cq0050),(ce0812,cq0005),(ce0390,cq0016),(ce0231,cq0053),(ce0391,cq0015),(ce0232,cq0004),(ce0392,cq0004),(ce0813,cq0036),(ce0233,cq0034),(ce0814,cq0016),(ce0234,cq0050)]

private def clearedChunk0292 : Poly :=
  [(ce0815,cq0006),(ce0395,cq0039),(ce0235,cq0015),(ce0396,cq0006),(ce0397,cq0001),(ce0816,cq0034),(ce0236,cq0015),(ce0817,cq0016),(ce0237,cq0016),(ce0818,cq0005),(ce0400,cq0006),(ce0819,cq0036),(ce0820,cq0039),(ce0821,cq0007),(ce0822,cq0012),(ce0145,cq0017),(ce0146,cq0013),(ce0401,cq0010),(ce0303,cq0016),(ce0304,cq0042),(ce0149,cq0036),(ce0305,cq0043),(ce0150,cq0100),(ce0306,cq0010),(ce0402,cq0014),(ce0823,cq0016),(ce0307,cq0058),(ce0714,cq0018),(ce0308,cq0032),(ce0715,cq0024),(ce0153,cq0049),(ce0309,cq0076),(ce0154,cq0097),(ce0310,cq0014),(ce0403,cq0010),(ce0824,cq0055),(ce0311,cq0050),(ce0719,cq0021),(ce0312,cq0067),(ce0720,cq0013),(ce0157,cq0012),(ce0313,cq0078),(ce0404,cq0007),(ce0722,cq0010),(ce0825,cq0077),(ce0314,cq0028),(ce0725,cq0025),(ce0315,cq0036),(ce0726,cq0024),(ce0727,cq0039),(ce0826,cq0037),(ce0730,cq0015),(ce0827,cq0006),(ce0828,cq0039),(ce0407,cq0007),(ce0408,cq0006),(ce0409,cq0001),(ce0242,cq0012),(ce0243,cq0039),(ce0412,cq0028),(ce0244,cq0005),(ce0413,cq0017),(ce0414,cq0004),(ce0246,cq0036)]

private def clearedChunk0293 : Poly :=
  [(ce0247,cq0016),(ce0417,cq0016),(ce0248,cq0006),(ce0418,cq0017),(ce0419,cq0001),(ce0250,cq0034),(ce0251,cq0016),(ce0422,cq0028),(ce0252,cq0005),(ce0423,cq0006),(ce0253,cq0036),(ce0254,cq0039),(ce0426,cq0007),(ce0829,cq0012),(ce0162,cq0017),(ce0163,cq0013),(ce0428,cq0010),(ce0320,cq0016),(ce0321,cq0049),(ce0166,cq0023),(ce0322,cq0105),(ce0167,cq0041),(ce0323,cq0002),(ce0429,cq0014),(ce0830,cq0039),(ce0324,cq0055),(ce0737,cq0012),(ce0325,cq0029),(ce0738,cq0004),(ce0170,cq0034),(ce0326,cq0016),(ce0171,cq0100),(ce0327,cq0005),(ce0430,cq0010),(ce0831,cq0041),(ce0328,cq0077),(ce0742,cq0018),(ce0329,cq0029),(ce0743,cq0007),(ce0174,cq0018),(ce0330,cq0043),(ce0431,cq0039),(ce0745,cq0002),(ce0832,cq0037),(ce0331,cq0037),(ce0748,cq0018),(ce0332,cq0036),(ce0749,cq0004),(ce0432,cq0006),(ce0750,cq0007),(ce0833,cq0041),(ce0834,cq0039),(ce0754,cq0012),(ce0755,cq0006),(ce0835,cq0039),(ce0836,cq0006),(ce0759,cq0007),(ce0760,cq0002),(ce0837,cq0039),(ce0762,cq0012),(ce0838,cq0015),(ce0763,cq0004),(ce0764,cq0013),(ce0766,cq0005)]

private def clearedChunk0294 : Poly :=
  [(ce0839,cq0041),(ce0768,cq0018),(ce0840,cq0018),(ce0769,cq0007),(ce0770,cq0013),(ce0772,cq0002),(ce0841,cq0037),(ce0774,cq0018),(ce0842,cq0015),(ce0775,cq0004),(ce0776,cq0007),(ce0843,cq0041),(ce0779,cq0012),(ce0844,cq0006),(ce0845,cq0039)]

private def clearedChunk0295 : Poly :=
  [(ce0338,cq0007),(ce0339,cq0014),(ce0555,cq0008),(ce0846,cq0003),(ce0194,cq0012),(ce0195,cq0013),(ce0343,cq0039),(ce0196,cq0014),(ce0344,cq0017),(ce0345,cq0001),(ce0556,cq0024),(ce0847,cq0002),(ce0198,cq0015),(ce0199,cq0016),(ce0348,cq0007),(ce0200,cq0017),(ce0349,cq0014),(ce0350,cq0004),(ce0557,cq0008),(ce0848,cq0003),(ce0202,cq0012),(ce0203,cq0013),(ce0351,cq0014),(ce0849,cq0001),(ce0119,cq0006),(ce0352,cq0024),(ce0850,cq0010),(ce0851,cq0000),(ce0272,cq0039),(ce0273,cq0017),(ce0123,cq0012),(ce0274,cq0024),(ce0353,cq0013),(ce0678,cq0002),(ce0852,cq0014),(ce0853,cq0001),(ce0276,cq0028),(ce0277,cq0018),(ce0127,cq0006),(ce0278,cq0013),(ce0354,cq0024),(ce0682,cq0005),(ce0854,cq0010),(ce0855,cq0000),(ce0280,cq0039),(ce0281,cq0017),(ce0686,cq0024),(ce0687,cq0002),(ce0856,cq0007),(ce0857,cq0014),(ce0858,cq0008),(ce0859,cq0003),(ce0356,cq0012),(ce0357,cq0016),(ce0860,cq0039),(ce0358,cq0018),(ce0861,cq0017),(ce0558,cq0105),(ce0862,cq0024),(ce0863,cq0009),(ce0864,cq0002),(ce0209,cq0018),(ce0361,cq0015),(ce0210,cq0019)]

private def clearedChunk0296 : Poly :=
  [(ce0362,cq0050),(ce0211,cq0020),(ce0865,cq0007),(ce0363,cq0025),(ce0364,cq0008),(ce0866,cq0014),(ce0559,cq0102),(ce0867,cq0008),(ce0868,cq0010),(ce0869,cq0003),(ce0213,cq0021),(ce0366,cq0012),(ce0214,cq0022),(ce0367,cq0035),(ce0215,cq0023),(ce0368,cq0023),(ce0369,cq0024),(ce0560,cq0081),(ce0870,cq0009),(ce0217,cq0025),(ce0218,cq0026),(ce0372,cq0039),(ce0373,cq0027),(ce0561,cq0012),(ce0871,cq0008),(ce0872,cq0004),(ce0220,cq0015),(ce0374,cq0028),(ce0873,cq0006),(ce0874,cq0006),(ce0875,cq0024),(ce0876,cq0010),(ce0877,cq0000),(ce0130,cq0039),(ce0131,cq0049),(ce0575,cq0012),(ce0375,cq0048),(ce0878,cq0013),(ce0691,cq0094),(ce0879,cq0014),(ce0880,cq0004),(ce0881,cq0001),(ce0287,cq0041),(ce0134,cq0028),(ce0288,cq0034),(ce0135,cq0021),(ce0289,cq0016),(ce0579,cq0006),(ce0376,cq0026),(ce0692,cq0006),(ce0882,cq0024),(ce0693,cq0049),(ce0883,cq0010),(ce0884,cq0007),(ce0885,cq0000),(ce0291,cq0055),(ce0138,cq0039),(ce0292,cq0059),(ce0139,cq0031),(ce0293,cq0088),(ce0377,cq0119),(ce0697,cq0012),(ce0698,cq0096),(ce0886,cq0004)]

private def clearedChunk0297 : Poly :=
  [(ce0295,cq0058),(ce0296,cq0029),(ce0378,cq0012),(ce0702,cq0041),(ce0887,cq0039),(ce0703,cq0006),(ce0888,cq0005),(ce0298,cq0028),(ce0706,cq0015),(ce0708,cq0007),(ce0889,cq0013),(ce0890,cq0020),(ce0891,cq0099),(ce0892,cq0009),(ce0380,cq0018),(ce0381,cq0037),(ce0893,cq0041),(ce0382,cq0042),(ce0894,cq0031),(ce0562,cq0013),(ce0895,cq0097),(ce0896,cq0009),(ce0897,cq0010),(ce0226,cq0018),(ce0385,cq0021),(ce0227,cq0019),(ce0386,cq0121),(ce0228,cq0020),(ce0898,cq0100),(ce0387,cq0132),(ce0388,cq0008),(ce0899,cq0033),(ce0563,cq0100),(ce0900,cq0101),(ce0901,cq0010),(ce0902,cq0009),(ce0230,cq0029),(ce0390,cq0025),(ce0231,cq0030),(ce0391,cq0133),(ce0232,cq0031),(ce0903,cq0039),(ce0392,cq0134),(ce0393,cq0024),(ce0904,cq0012),(ce0564,cq0097),(ce0905,cq0004),(ce0906,cq0009),(ce0234,cq0032),(ce0395,cq0015),(ce0235,cq0030),(ce0396,cq0035),(ce0397,cq0033),(ce0565,cq0018),(ce0907,cq0008),(ce0908,cq0007),(ce0237,cq0034),(ce0400,cq0035),(ce0566,cq0007),(ce0909,cq0012),(ce0910,cq0005),(ce0821,cq0012),(ce0911,cq0007),(ce0912,cq0015)]

private def clearedChunk0298 : Poly :=
  [(ce0913,cq0016),(ce0914,cq0017),(ce0915,cq0004),(ce0145,cq0041),(ce0146,cq0051),(ce0587,cq0023),(ce0401,cq0092),(ce0916,cq0050),(ce0711,cq0095),(ce0917,cq0027),(ce0918,cq0008),(ce0919,cq0007),(ce0304,cq0037),(ce0149,cq0055),(ce0305,cq0051),(ce0150,cq0135),(ce0306,cq0019),(ce0591,cq0036),(ce0402,cq0136),(ce0712,cq0014),(ce0920,cq0035),(ce0713,cq0137),(ce0921,cq0015),(ce0922,cq0024),(ce0923,cq0004),(ce0308,cq0060),(ce0153,cq0058),(ce0309,cq0089),(ce0154,cq0138),(ce0310,cq0090),(ce0595,cq0012),(ce0403,cq0139),(ce0717,cq0017),(ce0924,cq0039),(ce0718,cq0033),(ce0925,cq0005),(ce0926,cq0008),(ce0312,cq0064),(ce0157,cq0028),(ce0313,cq0091),(ce0404,cq0034),(ce0722,cq0092),(ce0723,cq0041),(ce0724,cq0014),(ce0927,cq0014),(ce0315,cq0058),(ce0727,cq0025),(ce0928,cq0006),(ce0729,cq0013),(ce0929,cq0004),(ce0827,cq0039),(ce0732,cq0006),(ce0930,cq0013),(ce0931,cq0020),(ce0932,cq0099),(ce0933,cq0009),(ce0407,cq0018),(ce0408,cq0035),(ce0934,cq0035),(ce0409,cq0018),(ce0935,cq0082),(ce0567,cq0024),(ce0936,cq0102),(ce0937,cq0003)]

private def clearedChunk0299 : Poly :=
  [(ce0938,cq0010),(ce0243,cq0012),(ce0412,cq0029),(ce0244,cq0013),(ce0413,cq0104),(ce0245,cq0014),(ce0939,cq0037),(ce0414,cq0021),(ce0415,cq0001),(ce0940,cq0082),(ce0568,cq0081),(ce0941,cq0103),(ce0942,cq0002),(ce0943,cq0009),(ce0247,cq0036),(ce0417,cq0032),(ce0248,cq0035),(ce0418,cq0121),(ce0249,cq0015),(ce0944,cq0016),(ce0419,cq0140),(ce0420,cq0004),(ce0945,cq0053),(ce0569,cq0105),(ce0946,cq0007),(ce0947,cq0003),(ce0251,cq0034),(ce0422,cq0034),(ce0252,cq0037),(ce0423,cq0050),(ce0424,cq0038),(ce0948,cq0007),(ce0570,cq0053),(ce0949,cq0001),(ce0950,cq0005),(ce0951,cq0004),(ce0254,cq0036),(ce0426,cq0012),(ce0427,cq0016),(ce0571,cq0039),(ce0952,cq0006),(ce0953,cq0005),(ce0954,cq0012),(ce0955,cq0007),(ce0956,cq0018),(ce0957,cq0019),(ce0958,cq0020),(ce0959,cq0008),(ce0162,cq0037),(ce0163,cq0067),(ce0602,cq0051),(ce0428,cq0092),(ce0960,cq0077),(ce0734,cq0020),(ce0961,cq0141),(ce0962,cq0004),(ce0963,cq0024),(ce0321,cq0041),(ce0166,cq0060),(ce0322,cq0034),(ce0167,cq0065),(ce0323,cq0016),(ce0606,cq0052),(ce0429,cq0142)]

private def clearedChunk0300 : Poly :=
  [(ce0735,cq0006),(ce0964,cq0143),(ce0736,cq0141),(ce0965,cq0128),(ce0966,cq0007),(ce0967,cq0008),(ce0325,cq0069),(ce0170,cq0064),(ce0326,cq0083),(ce0171,cq0144),(ce0327,cq0092),(ce0610,cq0036),(ce0430,cq0127),(ce0740,cq0012),(ce0968,cq0100),(ce0741,cq0128),(ce0969,cq0014),(ce0970,cq0004),(ce0329,cq0060),(ce0174,cq0058),(ce0330,cq0056),(ce0431,cq0032),(ce0745,cq0037),(ce0971,cq0006),(ce0746,cq0076),(ce0747,cq0006),(ce0972,cq0004),(ce0973,cq0014),(ce0332,cq0055),(ce0432,cq0039),(ce0750,cq0021),(ce0752,cq0017),(ce0753,cq0013),(ce0974,cq0007),(ce0755,cq0028),(ce0757,cq0012),(ce0975,cq0007),(ce0976,cq0014),(ce0977,cq0008),(ce0978,cq0003),(ce0979,cq0012),(ce0980,cq0013),(ce0981,cq0028),(ce0982,cq0014),(ce0983,cq0053),(ce0984,cq0001),(ce0985,cq0039),(ce0986,cq0002),(ce0987,cq0036),(ce0988,cq0035),(ce0989,cq0016),(ce0990,cq0015),(ce0991,cq0018),(ce0992,cq0004),(ce0993,cq0054),(ce0994,cq0003),(ce0995,cq0034),(ce0996,cq0037),(ce0997,cq0028),(ce0998,cq0038),(ce0999,cq0017),(ce1000,cq0001),(ce1001,cq0004),(ce1002,cq0036)]

private def clearedChunk0301 : Poly :=
  [(ce1003,cq0016),(ce1004,cq0007),(ce1005,cq0006),(ce1006,cq0005),(ce1007,cq0012),(ce1008,cq0007),(ce1009,cq0015),(ce1010,cq0016),(ce1011,cq0017),(ce1012,cq0004),(ce0836,cq0041),(ce0759,cq0082),(ce1013,cq0025),(ce0760,cq0048),(ce1014,cq0044),(ce0761,cq0098),(ce1015,cq0128),(ce1016,cq0000),(ce1017,cq0007),(ce0762,cq0039),(ce0838,cq0069),(ce0763,cq0017),(ce0764,cq0113),(ce0765,cq0024),(ce1018,cq0051),(ce0766,cq0055),(ce1019,cq0002),(ce1020,cq0046),(ce0767,cq0015),(ce1021,cq0018),(ce1022,cq0001),(ce1023,cq0004),(ce0768,cq0041),(ce0840,cq0060),(ce0769,cq0023),(ce0770,cq0122),(ce0771,cq0028),(ce1024,cq0023),(ce0772,cq0044),(ce1025,cq0005),(ce1026,cq0041),(ce0773,cq0145),(ce1027,cq0014),(ce1028,cq0000),(ce0774,cq0037),(ce0842,cq0055),(ce0775,cq0034),(ce0776,cq0029),(ce0777,cq0081),(ce1029,cq0012),(ce0778,cq0016),(ce1030,cq0002),(ce1031,cq0007),(ce1032,cq0005),(ce0779,cq0041),(ce0844,cq0028),(ce0780,cq0018),(ce0781,cq0017),(ce1033,cq0007),(ce1034,cq0004),(ce0782,cq0039),(ce1035,cq0006),(ce1036,cq0006),(ce1037,cq0024)]

private def clearedChunk0302 : Poly :=
  [(ce1038,cq0010),(ce1039,cq0000),(ce1040,cq0039),(ce1041,cq0017),(ce1042,cq0015),(ce1043,cq0024),(ce1044,cq0097),(ce1045,cq0002),(ce1046,cq0012),(ce1047,cq0001),(ce1048,cq0041),(ce1049,cq0023),(ce1050,cq0018),(ce1051,cq0028),(ce1052,cq0016),(ce1053,cq0005),(ce1054,cq0098),(ce1055,cq0000),(ce1056,cq0037),(ce1057,cq0034),(ce1058,cq0015),(ce1059,cq0081),(ce1060,cq0013),(ce1061,cq0002),(ce1062,cq0005),(ce1063,cq0041),(ce1064,cq0018),(ce1065,cq0006),(ce1066,cq0007),(ce1067,cq0004),(ce1068,cq0039),(ce1069,cq0006)]

private def clearedChunk0303 : Poly :=
  [(ce1070,cq0006),(ce1071,cq0007),(ce1072,cq0002),(ce1073,cq0012),(ce1074,cq0039),(ce1075,cq0005),(ce1076,cq0006),(ce1077,cq0007),(ce1078,cq0002),(ce1079,cq0007),(ce1080,cq0006),(ce1081,cq0001),(ce1082,cq0039),(ce1083,cq0012),(ce1084,cq0004),(ce1085,cq0007),(ce1086,cq0006),(ce1087,cq0001),(ce1088,cq0006),(ce1089,cq0007),(ce1090,cq0002),(ce1091,cq0012),(ce0796,cq0012),(ce1092,cq0039),(ce0797,cq0039),(ce1093,cq0005),(ce1094,cq0005),(ce1095,cq0018),(ce0799,cq0006),(ce1096,cq0097),(ce0800,cq0007),(ce1097,cq0006),(ce1098,cq0002),(ce1099,cq0018),(ce1100,cq0028),(ce1101,cq0005),(ce1102,cq0012),(ce1103,cq0007),(ce1104,cq0007),(ce1105,cq0006),(ce1106,cq0001),(ce1107,cq0013),(ce0694,cq0039),(ce1108,cq0017),(ce0695,cq0012),(ce1109,cq0008),(ce0696,cq0004),(ce1110,cq0041),(ce0699,cq0007),(ce1111,cq0049),(ce0700,cq0006),(ce1112,cq0024),(ce0701,cq0001),(ce1113,cq0100),(ce1114,cq0053),(ce1115,cq0008),(ce1116,cq0039),(ce1117,cq0006),(ce1118,cq0012),(ce1119,cq0039),(ce1120,cq0005),(ce1121,cq0006),(ce0811,cq0018),(ce1122,cq0007)]

private def clearedChunk0304 : Poly :=
  [(ce0812,cq0097),(ce1123,cq0002),(ce1124,cq0006),(ce1125,cq0015),(ce0814,cq0018),(ce1126,cq0013),(ce0815,cq0028),(ce1127,cq0005),(ce1128,cq0005),(ce1129,cq0018),(ce0817,cq0012),(ce1130,cq0013),(ce0818,cq0007),(ce1131,cq0002),(ce1132,cq0015),(ce1133,cq0007),(ce1134,cq0006),(ce1135,cq0013),(ce1136,cq0017),(ce1137,cq0008),(ce1138,cq0013),(ce0714,cq0041),(ce1139,cq0017),(ce0715,cq0049),(ce1140,cq0008),(ce0716,cq0024),(ce1141,cq0035),(ce0719,cq0100),(ce1142,cq0036),(ce0720,cq0053),(ce1143,cq0024),(ce0721,cq0008),(ce1144,cq0037),(ce0725,cq0039),(ce1145,cq0049),(ce0726,cq0006),(ce1146,cq0008),(ce1147,cq0016),(ce1148,cq0012),(ce1149,cq0007),(ce1150,cq0006),(ce1151,cq0007),(ce1152,cq0002),(ce1153,cq0015),(ce1154,cq0013),(ce1155,cq0005),(ce1156,cq0018),(ce1157,cq0013),(ce1158,cq0002),(ce1159,cq0015),(ce1160,cq0007),(ce1161,cq0006),(ce1162,cq0013),(ce1163,cq0017),(ce1164,cq0008),(ce1165,cq0007),(ce0737,cq0035),(ce1166,cq0006),(ce0738,cq0036),(ce1167,cq0001),(ce0739,cq0024),(ce1168,cq0028),(ce0742,cq0037),(ce1169,cq0017)]

private def clearedChunk0305 : Poly :=
  [(ce0743,cq0049),(ce1170,cq0004),(ce0744,cq0008),(ce1171,cq0016),(ce0748,cq0016),(ce1172,cq0017),(ce0749,cq0012),(ce1173,cq0001),(ce1174,cq0028),(ce0754,cq0007),(ce1175,cq0006),(ce1176,cq0007),(ce1177,cq0007),(ce1178,cq0006),(ce1179,cq0001),(ce1180,cq0028),(ce1181,cq0017),(ce1182,cq0004),(ce1183,cq0016),(ce1184,cq0017),(ce1185,cq0001),(ce1186,cq0028),(ce1187,cq0006),(ce1188,cq0007)]

private def clearedChunk0306 : Poly :=
  [(ce1091,cq0039),(ce1092,cq0017),(ce1093,cq0024),(ce1189,cq0002),(ce1095,cq0028),(ce1096,cq0018),(ce1097,cq0013),(ce1190,cq0005),(ce1099,cq0039),(ce1100,cq0017),(ce1101,cq0024),(ce1191,cq0002),(ce1107,cq0012),(ce1108,cq0013),(ce1109,cq0014),(ce1192,cq0001),(ce1110,cq0015),(ce1111,cq0016),(ce1112,cq0017),(ce1193,cq0004),(ce1113,cq0012),(ce1114,cq0013),(ce1115,cq0014),(ce1194,cq0001),(ce1118,cq0039),(ce1119,cq0017),(ce1120,cq0024),(ce1195,cq0002),(ce1121,cq0028),(ce0811,cq0028),(ce1122,cq0018),(ce0812,cq0018),(ce1123,cq0013),(ce1124,cq0013),(ce1196,cq0005),(ce1197,cq0005),(ce1125,cq0037),(ce0814,cq0039),(ce1126,cq0021),(ce0815,cq0017),(ce1127,cq0100),(ce1128,cq0024),(ce1198,cq0006),(ce1199,cq0002),(ce1129,cq0037),(ce1130,cq0025),(ce1131,cq0097),(ce1200,cq0005),(ce1132,cq0028),(ce1133,cq0015),(ce1201,cq0007),(ce1135,cq0012),(ce1136,cq0013),(ce1137,cq0014),(ce1202,cq0001),(ce1138,cq0018),(ce0714,cq0015),(ce1139,cq0019),(ce0715,cq0016),(ce1140,cq0020),(ce0716,cq0017),(ce1203,cq0008),(ce1204,cq0004),(ce1141,cq0021)]

private def clearedChunk0307 : Poly :=
  [(ce0719,cq0012),(ce1142,cq0022),(ce0720,cq0013),(ce1143,cq0023),(ce0721,cq0014),(ce1205,cq0024),(ce1206,cq0001),(ce1144,cq0025),(ce1145,cq0026),(ce1146,cq0027),(ce1207,cq0008),(ce1147,cq0015),(ce1148,cq0028),(ce1208,cq0006),(ce1150,cq0028),(ce1151,cq0018),(ce1152,cq0013),(ce1209,cq0005),(ce1210,cq0039),(ce1153,cq0037),(ce1211,cq0017),(ce1154,cq0021),(ce1212,cq0024),(ce1155,cq0100),(ce1213,cq0002),(ce1214,cq0006),(ce1215,cq0041),(ce1156,cq0037),(ce1216,cq0023),(ce1157,cq0025),(ce1217,cq0028),(ce1158,cq0097),(ce1218,cq0005),(ce1219,cq0005),(ce1220,cq0037),(ce1159,cq0028),(ce1221,cq0034),(ce1160,cq0015),(ce1222,cq0081),(ce1223,cq0007),(ce1224,cq0002),(ce1225,cq0041),(ce1226,cq0018),(ce1227,cq0007),(ce1228,cq0039),(ce1229,cq0006),(ce1162,cq0018),(ce1163,cq0019),(ce1164,cq0020),(ce1230,cq0008),(ce1165,cq0018),(ce0737,cq0021),(ce1166,cq0019),(ce0738,cq0022),(ce1167,cq0020),(ce0739,cq0023),(ce1231,cq0008),(ce1232,cq0024),(ce1168,cq0029),(ce0742,cq0025),(ce1169,cq0030),(ce0743,cq0026),(ce1170,cq0031),(ce0744,cq0027)]

private def clearedChunk0308 : Poly :=
  [(ce1233,cq0024),(ce1234,cq0008),(ce1171,cq0032),(ce0748,cq0015),(ce1172,cq0030),(ce0749,cq0028),(ce1173,cq0033),(ce0751,cq0006),(ce1235,cq0008),(ce1174,cq0034),(ce1175,cq0035),(ce1236,cq0012),(ce1176,cq0012),(ce1237,cq0007),(ce1238,cq0039),(ce1239,cq0017),(ce1240,cq0024),(ce1241,cq0002),(ce1242,cq0041),(ce1243,cq0023),(ce1244,cq0028),(ce1245,cq0005),(ce1246,cq0037),(ce1247,cq0034),(ce1248,cq0081),(ce1249,cq0002),(ce1250,cq0041),(ce1251,cq0018),(ce1252,cq0007),(ce1253,cq0039),(ce1254,cq0006),(ce1177,cq0018),(ce1178,cq0019),(ce1179,cq0020),(ce1255,cq0008),(ce1256,cq0012),(ce1180,cq0029),(ce1257,cq0013),(ce1181,cq0030),(ce1258,cq0014),(ce1182,cq0031),(ce1259,cq0001),(ce1260,cq0024),(ce1261,cq0036),(ce1183,cq0032),(ce1262,cq0035),(ce1184,cq0030),(ce1263,cq0015),(ce1185,cq0033),(ce1264,cq0004),(ce1265,cq0008),(ce1266,cq0034),(ce1186,cq0034),(ce1267,cq0037),(ce1187,cq0035),(ce1268,cq0038),(ce1269,cq0012),(ce1270,cq0001),(ce1271,cq0036),(ce1188,cq0012),(ce1272,cq0016),(ce1273,cq0007),(ce1274,cq0006),(ce1275,cq0012)]

private def clearedChunk0309 : Poly :=
  [(ce1276,cq0007),(ce1277,cq0012),(ce1278,cq0013),(ce1279,cq0014),(ce1280,cq0001),(ce1281,cq0036),(ce1282,cq0035),(ce1283,cq0015),(ce1284,cq0004),(ce1285,cq0034),(ce1286,cq0037),(ce1287,cq0038),(ce1288,cq0001),(ce1289,cq0036),(ce1290,cq0016),(ce1291,cq0006),(ce1292,cq0012),(ce1293,cq0007)]

private def clearedChunk0310 : Poly :=
  [(ce0358,cq0006),(ce0558,cq0007),(ce0863,cq0002),(ce0210,cq0039),(ce0211,cq0012),(ce0363,cq0012),(ce0364,cq0004),(ce0559,cq0039),(ce0868,cq0005),(ce0214,cq0028),(ce0215,cq0015),(ce0368,cq0006),(ce0369,cq0007),(ce0560,cq0007),(ce0870,cq0002),(ce0218,cq0039),(ce0373,cq0012),(ce0871,cq0004),(ce0375,cq0007),(ce0691,cq0006),(ce0880,cq0001),(ce0288,cq0012),(ce0289,cq0039),(ce0376,cq0039),(ce0692,cq0005),(ce0693,cq0012),(ce0884,cq0004),(ce0292,cq0015),(ce0293,cq0028),(ce0377,cq0007),(ce0697,cq0006),(ce0698,cq0006),(ce0886,cq0001),(ce0296,cq0012),(ce0702,cq0039),(ce0703,cq0005),(ce0890,cq0006),(ce0891,cq0007),(ce0892,cq0002),(ce0381,cq0039),(ce0382,cq0015),(ce0894,cq0012),(ce0562,cq0105),(ce0895,cq0039),(ce0896,cq0005),(ce0897,cq0005),(ce0227,cq0028),(ce0386,cq0028),(ce0228,cq0015),(ce0387,cq0023),(ce0388,cq0007),(ce0899,cq0006),(ce0563,cq0016),(ce0900,cq0007),(ce0901,cq0006),(ce0902,cq0002),(ce0231,cq0037),(ce0391,cq0039),(ce0232,cq0023),(ce0392,cq0036),(ce0393,cq0039),(ce0564,cq0043),(ce0906,cq0005),(ce0235,cq0037)]

private def clearedChunk0311 : Poly :=
  [(ce0397,cq0036),(ce0565,cq0012),(ce0907,cq0007),(ce0908,cq0007),(ce0400,cq0028),(ce0909,cq0012),(ce0913,cq0007),(ce0914,cq0006),(ce0915,cq0001),(ce0146,cq0012),(ce0401,cq0097),(ce0916,cq0039),(ce0711,cq0038),(ce0917,cq0012),(ce0918,cq0008),(ce0919,cq0004),(ce0305,cq0018),(ce0150,cq0015),(ce0306,cq0016),(ce0402,cq0037),(ce0712,cq0014),(ce0920,cq0007),(ce0713,cq0036),(ce0921,cq0006),(ce0922,cq0024),(ce0923,cq0001),(ce0309,cq0021),(ce0154,cq0012),(ce0310,cq0050),(ce0403,cq0019),(ce0717,cq0017),(ce0718,cq0095),(ce0926,cq0008),(ce0313,cq0025),(ce0722,cq0035),(ce0723,cq0039),(ce0724,cq0014),(ce0927,cq0006),(ce0727,cq0015),(ce0729,cq0039),(ce0931,cq0012),(ce0932,cq0039),(ce0933,cq0005),(ce0408,cq0028),(ce0409,cq0053),(ce0935,cq0018),(ce0567,cq0039),(ce0936,cq0097),(ce0937,cq0002),(ce0938,cq0006),(ce0244,cq0039),(ce0413,cq0037),(ce0245,cq0012),(ce0414,cq0025),(ce0415,cq0004),(ce0940,cq0018),(ce0568,cq0097),(ce0941,cq0028),(ce0942,cq0005),(ce0943,cq0005),(ce0248,cq0041),(ce0418,cq0037),(ce0249,cq0018),(ce0419,cq0025)]

private def clearedChunk0312 : Poly :=
  [(ce0420,cq0007),(ce0945,cq0012),(ce0569,cq0028),(ce0946,cq0007),(ce0947,cq0002),(ce0252,cq0037),(ce0423,cq0028),(ce0424,cq0018),(ce0570,cq0018),(ce0949,cq0004),(ce0951,cq0007),(ce0427,cq0041),(ce0952,cq0012),(ce0953,cq0006),(ce0955,cq0039),(ce0957,cq0013),(ce0958,cq0017),(ce0959,cq0008),(ce0163,cq0018),(ce0428,cq0019),(ce0960,cq0041),(ce0734,cq0020),(ce0961,cq0049),(ce0962,cq0008),(ce0963,cq0024),(ce0322,cq0018),(ce0167,cq0021),(ce0323,cq0016),(ce0429,cq0077),(ce0735,cq0014),(ce0964,cq0100),(ce0736,cq0031),(ce0965,cq0053),(ce0966,cq0024),(ce0967,cq0008),(ce0326,cq0029),(ce0171,cq0025),(ce0327,cq0058),(ce0430,cq0022),(ce0740,cq0017),(ce0968,cq0039),(ce0741,cq0033),(ce0969,cq0006),(ce0970,cq0008),(ce0330,cq0032),(ce0431,cq0015),(ce0745,cq0050),(ce0746,cq0041),(ce0747,cq0014),(ce0973,cq0012),(ce0750,cq0034),(ce0753,cq0028),(ce0974,cq0007),(ce0757,cq0012),(ce0976,cq0006),(ce0977,cq0007),(ce0978,cq0002),(ce0980,cq0039),(ce0982,cq0012),(ce0983,cq0015),(ce0984,cq0004),(ce0985,cq0013),(ce0986,cq0005),(ce0988,cq0041)]

private def clearedChunk0313 : Poly :=
  [(ce0990,cq0018),(ce0991,cq0018),(ce0992,cq0007),(ce0993,cq0013),(ce0994,cq0002),(ce0996,cq0037),(ce0998,cq0018),(ce0999,cq0015),(ce1000,cq0004),(ce1001,cq0007),(ce1003,cq0041),(ce1005,cq0012),(ce1006,cq0006),(ce1008,cq0039),(ce1010,cq0013),(ce1011,cq0017),(ce1012,cq0008),(ce0759,cq0018),(ce0760,cq0100),(ce1014,cq0035),(ce0761,cq0079),(ce1015,cq0036),(ce1016,cq0001),(ce1017,cq0024),(ce0763,cq0012),(ce0764,cq0029),(ce0765,cq0039),(ce0766,cq0055),(ce1019,cq0005),(ce1020,cq0037),(ce0767,cq0018),(ce1021,cq0049),(ce1022,cq0004),(ce1023,cq0008),(ce0769,cq0036),(ce0770,cq0032),(ce0771,cq0016),(ce0772,cq0055),(ce1025,cq0006),(ce1026,cq0016),(ce0773,cq0020),(ce1027,cq0012),(ce1028,cq0001),(ce0775,cq0034),(ce0776,cq0034),(ce0777,cq0016),(ce0778,cq0041),(ce1030,cq0005),(ce1031,cq0007),(ce1032,cq0006),(ce0780,cq0036),(ce0781,cq0012),(ce1033,cq0039),(ce1034,cq0007),(ce1035,cq0012),(ce1037,cq0007),(ce1038,cq0006),(ce1039,cq0001),(ce1041,cq0012),(ce1043,cq0039),(ce1044,cq0028),(ce1045,cq0005),(ce1046,cq0017),(ce1047,cq0004)]

private def clearedChunk0314 : Poly :=
  [(ce1049,cq0036),(ce1051,cq0016),(ce1052,cq0016),(ce1053,cq0006),(ce1054,cq0017),(ce1055,cq0001),(ce1057,cq0034),(ce1059,cq0016),(ce1060,cq0028),(ce1061,cq0005),(ce1062,cq0006),(ce1064,cq0036),(ce1066,cq0039),(ce1067,cq0007),(ce1069,cq0012)]

private def clearedChunk0315 : Poly :=
  [(ce1294,cq0007),(ce1295,cq0006),(ce1296,cq0001),(ce0785,cq0039),(ce1297,cq0012),(ce1298,cq0004),(ce0788,cq0007),(ce1299,cq0006),(ce1300,cq0001),(ce1301,cq0006),(ce1302,cq0007),(ce1303,cq0002),(ce0680,cq0012),(ce0681,cq0039),(ce1304,cq0005),(ce0684,cq0006),(ce0685,cq0007),(ce1305,cq0002),(ce0206,cq0007),(ce0207,cq0006),(ce0359,cq0001),(ce1089,cq0013),(ce0210,cq0007),(ce1090,cq0017),(ce0211,cq0006),(ce1306,cq0008),(ce0364,cq0001),(ce0797,cq0041),(ce0214,cq0006),(ce1094,cq0049),(ce0215,cq0007),(ce1307,cq0024),(ce0369,cq0002),(ce0800,cq0100),(ce0218,cq0006),(ce1098,cq0053),(ce0373,cq0007),(ce1308,cq0008),(ce0871,cq0002),(ce0803,cq0039),(ce1309,cq0006),(ce0284,cq0006),(ce0285,cq0007),(ce1310,cq0002),(ce1105,cq0015),(ce0288,cq0006),(ce1106,cq0028),(ce0289,cq0007),(ce1311,cq0006),(ce0692,cq0002),(ce0695,cq0023),(ce0292,cq0007),(ce0696,cq0019),(ce0293,cq0006),(ce1312,cq0012),(ce0697,cq0001),(ce0700,cq0036),(ce0296,cq0007),(ce0701,cq0016),(ce0702,cq0006),(ce1313,cq0006),(ce0703,cq0001),(ce0705,cq0012),(ce0707,cq0007)]

private def clearedChunk0316 : Poly :=
  [(ce0223,cq0013),(ce0381,cq0006),(ce0224,cq0017),(ce0382,cq0007),(ce0383,cq0008),(ce0562,cq0002),(ce1119,cq0013),(ce0227,cq0016),(ce1120,cq0017),(ce0386,cq0012),(ce0228,cq0053),(ce1195,cq0008),(ce0387,cq0039),(ce0388,cq0007),(ce0563,cq0005),(ce0812,cq0035),(ce0231,cq0007),(ce1124,cq0036),(ce0391,cq0006),(ce1197,cq0024),(ce0392,cq0007),(ce0393,cq0002),(ce0564,cq0002),(ce0815,cq0037),(ce0235,cq0015),(ce1128,cq0049),(ce0397,cq0013),(ce1199,cq0008),(ce0907,cq0005),(ce0818,cq0016),(ce0400,cq0012),(ce1314,cq0012),(ce0909,cq0007),(ce1315,cq0007),(ce0301,cq0015),(ce0146,cq0007),(ce0302,cq0028),(ce0401,cq0006),(ce1316,cq0006),(ce0711,cq0001),(ce1136,cq0018),(ce0305,cq0049),(ce1137,cq0016),(ce0150,cq0039),(ce0306,cq0016),(ce1202,cq0014),(ce0402,cq0012),(ce0712,cq0146),(ce0713,cq0004),(ce0715,cq0051),(ce0716,cq0092),(ce0154,cq0007),(ce0310,cq0006),(ce1204,cq0017),(ce0403,cq0006),(ce0717,cq0004),(ce0718,cq0001),(ce0720,cq0052),(ce0313,cq0097),(ce0721,cq0037),(ce0722,cq0015),(ce1206,cq0014),(ce0724,cq0008),(ce0726,cq0036)]

private def clearedChunk0317 : Poly :=
  [(ce0727,cq0039),(ce0728,cq0013),(ce0729,cq0006),(ce0731,cq0006),(ce0240,cq0013),(ce0408,cq0012),(ce0241,cq0017),(ce0409,cq0039),(ce0410,cq0008),(ce0567,cq0005),(ce1151,cq0007),(ce0244,cq0019),(ce1152,cq0006),(ce0413,cq0018),(ce0245,cq0049),(ce1209,cq0001),(ce0414,cq0097),(ce0415,cq0106),(ce0568,cq0006),(ce1154,cq0028),(ce0248,cq0041),(ce1155,cq0017),(ce0418,cq0018),(ce0249,cq0015),(ce1214,cq0004),(ce0419,cq0028),(ce0420,cq0001),(ce0569,cq0005),(ce1157,cq0016),(ce1158,cq0017),(ce0423,cq0012),(ce0424,cq0007),(ce1219,cq0001),(ce0570,cq0007),(ce0949,cq0002),(ce1160,cq0028),(ce0427,cq0017),(ce1223,cq0006),(ce0952,cq0007),(ce1317,cq0007),(ce0955,cq0006),(ce0318,cq0018),(ce0163,cq0013),(ce0319,cq0016),(ce0428,cq0017),(ce1318,cq0014),(ce0734,cq0008),(ce1163,cq0015),(ce0322,cq0087),(ce1164,cq0028),(ce0167,cq0041),(ce0323,cq0037),(ce1230,cq0006),(ce0429,cq0049),(ce0735,cq0093),(ce0736,cq0024),(ce0738,cq0025),(ce0326,cq0042),(ce0739,cq0076),(ce0171,cq0100),(ce0327,cq0028),(ce1232,cq0012),(ce0430,cq0053),(ce0741,cq0008)]

private def clearedChunk0318 : Poly :=
  [(ce0743,cq0051),(ce0330,cq0028),(ce0744,cq0035),(ce0431,cq0039),(ce0745,cq0015),(ce1234,cq0006),(ce0746,cq0006),(ce0747,cq0008),(ce0749,cq0023),(ce0750,cq0097),(ce0751,cq0013),(ce0753,cq0012),(ce0756,cq0012),(ce0757,cq0007),(ce1319,cq0007),(ce0980,cq0006),(ce1320,cq0006),(ce0982,cq0007),(ce1321,cq0001),(ce0984,cq0002),(ce1322,cq0028),(ce0988,cq0015),(ce1323,cq0017),(ce0990,cq0013),(ce1324,cq0004),(ce0992,cq0005),(ce1325,cq0016),(ce0996,cq0018),(ce1326,cq0017),(ce0998,cq0013),(ce1327,cq0001),(ce1000,cq0002),(ce1328,cq0028),(ce1003,cq0015),(ce1329,cq0006),(ce1005,cq0007),(ce1330,cq0007),(ce1008,cq0006),(ce1331,cq0015),(ce0759,cq0013),(ce1332,cq0028),(ce0760,cq0017),(ce1333,cq0006),(ce0761,cq0008),(ce1178,cq0006),(ce0763,cq0082),(ce1179,cq0007),(ce0764,cq0035),(ce0765,cq0035),(ce1255,cq0002),(ce0766,cq0036),(ce1019,cq0098),(ce0767,cq0024),(ce1181,cq0015),(ce0769,cq0025),(ce1182,cq0013),(ce0770,cq0037),(ce0771,cq0100),(ce1260,cq0005),(ce0772,cq0049),(ce1025,cq0005),(ce0773,cq0008),(ce1184,cq0018),(ce0775,cq0015)]

private def clearedChunk0319 : Poly :=
  [(ce1185,cq0013),(ce0776,cq0016),(ce1265,cq0002),(ce0778,cq0012),(ce1030,cq0001),(ce1187,cq0015),(ce0780,cq0039),(ce1269,cq0007),(ce0781,cq0007),(ce1033,cq0006),(ce1273,cq0006),(ce1035,cq0007),(ce1334,cq0006),(ce1041,cq0007),(ce1335,cq0007),(ce1043,cq0006),(ce1336,cq0002),(ce1045,cq0001),(ce1337,cq0015),(ce1049,cq0028),(ce1338,cq0013),(ce1051,cq0017),(ce1339,cq0005),(ce1053,cq0004),(ce1340,cq0018),(ce1057,cq0016),(ce1341,cq0013),(ce1059,cq0017),(ce1342,cq0002),(ce1061,cq0001),(ce1343,cq0015),(ce1064,cq0028),(ce1344,cq0007),(ce1066,cq0006),(ce1345,cq0006),(ce1069,cq0007)]

private def clearedChunk0320 : Poly :=
  [(ce1089,cq0039),(ce1090,cq0012),(ce1306,cq0004),(ce0797,cq0028),(ce1094,cq0015),(ce1307,cq0007),(ce0800,cq0039),(ce1098,cq0012),(ce1308,cq0004),(ce1105,cq0012),(ce1106,cq0039),(ce1311,cq0005),(ce0695,cq0015),(ce0696,cq0028),(ce1312,cq0006),(ce0700,cq0012),(ce0701,cq0039),(ce1313,cq0005),(ce0223,cq0039),(ce0224,cq0012),(ce0383,cq0004),(ce1119,cq0028),(ce0227,cq0028),(ce1120,cq0015),(ce0228,cq0015),(ce1195,cq0007),(ce0388,cq0007),(ce0812,cq0037),(ce0231,cq0039),(ce1124,cq0023),(ce0232,cq0012),(ce1197,cq0039),(ce0393,cq0004),(ce0815,cq0037),(ce1128,cq0036),(ce1199,cq0007),(ce0818,cq0028),(ce1314,cq0012),(ce0301,cq0012),(ce0302,cq0039),(ce1316,cq0005),(ce1136,cq0018),(ce0305,cq0015),(ce1137,cq0016),(ce0306,cq0028),(ce1202,cq0014),(ce0712,cq0006),(ce0715,cq0021),(ce0309,cq0012),(ce0716,cq0050),(ce0310,cq0039),(ce1204,cq0017),(ce0717,cq0005),(ce0720,cq0025),(ce0721,cq0035),(ce1206,cq0014),(ce0726,cq0015),(ce0728,cq0039),(ce0240,cq0028),(ce0241,cq0015),(ce0410,cq0007),(ce1151,cq0039),(ce0244,cq0037),(ce1152,cq0012)]

private def clearedChunk0321 : Poly :=
  [(ce0245,cq0023),(ce1209,cq0004),(ce0415,cq0039),(ce1154,cq0041),(ce0248,cq0037),(ce1155,cq0018),(ce0249,cq0036),(ce1214,cq0007),(ce0420,cq0007),(ce1157,cq0037),(ce0252,cq0028),(ce1158,cq0018),(ce0424,cq0012),(ce1219,cq0004),(ce1160,cq0041),(ce1223,cq0012),(ce1317,cq0039),(ce0318,cq0018),(ce0319,cq0016),(ce1318,cq0014),(ce1163,cq0018),(ce0322,cq0021),(ce1164,cq0016),(ce0323,cq0050),(ce1230,cq0014),(ce0735,cq0017),(ce0738,cq0029),(ce0326,cq0025),(ce0739,cq0058),(ce0327,cq0035),(ce1232,cq0017),(ce0740,cq0014),(ce0743,cq0032),(ce0330,cq0015),(ce0744,cq0050),(ce0745,cq0039),(ce1234,cq0014),(ce0749,cq0034),(ce0751,cq0028),(ce0756,cq0012),(ce1319,cq0039),(ce1320,cq0012),(ce1321,cq0004),(ce1322,cq0041),(ce1323,cq0018),(ce1324,cq0007),(ce1325,cq0037),(ce1326,cq0018),(ce1327,cq0004),(ce1328,cq0041),(ce1329,cq0012),(ce1330,cq0039),(ce1331,cq0018),(ce1332,cq0016),(ce1333,cq0014),(ce1178,cq0012),(ce0763,cq0029),(ce1179,cq0039),(ce0765,cq0058),(ce1255,cq0005),(ce1019,cq0017),(ce1181,cq0036),(ce0769,cq0032),(ce1182,cq0016)]

private def clearedChunk0322 : Poly :=
  [(ce0771,cq0050),(ce1260,cq0006),(ce1025,cq0014),(ce1184,cq0034),(ce0775,cq0034),(ce1185,cq0016),(ce0777,cq0028),(ce1265,cq0005),(ce1187,cq0036),(ce0780,cq0012),(ce1269,cq0039),(ce1273,cq0012),(ce1334,cq0012),(ce1335,cq0039),(ce1336,cq0005),(ce1337,cq0036),(ce1338,cq0016),(ce1339,cq0006),(ce1340,cq0034),(ce1341,cq0016),(ce1342,cq0005),(ce1343,cq0036),(ce1344,cq0039),(ce1345,cq0012)]

private def clearedChunk0323 : Poly :=
  [(ce0210,cq0007),(ce0211,cq0006),(ce0364,cq0001),(ce0214,cq0039),(ce0215,cq0012),(ce0369,cq0004),(ce0218,cq0007),(ce0373,cq0006),(ce0871,cq0001),(ce0288,cq0006),(ce0289,cq0007),(ce0692,cq0002),(ce0292,cq0012),(ce0293,cq0039),(ce0697,cq0005),(ce0296,cq0006),(ce0702,cq0007),(ce0703,cq0002),(ce0381,cq0007),(ce0382,cq0006),(ce0562,cq0001),(ce0227,cq0039),(ce0386,cq0039),(ce0228,cq0012),(ce0387,cq0012),(ce0388,cq0004),(ce0563,cq0004),(ce0231,cq0016),(ce0391,cq0007),(ce0232,cq0053),(ce0392,cq0006),(ce0393,cq0007),(ce0564,cq0001),(ce0235,cq0016),(ce0397,cq0015),(ce0907,cq0004),(ce0400,cq0039),(ce0909,cq0006),(ce0146,cq0006),(ce0401,cq0007),(ce0711,cq0002),(ce0305,cq0017),(ce0150,cq0012),(ce0306,cq0013),(ce0402,cq0039),(ce0712,cq0010),(ce0713,cq0005),(ce0309,cq0036),(ce0154,cq0006),(ce0310,cq0100),(ce0403,cq0007),(ce0717,cq0014),(ce0718,cq0002),(ce0313,cq0049),(ce0722,cq0097),(ce0724,cq0010),(ce0727,cq0012),(ce0729,cq0007),(ce0408,cq0039),(ce0409,cq0012),(ce0567,cq0004),(ce0244,cq0007),(ce0413,cq0016),(ce0245,cq0006)]

private def clearedChunk0324 : Poly :=
  [(ce0414,cq0053),(ce0415,cq0001),(ce0568,cq0007),(ce0248,cq0028),(ce0418,cq0016),(ce0249,cq0017),(ce0419,cq0015),(ce0420,cq0004),(ce0569,cq0004),(ce0252,cq0016),(ce0423,cq0039),(ce0424,cq0017),(ce0570,cq0006),(ce0949,cq0001),(ce0427,cq0028),(ce0952,cq0006),(ce0955,cq0007),(ce0163,cq0017),(ce0428,cq0013),(ce0734,cq0010),(ce0322,cq0017),(ce0167,cq0036),(ce0323,cq0013),(ce0429,cq0100),(ce0735,cq0010),(ce0736,cq0014),(ce0326,cq0023),(ce0171,cq0049),(ce0327,cq0041),(ce0430,cq0097),(ce0740,cq0014),(ce0741,cq0010),(ce0330,cq0034),(ce0431,cq0012),(ce0745,cq0100),(ce0746,cq0007),(ce0747,cq0010),(ce0750,cq0018),(ce0753,cq0039),(ce0757,cq0006),(ce0980,cq0007),(ce0982,cq0006),(ce0984,cq0001),(ce0988,cq0028),(ce0990,cq0017),(ce0992,cq0004),(ce0996,cq0016),(ce0998,cq0017),(ce1000,cq0001),(ce1003,cq0028),(ce1005,cq0006),(ce1008,cq0007),(ce0759,cq0017),(ce0760,cq0013),(ce0761,cq0010),(ce0763,cq0006),(ce0764,cq0023),(ce0765,cq0007),(ce0766,cq0041),(ce1019,cq0002),(ce0767,cq0014),(ce0769,cq0015),(ce0770,cq0034),(ce0771,cq0013)]

private def clearedChunk0325 : Poly :=
  [(ce0772,cq0100),(ce1025,cq0005),(ce0773,cq0010),(ce0775,cq0018),(ce0776,cq0018),(ce0777,cq0013),(ce0778,cq0039),(ce1030,cq0002),(ce0780,cq0015),(ce0781,cq0006),(ce1033,cq0007),(ce1035,cq0006),(ce1041,cq0006),(ce1043,cq0007),(ce1045,cq0002),(ce1049,cq0015),(ce1051,cq0013),(ce1053,cq0005),(ce1057,cq0018),(ce1059,cq0013),(ce1061,cq0002),(ce1064,cq0015),(ce1066,cq0007),(ce1069,cq0006)]

private def clearedChunk0326 : Poly :=
  [(ce0209,cq0012),(ce0210,cq0013),(ce0211,cq0014),(ce0364,cq0001),(ce0795,cq0028),(ce0796,cq0018),(ce0213,cq0015),(ce0797,cq0013),(ce0214,cq0016),(ce1094,cq0005),(ce0215,cq0017),(ce0369,cq0004),(ce0798,cq0041),(ce0799,cq0034),(ce0217,cq0012),(ce0800,cq0016),(ce0218,cq0013),(ce1098,cq0006),(ce0373,cq0014),(ce0871,cq0001),(ce0801,cq0028),(ce0802,cq0018),(ce0803,cq0013),(ce1309,cq0005),(ce0287,cq0039),(ce0288,cq0017),(ce0289,cq0024),(ce0692,cq0002),(ce0806,cq0015),(ce0694,cq0016),(ce0291,cq0028),(ce0695,cq0017),(ce0292,cq0018),(ce0696,cq0004),(ce0293,cq0013),(ce0697,cq0005),(ce0807,cq0036),(ce0699,cq0037),(ce0295,cq0039),(ce0700,cq0018),(ce0296,cq0017),(ce0701,cq0007),(ce0702,cq0024),(ce0703,cq0002),(ce0808,cq0015),(ce0704,cq0016),(ce0705,cq0017),(ce0707,cq0004),(ce0380,cq0012),(ce0381,cq0013),(ce0382,cq0014),(ce0562,cq0001),(ce0225,cq0028),(ce0226,cq0023),(ce0385,cq0015),(ce0227,cq0019),(ce0386,cq0016),(ce0228,cq0038),(ce0387,cq0017),(ce0388,cq0004),(ce0563,cq0004),(ce0810,cq0041),(ce0229,cq0041),(ce0811,cq0034)]

private def clearedChunk0327 : Poly :=
  [(ce0230,cq0032),(ce0812,cq0016),(ce0390,cq0012),(ce0231,cq0022),(ce1124,cq0006),(ce0391,cq0013),(ce0232,cq0036),(ce0392,cq0014),(ce0393,cq0007),(ce0564,cq0001),(ce0813,cq0077),(ce0233,cq0028),(ce0814,cq0108),(ce0234,cq0051),(ce0815,cq0050),(ce0235,cq0026),(ce1128,cq0012),(ce0397,cq0095),(ce0907,cq0004),(ce0816,cq0077),(ce0817,cq0059),(ce0237,cq0015),(ce0818,cq0035),(ce0400,cq0028),(ce1314,cq0006),(ce0909,cq0006),(ce0819,cq0041),(ce0820,cq0036),(ce1315,cq0039),(ce0145,cq0039),(ce0146,cq0017),(ce0401,cq0024),(ce0711,cq0002),(ce0303,cq0015),(ce0304,cq0037),(ce0149,cq0028),(ce0305,cq0034),(ce0150,cq0018),(ce0306,cq0097),(ce0402,cq0013),(ce0712,cq0010),(ce0713,cq0005),(ce0823,cq0034),(ce0307,cq0036),(ce0714,cq0044),(ce0308,cq0069),(ce0715,cq0042),(ce0153,cq0039),(ce0309,cq0059),(ce0716,cq0024),(ce0154,cq0017),(ce0310,cq0076),(ce0403,cq0024),(ce0717,cq0014),(ce0718,cq0002),(ce0824,cq0108),(ce0311,cq0015),(ce0719,cq0126),(ce0312,cq0055),(ce0720,cq0029),(ce0313,cq0029),(ce0721,cq0013),(ce0722,cq0100),(ce0724,cq0010)]

private def clearedChunk0328 : Poly :=
  [(ce0825,cq0059),(ce0725,cq0127),(ce0315,cq0028),(ce0726,cq0082),(ce0727,cq0015),(ce0728,cq0024),(ce0729,cq0007),(ce0826,cq0036),(ce0730,cq0041),(ce0731,cq0012),(ce0407,cq0015),(ce0408,cq0016),(ce0409,cq0017),(ce0567,cq0004),(ce0242,cq0041),(ce0243,cq0025),(ce0412,cq0034),(ce0244,cq0019),(ce0413,cq0058),(ce0245,cq0079),(ce0414,cq0049),(ce0415,cq0001),(ce0568,cq0007),(ce1346,cq0028),(ce0246,cq0077),(ce1153,cq0018),(ce0247,cq0113),(ce1154,cq0013),(ce0417,cq0034),(ce0248,cq0077),(ce1155,cq0005),(ce0418,cq0050),(ce0249,cq0018),(ce0419,cq0053),(ce0420,cq0004),(ce0569,cq0004),(ce1347,cq0058),(ce0250,cq0077),(ce1156,cq0029),(ce0251,cq0113),(ce1157,cq0041),(ce0422,cq0015),(ce0252,cq0022),(ce1158,cq0006),(ce0423,cq0028),(ce0424,cq0020),(ce0570,cq0006),(ce0949,cq0001),(ce1348,cq0077),(ce0253,cq0041),(ce1159,cq0032),(ce0254,cq0021),(ce1160,cq0100),(ce0427,cq0041),(ce1223,cq0005),(ce0952,cq0006),(ce1349,cq0058),(ce1161,cq0034),(ce0954,cq0012),(ce1317,cq0039),(ce0955,cq0007),(ce1350,cq0028),(ce1351,cq0012),(ce0162,cq0016)]

private def clearedChunk0329 : Poly :=
  [(ce0163,cq0042),(ce0428,cq0043),(ce0734,cq0010),(ce0320,cq0034),(ce0321,cq0077),(ce0166,cq0058),(ce0322,cq0051),(ce0167,cq0067),(ce0323,cq0016),(ce0429,cq0035),(ce0735,cq0010),(ce0736,cq0014),(ce0830,cq0034),(ce0324,cq0108),(ce0737,cq0044),(ce0325,cq0116),(ce0738,cq0042),(ce0170,cq0050),(ce0326,cq0135),(ce0739,cq0024),(ce0171,cq0068),(ce0327,cq0050),(ce0430,cq0040),(ce0740,cq0014),(ce0741,cq0010),(ce0831,cq0113),(ce0328,cq0059),(ce0742,cq0109),(ce0329,cq0147),(ce0743,cq0067),(ce0174,cq0028),(ce0330,cq0138),(ce0744,cq0013),(ce0431,cq0015),(ce0745,cq0035),(ce0746,cq0007),(ce0747,cq0010),(ce0832,cq0089),(ce0331,cq0036),(ce0748,cq0109),(ce0332,cq0055),(ce0749,cq0068),(ce0750,cq0034),(ce0751,cq0024),(ce0753,cq0039),(ce0833,cq0032),(ce0754,cq0055),(ce0755,cq0039),(ce0756,cq0015),(ce0757,cq0006),(ce0835,cq0015),(ce0758,cq0039),(ce0979,cq0012),(ce0980,cq0013),(ce0982,cq0014),(ce0984,cq0001),(ce1352,cq0028),(ce1353,cq0018),(ce0987,cq0036),(ce1322,cq0013),(ce0988,cq0035),(ce1323,cq0005),(ce0990,cq0015),(ce0992,cq0004)]

private def clearedChunk0330 : Poly :=
  [(ce1354,cq0058),(ce1355,cq0029),(ce0995,cq0034),(ce1325,cq0041),(ce0996,cq0037),(ce1326,cq0006),(ce0998,cq0038),(ce1000,cq0001),(ce1356,cq0077),(ce1357,cq0032),(ce1002,cq0036),(ce1328,cq0100),(ce1003,cq0016),(ce1329,cq0005),(ce1005,cq0006),(ce1358,cq0058),(ce1359,cq0034),(ce1007,cq0012),(ce1330,cq0039),(ce1008,cq0007),(ce1360,cq0028),(ce1361,cq0012),(ce0836,cq0016),(ce0759,cq0042),(ce0760,cq0043),(ce0761,cq0010),(ce0837,cq0034),(ce0762,cq0055),(ce0838,cq0055),(ce0763,cq0034),(ce0764,cq0075),(ce0765,cq0013),(ce0766,cq0076),(ce1019,cq0002),(ce0767,cq0014),(ce1362,cq0015),(ce0839,cq0113),(ce1180,cq0016),(ce0768,cq0148),(ce1181,cq0017),(ce0840,cq0077),(ce0769,cq0108),(ce1182,cq0004),(ce0770,cq0075),(ce0771,cq0100),(ce0772,cq0078),(ce1025,cq0005),(ce0773,cq0010),(ce1363,cq0021),(ce0841,cq0089),(ce1183,cq0055),(ce0774,cq0116),(ce1184,cq0036),(ce0842,cq0037),(ce0775,cq0149),(ce1185,cq0007),(ce0776,cq0023),(ce0777,cq0097),(ce0778,cq0039),(ce1030,cq0002),(ce1364,cq0032),(ce0843,cq0032),(ce1186,cq0077),(ce0779,cq0069)]

private def clearedChunk0331 : Poly :=
  [(ce1187,cq0049),(ce0844,cq0039),(ce0780,cq0023),(ce1269,cq0004),(ce0781,cq0006),(ce1033,cq0007),(ce1365,cq0021),(ce0845,cq0015),(ce1188,cq0037),(ce0782,cq0028),(ce1273,cq0012),(ce1035,cq0006),(ce1366,cq0015),(ce1367,cq0039),(ce1040,cq0039),(ce1041,cq0017),(ce1043,cq0024),(ce1045,cq0002),(ce1368,cq0015),(ce1369,cq0016),(ce1048,cq0041),(ce1337,cq0017),(ce1049,cq0023),(ce1338,cq0004),(ce1051,cq0028),(ce1053,cq0005),(ce1370,cq0021),(ce1371,cq0055),(ce1056,cq0037),(ce1340,cq0036),(ce1057,cq0034),(ce1341,cq0007),(ce1059,cq0081),(ce1061,cq0002),(ce1372,cq0032),(ce1373,cq0077),(ce1063,cq0041),(ce1343,cq0049),(ce1064,cq0018),(ce1344,cq0004),(ce1066,cq0007),(ce1374,cq0021),(ce1375,cq0037),(ce1068,cq0039),(ce1345,cq0012),(ce1069,cq0006),(ce1376,cq0015),(ce1377,cq0039)]

private def clearedChunk0332 : Poly :=
  [(ce0358,cq0007),(ce0558,cq0006),(ce0863,cq0001),(ce0210,cq0012),(ce0211,cq0039),(ce0363,cq0039),(ce0364,cq0005),(ce0559,cq0012),(ce0868,cq0004),(ce0214,cq0015),(ce0215,cq0028),(ce0368,cq0007),(ce0369,cq0006),(ce0560,cq0006),(ce0870,cq0001),(ce0218,cq0012),(ce0373,cq0039),(ce0871,cq0005),(ce0375,cq0006),(ce0691,cq0007),(ce0880,cq0002),(ce0288,cq0039),(ce0289,cq0012),(ce0376,cq0012),(ce0692,cq0004),(ce0693,cq0039),(ce0884,cq0005),(ce0292,cq0028),(ce0293,cq0015),(ce0377,cq0006),(ce0697,cq0007),(ce0698,cq0007),(ce0886,cq0002),(ce0296,cq0039),(ce0702,cq0012),(ce0703,cq0004),(ce0890,cq0007),(ce0891,cq0006),(ce0892,cq0001),(ce0381,cq0012),(ce0382,cq0028),(ce0894,cq0039),(ce0562,cq0079),(ce0895,cq0012),(ce0896,cq0004),(ce0897,cq0004),(ce0227,cq0015),(ce0386,cq0015),(ce0228,cq0028),(ce0387,cq0035),(ce0388,cq0006),(ce0899,cq0007),(ce0563,cq0018),(ce0900,cq0006),(ce0901,cq0007),(ce0902,cq0001),(ce0231,cq0034),(ce0391,cq0012),(ce0232,cq0035),(ce0392,cq0041),(ce0393,cq0012),(ce0564,cq0020),(ce0906,cq0004),(ce0235,cq0034)]

private def clearedChunk0333 : Poly :=
  [(ce0397,cq0041),(ce0565,cq0039),(ce0907,cq0006),(ce0908,cq0006),(ce0400,cq0015),(ce0909,cq0039),(ce0913,cq0006),(ce0914,cq0007),(ce0915,cq0002),(ce0146,cq0039),(ce0401,cq0053),(ce0916,cq0012),(ce0711,cq0081),(ce0917,cq0039),(ce0918,cq0010),(ce0919,cq0005),(ce0305,cq0016),(ce0150,cq0028),(ce0306,cq0018),(ce0402,cq0034),(ce0712,cq0024),(ce0920,cq0006),(ce0713,cq0041),(ce0921,cq0007),(ce0922,cq0014),(ce0923,cq0002),(ce0309,cq0058),(ce0154,cq0039),(ce0310,cq0025),(ce0403,cq0042),(ce0717,cq0013),(ce0718,cq0102),(ce0926,cq0010),(ce0313,cq0050),(ce0722,cq0023),(ce0723,cq0012),(ce0724,cq0024),(ce0927,cq0007),(ce0727,cq0028),(ce0729,cq0012),(ce0931,cq0039),(ce0932,cq0012),(ce0933,cq0004),(ce0408,cq0015),(ce0409,cq0097),(ce0935,cq0016),(ce0567,cq0012),(ce0936,cq0053),(ce0937,cq0001),(ce0938,cq0007),(ce0244,cq0012),(ce0413,cq0034),(ce0245,cq0039),(ce0414,cq0050),(ce0415,cq0005),(ce0940,cq0016),(ce0568,cq0053),(ce0941,cq0015),(ce0942,cq0004),(ce0943,cq0004),(ce0248,cq0036),(ce0418,cq0034),(ce0249,cq0016),(ce0419,cq0050)]

private def clearedChunk0334 : Poly :=
  [(ce0420,cq0006),(ce0945,cq0039),(ce0569,cq0015),(ce0946,cq0006),(ce0947,cq0001),(ce0252,cq0034),(ce0423,cq0015),(ce0424,cq0016),(ce0570,cq0016),(ce0949,cq0005),(ce0951,cq0006),(ce0427,cq0036),(ce0952,cq0039),(ce0953,cq0007),(ce0955,cq0012),(ce0957,cq0017),(ce0958,cq0013),(ce0959,cq0010),(ce0163,cq0016),(ce0428,cq0042),(ce0960,cq0036),(ce0734,cq0043),(ce0961,cq0100),(ce0962,cq0010),(ce0963,cq0014),(ce0322,cq0016),(ce0167,cq0058),(ce0323,cq0018),(ce0429,cq0032),(ce0735,cq0024),(ce0964,cq0049),(ce0736,cq0076),(ce0965,cq0097),(ce0966,cq0014),(ce0967,cq0010),(ce0326,cq0055),(ce0171,cq0050),(ce0327,cq0021),(ce0430,cq0067),(ce0740,cq0013),(ce0968,cq0012),(ce0741,cq0078),(ce0969,cq0007),(ce0970,cq0010),(ce0330,cq0077),(ce0431,cq0028),(ce0745,cq0025),(ce0746,cq0036),(ce0747,cq0024),(ce0973,cq0039),(ce0750,cq0037),(ce0753,cq0015),(ce0974,cq0006),(ce0757,cq0039),(ce0976,cq0007),(ce0977,cq0006),(ce0978,cq0001),(ce0980,cq0012),(ce0982,cq0039),(ce0983,cq0028),(ce0984,cq0005),(ce0985,cq0017),(ce0986,cq0004),(ce0988,cq0036)]

private def clearedChunk0335 : Poly :=
  [(ce0990,cq0016),(ce0991,cq0016),(ce0992,cq0006),(ce0993,cq0017),(ce0994,cq0001),(ce0996,cq0034),(ce0998,cq0016),(ce0999,cq0028),(ce1000,cq0005),(ce1001,cq0006),(ce1003,cq0036),(ce1005,cq0039),(ce1006,cq0007),(ce1008,cq0012),(ce1010,cq0017),(ce1011,cq0013),(ce1012,cq0010),(ce0759,cq0016),(ce0760,cq0049),(ce1014,cq0023),(ce0761,cq0105),(ce1015,cq0041),(ce1016,cq0002),(ce1017,cq0014),(ce0763,cq0039),(ce0764,cq0055),(ce0765,cq0012),(ce0766,cq0029),(ce1019,cq0004),(ce1020,cq0034),(ce0767,cq0016),(ce1021,cq0100),(ce1022,cq0005),(ce1023,cq0010),(ce0769,cq0041),(ce0770,cq0077),(ce0771,cq0018),(ce0772,cq0029),(ce1025,cq0007),(ce1026,cq0018),(ce0773,cq0043),(ce1027,cq0039),(ce1028,cq0002),(ce0775,cq0037),(ce0776,cq0037),(ce0777,cq0018),(ce0778,cq0036),(ce1030,cq0004),(ce1031,cq0006),(ce1032,cq0007),(ce0780,cq0041),(ce0781,cq0039),(ce1033,cq0012),(ce1034,cq0006),(ce1035,cq0039),(ce1037,cq0006),(ce1038,cq0007),(ce1039,cq0002),(ce1041,cq0039),(ce1043,cq0012),(ce1044,cq0015),(ce1045,cq0004),(ce1046,cq0013),(ce1047,cq0005)]

private def clearedChunk0336 : Poly :=
  [(ce1049,cq0041),(ce1051,cq0018),(ce1052,cq0018),(ce1053,cq0007),(ce1054,cq0013),(ce1055,cq0002),(ce1057,cq0037),(ce1059,cq0018),(ce1060,cq0015),(ce1061,cq0004),(ce1062,cq0007),(ce1064,cq0041),(ce1066,cq0012),(ce1067,cq0006),(ce1069,cq0039)]

private def clearedChunk0337 : Poly :=
  [(ce1378,cq0004),(ce1379,cq0005),(ce1380,cq0000),(ce1381,cq0007),(ce1382,cq0006),(ce1383,cq0001),(ce1384,cq0004),(ce1385,cq0005),(ce1386,cq0000),(ce1387,cq0005),(ce1388,cq0004),(ce1389,cq0003),(ce1390,cq0006),(ce1391,cq0007),(ce1392,cq0002),(ce1393,cq0005),(ce1394,cq0004),(ce1395,cq0003),(ce0191,cq0004),(ce0192,cq0005),(ce0340,cq0000),(ce1294,cq0024),(ce0195,cq0007),(ce1295,cq0014),(ce0196,cq0006),(ce1296,cq0011),(ce0345,cq0001),(ce0785,cq0028),(ce0199,cq0004),(ce1297,cq0038),(ce0200,cq0005),(ce1298,cq0008),(ce0350,cq0000),(ce0788,cq0081),(ce1299,cq0079),(ce1300,cq0011),(ce0791,cq0007),(ce1396,cq0005),(ce0269,cq0005),(ce0270,cq0004),(ce1397,cq0003),(ce1301,cq0012),(ce0273,cq0006),(ce1302,cq0039),(ce0274,cq0007),(ce1303,cq0005),(ce0678,cq0002),(ce0680,cq0053),(ce0277,cq0005),(ce0681,cq0043),(ce0278,cq0004),(ce1304,cq0006),(ce0682,cq0003),(ce0684,cq0015),(ce0685,cq0013),(ce1305,cq0005),(ce0689,cq0006),(ce0690,cq0004),(ce0206,cq0024),(ce0207,cq0014),(ce0359,cq0011),(ce1089,cq0024),(ce0210,cq0028),(ce1090,cq0014)]

private def clearedChunk0338 : Poly :=
  [(ce0211,cq0038),(ce1306,cq0011),(ce0364,cq0008),(ce0797,cq0097),(ce0214,cq0081),(ce1094,cq0015),(ce0215,cq0079),(ce1307,cq0008),(ce0369,cq0011),(ce0800,cq0016),(ce0218,cq0007),(ce1098,cq0038),(ce0373,cq0005),(ce1308,cq0011),(ce0803,cq0013),(ce1309,cq0006),(ce1398,cq0004),(ce0284,cq0012),(ce0285,cq0039),(ce1310,cq0005),(ce1105,cq0017),(ce0288,cq0053),(ce1106,cq0013),(ce0289,cq0043),(ce1311,cq0010),(ce0692,cq0006),(ce0695,cq0042),(ce0292,cq0015),(ce0696,cq0048),(ce0293,cq0013),(ce1312,cq0014),(ce0697,cq0005),(ce0700,cq0072),(ce0296,cq0006),(ce0701,cq0016),(ce0702,cq0004),(ce1313,cq0010),(ce0705,cq0015),(ce0707,cq0024),(ce0710,cq0005),(ce0223,cq0024),(ce0224,cq0014),(ce0383,cq0011),(ce1119,cq0004),(ce0227,cq0097),(ce1120,cq0005),(ce0228,cq0015),(ce1195,cq0000),(ce0388,cq0008),(ce0812,cq0039),(ce0231,cq0016),(ce1124,cq0014),(ce0232,cq0038),(ce1197,cq0001),(ce0393,cq0011),(ce0815,cq0013),(ce0235,cq0013),(ce1128,cq0014),(ce0397,cq0006),(ce1199,cq0000),(ce0818,cq0039),(ce0400,cq0004),(ce1314,cq0005),(ce1315,cq0004)]

private def clearedChunk0339 : Poly :=
  [(ce0301,cq0017),(ce0302,cq0013),(ce1316,cq0010),(ce1136,cq0012),(ce0305,cq0042),(ce1137,cq0039),(ce0306,cq0048),(ce1202,cq0005),(ce0712,cq0014),(ce0715,cq0049),(ce0309,cq0072),(ce0716,cq0102),(ce0310,cq0016),(ce1204,cq0006),(ce0717,cq0010),(ce0720,cq0042),(ce0313,cq0015),(ce0721,cq0097),(ce0722,cq0024),(ce1206,cq0005),(ce0726,cq0053),(ce0727,cq0005),(ce0728,cq0024),(ce0731,cq0006),(ce0240,cq0004),(ce0241,cq0005),(ce0410,cq0000),(ce0244,cq0039),(ce0245,cq0014),(ce0415,cq0001),(ce0248,cq0013),(ce0249,cq0014),(ce0420,cq0000),(ce0252,cq0039),(ce0424,cq0005),(ce0427,cq0004),(ce0318,cq0012),(ce0319,cq0039),(ce1318,cq0005),(ce1163,cq0005),(ce0322,cq0049),(ce1164,cq0004),(ce0323,cq0102),(ce1230,cq0003),(ce0735,cq0006),(ce0738,cq0012),(ce0326,cq0042),(ce0739,cq0024),(ce0327,cq0097),(ce1232,cq0002),(ce0740,cq0005),(ce0743,cq0017),(ce0330,cq0053),(ce0744,cq0024),(ce0745,cq0024),(ce1234,cq0003),(ce0749,cq0012),(ce0750,cq0006),(ce0751,cq0004),(ce0756,cq0005),(ce1331,cq0005),(ce1332,cq0004),(ce1333,cq0003),(ce0763,cq0012)]

private def clearedChunk0340 : Poly :=
  [(ce0765,cq0024),(ce1019,cq0002),(ce0769,cq0017),(ce0771,cq0024),(ce1025,cq0003),(ce0775,cq0012),(ce0777,cq0004),(ce0780,cq0005)]

private def clearedChunk0341 : Poly :=
  [(ce0338,cq0006),(ce0339,cq0039),(ce0555,cq0146),(ce0846,cq0001),(ce0194,cq0039),(ce0195,cq0015),(ce0343,cq0012),(ce0196,cq0105),(ce0344,cq0028),(ce0345,cq0005),(ce0556,cq0079),(ce0847,cq0004),(ce0198,cq0028),(ce0199,cq0036),(ce0348,cq0006),(ce0200,cq0097),(ce0349,cq0039),(ce0350,cq0006),(ce0557,cq0146),(ce0848,cq0001),(ce0202,cq0039),(ce0203,cq0015),(ce0351,cq0105),(ce0849,cq0005),(ce0119,cq0007),(ce0352,cq0012),(ce0850,cq0106),(ce0851,cq0002),(ce0272,cq0012),(ce0273,cq0028),(ce0123,cq0039),(ce0274,cq0079),(ce0353,cq0015),(ce0678,cq0004),(ce0852,cq0105),(ce0853,cq0005),(ce0276,cq0015),(ce0277,cq0041),(ce0127,cq0007),(ce0278,cq0053),(ce0354,cq0012),(ce0682,cq0007),(ce0854,cq0106),(ce0855,cq0002),(ce0280,cq0012),(ce0281,cq0028),(ce0686,cq0079),(ce0687,cq0004),(ce0856,cq0006),(ce0857,cq0039),(ce0858,cq0146),(ce0859,cq0001),(ce0356,cq0039),(ce0357,cq0049),(ce0860,cq0012),(ce0358,cq0078),(ce0861,cq0028),(ce0558,cq0096),(ce0862,cq0079),(ce0863,cq0008),(ce0864,cq0004),(ce0209,cq0016),(ce0361,cq0028),(ce0210,cq0034)]

private def clearedChunk0342 : Poly :=
  [(ce0362,cq0021),(ce0211,cq0048),(ce0865,cq0006),(ce0363,cq0055),(ce0364,cq0014),(ce0866,cq0039),(ce0559,cq0072),(ce0867,cq0146),(ce0868,cq0024),(ce0869,cq0001),(ce0213,cq0058),(ce0366,cq0039),(ce0214,cq0117),(ce0367,cq0031),(ce0215,cq0026),(ce0368,cq0150),(ce0369,cq0017),(ce0560,cq0151),(ce0870,cq0008),(ce0217,cq0050),(ce0218,cq0032),(ce0372,cq0012),(ce0373,cq0119),(ce0561,cq0013),(ce0871,cq0014),(ce0872,cq0006),(ce0220,cq0028),(ce0374,cq0018),(ce0873,cq0039),(ce0874,cq0007),(ce0875,cq0012),(ce0876,cq0106),(ce0877,cq0002),(ce0130,cq0012),(ce0131,cq0041),(ce0575,cq0039),(ce0375,cq0141),(ce0878,cq0015),(ce0691,cq0102),(ce0879,cq0105),(ce0880,cq0006),(ce0881,cq0005),(ce0287,cq0036),(ce0134,cq0015),(ce0288,cq0058),(ce0135,cq0044),(ce0289,cq0023),(ce0579,cq0007),(ce0376,cq0032),(ce0692,cq0039),(ce0882,cq0012),(ce0693,cq0037),(ce0883,cq0106),(ce0884,cq0012),(ce0885,cq0002),(ce0291,cq0029),(ce0138,cq0012),(ce0292,cq0064),(ce0139,cq0037),(ce0293,cq0067),(ce0377,cq0152),(ce0697,cq0028),(ce0698,cq0048),(ce0886,cq0006)]

private def clearedChunk0343 : Poly :=
  [(ce0295,cq0021),(ce0296,cq0069),(ce0378,cq0039),(ce0702,cq0025),(ce0887,cq0017),(ce0703,cq0039),(ce0888,cq0007),(ce0298,cq0015),(ce0706,cq0016),(ce0708,cq0012),(ce0889,cq0017),(ce0890,cq0016),(ce0891,cq0153),(ce0892,cq0008),(ce0380,cq0016),(ce0381,cq0087),(ce0893,cq0036),(ce0382,cq0154),(ce0894,cq0092),(ce0562,cq0155),(ce0895,cq0033),(ce0896,cq0008),(ce0897,cq0024),(ce0226,cq0016),(ce0385,cq0058),(ce0227,cq0034),(ce0386,cq0113),(ce0228,cq0048),(ce0898,cq0049),(ce0387,cq0156),(ce0388,cq0014),(ce0899,cq0037),(ce0563,cq0137),(ce0900,cq0157),(ce0901,cq0024),(ce0902,cq0008),(ce0230,cq0055),(ce0390,cq0050),(ce0231,cq0083),(ce0391,cq0083),(ce0232,cq0046),(ce0903,cq0012),(ce0392,cq0158),(ce0393,cq0017),(ce0904,cq0013),(ce0564,cq0159),(ce0905,cq0006),(ce0906,cq0008),(ce0234,cq0077),(ce0395,cq0028),(ce0235,cq0056),(ce0396,cq0034),(ce0397,cq0120),(ce0565,cq0035),(ce0907,cq0014),(ce0908,cq0012),(ce0237,cq0037),(ce0400,cq0021),(ce0566,cq0006),(ce0909,cq0028),(ce0910,cq0007),(ce0821,cq0039),(ce0911,cq0012),(ce0912,cq0028)]

private def clearedChunk0344 : Poly :=
  [(ce0913,cq0036),(ce0914,cq0097),(ce0915,cq0006),(ce0145,cq0036),(ce0146,cq0022),(ce0587,cq0035),(ce0401,cq0067),(ce0916,cq0052),(ce0711,cq0080),(ce0917,cq0076),(ce0918,cq0014),(ce0919,cq0012),(ce0304,cq0034),(ce0149,cq0029),(ce0305,cq0077),(ce0150,cq0160),(ce0306,cq0087),(ce0591,cq0041),(ce0402,cq0161),(ce0712,cq0013),(ce0920,cq0025),(ce0713,cq0022),(ce0921,cq0100),(ce0922,cq0017),(ce0923,cq0006),(ce0308,cq0083),(ce0153,cq0021),(ce0309,cq0162),(ce0154,cq0163),(ce0310,cq0083),(ce0595,cq0039),(ce0403,cq0164),(ce0717,cq0016),(ce0924,cq0017),(ce0718,cq0120),(ce0925,cq0007),(ce0926,cq0014),(ce0312,cq0056),(ce0157,cq0015),(ce0313,cq0114),(ce0404,cq0050),(ce0722,cq0165),(ce0723,cq0082),(ce0724,cq0013),(ce0927,cq0013),(ce0315,cq0021),(ce0727,cq0022),(ce0928,cq0007),(ce0729,cq0018),(ce0929,cq0006),(ce0827,cq0012),(ce0732,cq0039),(ce0930,cq0017),(ce0931,cq0016),(ce0932,cq0153),(ce0933,cq0008),(ce0407,cq0016),(ce0408,cq0082),(ce0934,cq0023),(ce0409,cq0080),(ce0935,cq0044),(ce0567,cq0145),(ce0936,cq0072),(ce0937,cq0001)]

private def clearedChunk0345 : Poly :=
  [(ce0938,cq0024),(ce0243,cq0039),(ce0412,cq0055),(ce0244,cq0015),(ce0413,cq0113),(ce0245,cq0105),(ce0939,cq0034),(ce0414,cq0030),(ce0415,cq0005),(ce0940,cq0046),(ce0568,cq0027),(ce0941,cq0166),(ce0942,cq0004),(ce0943,cq0008),(ce0247,cq0041),(ce0417,cq0077),(ce0248,cq0025),(ce0418,cq0122),(ce0249,cq0100),(ce0944,cq0018),(ce0419,cq0167),(ce0420,cq0006),(ce0945,cq0041),(ce0569,cq0168),(ce0946,cq0012),(ce0947,cq0001),(ce0251,cq0037),(ce0422,cq0037),(ce0252,cq0051),(ce0423,cq0029),(ce0424,cq0040),(ce0948,cq0006),(ce0570,cq0019),(ce0949,cq0005),(ce0950,cq0007),(ce0951,cq0006),(ce0254,cq0041),(ce0426,cq0039),(ce0427,cq0023),(ce0571,cq0017),(ce0952,cq0039),(ce0953,cq0007),(ce0954,cq0039),(ce0955,cq0012),(ce0956,cq0016),(ce0957,cq0034),(ce0958,cq0048),(ce0959,cq0014),(ce0162,cq0034),(ce0163,cq0069),(ce0602,cq0044),(ce0428,cq0132),(ce0960,cq0169),(ce0734,cq0041),(ce0961,cq0044),(ce0962,cq0006),(ce0963,cq0017),(ce0321,cq0036),(ce0166,cq0083),(ce0322,cq0058),(ce0167,cq0170),(ce0323,cq0023),(ce0606,cq0046),(ce0429,cq0144)]

private def clearedChunk0346 : Poly :=
  [(ce0735,cq0039),(ce0964,cq0110),(ce0736,cq0046),(ce0965,cq0154),(ce0966,cq0012),(ce0967,cq0014),(ce0325,cq0059),(ce0170,cq0056),(ce0326,cq0171),(ce0171,cq0170),(ce0327,cq0075),(ce0610,cq0041),(ce0430,cq0161),(ce0740,cq0028),(ce0968,cq0031),(ce0741,cq0050),(ce0969,cq0013),(ce0970,cq0006),(ce0329,cq0083),(ce0174,cq0021),(ce0330,cq0160),(ce0431,cq0121),(ce0745,cq0067),(ce0971,cq0007),(ce0746,cq0052),(ce0747,cq0039),(ce0972,cq0006),(ce0973,cq0013),(ce0332,cq0029),(ce0432,cq0012),(ce0750,cq0030),(ce0752,cq0028),(ce0753,cq0018),(ce0974,cq0012),(ce0755,cq0015),(ce0757,cq0028),(ce0975,cq0006),(ce0976,cq0039),(ce0977,cq0146),(ce0978,cq0001),(ce0979,cq0039),(ce0980,cq0015),(ce0981,cq0015),(ce0982,cq0105),(ce0983,cq0100),(ce0984,cq0005),(ce0985,cq0038),(ce0986,cq0004),(ce0987,cq0041),(ce0988,cq0025),(ce0989,cq0018),(ce0990,cq0100),(ce0991,cq0019),(ce0992,cq0006),(ce0993,cq0094),(ce0994,cq0001),(ce0995,cq0037),(ce0996,cq0051),(ce0997,cq0015),(ce0998,cq0040),(ce0999,cq0097),(ce1000,cq0005),(ce1001,cq0006),(ce1002,cq0041)]

private def clearedChunk0347 : Poly :=
  [(ce1003,cq0023),(ce1004,cq0006),(ce1005,cq0039),(ce1006,cq0007),(ce1007,cq0039),(ce1008,cq0012),(ce1009,cq0028),(ce1010,cq0036),(ce1011,cq0097),(ce1012,cq0006),(ce0836,cq0036),(ce0759,cq0026),(ce1013,cq0050),(ce0760,cq0034),(ce1014,cq0172),(ce0761,cq0101),(ce1015,cq0088),(ce1016,cq0002),(ce1017,cq0012),(ce0762,cq0012),(ce0838,cq0059),(ce0763,cq0028),(ce0764,cq0173),(ce0765,cq0079),(ce1018,cq0044),(ce0766,cq0169),(ce1019,cq0004),(ce1020,cq0059),(ce0767,cq0048),(ce1021,cq0076),(ce1022,cq0005),(ce1023,cq0006),(ce0768,cq0036),(ce0840,cq0083),(ce0769,cq0050),(ce0770,cq0114),(ce0771,cq0049),(ce1024,cq0035),(ce0772,cq0110),(ce1025,cq0007),(ce1026,cq0082),(ce0773,cq0174),(ce1027,cq0013),(ce1028,cq0002),(ce0774,cq0034),(ce0842,cq0029),(ce0775,cq0044),(ce0776,cq0104),(ce0777,cq0027),(ce1029,cq0039),(ce0778,cq0031),(ce1030,cq0004),(ce1031,cq0012),(ce1032,cq0007),(ce0779,cq0036),(ce0844,cq0015),(ce0780,cq0035),(ce0781,cq0097),(ce1033,cq0012),(ce1034,cq0006),(ce0782,cq0012),(ce1035,cq0039),(ce1036,cq0007),(ce1037,cq0012)]

private def clearedChunk0348 : Poly :=
  [(ce1038,cq0106),(ce1039,cq0002),(ce1040,cq0012),(ce1041,cq0028),(ce1042,cq0028),(ce1043,cq0079),(ce1044,cq0049),(ce1045,cq0004),(ce1046,cq0081),(ce1047,cq0005),(ce1048,cq0036),(ce1049,cq0050),(ce1050,cq0016),(ce1051,cq0049),(ce1052,cq0042),(ce1053,cq0007),(ce1054,cq0101),(ce1055,cq0002),(ce1056,cq0034),(ce1057,cq0044),(ce1058,cq0028),(ce1059,cq0027),(ce1060,cq0053),(ce1061,cq0004),(ce1062,cq0007),(ce1063,cq0036),(ce1064,cq0035),(ce1065,cq0007),(ce1066,cq0012),(ce1067,cq0006),(ce1068,cq0012),(ce1069,cq0039)]

private def clearedChunk0349 : Poly :=
  [(ce1294,cq0006),(ce1295,cq0024),(ce1296,cq0010),(ce1399,cq0000),(ce0785,cq0012),(ce1297,cq0013),(ce1298,cq0014),(ce1400,cq0001),(ce0788,cq0006),(ce1299,cq0024),(ce1300,cq0010),(ce1401,cq0000),(ce1301,cq0007),(ce1302,cq0014),(ce1303,cq0008),(ce1402,cq0003),(ce0680,cq0039),(ce0681,cq0017),(ce1304,cq0024),(ce1403,cq0002),(ce0684,cq0007),(ce0685,cq0014),(ce1305,cq0008),(ce1404,cq0003),(ce0206,cq0006),(ce0207,cq0024),(ce0359,cq0010),(ce1405,cq0000),(ce1089,cq0017),(ce0210,cq0012),(ce1090,cq0043),(ce0211,cq0013),(ce1306,cq0093),(ce0364,cq0014),(ce1406,cq0011),(ce1407,cq0001),(ce0797,cq0036),(ce0214,cq0006),(ce1094,cq0076),(ce0215,cq0024),(ce1307,cq0053),(ce0369,cq0010),(ce1408,cq0008),(ce1409,cq0000),(ce0800,cq0049),(ce1098,cq0078),(ce1308,cq0094),(ce1410,cq0011),(ce0803,cq0012),(ce1309,cq0039),(ce1411,cq0005),(ce0284,cq0007),(ce0285,cq0014),(ce1310,cq0008),(ce1412,cq0003),(ce1105,cq0028),(ce0288,cq0039),(ce1106,cq0018),(ce0289,cq0017),(ce1311,cq0013),(ce0692,cq0024),(ce1413,cq0005),(ce1414,cq0002),(ce0695,cq0035)]

private def clearedChunk0350 : Poly :=
  [(ce0292,cq0007),(ce0696,cq0025),(ce0293,cq0014),(ce1312,cq0040),(ce0697,cq0008),(ce1415,cq0006),(ce1416,cq0003),(ce0700,cq0041),(ce0701,cq0023),(ce1313,cq0028),(ce1417,cq0005),(ce0705,cq0039),(ce0707,cq0012),(ce1418,cq0004),(ce0223,cq0017),(ce0224,cq0043),(ce0383,cq0093),(ce1419,cq0011),(ce1119,cq0017),(ce0227,cq0036),(ce1120,cq0043),(ce0228,cq0076),(ce1195,cq0093),(ce0388,cq0053),(ce1420,cq0011),(ce1421,cq0008),(ce0812,cq0023),(ce0231,cq0049),(ce1124,cq0088),(ce0232,cq0078),(ce1197,cq0095),(ce0393,cq0094),(ce1422,cq0008),(ce1423,cq0011),(ce0815,cq0034),(ce0235,cq0012),(ce1128,cq0088),(ce0397,cq0039),(ce1199,cq0096),(ce0907,cq0005),(ce1424,cq0011),(ce0818,cq0018),(ce1314,cq0097),(ce1425,cq0006),(ce1315,cq0006),(ce1426,cq0004),(ce0301,cq0028),(ce0302,cq0018),(ce1316,cq0013),(ce1427,cq0005),(ce1136,cq0016),(ce0305,cq0035),(ce1137,cq0042),(ce0306,cq0025),(ce1202,cq0043),(ce0712,cq0040),(ce1428,cq0010),(ce1429,cq0006),(ce0715,cq0044),(ce0309,cq0041),(ce0716,cq0032),(ce0310,cq0023),(ce1204,cq0045),(ce0717,cq0028)]

private def clearedChunk0351 : Poly :=
  [(ce1430,cq0014),(ce1431,cq0005),(ce0720,cq0046),(ce0313,cq0039),(ce0721,cq0047),(ce0722,cq0012),(ce1206,cq0048),(ce0724,cq0004),(ce1432,cq0010),(ce0726,cq0041),(ce0728,cq0049),(ce1433,cq0024),(ce0731,cq0007),(ce1434,cq0005),(ce0240,cq0017),(ce0241,cq0043),(ce0410,cq0093),(ce1435,cq0011),(ce1151,cq0006),(ce0244,cq0023),(ce1152,cq0024),(ce0245,cq0088),(ce1209,cq0010),(ce0415,cq0095),(ce1436,cq0000),(ce1437,cq0008),(ce1154,cq0015),(ce0248,cq0034),(ce1155,cq0097),(ce0249,cq0088),(ce1214,cq0012),(ce0420,cq0096),(ce1438,cq0001),(ce1439,cq0011),(ce1157,cq0018),(ce0252,cq0018),(ce1158,cq0016),(ce0424,cq0097),(ce1219,cq0098),(ce0949,cq0006),(ce1440,cq0000),(ce1160,cq0015),(ce0427,cq0006),(ce1223,cq0013),(ce0952,cq0004),(ce1441,cq0005),(ce1317,cq0006),(ce1442,cq0004),(ce0318,cq0016),(ce0319,cq0042),(ce1318,cq0043),(ce1443,cq0010),(ce1163,cq0028),(ce0322,cq0044),(ce1164,cq0018),(ce0323,cq0032),(ce1230,cq0013),(ce0735,cq0045),(ce1444,cq0005),(ce1445,cq0014),(ce0738,cq0050),(ce0326,cq0046),(ce0739,cq0051),(ce0327,cq0047)]

private def clearedChunk0352 : Poly :=
  [(ce1232,cq0048),(ce0740,cq0048),(ce1446,cq0006),(ce1447,cq0010),(ce0743,cq0044),(ce0330,cq0041),(ce0744,cq0052),(ce0745,cq0049),(ce1234,cq0016),(ce0747,cq0024),(ce1448,cq0005),(ce0749,cq0035),(ce0750,cq0007),(ce0751,cq0036),(ce0753,cq0005),(ce1449,cq0024),(ce0756,cq0039),(ce1450,cq0006),(ce1319,cq0006),(ce1320,cq0024),(ce1321,cq0010),(ce1451,cq0000),(ce1322,cq0015),(ce1323,cq0097),(ce1324,cq0012),(ce1452,cq0001),(ce1325,cq0018),(ce1326,cq0016),(ce1327,cq0098),(ce1453,cq0000),(ce1328,cq0015),(ce1329,cq0013),(ce1454,cq0005),(ce1330,cq0006),(ce1455,cq0004),(ce1331,cq0028),(ce1332,cq0018),(ce1333,cq0013),(ce1456,cq0005),(ce1178,cq0007),(ce0763,cq0050),(ce1179,cq0014),(ce0765,cq0051),(ce1255,cq0008),(ce1019,cq0048),(ce1457,cq0003),(ce1458,cq0006),(ce1181,cq0028),(ce0769,cq0044),(ce1182,cq0053),(ce0771,cq0052),(ce1260,cq0039),(ce1025,cq0016),(ce1459,cq0002),(ce1460,cq0005),(ce1184,cq0016),(ce0775,cq0035),(ce1185,cq0018),(ce0777,cq0036),(ce1265,cq0054),(ce1030,cq0024),(ce1461,cq0003),(ce1187,cq0028),(ce0780,cq0039)]

private def clearedChunk0353 : Poly :=
  [(ce1269,cq0017),(ce1033,cq0006),(ce1462,cq0004),(ce1273,cq0007),(ce1463,cq0005),(ce1334,cq0007),(ce1335,cq0014),(ce1336,cq0008),(ce1464,cq0003),(ce1337,cq0028),(ce1338,cq0053),(ce1339,cq0039),(ce1465,cq0002),(ce1340,cq0016),(ce1341,cq0018),(ce1342,cq0054),(ce1466,cq0003),(ce1343,cq0028),(ce1344,cq0017),(ce1467,cq0004),(ce1345,cq0007),(ce1468,cq0005)]

private def clearedChunk0354 : Poly :=
  [(ce0180,cq0005),(ce0333,cq0004),(ce1469,cq0003),(ce0184,cq0006),(ce0334,cq0007),(ce1470,cq0002),(ce0188,cq0005),(ce0335,cq0004),(ce1471,cq0003),(ce0258,cq0004),(ce1472,cq0005),(ce1473,cq0000),(ce0262,cq0007),(ce1474,cq0006),(ce1475,cq0001),(ce0266,cq0004),(ce1476,cq0005),(ce1477,cq0000),(ce1478,cq0005),(ce1479,cq0004),(ce1480,cq0003),(ce0192,cq0012),(ce0339,cq0006),(ce0340,cq0039),(ce0555,cq0007),(ce1481,cq0005),(ce0846,cq0002),(ce0195,cq0007),(ce0196,cq0018),(ce0344,cq0005),(ce0345,cq0112),(ce0556,cq0004),(ce1482,cq0006),(ce0847,cq0003),(ce0199,cq0039),(ce0200,cq0018),(ce0350,cq0081),(ce1483,cq0005),(ce0203,cq0007),(ce0351,cq0012),(ce0849,cq0008),(ce1484,cq0004),(ce1485,cq0005),(ce1486,cq0000),(ce0270,cq0105),(ce0352,cq0007),(ce1397,cq0079),(ce0850,cq0006),(ce1487,cq0175),(ce0851,cq0001),(ce0273,cq0006),(ce0274,cq0100),(ce0353,cq0004),(ce0678,cq0157),(ce0852,cq0005),(ce1488,cq0106),(ce0853,cq0000),(ce0277,cq0012),(ce0278,cq0040),(ce0682,cq0015),(ce1489,cq0175),(ce0281,cq0006),(ce0686,cq0039),(ce0687,cq0010)]

private def clearedChunk0355 : Poly :=
  [(ce1490,cq0012),(ce1491,cq0039),(ce1492,cq0005),(ce0357,cq0007),(ce0207,cq0017),(ce0358,cq0018),(ce0359,cq0013),(ce0558,cq0112),(ce1405,cq0010),(ce0863,cq0006),(ce0210,cq0013),(ce0362,cq0039),(ce0211,cq0034),(ce0363,cq0018),(ce0364,cq0176),(ce0559,cq0081),(ce1407,cq0014),(ce0868,cq0005),(ce0214,cq0041),(ce0367,cq0007),(ce0215,cq0152),(ce0368,cq0012),(ce0369,cq0048),(ce0560,cq0008),(ce1409,cq0010),(ce0218,cq0100),(ce0373,cq0042),(ce0871,cq0099),(ce0374,cq0039),(ce0873,cq0014),(ce1493,cq0105),(ce1494,cq0079),(ce1495,cq0175),(ce0131,cq0006),(ce0285,cq0097),(ce0375,cq0100),(ce1310,cq0053),(ce0691,cq0157),(ce1412,cq0106),(ce0880,cq0106),(ce0288,cq0015),(ce0135,cq0012),(ce0289,cq0044),(ce0376,cq0040),(ce0692,cq0082),(ce0693,cq0015),(ce1414,cq0105),(ce0884,cq0175),(ce0292,cq0023),(ce0139,cq0006),(ce0293,cq0177),(ce0377,cq0039),(ce0697,cq0031),(ce0698,cq0010),(ce1416,cq0106),(ce0296,cq0036),(ce0702,cq0076),(ce0703,cq0017),(ce0706,cq0012),(ce0708,cq0024),(ce1496,cq0017),(ce1497,cq0013),(ce1498,cq0010),(ce0381,cq0013)]

private def clearedChunk0356 : Poly :=
  [(ce0224,cq0012),(ce0382,cq0034),(ce0383,cq0039),(ce0562,cq0176),(ce1419,cq0005),(ce0896,cq0014),(ce0227,cq0013),(ce0386,cq0041),(ce0228,cq0023),(ce0387,cq0152),(ce0388,cq0178),(ce0563,cq0048),(ce1421,cq0006),(ce0901,cq0010),(ce0231,cq0035),(ce0391,cq0100),(ce0232,cq0068),(ce0392,cq0042),(ce0393,cq0040),(ce0564,cq0099),(ce1423,cq0005),(ce0235,cq0037),(ce0396,cq0039),(ce0397,cq0034),(ce0565,cq0014),(ce0907,cq0099),(ce0400,cq0016),(ce0909,cq0017),(ce0911,cq0007),(ce1499,cq0097),(ce1500,cq0053),(ce1501,cq0106),(ce0146,cq0015),(ce0302,cq0097),(ce0401,cq0044),(ce1316,cq0053),(ce0711,cq0082),(ce1427,cq0106),(ce0918,cq0105),(ce0305,cq0018),(ce0150,cq0023),(ce0306,cq0022),(ce0402,cq0177),(ce0712,cq0140),(ce0713,cq0031),(ce1429,cq0105),(ce0922,cq0106),(ce0309,cq0051),(ce0154,cq0036),(ce0310,cq0179),(ce0403,cq0076),(ce0717,cq0025),(ce0718,cq0017),(ce1431,cq0106),(ce0313,cq0052),(ce0404,cq0012),(ce0722,cq0090),(ce0723,cq0024),(ce0724,cq0020),(ce0727,cq0036),(ce0729,cq0043),(ce0732,cq0006),(ce1502,cq0012),(ce1503,cq0039)]

private def clearedChunk0357 : Poly :=
  [(ce1504,cq0005),(ce0408,cq0013),(ce0241,cq0005),(ce0409,cq0023),(ce0410,cq0004),(ce0567,cq0178),(ce1435,cq0003),(ce0937,cq0006),(ce0244,cq0007),(ce0413,cq0035),(ce0245,cq0017),(ce0414,cq0068),(ce0415,cq0054),(ce0568,cq0040),(ce1437,cq0002),(ce0942,cq0005),(ce0248,cq0028),(ce0418,cq0037),(ce0249,cq0018),(ce0419,cq0034),(ce0420,cq0039),(ce0569,cq0099),(ce1439,cq0003),(ce0252,cq0016),(ce0423,cq0016),(ce0424,cq0053),(ce0570,cq0017),(ce0949,cq0008),(ce0427,cq0028),(ce0571,cq0007),(ce0952,cq0014),(ce0955,cq0007),(ce1505,cq0097),(ce1506,cq0053),(ce1507,cq0106),(ce0163,cq0018),(ce0319,cq0105),(ce0428,cq0022),(ce1318,cq0079),(ce0734,cq0140),(ce1443,cq0175),(ce0962,cq0105),(ce0322,cq0015),(ce0167,cq0051),(ce0323,cq0088),(ce0429,cq0179),(ce0735,cq0036),(ce0736,cq0025),(ce1445,cq0106),(ce0966,cq0106),(ce0326,cq0025),(ce0171,cq0052),(ce0327,cq0180),(ce0430,cq0090),(ce0740,cq0033),(ce0741,cq0020),(ce1447,cq0175),(ce0330,cq0051),(ce0431,cq0036),(ce0745,cq0026),(ce0746,cq0043),(ce0747,cq0017),(ce0750,cq0023),(ce0752,cq0006)]

private def clearedChunk0358 : Poly :=
  [(ce0753,cq0043),(ce0757,cq0012),(ce1508,cq0005),(ce1509,cq0004),(ce1510,cq0003),(ce0980,cq0007),(ce0982,cq0017),(ce0984,cq0054),(ce1511,cq0002),(ce0988,cq0028),(ce0990,cq0018),(ce0992,cq0039),(ce1512,cq0003),(ce0996,cq0016),(ce0998,cq0053),(ce1000,cq0008),(ce1003,cq0028),(ce1005,cq0014),(ce1008,cq0007),(ce1513,cq0105),(ce1514,cq0079),(ce1515,cq0175),(ce0759,cq0015),(ce1332,cq0004),(ce0760,cq0088),(ce1333,cq0005),(ce0761,cq0036),(ce1456,cq0000),(ce1016,cq0106),(ce0763,cq0006),(ce0764,cq0025),(ce0765,cq0013),(ce0766,cq0180),(ce1019,cq0098),(ce0767,cq0033),(ce1458,cq0001),(ce1022,cq0175),(ce0769,cq0015),(ce0770,cq0051),(ce0771,cq0016),(ce0772,cq0026),(ce1025,cq0012),(ce0773,cq0017),(ce1460,cq0000),(ce0775,cq0018),(ce0776,cq0023),(ce0777,cq0097),(ce0778,cq0043),(ce1030,cq0010),(ce0780,cq0015),(ce0781,cq0012),(ce1033,cq0024),(ce1035,cq0006),(ce1516,cq0004),(ce1517,cq0005),(ce1518,cq0000),(ce1041,cq0006),(ce1043,cq0013),(ce1045,cq0098),(ce1519,cq0001),(ce1049,cq0015),(ce1051,cq0016),(ce1053,cq0012),(ce1520,cq0000)]

private def clearedChunk0359 : Poly :=
  [(ce1057,cq0018),(ce1059,cq0097),(ce1061,cq0010),(ce1064,cq0015),(ce1066,cq0024),(ce1069,cq0006)]

private def clearedChunk0360 : Poly :=
  [(ce0192,cq0006),(ce0340,cq0007),(ce1481,cq0002),(ce0196,cq0012),(ce0345,cq0039),(ce1482,cq0005),(ce0200,cq0006),(ce0350,cq0007),(ce1483,cq0002),(ce0270,cq0007),(ce1397,cq0006),(ce1487,cq0001),(ce0274,cq0039),(ce0678,cq0012),(ce1488,cq0004),(ce0278,cq0007),(ce0682,cq0006),(ce1489,cq0001),(ce1490,cq0006),(ce1491,cq0007),(ce1492,cq0002),(ce0207,cq0017),(ce0358,cq0012),(ce0359,cq0013),(ce0558,cq0039),(ce1405,cq0010),(ce0863,cq0005),(ce0211,cq0036),(ce0363,cq0006),(ce0364,cq0100),(ce0559,cq0007),(ce1407,cq0014),(ce0868,cq0002),(ce0215,cq0049),(ce0369,cq0097),(ce1409,cq0010),(ce0373,cq0012),(ce0871,cq0007),(ce1493,cq0007),(ce1494,cq0006),(ce1495,cq0001),(ce0285,cq0028),(ce0375,cq0039),(ce1310,cq0015),(ce0691,cq0012),(ce1412,cq0007),(ce0880,cq0004),(ce0289,cq0035),(ce0376,cq0007),(ce0692,cq0042),(ce0693,cq0006),(ce1414,cq0039),(ce0884,cq0001),(ce0293,cq0041),(ce0697,cq0018),(ce1416,cq0007),(ce0702,cq0039),(ce0703,cq0006),(ce1496,cq0017),(ce1497,cq0013),(ce1498,cq0010),(ce0224,cq0017),(ce0382,cq0036),(ce0383,cq0013)]

private def clearedChunk0361 : Poly :=
  [(ce0562,cq0100),(ce1419,cq0010),(ce0896,cq0014),(ce0228,cq0023),(ce0387,cq0049),(ce0388,cq0041),(ce0563,cq0097),(ce1421,cq0014),(ce0901,cq0010),(ce0232,cq0034),(ce0392,cq0012),(ce0393,cq0100),(ce0564,cq0007),(ce1423,cq0010),(ce0397,cq0018),(ce0907,cq0039),(ce0909,cq0006),(ce1499,cq0028),(ce1500,cq0015),(ce1501,cq0007),(ce0302,cq0016),(ce0401,cq0035),(ce1316,cq0018),(ce0711,cq0042),(ce1427,cq0024),(ce0918,cq0039),(ce0306,cq0044),(ce0402,cq0041),(ce0712,cq0087),(ce0713,cq0018),(ce1429,cq0013),(ce0922,cq0007),(ce0310,cq0046),(ce0403,cq0039),(ce0717,cq0034),(ce0718,cq0006),(ce1431,cq0024),(ce0722,cq0041),(ce0724,cq0017),(ce0729,cq0007),(ce1502,cq0017),(ce1503,cq0013),(ce1504,cq0010),(ce0241,cq0006),(ce0409,cq0023),(ce0410,cq0007),(ce0567,cq0041),(ce1435,cq0002),(ce0937,cq0014),(ce0245,cq0015),(ce0414,cq0034),(ce0415,cq0013),(ce0568,cq0100),(ce1437,cq0005),(ce0942,cq0010),(ce0249,cq0018),(ce0419,cq0018),(ce0420,cq0013),(ce0569,cq0039),(ce1439,cq0002),(ce0424,cq0015),(ce0570,cq0006),(ce0949,cq0007),(ce0952,cq0006)]

private def clearedChunk0362 : Poly :=
  [(ce1505,cq0016),(ce1506,cq0018),(ce1507,cq0024),(ce0319,cq0028),(ce0428,cq0044),(ce1318,cq0015),(ce0734,cq0087),(ce1443,cq0007),(ce0962,cq0013),(ce0323,cq0050),(ce0429,cq0046),(ce0735,cq0031),(ce0736,cq0034),(ce1445,cq0039),(ce0966,cq0024),(ce0327,cq0044),(ce0430,cq0041),(ce0740,cq0023),(ce0741,cq0017),(ce1447,cq0007),(ce0745,cq0035),(ce0746,cq0007),(ce0747,cq0017),(ce0753,cq0039),(ce1508,cq0006),(ce1509,cq0007),(ce1510,cq0002),(ce0982,cq0015),(ce0984,cq0013),(ce1511,cq0005),(ce0990,cq0018),(ce0992,cq0013),(ce1512,cq0002),(ce0998,cq0015),(ce1000,cq0007),(ce1005,cq0006),(ce1513,cq0028),(ce1514,cq0015),(ce1515,cq0007),(ce1332,cq0007),(ce0760,cq0050),(ce1333,cq0006),(ce0761,cq0031),(ce1456,cq0001),(ce1016,cq0039),(ce0765,cq0028),(ce0766,cq0044),(ce1019,cq0017),(ce0767,cq0023),(ce1458,cq0004),(ce1022,cq0007),(ce0771,cq0016),(ce0772,cq0035),(ce1025,cq0017),(ce0773,cq0017),(ce1460,cq0001),(ce0777,cq0028),(ce0778,cq0039),(ce1030,cq0006),(ce1033,cq0007),(ce1516,cq0007),(ce1517,cq0006),(ce1518,cq0001),(ce1043,cq0028)]

private def clearedChunk0363 : Poly :=
  [(ce1045,cq0017),(ce1519,cq0004),(ce1051,cq0016),(ce1053,cq0017),(ce1520,cq0001),(ce1059,cq0028),(ce1061,cq0006),(ce1066,cq0007)]

private def clearedChunk0364 : Poly :=
  [(ce0195,cq0006),(ce0196,cq0007),(ce0345,cq0002),(ce0199,cq0012),(ce0200,cq0039),(ce0350,cq0005),(ce0203,cq0006),(ce0351,cq0007),(ce0849,cq0002),(ce0273,cq0007),(ce0274,cq0006),(ce0678,cq0001),(ce0277,cq0039),(ce0278,cq0012),(ce0682,cq0004),(ce0281,cq0007),(ce0686,cq0006),(ce0687,cq0001),(ce0357,cq0006),(ce0358,cq0007),(ce0558,cq0002),(ce0210,cq0017),(ce0362,cq0012),(ce0211,cq0013),(ce0363,cq0039),(ce0364,cq0010),(ce0559,cq0005),(ce0214,cq0036),(ce0367,cq0006),(ce0215,cq0100),(ce0368,cq0007),(ce0369,cq0014),(ce0560,cq0002),(ce0218,cq0049),(ce0373,cq0097),(ce0871,cq0010),(ce0374,cq0012),(ce0873,cq0007),(ce0131,cq0007),(ce0375,cq0006),(ce0691,cq0001),(ce0288,cq0028),(ce0135,cq0039),(ce0289,cq0015),(ce0376,cq0012),(ce0692,cq0007),(ce0693,cq0004),(ce0292,cq0035),(ce0139,cq0007),(ce0293,cq0042),(ce0377,cq0006),(ce0697,cq0039),(ce0698,cq0001),(ce0296,cq0041),(ce0702,cq0018),(ce0703,cq0007),(ce0706,cq0039),(ce0708,cq0006),(ce0381,cq0017),(ce0382,cq0013),(ce0562,cq0010),(ce0227,cq0017),(ce0386,cq0036),(ce0228,cq0013)]

private def clearedChunk0365 : Poly :=
  [(ce0387,cq0100),(ce0388,cq0010),(ce0563,cq0014),(ce0231,cq0023),(ce0391,cq0049),(ce0232,cq0041),(ce0392,cq0097),(ce0393,cq0014),(ce0564,cq0010),(ce0235,cq0034),(ce0396,cq0012),(ce0397,cq0100),(ce0565,cq0007),(ce0907,cq0010),(ce0400,cq0018),(ce0909,cq0039),(ce0911,cq0006),(ce0146,cq0028),(ce0401,cq0015),(ce0711,cq0007),(ce0305,cq0016),(ce0150,cq0035),(ce0306,cq0018),(ce0402,cq0042),(ce0712,cq0024),(ce0713,cq0039),(ce0309,cq0044),(ce0154,cq0041),(ce0310,cq0087),(ce0403,cq0018),(ce0717,cq0013),(ce0718,cq0007),(ce0313,cq0046),(ce0404,cq0039),(ce0722,cq0034),(ce0723,cq0006),(ce0724,cq0024),(ce0727,cq0041),(ce0729,cq0017),(ce0732,cq0007),(ce0408,cq0017),(ce0409,cq0013),(ce0567,cq0010),(ce0244,cq0006),(ce0413,cq0023),(ce0245,cq0007),(ce0414,cq0041),(ce0415,cq0002),(ce0568,cq0014),(ce0248,cq0015),(ce0418,cq0034),(ce0249,cq0013),(ce0419,cq0100),(ce0420,cq0005),(ce0569,cq0010),(ce0252,cq0018),(ce0423,cq0018),(ce0424,cq0013),(ce0570,cq0039),(ce0949,cq0002),(ce0427,cq0015),(ce0571,cq0006),(ce0952,cq0007),(ce0955,cq0006)]

private def clearedChunk0366 : Poly :=
  [(ce0163,cq0016),(ce0428,cq0018),(ce0734,cq0024),(ce0322,cq0028),(ce0167,cq0044),(ce0323,cq0015),(ce0429,cq0087),(ce0735,cq0007),(ce0736,cq0013),(ce0326,cq0050),(ce0171,cq0046),(ce0327,cq0031),(ce0430,cq0034),(ce0740,cq0039),(ce0741,cq0024),(ce0330,cq0044),(ce0431,cq0041),(ce0745,cq0023),(ce0746,cq0017),(ce0747,cq0007),(ce0750,cq0035),(ce0752,cq0007),(ce0753,cq0017),(ce0757,cq0039),(ce0980,cq0006),(ce0982,cq0007),(ce0984,cq0002),(ce0988,cq0015),(ce0990,cq0013),(ce0992,cq0005),(ce0996,cq0018),(ce0998,cq0013),(ce1000,cq0002),(ce1003,cq0015),(ce1005,cq0007),(ce1008,cq0006),(ce0759,cq0028),(ce0760,cq0015),(ce0761,cq0007),(ce0763,cq0007),(ce0764,cq0050),(ce0765,cq0006),(ce0766,cq0031),(ce1019,cq0001),(ce0767,cq0039),(ce0769,cq0028),(ce0770,cq0044),(ce0771,cq0017),(ce0772,cq0023),(ce1025,cq0004),(ce0773,cq0007),(ce0775,cq0016),(ce0776,cq0035),(ce0777,cq0017),(ce0778,cq0017),(ce1030,cq0001),(ce0780,cq0028),(ce0781,cq0039),(ce1033,cq0006),(ce1035,cq0007),(ce1041,cq0007),(ce1043,cq0006),(ce1045,cq0001),(ce1049,cq0028)]

private def clearedChunk0367 : Poly :=
  [(ce1051,cq0017),(ce1053,cq0004),(ce1057,cq0016),(ce1059,cq0017),(ce1061,cq0001),(ce1064,cq0028),(ce1066,cq0006),(ce1069,cq0007)]

private def clearedChunk0368 : Poly :=
  [(ce0357,cq0007),(ce0358,cq0006),(ce0558,cq0001),(ce0209,cq0012),(ce0210,cq0039),(ce0362,cq0039),(ce0211,cq0005),(ce0363,cq0012),(ce0559,cq0004),(ce0213,cq0015),(ce0214,cq0028),(ce0367,cq0007),(ce0215,cq0006),(ce0368,cq0006),(ce0560,cq0001),(ce0217,cq0012),(ce0218,cq0039),(ce0373,cq0005),(ce0131,cq0006),(ce0375,cq0007),(ce0691,cq0002),(ce0287,cq0039),(ce0288,cq0012),(ce0135,cq0012),(ce0289,cq0004),(ce0376,cq0039),(ce0693,cq0005),(ce0291,cq0028),(ce0292,cq0015),(ce0139,cq0006),(ce0293,cq0007),(ce0377,cq0007),(ce0698,cq0002),(ce0295,cq0039),(ce0296,cq0012),(ce0702,cq0004),(ce0889,cq0007),(ce0890,cq0006),(ce0891,cq0001),(ce0380,cq0012),(ce0381,cq0097),(ce0893,cq0007),(ce0382,cq0038),(ce0894,cq0006),(ce0562,cq0008),(ce0895,cq0001),(ce0226,cq0018),(ce0385,cq0012),(ce0227,cq0016),(ce0386,cq0035),(ce0228,cq0014),(ce0898,cq0006),(ce0387,cq0128),(ce0899,cq0007),(ce0563,cq0024),(ce0900,cq0002),(ce0230,cq0021),(ce0390,cq0039),(ce0231,cq0050),(ce0391,cq0097),(ce0232,cq0017),(ce0903,cq0006),(ce0392,cq0020),(ce0904,cq0007)]

private def clearedChunk0369 : Poly :=
  [(ce0564,cq0008),(ce0905,cq0002),(ce0234,cq0025),(ce0395,cq0039),(ce0235,cq0035),(ce0397,cq0014),(ce0565,cq0005),(ce0237,cq0015),(ce0400,cq0039),(ce0912,cq0006),(ce0913,cq0007),(ce0914,cq0002),(ce0145,cq0039),(ce0146,cq0018),(ce0587,cq0006),(ce0401,cq0043),(ce0916,cq0007),(ce0711,cq0006),(ce0917,cq0002),(ce0304,cq0041),(ce0149,cq0039),(ce0305,cq0036),(ce0150,cq0034),(ce0306,cq0039),(ce0591,cq0007),(ce0402,cq0080),(ce0920,cq0006),(ce0713,cq0012),(ce0921,cq0001),(ce0308,cq0055),(ce0153,cq0012),(ce0309,cq0051),(ce0154,cq0018),(ce0310,cq0028),(ce0595,cq0007),(ce0403,cq0102),(ce0924,cq0006),(ce0718,cq0006),(ce0925,cq0001),(ce0312,cq0058),(ce0157,cq0012),(ce0313,cq0034),(ce0722,cq0039),(ce0723,cq0004),(ce0315,cq0028),(ce0727,cq0012),(ce0930,cq0013),(ce1521,cq0006),(ce0931,cq0017),(ce1522,cq0007),(ce0932,cq0008),(ce1523,cq0002),(ce0407,cq0018),(ce1524,cq0039),(ce0408,cq0019),(ce0934,cq0028),(ce0409,cq0020),(ce1525,cq0012),(ce0935,cq0020),(ce0567,cq0008),(ce1526,cq0039),(ce0936,cq0007),(ce1527,cq0005),(ce0243,cq0018)]

private def clearedChunk0370 : Poly :=
  [(ce0412,cq0034),(ce0244,cq0016),(ce1528,cq0028),(ce0413,cq0055),(ce0245,cq0014),(ce0939,cq0017),(ce0414,cq0023),(ce1529,cq0006),(ce0940,cq0007),(ce0568,cq0024),(ce1530,cq0007),(ce0941,cq0002),(ce1531,cq0002),(ce0247,cq0029),(ce0417,cq0012),(ce0248,cq0058),(ce1532,cq0039),(ce0418,cq0037),(ce0249,cq0017),(ce0944,cq0018),(ce0419,cq0027),(ce0945,cq0081),(ce0569,cq0008),(ce0946,cq0005),(ce0251,cq0032),(ce0422,cq0041),(ce0252,cq0050),(ce0424,cq0014),(ce0948,cq0012),(ce0570,cq0006),(ce0950,cq0007),(ce0254,cq0034),(ce0426,cq0028),(ce0427,cq0028),(ce0571,cq0006),(ce0954,cq0012),(ce0956,cq0015),(ce1533,cq0007),(ce0957,cq0028),(ce1534,cq0006),(ce0958,cq0006),(ce1535,cq0001),(ce0162,cq0041),(ce0601,cq0012),(ce0163,cq0025),(ce0602,cq0053),(ce0428,cq0041),(ce1536,cq0039),(ce0960,cq0102),(ce0734,cq0014),(ce1537,cq0012),(ce0961,cq0146),(ce1538,cq0004),(ce0321,cq0037),(ce0166,cq0050),(ce0322,cq0034),(ce0605,cq0015),(ce0167,cq0117),(ce0323,cq0013),(ce0606,cq0028),(ce0429,cq0181),(ce1539,cq0007),(ce0964,cq0012),(ce0736,cq0017)]

private def clearedChunk0371 : Poly :=
  [(ce1540,cq0006),(ce0965,cq0004),(ce1541,cq0001),(ce0325,cq0060),(ce0326,cq0117),(ce0609,cq0012),(ce0171,cq0068),(ce0327,cq0016),(ce0610,cq0100),(ce0430,cq0076),(ce0968,cq0020),(ce0741,cq0014),(ce0969,cq0008),(ce0329,cq0064),(ce0174,cq0023),(ce0330,cq0032),(ce0745,cq0013),(ce0971,cq0039),(ce0746,cq0024),(ce0972,cq0006),(ce0332,cq0058),(ce0432,cq0015),(ce0750,cq0018),(ce0752,cq0007),(ce0755,cq0039),(ce0975,cq0013),(ce1542,cq0012),(ce0976,cq0017),(ce1543,cq0039),(ce0977,cq0008),(ce1544,cq0005),(ce0979,cq0018),(ce1545,cq0028),(ce0980,cq0100),(ce0981,cq0097),(ce0982,cq0079),(ce1546,cq0018),(ce0983,cq0018),(ce0984,cq0001),(ce1547,cq0097),(ce0985,cq0106),(ce1548,cq0006),(ce1353,cq0012),(ce0987,cq0051),(ce1322,cq0039),(ce1549,cq0037),(ce0988,cq0044),(ce1323,cq0005),(ce0989,cq0012),(ce0990,cq0095),(ce1550,cq0018),(ce0991,cq0012),(ce0992,cq0004),(ce1551,cq0028),(ce0993,cq0001),(ce1552,cq0005),(ce1355,cq0036),(ce0995,cq0021),(ce1325,cq0016),(ce1553,cq0037),(ce0996,cq0050),(ce1326,cq0006),(ce0997,cq0036),(ce0998,cq0038)]

private def clearedChunk0372 : Poly :=
  [(ce1554,cq0012),(ce0999,cq0039),(ce1000,cq0001),(ce1555,cq0007),(ce1001,cq0002),(ce1357,cq0034),(ce1328,cq0016),(ce1556,cq0028),(ce1003,cq0039),(ce1329,cq0005),(ce1004,cq0053),(ce1005,cq0005),(ce1006,cq0007),(ce1359,cq0036),(ce1007,cq0016),(ce1330,cq0039),(ce1008,cq0006),(ce1557,cq0006),(ce1361,cq0012),(ce1558,cq0039),(ce1009,cq0018),(ce1559,cq0013),(ce1010,cq0016),(ce1560,cq0017),(ce1011,cq0014),(ce1561,cq0008),(ce0836,cq0037),(ce1562,cq0018),(ce0759,cq0021),(ce1013,cq0042),(ce0760,cq0100),(ce1563,cq0041),(ce1014,cq0045),(ce0761,cq0006),(ce1564,cq0049),(ce1015,cq0093),(ce1565,cq0024),(ce0762,cq0041),(ce0838,cq0104),(ce0763,cq0036),(ce1566,cq0021),(ce0764,cq0056),(ce0765,cq0039),(ce1018,cq0097),(ce0766,cq0120),(ce1567,cq0100),(ce1020,cq0007),(ce0767,cq0012),(ce1568,cq0053),(ce1569,cq0008),(ce0768,cq0069),(ce0840,cq0044),(ce0769,cq0067),(ce1570,cq0025),(ce0770,cq0075),(ce0771,cq0028),(ce1024,cq0050),(ce0772,cq0035),(ce1571,cq0039),(ce1026,cq0095),(ce0773,cq0006),(ce1572,cq0006),(ce1027,cq0008),(ce0774,cq0060)]

private def clearedChunk0373 : Poly :=
  [(ce0842,cq0036),(ce0775,cq0029),(ce1573,cq0015),(ce0776,cq0012),(ce0777,cq0039),(ce1029,cq0100),(ce0778,cq0024),(ce1031,cq0012),(ce0779,cq0055),(ce0844,cq0023),(ce0780,cq0018),(ce0781,cq0039),(ce1574,cq0007),(ce0782,cq0028),(ce1575,cq0012),(ce1576,cq0007),(ce1577,cq0006),(ce1578,cq0006),(ce1579,cq0007),(ce1580,cq0001),(ce1581,cq0002),(ce1582,cq0012),(ce1583,cq0039),(ce1584,cq0039),(ce1585,cq0039),(ce1586,cq0005),(ce1587,cq0015),(ce1588,cq0079),(ce1589,cq0013),(ce1590,cq0004),(ce1591,cq0005),(ce1592,cq0036),(ce1593,cq0041),(ce1594,cq0016),(ce1595,cq0006),(ce1596,cq0018),(ce1597,cq0012),(ce1598,cq0013),(ce1599,cq0001),(ce1600,cq0002),(ce1601,cq0034),(ce1602,cq0037),(ce1603,cq0016),(ce1604,cq0012),(ce1605,cq0005),(ce1606,cq0015),(ce1607,cq0005),(ce1608,cq0007),(ce1609,cq0036),(ce1610,cq0041),(ce1611,cq0039),(ce1612,cq0006),(ce1613,cq0006),(ce1614,cq0012),(ce1615,cq0039),(ce1036,cq0015),(ce1616,cq0013),(ce1037,cq0028),(ce1617,cq0017),(ce1038,cq0006),(ce1618,cq0008),(ce1040,cq0041),(ce1619,cq0018),(ce1041,cq0042)]

private def clearedChunk0374 : Poly :=
  [(ce1042,cq0049),(ce1043,cq0013),(ce1620,cq0035),(ce1044,cq0078),(ce1045,cq0002),(ce1621,cq0036),(ce1046,cq0098),(ce1622,cq0024),(ce1369,cq0039),(ce1048,cq0030),(ce1337,cq0012),(ce1623,cq0029),(ce1049,cq0032),(ce1338,cq0004),(ce1050,cq0039),(ce1051,cq0040),(ce1624,cq0037),(ce1052,cq0028),(ce1053,cq0005),(ce1625,cq0049),(ce1054,cq0005),(ce1626,cq0008),(ce1371,cq0041),(ce1056,cq0069),(ce1340,cq0018),(ce1627,cq0032),(ce1057,cq0029),(ce1341,cq0007),(ce1058,cq0035),(ce1059,cq0028),(ce1628,cq0016),(ce1060,cq0014),(ce1061,cq0002),(ce1629,cq0012),(ce1062,cq0001),(ce1373,cq0037),(ce1063,cq0041),(ce1343,cq0018),(ce1630,cq0034),(ce1064,cq0015),(ce1344,cq0004),(ce1065,cq0016),(ce1066,cq0004),(ce1631,cq0007),(ce1067,cq0006),(ce1375,cq0041),(ce1068,cq0015),(ce1345,cq0012),(ce1632,cq0012),(ce1069,cq0007),(ce1633,cq0007),(ce1377,cq0039),(ce1634,cq0012),(ce1635,cq0006),(ce1636,cq0007),(ce1637,cq0007),(ce1638,cq0006),(ce1639,cq0002),(ce1640,cq0001),(ce1641,cq0039),(ce1642,cq0012),(ce1643,cq0012),(ce1644,cq0012),(ce1645,cq0004)]

private def clearedChunk0375 : Poly :=
  [(ce1646,cq0028),(ce1647,cq0105),(ce1648,cq0017),(ce1649,cq0005),(ce1650,cq0004),(ce1651,cq0041),(ce1652,cq0036),(ce1653,cq0018),(ce1654,cq0007),(ce1655,cq0016),(ce1656,cq0039),(ce1657,cq0017),(ce1658,cq0002),(ce1659,cq0001),(ce1660,cq0037),(ce1661,cq0034),(ce1662,cq0018),(ce1663,cq0039),(ce1664,cq0004),(ce1665,cq0028),(ce1666,cq0004),(ce1667,cq0006),(ce1668,cq0041),(ce1669,cq0036),(ce1670,cq0012),(ce1671,cq0007),(ce1672,cq0007),(ce1673,cq0039),(ce1674,cq0012)]

private def clearedChunk0376 : Poly :=
  [(ce0858,cq0005),(ce0859,cq0004),(ce1675,cq0003),(ce0358,cq0039),(ce0558,cq0012),(ce0862,cq0006),(ce0863,cq0004),(ce0864,cq0007),(ce1676,cq0002),(ce0210,cq0012),(ce0211,cq0039),(ce0363,cq0028),(ce0364,cq0005),(ce0559,cq0015),(ce0867,cq0005),(ce0868,cq0007),(ce0869,cq0004),(ce1677,cq0003),(ce0214,cq0015),(ce0215,cq0028),(ce0368,cq0039),(ce0369,cq0006),(ce0560,cq0012),(ce0870,cq0004),(ce0218,cq0012),(ce0373,cq0039),(ce0871,cq0005),(ce0876,cq0004),(ce0877,cq0005),(ce1678,cq0000),(ce0375,cq0012),(ce0691,cq0039),(ce0879,cq0007),(ce0880,cq0005),(ce0881,cq0006),(ce1679,cq0001),(ce0288,cq0039),(ce0289,cq0012),(ce0376,cq0015),(ce0692,cq0004),(ce0693,cq0028),(ce0883,cq0004),(ce0884,cq0006),(ce0885,cq0005),(ce1680,cq0000),(ce0292,cq0028),(ce0293,cq0015),(ce0377,cq0012),(ce0697,cq0007),(ce0698,cq0039),(ce0886,cq0005),(ce0296,cq0039),(ce0702,cq0012),(ce0703,cq0004),(ce1681,cq0005),(ce1682,cq0004),(ce1683,cq0003),(ce0890,cq0039),(ce0891,cq0038),(ce1684,cq0006),(ce0892,cq0039),(ce1685,cq0007),(ce1686,cq0009),(ce1687,cq0002)]

private def clearedChunk0377 : Poly :=
  [(ce0381,cq0012),(ce0382,cq0041),(ce0894,cq0028),(ce0562,cq0027),(ce0895,cq0036),(ce0896,cq0024),(ce1688,cq0005),(ce0897,cq0043),(ce1689,cq0004),(ce1690,cq0010),(ce1691,cq0003),(ce0227,cq0018),(ce0386,cq0015),(ce0228,cq0016),(ce0387,cq0055),(ce0388,cq0014),(ce0899,cq0039),(ce0563,cq0087),(ce0900,cq0095),(ce0901,cq0013),(ce0902,cq0013),(ce1692,cq0009),(ce0231,cq0021),(ce0391,cq0012),(ce0232,cq0050),(ce0392,cq0058),(ce0393,cq0017),(ce0564,cq0141),(ce0905,cq0006),(ce0906,cq0024),(ce1693,cq0004),(ce0235,cq0025),(ce0397,cq0035),(ce0565,cq0028),(ce0907,cq0014),(ce0908,cq0012),(ce0400,cq0015),(ce0909,cq0039),(ce1694,cq0004),(ce1695,cq0005),(ce1696,cq0000),(ce0913,cq0012),(ce0914,cq0028),(ce1697,cq0007),(ce0915,cq0079),(ce1698,cq0006),(ce1699,cq0004),(ce1700,cq0001),(ce0146,cq0039),(ce0401,cq0023),(ce0916,cq0015),(ce0711,cq0078),(ce0917,cq0019),(ce0918,cq0012),(ce1701,cq0004),(ce0919,cq0095),(ce1702,cq0005),(ce1703,cq0007),(ce1704,cq0000),(ce0305,cq0041),(ce0150,cq0028),(ce0306,cq0036),(ce0402,cq0032),(ce0712,cq0039)]

private def clearedChunk0378 : Poly :=
  [(ce0920,cq0012),(ce0713,cq0046),(ce0921,cq0016),(ce0922,cq0015),(ce0923,cq0038),(ce1705,cq0004),(ce0309,cq0055),(ce0154,cq0039),(ce0310,cq0051),(ce0403,cq0051),(ce0717,cq0028),(ce0718,cq0182),(ce0925,cq0007),(ce0926,cq0012),(ce1706,cq0005),(ce0313,cq0058),(ce0722,cq0034),(ce0723,cq0015),(ce0724,cq0039),(ce0927,cq0039),(ce0727,cq0028),(ce0729,cq0012),(ce1707,cq0014),(ce1708,cq0024),(ce1709,cq0009),(ce0931,cq0016),(ce0932,cq0128),(ce1523,cq0015),(ce0933,cq0013),(ce1710,cq0081),(ce1711,cq0009),(ce1712,cq0010),(ce0408,cq0018),(ce0409,cq0037),(ce0935,cq0058),(ce0567,cq0128),(ce0936,cq0052),(ce0937,cq0024),(ce1527,cq0038),(ce0938,cq0100),(ce1713,cq0105),(ce1714,cq0010),(ce1715,cq0009),(ce0244,cq0018),(ce0413,cq0021),(ce0245,cq0016),(ce0414,cq0127),(ce0415,cq0014),(ce0940,cq0050),(ce0568,cq0052),(ce0941,cq0021),(ce0942,cq0013),(ce1531,cq0006),(ce0943,cq0097),(ce1716,cq0004),(ce1717,cq0009),(ce0248,cq0029),(ce0418,cq0025),(ce0249,cq0058),(ce0419,cq0127),(ce0420,cq0017),(ce0945,cq0028),(ce0569,cq0130),(ce0946,cq0053)]

private def clearedChunk0379 : Poly :=
  [(ce0947,cq0024),(ce1718,cq0007),(ce0252,cq0032),(ce0423,cq0015),(ce0424,cq0050),(ce0570,cq0050),(ce0949,cq0014),(ce0951,cq0015),(ce1719,cq0005),(ce0427,cq0034),(ce0952,cq0028),(ce0953,cq0039),(ce0955,cq0012),(ce1720,cq0039),(ce1721,cq0012),(ce1722,cq0004),(ce0957,cq0036),(ce0958,cq0076),(ce1535,cq0097),(ce0959,cq0053),(ce1723,cq0020),(ce1724,cq0008),(ce1725,cq0007),(ce0163,cq0041),(ce0428,cq0029),(ce0960,cq0029),(ce0734,cq0050),(ce0961,cq0057),(ce0962,cq0017),(ce1538,cq0028),(ce0963,cq0129),(ce1726,cq0017),(ce1727,cq0024),(ce1728,cq0004),(ce0322,cq0037),(ce0167,cq0055),(ce0323,cq0034),(ce0429,cq0183),(ce0735,cq0013),(ce0964,cq0021),(ce0736,cq0127),(ce0965,cq0143),(ce0966,cq0018),(ce1541,cq0007),(ce0967,cq0036),(ce1729,cq0005),(ce1730,cq0008),(ce0326,cq0060),(ce0171,cq0058),(ce0327,cq0117),(ce0430,cq0070),(ce0740,cq0016),(ce0968,cq0015),(ce0741,cq0030),(ce0969,cq0016),(ce0970,cq0017),(ce1731,cq0014),(ce0330,cq0064),(ce0431,cq0028),(ce0745,cq0032),(ce0746,cq0051),(ce0747,cq0013),(ce0973,cq0016),(ce1732,cq0004)]

private def clearedChunk0380 : Poly :=
  [(ce0750,cq0058),(ce0753,cq0018),(ce0974,cq0012),(ce0757,cq0039),(ce1733,cq0014),(ce1734,cq0024),(ce1735,cq0009),(ce0976,cq0016),(ce0977,cq0027),(ce1544,cq0053),(ce0978,cq0039),(ce1736,cq0028),(ce1737,cq0003),(ce1738,cq0010),(ce0980,cq0018),(ce0982,cq0041),(ce0983,cq0055),(ce0984,cq0038),(ce0985,cq0051),(ce1511,cq0004),(ce1548,cq0018),(ce0986,cq0043),(ce1739,cq0081),(ce1740,cq0002),(ce1741,cq0009),(ce1322,cq0012),(ce0988,cq0029),(ce1323,cq0039),(ce0990,cq0077),(ce1324,cq0005),(ce0991,cq0077),(ce0992,cq0042),(ce0993,cq0068),(ce1512,cq0007),(ce1552,cq0017),(ce0994,cq0013),(ce1742,cq0007),(ce1743,cq0003),(ce1325,cq0036),(ce0996,cq0032),(ce1326,cq0016),(ce0998,cq0030),(ce1327,cq0006),(ce0999,cq0037),(ce1000,cq0128),(ce1001,cq0018),(ce1744,cq0004),(ce1745,cq0005),(ce1746,cq0004),(ce1328,cq0034),(ce1003,cq0034),(ce1329,cq0016),(ce1005,cq0037),(ce1454,cq0005),(ce1006,cq0039),(ce1747,cq0012),(ce1748,cq0005),(ce1330,cq0036),(ce1008,cq0012),(ce1455,cq0039),(ce1749,cq0039),(ce1750,cq0012),(ce1751,cq0013),(ce1752,cq0017)]

private def clearedChunk0381 : Poly :=
  [(ce1753,cq0008),(ce1010,cq0034),(ce1011,cq0050),(ce1561,cq0019),(ce1012,cq0053),(ce1754,cq0128),(ce1755,cq0004),(ce1756,cq0024),(ce0759,cq0037),(ce0760,cq0029),(ce1014,cq0083),(ce0761,cq0076),(ce1015,cq0136),(ce1016,cq0012),(ce1565,cq0080),(ce1017,cq0129),(ce1757,cq0018),(ce1758,cq0007),(ce1759,cq0008),(ce0763,cq0041),(ce0764,cq0060),(ce0765,cq0036),(ce0766,cq0184),(ce1019,cq0039),(ce1020,cq0056),(ce0767,cq0069),(ce1021,cq0071),(ce1022,cq0015),(ce1569,cq0028),(ce1023,cq0036),(ce1760,cq0014),(ce1761,cq0004),(ce0769,cq0069),(ce0770,cq0064),(ce0771,cq0067),(ce0772,cq0185),(ce1025,cq0028),(ce1026,cq0021),(ce0773,cq0180),(ce1027,cq0076),(ce1028,cq0012),(ce1762,cq0004),(ce1763,cq0014),(ce0775,cq0060),(ce0776,cq0058),(ce0777,cq0029),(ce0778,cq0075),(ce1030,cq0039),(ce1031,cq0012),(ce1032,cq0016),(ce1764,cq0007),(ce0780,cq0055),(ce0781,cq0039),(ce1033,cq0018),(ce1034,cq0015),(ce1035,cq0028),(ce1765,cq0005),(ce1766,cq0004),(ce1767,cq0003),(ce1578,cq0039),(ce1580,cq0012),(ce1581,cq0012),(ce1768,cq0004),(ce1769,cq0024)]

private def clearedChunk0382 : Poly :=
  [(ce1770,cq0002),(ce1584,cq0012),(ce1586,cq0039),(ce1588,cq0041),(ce1771,cq0005),(ce1590,cq0018),(ce1591,cq0017),(ce1772,cq0007),(ce1773,cq0024),(ce1774,cq0003),(ce1594,cq0036),(ce1595,cq0016),(ce1597,cq0037),(ce1775,cq0006),(ce1599,cq0018),(ce1600,cq0012),(ce1776,cq0004),(ce1777,cq0004),(ce1603,cq0034),(ce1605,cq0016),(ce1607,cq0041),(ce1778,cq0005),(ce1779,cq0012),(ce1780,cq0005),(ce1611,cq0036),(ce1781,cq0039),(ce1782,cq0039),(ce1783,cq0012),(ce1784,cq0039),(ce1785,cq0012),(ce1786,cq0004),(ce1037,cq0036),(ce1038,cq0078),(ce1618,cq0100),(ce1039,cq0079),(ce1787,cq0095),(ce1788,cq0000),(ce1789,cq0007),(ce1041,cq0041),(ce1043,cq0023),(ce1044,cq0059),(ce1045,cq0028),(ce1046,cq0077),(ce1519,cq0005),(ce1622,cq0019),(ce1047,cq0095),(ce1790,cq0053),(ce1791,cq0001),(ce1792,cq0004),(ce1337,cq0039),(ce1049,cq0069),(ce1338,cq0012),(ce1051,cq0117),(ce1339,cq0004),(ce1052,cq0083),(ce1053,cq0035),(ce1054,cq0180),(ce1520,cq0006),(ce1626,cq0097),(ce1055,cq0038),(ce1793,cq0014),(ce1794,cq0000),(ce1340,cq0041),(ce1057,cq0060)]

private def clearedChunk0383 : Poly :=
  [(ce1341,cq0018),(ce1059,cq0108),(ce1342,cq0007),(ce1060,cq0029),(ce1061,cq0041),(ce1062,cq0041),(ce1795,cq0005),(ce1796,cq0007),(ce1797,cq0005),(ce1343,cq0037),(ce1064,cq0055),(ce1344,cq0018),(ce1066,cq0025),(ce1467,cq0004),(ce1067,cq0015),(ce1798,cq0039),(ce1799,cq0004),(ce1345,cq0041),(ce1069,cq0028),(ce1468,cq0012),(ce1800,cq0012),(ce1801,cq0039),(ce1802,cq0004),(ce1803,cq0005),(ce1804,cq0000),(ce1637,cq0012),(ce1639,cq0039),(ce1640,cq0039),(ce1805,cq0005),(ce1806,cq0014),(ce1807,cq0001),(ce1643,cq0039),(ce1645,cq0012),(ce1647,cq0036),(ce1808,cq0004),(ce1649,cq0016),(ce1650,cq0013),(ce1809,cq0006),(ce1810,cq0014),(ce1811,cq0000),(ce1653,cq0041),(ce1654,cq0018),(ce1656,cq0034),(ce1812,cq0007),(ce1658,cq0016),(ce1659,cq0039),(ce1813,cq0005),(ce1814,cq0005),(ce1662,cq0037),(ce1664,cq0018),(ce1666,cq0036),(ce1815,cq0004),(ce1816,cq0039),(ce1817,cq0004),(ce1670,cq0041),(ce1818,cq0012),(ce1819,cq0012),(ce1820,cq0039)]

private def clearedChunk0384 : Poly :=
  [(ce0382,cq0007),(ce0562,cq0006),(ce0896,cq0001),(ce0227,cq0012),(ce0228,cq0039),(ce0387,cq0039),(ce0388,cq0005),(ce0563,cq0012),(ce0901,cq0004),(ce0231,cq0015),(ce0232,cq0028),(ce0392,cq0007),(ce0393,cq0006),(ce0564,cq0006),(ce0906,cq0001),(ce0235,cq0012),(ce0397,cq0039),(ce0907,cq0005),(ce0401,cq0006),(ce0711,cq0007),(ce0918,cq0002),(ce0305,cq0039),(ce0306,cq0012),(ce0402,cq0012),(ce0712,cq0004),(ce0713,cq0039),(ce0922,cq0005),(ce0309,cq0028),(ce0310,cq0015),(ce0403,cq0006),(ce0717,cq0007),(ce0718,cq0007),(ce0926,cq0002),(ce0313,cq0039),(ce0722,cq0012),(ce0724,cq0004),(ce0931,cq0007),(ce0932,cq0006),(ce0933,cq0001),(ce0408,cq0012),(ce0409,cq0028),(ce0935,cq0039),(ce0567,cq0079),(ce0936,cq0012),(ce0937,cq0004),(ce0938,cq0004),(ce0244,cq0015),(ce0413,cq0015),(ce0245,cq0028),(ce0414,cq0035),(ce0415,cq0006),(ce0940,cq0007),(ce0568,cq0018),(ce0941,cq0006),(ce0942,cq0007),(ce0943,cq0001),(ce0248,cq0034),(ce0418,cq0012),(ce0249,cq0035),(ce0419,cq0041),(ce0420,cq0012),(ce0569,cq0020),(ce0947,cq0004),(ce0252,cq0034)]

private def clearedChunk0385 : Poly :=
  [(ce0424,cq0041),(ce0570,cq0039),(ce0949,cq0006),(ce0951,cq0006),(ce0427,cq0015),(ce0952,cq0039),(ce0957,cq0006),(ce0958,cq0007),(ce0959,cq0002),(ce0163,cq0039),(ce0428,cq0053),(ce0960,cq0012),(ce0734,cq0081),(ce0961,cq0039),(ce0962,cq0010),(ce0963,cq0005),(ce0322,cq0016),(ce0167,cq0028),(ce0323,cq0018),(ce0429,cq0034),(ce0735,cq0024),(ce0964,cq0006),(ce0736,cq0041),(ce0965,cq0007),(ce0966,cq0014),(ce0967,cq0002),(ce0326,cq0058),(ce0171,cq0039),(ce0327,cq0025),(ce0430,cq0042),(ce0740,cq0013),(ce0741,cq0102),(ce0970,cq0010),(ce0330,cq0050),(ce0745,cq0023),(ce0746,cq0012),(ce0747,cq0024),(ce0973,cq0007),(ce0750,cq0028),(ce0753,cq0012),(ce0976,cq0039),(ce0977,cq0012),(ce0978,cq0004),(ce0980,cq0015),(ce0982,cq0097),(ce0983,cq0016),(ce0984,cq0012),(ce0985,cq0053),(ce1511,cq0001),(ce0986,cq0007),(ce1322,cq0012),(ce0988,cq0034),(ce1323,cq0039),(ce0990,cq0050),(ce1324,cq0005),(ce0991,cq0016),(ce0992,cq0053),(ce0993,cq0015),(ce1512,cq0004),(ce0994,cq0004),(ce1325,cq0036),(ce0996,cq0034),(ce1326,cq0016),(ce0998,cq0050)]

private def clearedChunk0386 : Poly :=
  [(ce1327,cq0006),(ce0999,cq0039),(ce1000,cq0015),(ce1001,cq0006),(ce1744,cq0001),(ce1328,cq0034),(ce1003,cq0015),(ce1329,cq0016),(ce1005,cq0016),(ce1454,cq0005),(ce1747,cq0006),(ce1330,cq0036),(ce1455,cq0039),(ce1749,cq0007),(ce1750,cq0012),(ce1010,cq0017),(ce1011,cq0013),(ce1012,cq0010),(ce0759,cq0016),(ce0760,cq0042),(ce1014,cq0036),(ce0761,cq0043),(ce1015,cq0100),(ce1016,cq0010),(ce1017,cq0014),(ce0763,cq0016),(ce0764,cq0058),(ce0765,cq0018),(ce0766,cq0032),(ce1019,cq0024),(ce1020,cq0049),(ce0767,cq0076),(ce1021,cq0097),(ce1022,cq0014),(ce1023,cq0010),(ce0769,cq0055),(ce0770,cq0050),(ce0771,cq0021),(ce0772,cq0067),(ce1025,cq0013),(ce1026,cq0012),(ce0773,cq0078),(ce1027,cq0007),(ce1028,cq0010),(ce0775,cq0077),(ce0776,cq0028),(ce0777,cq0025),(ce0778,cq0036),(ce1030,cq0024),(ce1032,cq0039),(ce0780,cq0037),(ce1033,cq0015),(ce1034,cq0006),(ce1035,cq0039),(ce1578,cq0007),(ce1580,cq0006),(ce1768,cq0001),(ce1584,cq0012),(ce1586,cq0039),(ce1588,cq0028),(ce1771,cq0005),(ce1590,cq0017),(ce1772,cq0004),(ce1594,cq0036)]

private def clearedChunk0387 : Poly :=
  [(ce1595,cq0016),(ce1597,cq0016),(ce1775,cq0006),(ce1599,cq0017),(ce1776,cq0001),(ce1603,cq0034),(ce1605,cq0016),(ce1607,cq0028),(ce1778,cq0005),(ce1779,cq0006),(ce1611,cq0036),(ce1781,cq0039),(ce1782,cq0007),(ce1783,cq0012),(ce1037,cq0017),(ce1038,cq0013),(ce1039,cq0010),(ce1041,cq0016),(ce1043,cq0049),(ce1044,cq0023),(ce1045,cq0105),(ce1046,cq0041),(ce1519,cq0002),(ce1047,cq0014),(ce1337,cq0039),(ce1049,cq0055),(ce1338,cq0012),(ce1051,cq0029),(ce1339,cq0004),(ce1052,cq0034),(ce1053,cq0016),(ce1054,cq0100),(ce1520,cq0005),(ce1055,cq0010),(ce1340,cq0041),(ce1057,cq0077),(ce1341,cq0018),(ce1059,cq0029),(ce1342,cq0007),(ce1060,cq0018),(ce1061,cq0043),(ce1062,cq0039),(ce1795,cq0002),(ce1343,cq0037),(ce1064,cq0037),(ce1344,cq0018),(ce1066,cq0036),(ce1467,cq0004),(ce1067,cq0006),(ce1798,cq0007),(ce1345,cq0041),(ce1069,cq0039),(ce1468,cq0012),(ce1800,cq0006),(ce1801,cq0039),(ce1637,cq0006),(ce1639,cq0007),(ce1805,cq0002),(ce1643,cq0039),(ce1645,cq0012),(ce1647,cq0015),(ce1808,cq0004),(ce1649,cq0013),(ce1809,cq0005)]

private def clearedChunk0388 : Poly :=
  [(ce1653,cq0041),(ce1654,cq0018),(ce1656,cq0018),(ce1812,cq0007),(ce1658,cq0013),(ce1813,cq0002),(ce1662,cq0037),(ce1664,cq0018),(ce1666,cq0015),(ce1815,cq0004),(ce1816,cq0007),(ce1670,cq0041),(ce1818,cq0012),(ce1819,cq0006),(ce1820,cq0039)]

private def clearedChunk0389 : Poly :=
  [(ce0358,cq0004),(ce0558,cq0005),(ce0863,cq0000),(ce0210,cq0006),(ce0211,cq0007),(ce0363,cq0007),(ce0364,cq0002),(ce0559,cq0006),(ce0868,cq0001),(ce0214,cq0012),(ce0215,cq0039),(ce0368,cq0004),(ce0369,cq0005),(ce0560,cq0005),(ce0870,cq0000),(ce0218,cq0006),(ce0373,cq0007),(ce0871,cq0002),(ce0375,cq0005),(ce0691,cq0004),(ce0880,cq0003),(ce0288,cq0007),(ce0289,cq0006),(ce0376,cq0006),(ce0692,cq0001),(ce0693,cq0007),(ce0884,cq0002),(ce0292,cq0039),(ce0293,cq0012),(ce0377,cq0005),(ce0697,cq0004),(ce0698,cq0004),(ce0886,cq0003),(ce0296,cq0007),(ce0702,cq0006),(ce0703,cq0001),(ce0890,cq0004),(ce0891,cq0005),(ce0892,cq0000),(ce0381,cq0006),(ce0382,cq0105),(ce0894,cq0007),(ce0562,cq0098),(ce0895,cq0006),(ce0896,cq0011),(ce0897,cq0001),(ce0227,cq0017),(ce0386,cq0012),(ce0228,cq0013),(ce0387,cq0016),(ce0388,cq0010),(ce0899,cq0004),(ce0563,cq0015),(ce0900,cq0005),(ce0901,cq0008),(ce0902,cq0000),(ce0231,cq0036),(ce0391,cq0006),(ce0232,cq0100),(ce0392,cq0043),(ce0393,cq0014),(ce0564,cq0145),(ce0906,cq0011),(ce0235,cq0049)]

private def clearedChunk0390 : Poly :=
  [(ce0397,cq0097),(ce0565,cq0007),(ce0907,cq0010),(ce0908,cq0005),(ce0400,cq0012),(ce0909,cq0007),(ce0913,cq0005),(ce0914,cq0004),(ce0915,cq0003),(ce0146,cq0007),(ce0401,cq0017),(ce0916,cq0006),(ce0711,cq0099),(ce0917,cq0007),(ce0918,cq0005),(ce0919,cq0002),(ce0305,cq0028),(ce0150,cq0039),(ce0306,cq0015),(ce0402,cq0049),(ce0712,cq0007),(ce0920,cq0005),(ce0713,cq0097),(ce0921,cq0004),(ce0922,cq0006),(ce0923,cq0003),(ce0309,cq0035),(ce0154,cq0007),(ce0310,cq0042),(ce0403,cq0053),(ce0717,cq0039),(ce0718,cq0101),(ce0926,cq0005),(ce0313,cq0041),(ce0722,cq0018),(ce0723,cq0006),(ce0724,cq0007),(ce0927,cq0004),(ce0727,cq0039),(ce0729,cq0006),(ce0931,cq0024),(ce0932,cq0014),(ce0933,cq0011),(ce0408,cq0017),(ce0409,cq0043),(ce0935,cq0028),(ce0567,cq0093),(ce0936,cq0038),(ce0937,cq0011),(ce0938,cq0008),(ce0244,cq0017),(ce0413,cq0036),(ce0245,cq0013),(ce0414,cq0037),(ce0415,cq0010),(ce0940,cq0081),(ce0568,cq0095),(ce0941,cq0079),(ce0942,cq0008),(ce0943,cq0011),(ce0248,cq0023),(ce0418,cq0049),(ce0249,cq0041),(ce0419,cq0076)]

private def clearedChunk0391 : Poly :=
  [(ce0420,cq0014),(ce0945,cq0007),(ce0569,cq0096),(ce0946,cq0005),(ce0947,cq0011),(ce0252,cq0034),(ce0423,cq0012),(ce0424,cq0100),(ce0570,cq0028),(ce0949,cq0010),(ce0951,cq0006),(ce0427,cq0018),(ce0952,cq0039),(ce0953,cq0004),(ce0955,cq0006),(ce0957,cq0012),(ce0958,cq0039),(ce0959,cq0005),(ce0163,cq0028),(ce0428,cq0049),(ce0960,cq0053),(ce0734,cq0028),(ce0961,cq0043),(ce0962,cq0010),(ce0963,cq0006),(ce0322,cq0016),(ce0167,cq0035),(ce0323,cq0018),(ce0429,cq0051),(ce0735,cq0024),(ce0964,cq0015),(ce0736,cq0080),(ce0965,cq0013),(ce0966,cq0014),(ce0967,cq0005),(ce0326,cq0044),(ce0171,cq0041),(ce0327,cq0087),(ce0430,cq0130),(ce0740,cq0013),(ce0968,cq0006),(ce0741,cq0100),(ce0969,cq0004),(ce0970,cq0010),(ce0330,cq0046),(ce0431,cq0039),(ce0745,cq0034),(ce0746,cq0053),(ce0747,cq0024),(ce0973,cq0024),(ce0750,cq0041),(ce0753,cq0017),(ce0974,cq0005),(ce0757,cq0007),(ce0976,cq0024),(ce0977,cq0014),(ce0978,cq0011),(ce0980,cq0017),(ce0982,cq0081),(ce0983,cq0097),(ce0984,cq0146),(ce0985,cq0015),(ce1511,cq0000),(ce0986,cq0008)]

private def clearedChunk0392 : Poly :=
  [(ce1322,cq0006),(ce0988,cq0023),(ce1323,cq0007),(ce0990,cq0035),(ce1324,cq0002),(ce0991,cq0016),(ce0992,cq0017),(ce0993,cq0038),(ce1512,cq0001),(ce0994,cq0011),(ce1325,cq0015),(ce0996,cq0034),(ce1326,cq0013),(ce0998,cq0035),(ce1327,cq0005),(ce0999,cq0013),(ce1000,cq0093),(ce1001,cq0006),(ce1744,cq0000),(ce1328,cq0018),(ce1003,cq0018),(ce1329,cq0013),(ce1005,cq0028),(ce1454,cq0002),(ce1006,cq0004),(ce1747,cq0005),(ce1330,cq0015),(ce1008,cq0006),(ce1455,cq0007),(ce1749,cq0004),(ce1750,cq0006),(ce1010,cq0017),(ce1011,cq0013),(ce1012,cq0010),(ce0759,cq0016),(ce0760,cq0036),(ce1014,cq0042),(ce0761,cq0081),(ce1015,cq0048),(ce1016,cq0005),(ce1017,cq0014),(ce0763,cq0028),(ce0764,cq0044),(ce0765,cq0015),(ce0766,cq0067),(ce1019,cq0007),(ce1020,cq0072),(ce0767,cq0078),(ce1021,cq0016),(ce1022,cq0006),(ce1023,cq0010),(ce0769,cq0050),(ce0770,cq0046),(ce0771,cq0031),(ce0772,cq0085),(ce1025,cq0039),(ce1026,cq0015),(ce0773,cq0040),(ce1027,cq0024),(ce1028,cq0005),(ce0775,cq0044),(ce0776,cq0041),(ce0777,cq0023),(ce0778,cq0036)]

private def clearedChunk0393 : Poly :=
  [(ce1030,cq0007),(ce1031,cq0005),(ce1032,cq0024),(ce0780,cq0035),(ce0781,cq0007),(ce1033,cq0017),(ce1034,cq0006),(ce1035,cq0039),(ce1578,cq0004),(ce1580,cq0005),(ce1768,cq0000),(ce1584,cq0006),(ce1586,cq0007),(ce1588,cq0039),(ce1771,cq0002),(ce1590,cq0014),(ce1772,cq0001),(ce1594,cq0015),(ce1595,cq0013),(ce1597,cq0013),(ce1775,cq0005),(ce1599,cq0014),(ce1776,cq0000),(ce1603,cq0018),(ce1605,cq0013),(ce1607,cq0039),(ce1778,cq0002),(ce1779,cq0005),(ce1611,cq0015),(ce1781,cq0007),(ce1782,cq0004),(ce1783,cq0006),(ce1037,cq0012),(ce1038,cq0039),(ce1039,cq0005),(ce1041,cq0028),(ce1043,cq0020),(ce1044,cq0049),(ce1045,cq0024),(ce1046,cq0102),(ce1519,cq0003),(ce1047,cq0006),(ce1337,cq0007),(ce1049,cq0050),(ce1338,cq0006),(ce1051,cq0082),(ce1339,cq0001),(ce1052,cq0042),(ce1053,cq0081),(ce1054,cq0097),(ce1520,cq0002),(ce1055,cq0005),(ce1340,cq0028),(ce1057,cq0044),(ce1341,cq0017),(ce1059,cq0082),(ce1342,cq0004),(ce1060,cq0053),(ce1061,cq0105),(ce1062,cq0024),(ce1795,cq0003),(ce1343,cq0016),(ce1064,cq0035),(ce1344,cq0017)]

private def clearedChunk0394 : Poly :=
  [(ce1066,cq0053),(ce1467,cq0001),(ce1067,cq0006),(ce1798,cq0004),(ce1345,cq0028),(ce1069,cq0039),(ce1468,cq0006),(ce1800,cq0005),(ce1801,cq0007),(ce1637,cq0005),(ce1639,cq0004),(ce1805,cq0003),(ce1643,cq0007),(ce1645,cq0006),(ce1647,cq0012),(ce1808,cq0001),(ce1649,cq0024),(ce1809,cq0002),(ce1653,cq0028),(ce1654,cq0017),(ce1656,cq0017),(ce1812,cq0004),(ce1658,cq0024),(ce1813,cq0003),(ce1662,cq0016),(ce1664,cq0017),(ce1666,cq0012),(ce1815,cq0001),(ce1816,cq0004),(ce1670,cq0028),(ce1818,cq0006),(ce1819,cq0005),(ce1820,cq0007)]

private def clearedChunk0395 : Poly :=
  [(ce0357,cq0007),(ce0358,cq0014),(ce0558,cq0008),(ce0863,cq0003),(ce0209,cq0012),(ce0210,cq0013),(ce0362,cq0039),(ce0211,cq0014),(ce0363,cq0017),(ce0364,cq0001),(ce0559,cq0024),(ce0868,cq0002),(ce0213,cq0015),(ce0214,cq0016),(ce0367,cq0007),(ce0215,cq0017),(ce0368,cq0014),(ce0369,cq0004),(ce0560,cq0008),(ce0870,cq0003),(ce0217,cq0012),(ce0218,cq0013),(ce0373,cq0014),(ce0871,cq0001),(ce0131,cq0006),(ce0375,cq0024),(ce0691,cq0010),(ce0880,cq0000),(ce0287,cq0039),(ce0288,cq0017),(ce0135,cq0012),(ce0289,cq0024),(ce0376,cq0013),(ce0692,cq0002),(ce0693,cq0014),(ce0884,cq0001),(ce0291,cq0028),(ce0292,cq0018),(ce0139,cq0006),(ce0293,cq0013),(ce0377,cq0024),(ce0697,cq0005),(ce0698,cq0010),(ce0886,cq0000),(ce0295,cq0039),(ce0296,cq0017),(ce0702,cq0024),(ce0703,cq0002),(ce0889,cq0007),(ce0890,cq0014),(ce0891,cq0008),(ce0892,cq0003),(ce0380,cq0012),(ce0381,cq0016),(ce0893,cq0039),(ce0382,cq0018),(ce0894,cq0017),(ce0562,cq0105),(ce0895,cq0024),(ce0896,cq0009),(ce0897,cq0002),(ce0226,cq0018),(ce0385,cq0015),(ce0227,cq0019)]

private def clearedChunk0396 : Poly :=
  [(ce0386,cq0050),(ce0228,cq0020),(ce0898,cq0007),(ce0387,cq0025),(ce0388,cq0008),(ce0899,cq0014),(ce0563,cq0102),(ce0900,cq0008),(ce0901,cq0010),(ce0902,cq0003),(ce0230,cq0021),(ce0390,cq0012),(ce0231,cq0022),(ce0391,cq0035),(ce0232,cq0023),(ce0392,cq0023),(ce0393,cq0024),(ce0564,cq0081),(ce0906,cq0009),(ce0234,cq0025),(ce0235,cq0026),(ce0396,cq0039),(ce0397,cq0027),(ce0565,cq0012),(ce0907,cq0008),(ce0908,cq0004),(ce0237,cq0015),(ce0400,cq0028),(ce0909,cq0006),(ce0912,cq0006),(ce0913,cq0024),(ce0914,cq0010),(ce0915,cq0000),(ce0145,cq0039),(ce0146,cq0049),(ce0587,cq0012),(ce0401,cq0048),(ce0916,cq0013),(ce0711,cq0094),(ce0917,cq0014),(ce0918,cq0004),(ce0919,cq0001),(ce0304,cq0041),(ce0149,cq0028),(ce0305,cq0034),(ce0150,cq0021),(ce0306,cq0016),(ce0591,cq0006),(ce0402,cq0026),(ce0712,cq0006),(ce0920,cq0024),(ce0713,cq0049),(ce0921,cq0010),(ce0922,cq0007),(ce0923,cq0000),(ce0308,cq0055),(ce0153,cq0039),(ce0309,cq0059),(ce0154,cq0031),(ce0310,cq0088),(ce0403,cq0119),(ce0717,cq0012),(ce0718,cq0096),(ce0926,cq0004)]

private def clearedChunk0397 : Poly :=
  [(ce0312,cq0058),(ce0313,cq0029),(ce0404,cq0012),(ce0722,cq0041),(ce0723,cq0039),(ce0724,cq0006),(ce0927,cq0005),(ce0315,cq0028),(ce0727,cq0015),(ce0729,cq0007),(ce0930,cq0013),(ce0931,cq0020),(ce0932,cq0099),(ce0933,cq0009),(ce0407,cq0018),(ce0408,cq0037),(ce0934,cq0041),(ce0409,cq0042),(ce0935,cq0031),(ce0567,cq0013),(ce0936,cq0097),(ce0937,cq0009),(ce0938,cq0010),(ce0243,cq0018),(ce0412,cq0021),(ce0244,cq0019),(ce0413,cq0121),(ce0245,cq0020),(ce0939,cq0100),(ce0414,cq0132),(ce0415,cq0008),(ce0940,cq0033),(ce0568,cq0100),(ce0941,cq0101),(ce0942,cq0010),(ce0943,cq0009),(ce0247,cq0029),(ce0417,cq0025),(ce0248,cq0030),(ce0418,cq0133),(ce0249,cq0031),(ce0944,cq0039),(ce0419,cq0134),(ce0420,cq0024),(ce0945,cq0012),(ce0569,cq0097),(ce0946,cq0004),(ce0947,cq0009),(ce0251,cq0032),(ce0422,cq0015),(ce0252,cq0030),(ce0423,cq0035),(ce0424,cq0033),(ce0570,cq0018),(ce0949,cq0008),(ce0951,cq0007),(ce0254,cq0034),(ce0427,cq0035),(ce0571,cq0007),(ce0952,cq0012),(ce0953,cq0005),(ce0954,cq0012),(ce0955,cq0007),(ce0956,cq0015)]

private def clearedChunk0398 : Poly :=
  [(ce0957,cq0016),(ce0958,cq0017),(ce0959,cq0004),(ce0162,cq0041),(ce0163,cq0051),(ce0602,cq0023),(ce0428,cq0092),(ce0960,cq0050),(ce0734,cq0095),(ce0961,cq0027),(ce0962,cq0008),(ce0963,cq0007),(ce0321,cq0037),(ce0166,cq0055),(ce0322,cq0051),(ce0167,cq0135),(ce0323,cq0019),(ce0606,cq0036),(ce0429,cq0136),(ce0735,cq0014),(ce0964,cq0035),(ce0736,cq0137),(ce0965,cq0015),(ce0966,cq0024),(ce0967,cq0004),(ce0325,cq0060),(ce0170,cq0058),(ce0326,cq0089),(ce0171,cq0138),(ce0327,cq0090),(ce0610,cq0012),(ce0430,cq0139),(ce0740,cq0017),(ce0968,cq0039),(ce0741,cq0033),(ce0969,cq0005),(ce0970,cq0008),(ce0329,cq0064),(ce0174,cq0028),(ce0330,cq0091),(ce0431,cq0034),(ce0745,cq0092),(ce0746,cq0041),(ce0747,cq0014),(ce0973,cq0014),(ce0332,cq0058),(ce0750,cq0025),(ce0752,cq0006),(ce0753,cq0013),(ce0974,cq0004),(ce0755,cq0039),(ce0757,cq0006),(ce0975,cq0013),(ce0976,cq0020),(ce0977,cq0099),(ce0978,cq0009),(ce0979,cq0018),(ce0980,cq0035),(ce0981,cq0035),(ce0982,cq0018),(ce0983,cq0082),(ce0984,cq0024),(ce0985,cq0102),(ce1511,cq0003)]

private def clearedChunk0399 : Poly :=
  [(ce0986,cq0010),(ce1353,cq0012),(ce0987,cq0029),(ce1322,cq0013),(ce0988,cq0104),(ce1323,cq0014),(ce0989,cq0037),(ce0990,cq0021),(ce1324,cq0001),(ce0991,cq0082),(ce0992,cq0081),(ce0993,cq0103),(ce1512,cq0002),(ce0994,cq0009),(ce1355,cq0036),(ce0995,cq0032),(ce1325,cq0035),(ce0996,cq0121),(ce1326,cq0015),(ce0997,cq0016),(ce0998,cq0140),(ce1327,cq0004),(ce0999,cq0053),(ce1000,cq0105),(ce1001,cq0007),(ce1744,cq0003),(ce1357,cq0034),(ce1002,cq0034),(ce1328,cq0037),(ce1003,cq0050),(ce1329,cq0038),(ce1004,cq0007),(ce1005,cq0053),(ce1454,cq0001),(ce1006,cq0005),(ce1747,cq0004),(ce1359,cq0036),(ce1007,cq0012),(ce1330,cq0016),(ce1008,cq0039),(ce1455,cq0006),(ce1749,cq0005),(ce1361,cq0012),(ce1750,cq0007),(ce1009,cq0018),(ce1010,cq0019),(ce1011,cq0020),(ce1012,cq0008),(ce0836,cq0037),(ce0759,cq0067),(ce1013,cq0051),(ce0760,cq0092),(ce1014,cq0077),(ce0761,cq0020),(ce1015,cq0141),(ce1016,cq0004),(ce1017,cq0024),(ce0762,cq0041),(ce0838,cq0060),(ce0763,cq0034),(ce0764,cq0065),(ce0765,cq0016),(ce1018,cq0052),(ce0766,cq0142)]

private def clearedChunk0400 : Poly :=
  [(ce1019,cq0006),(ce1020,cq0143),(ce0767,cq0141),(ce1021,cq0128),(ce1022,cq0007),(ce1023,cq0008),(ce0768,cq0069),(ce0840,cq0064),(ce0769,cq0083),(ce0770,cq0144),(ce0771,cq0092),(ce1024,cq0036),(ce0772,cq0127),(ce1025,cq0012),(ce1026,cq0100),(ce0773,cq0128),(ce1027,cq0014),(ce1028,cq0004),(ce0774,cq0060),(ce0842,cq0058),(ce0775,cq0056),(ce0776,cq0032),(ce0777,cq0037),(ce1029,cq0006),(ce0778,cq0076),(ce1030,cq0006),(ce1031,cq0004),(ce1032,cq0014),(ce0779,cq0055),(ce0844,cq0039),(ce0780,cq0021),(ce0781,cq0017),(ce1033,cq0013),(ce1034,cq0007),(ce0782,cq0028),(ce1035,cq0012),(ce1576,cq0007),(ce1578,cq0014),(ce1580,cq0008),(ce1768,cq0003),(ce1582,cq0012),(ce1584,cq0013),(ce1585,cq0028),(ce1586,cq0014),(ce1588,cq0053),(ce1771,cq0001),(ce1590,cq0039),(ce1772,cq0002),(ce1592,cq0036),(ce1594,cq0035),(ce1821,cq0016),(ce1595,cq0015),(ce1597,cq0018),(ce1775,cq0004),(ce1599,cq0054),(ce1776,cq0003),(ce1601,cq0034),(ce1603,cq0037),(ce1604,cq0028),(ce1605,cq0038),(ce1607,cq0017),(ce1778,cq0001),(ce1779,cq0004),(ce1609,cq0036)]

private def clearedChunk0401 : Poly :=
  [(ce1611,cq0016),(ce1612,cq0007),(ce1781,cq0006),(ce1782,cq0005),(ce1614,cq0012),(ce1783,cq0007),(ce1036,cq0015),(ce1037,cq0016),(ce1038,cq0017),(ce1039,cq0004),(ce1040,cq0041),(ce1041,cq0082),(ce1042,cq0025),(ce1043,cq0048),(ce1044,cq0044),(ce1045,cq0098),(ce1046,cq0128),(ce1519,cq0000),(ce1047,cq0007),(ce1369,cq0039),(ce1048,cq0069),(ce1337,cq0017),(ce1049,cq0113),(ce1338,cq0024),(ce1050,cq0051),(ce1051,cq0055),(ce1339,cq0002),(ce1052,cq0046),(ce1053,cq0015),(ce1054,cq0018),(ce1520,cq0001),(ce1055,cq0004),(ce1371,cq0041),(ce1056,cq0060),(ce1340,cq0023),(ce1057,cq0122),(ce1341,cq0028),(ce1058,cq0023),(ce1059,cq0044),(ce1342,cq0005),(ce1060,cq0041),(ce1061,cq0145),(ce1062,cq0014),(ce1795,cq0000),(ce1373,cq0037),(ce1063,cq0055),(ce1343,cq0034),(ce1064,cq0029),(ce1344,cq0081),(ce1065,cq0012),(ce1066,cq0016),(ce1467,cq0002),(ce1067,cq0007),(ce1798,cq0005),(ce1375,cq0041),(ce1068,cq0028),(ce1345,cq0018),(ce1069,cq0017),(ce1468,cq0007),(ce1800,cq0004),(ce1377,cq0039),(ce1801,cq0006),(ce1635,cq0006),(ce1637,cq0024)]

private def clearedChunk0402 : Poly :=
  [(ce1639,cq0010),(ce1805,cq0000),(ce1641,cq0039),(ce1643,cq0017),(ce1644,cq0015),(ce1645,cq0024),(ce1647,cq0097),(ce1808,cq0002),(ce1649,cq0012),(ce1809,cq0001),(ce1651,cq0041),(ce1653,cq0023),(ce1822,cq0018),(ce1654,cq0028),(ce1656,cq0016),(ce1812,cq0005),(ce1658,cq0098),(ce1813,cq0000),(ce1660,cq0037),(ce1662,cq0034),(ce1663,cq0015),(ce1664,cq0081),(ce1666,cq0013),(ce1815,cq0002),(ce1816,cq0005),(ce1668,cq0041),(ce1670,cq0018),(ce1671,cq0006),(ce1818,cq0007),(ce1819,cq0004),(ce1673,cq0039),(ce1820,cq0006)]

private def clearedChunk0403 : Poly :=
  [(ce0209,cq0039),(ce0210,cq0017),(ce0211,cq0024),(ce0364,cq0002),(ce0795,cq0015),(ce0796,cq0016),(ce0213,cq0028),(ce0797,cq0017),(ce0214,cq0018),(ce1094,cq0004),(ce0215,cq0013),(ce0369,cq0005),(ce0798,cq0036),(ce0799,cq0037),(ce0217,cq0039),(ce0800,cq0018),(ce0218,cq0017),(ce1098,cq0007),(ce0373,cq0024),(ce0871,cq0002),(ce0801,cq0015),(ce0802,cq0016),(ce0803,cq0017),(ce1309,cq0004),(ce0287,cq0012),(ce0288,cq0013),(ce0289,cq0014),(ce0692,cq0001),(ce0806,cq0028),(ce0694,cq0018),(ce0291,cq0015),(ce0695,cq0013),(ce0292,cq0016),(ce0696,cq0005),(ce0293,cq0017),(ce0697,cq0004),(ce0807,cq0041),(ce0699,cq0034),(ce0295,cq0012),(ce0700,cq0016),(ce0296,cq0013),(ce0701,cq0006),(ce0702,cq0014),(ce0703,cq0001),(ce0808,cq0028),(ce0704,cq0018),(ce0705,cq0013),(ce0707,cq0005),(ce0380,cq0039),(ce0381,cq0017),(ce0382,cq0024),(ce0562,cq0002),(ce0225,cq0015),(ce0226,cq0035),(ce0385,cq0028),(ce0227,cq0042),(ce0386,cq0018),(ce0228,cq0081),(ce0387,cq0013),(ce0388,cq0005),(ce0563,cq0005),(ce0810,cq0036),(ce0229,cq0036),(ce0811,cq0037)]

private def clearedChunk0404 : Poly :=
  [(ce0230,cq0077),(ce0812,cq0018),(ce0390,cq0039),(ce0231,cq0067),(ce1124,cq0007),(ce0391,cq0017),(ce0232,cq0041),(ce0392,cq0024),(ce0393,cq0006),(ce0564,cq0002),(ce0813,cq0032),(ce0233,cq0015),(ce0814,cq0121),(ce0234,cq0044),(ce0815,cq0025),(ce0235,cq0068),(ce1128,cq0039),(ce0397,cq0102),(ce0907,cq0005),(ce0816,cq0032),(ce0817,cq0069),(ce0237,cq0028),(ce0818,cq0023),(ce0400,cq0015),(ce1314,cq0007),(ce0909,cq0007),(ce0819,cq0036),(ce0820,cq0041),(ce1315,cq0012),(ce0145,cq0012),(ce0146,cq0013),(ce0401,cq0014),(ce0711,cq0001),(ce0303,cq0028),(ce0304,cq0034),(ce0149,cq0015),(ce0305,cq0037),(ce0150,cq0016),(ce0306,cq0053),(ce0402,cq0017),(ce0712,cq0008),(ce0713,cq0004),(ce0823,cq0037),(ce0307,cq0041),(ce0714,cq0051),(ce0308,cq0059),(ce0715,cq0019),(ce0153,cq0012),(ce0309,cq0069),(ce0716,cq0014),(ce0154,cq0013),(ce0310,cq0031),(ce0403,cq0014),(ce0717,cq0024),(ce0718,cq0001),(ce0824,cq0121),(ce0311,cq0028),(ce0719,cq0122),(ce0312,cq0029),(ce0720,cq0055),(ce0313,cq0055),(ce0721,cq0017),(ce0722,cq0049),(ce0724,cq0008)]

private def clearedChunk0405 : Poly :=
  [(ce0825,cq0069),(ce0725,cq0123),(ce0315,cq0015),(ce0726,cq0088),(ce0727,cq0028),(ce0728,cq0014),(ce0729,cq0006),(ce0826,cq0041),(ce0730,cq0036),(ce0731,cq0039),(ce0407,cq0028),(ce0408,cq0018),(ce0409,cq0013),(ce0567,cq0005),(ce0242,cq0036),(ce0243,cq0050),(ce0412,cq0037),(ce0244,cq0042),(ce0413,cq0021),(ce0245,cq0105),(ce0414,cq0100),(ce0415,cq0002),(ce0568,cq0006),(ce1346,cq0015),(ce0246,cq0032),(ce1153,cq0016),(ce0247,cq0124),(ce1154,cq0017),(ce0417,cq0037),(ce0248,cq0032),(ce1155,cq0004),(ce0418,cq0025),(ce0249,cq0016),(ce0419,cq0097),(ce0420,cq0005),(ce0569,cq0005),(ce1347,cq0021),(ce0250,cq0032),(ce1156,cq0055),(ce0251,cq0124),(ce1157,cq0036),(ce0422,cq0028),(ce0252,cq0067),(ce1158,cq0007),(ce0423,cq0015),(ce0424,cq0043),(ce0570,cq0007),(ce0949,cq0002),(ce1348,cq0032),(ce0253,cq0036),(ce1159,cq0077),(ce0254,cq0058),(ce1160,cq0049),(ce0427,cq0036),(ce1223,cq0004),(ce0952,cq0007),(ce1349,cq0021),(ce1161,cq0037),(ce0954,cq0039),(ce1317,cq0012),(ce0955,cq0006),(ce1350,cq0015),(ce1351,cq0039),(ce0162,cq0018)]

private def clearedChunk0406 : Poly :=
  [(ce0163,cq0019),(ce0428,cq0020),(ce0734,cq0008),(ce0320,cq0037),(ce0321,cq0032),(ce0166,cq0021),(ce0322,cq0044),(ce0167,cq0022),(ce0323,cq0018),(ce0429,cq0023),(ce0735,cq0008),(ce0736,cq0024),(ce0830,cq0037),(ce0324,cq0121),(ce0737,cq0051),(ce0325,cq0186),(ce0738,cq0019),(ce0170,cq0025),(ce0326,cq0187),(ce0739,cq0014),(ce0171,cq0026),(ce0327,cq0025),(ce0430,cq0027),(ce0740,cq0024),(ce0741,cq0008),(ce0831,cq0124),(ce0328,cq0069),(ce0742,cq0125),(ce0329,cq0184),(ce0743,cq0022),(ce0174,cq0015),(ce0330,cq0142),(ce0744,cq0017),(ce0431,cq0028),(ce0745,cq0023),(ce0746,cq0006),(ce0747,cq0008),(ce0832,cq0084),(ce0331,cq0041),(ce0748,cq0125),(ce0332,cq0029),(ce0749,cq0026),(ce0750,cq0037),(ce0751,cq0014),(ce0753,cq0012),(ce0833,cq0077),(ce0754,cq0029),(ce0755,cq0012),(ce0756,cq0028),(ce0757,cq0007),(ce0835,cq0028),(ce0758,cq0012),(ce0979,cq0039),(ce0980,cq0017),(ce0982,cq0024),(ce0984,cq0002),(ce1352,cq0015),(ce1353,cq0016),(ce0987,cq0041),(ce1322,cq0017),(ce0988,cq0023),(ce1323,cq0004),(ce0990,cq0028),(ce0992,cq0005)]

private def clearedChunk0407 : Poly :=
  [(ce1354,cq0021),(ce1355,cq0055),(ce0995,cq0037),(ce1325,cq0036),(ce0996,cq0034),(ce1326,cq0007),(ce0998,cq0081),(ce1000,cq0002),(ce1356,cq0032),(ce1357,cq0077),(ce1002,cq0041),(ce1328,cq0049),(ce1003,cq0018),(ce1329,cq0004),(ce1005,cq0007),(ce1358,cq0021),(ce1359,cq0037),(ce1007,cq0039),(ce1330,cq0012),(ce1008,cq0006),(ce1360,cq0015),(ce1361,cq0039),(ce0836,cq0018),(ce0759,cq0019),(ce0760,cq0020),(ce0761,cq0008),(ce0837,cq0037),(ce0762,cq0029),(ce0838,cq0029),(ce0763,cq0037),(ce0764,cq0030),(ce0765,cq0017),(ce0766,cq0031),(ce1019,cq0001),(ce0767,cq0024),(ce1362,cq0028),(ce0839,cq0124),(ce1180,cq0018),(ce0768,cq0185),(ce1181,cq0013),(ce0840,cq0032),(ce0769,cq0121),(ce1182,cq0005),(ce0770,cq0030),(ce0771,cq0049),(ce0772,cq0033),(ce1025,cq0004),(ce0773,cq0008),(ce1363,cq0058),(ce0841,cq0084),(ce1183,cq0029),(ce0774,cq0186),(ce1184,cq0041),(ce0842,cq0034),(ce0775,cq0133),(ce1185,cq0006),(ce0776,cq0035),(ce0777,cq0053),(ce0778,cq0012),(ce1030,cq0001),(ce1364,cq0077),(ce0843,cq0077),(ce1186,cq0032),(ce0779,cq0059)]

private def clearedChunk0408 : Poly :=
  [(ce1187,cq0100),(ce0844,cq0012),(ce0780,cq0035),(ce1269,cq0005),(ce0781,cq0007),(ce1033,cq0006),(ce1365,cq0058),(ce0845,cq0028),(ce1188,cq0034),(ce0782,cq0015),(ce1273,cq0039),(ce1035,cq0007),(ce1366,cq0028),(ce1367,cq0012),(ce1040,cq0012),(ce1041,cq0013),(ce1043,cq0014),(ce1045,cq0001),(ce1368,cq0028),(ce1369,cq0018),(ce1048,cq0036),(ce1337,cq0013),(ce1049,cq0035),(ce1338,cq0005),(ce1051,cq0015),(ce1053,cq0004),(ce1370,cq0058),(ce1371,cq0029),(ce1056,cq0034),(ce1340,cq0041),(ce1057,cq0037),(ce1341,cq0006),(ce1059,cq0038),(ce1061,cq0001),(ce1372,cq0077),(ce1373,cq0032),(ce1063,cq0036),(ce1343,cq0100),(ce1064,cq0016),(ce1344,cq0005),(ce1066,cq0006),(ce1374,cq0058),(ce1375,cq0034),(ce1068,cq0012),(ce1345,cq0039),(ce1069,cq0007),(ce1376,cq0028),(ce1377,cq0012)]

private def clearedChunk0409 : Poly :=
  [(ce1823,cq0015),(ce1824,cq0035),(ce1825,cq0023),(ce1826,cq0097),(ce1827,cq0146),(ce1828,cq0000),(ce1829,cq0021),(ce1830,cq0124),(ce1831,cq0113),(ce1832,cq0055),(ce1833,cq0053),(ce1834,cq0004),(ce1835,cq0032),(ce1836,cq0148),(ce1837,cq0185),(ce1838,cq0104),(ce1839,cq0128),(ce1840,cq0008),(ce1841,cq0021),(ce1842,cq0124),(ce1843,cq0113),(ce1844,cq0055),(ce1845,cq0053),(ce1846,cq0004),(ce1847,cq0015),(ce1848,cq0035),(ce1849,cq0023),(ce1850,cq0097),(ce1851,cq0146),(ce1852,cq0000),(ce1853,cq0029),(ce1854,cq0171),(ce1855,cq0070),(ce1856,cq0188),(ce1857,cq0151),(ce1858,cq0175),(ce1859,cq0189),(ce1860,cq0190),(ce1861,cq0191),(ce1862,cq0192),(ce1863,cq0075),(ce1864,cq0105),(ce1865,cq0193),(ce1866,cq0194),(ce1867,cq0195),(ce1868,cq0196),(ce1869,cq0197),(ce1870,cq0107),(ce1871,cq0198),(ce1872,cq0199),(ce1873,cq0200),(ce1874,cq0201),(ce1875,cq0110),(ce1876,cq0105),(ce1877,cq0202),(ce1878,cq0203),(ce1879,cq0204),(ce1880,cq0205),(ce1881,cq0206),(ce1882,cq0175),(ce1883,cq0021),(ce1884,cq0121),(ce1885,cq0032),(ce1886,cq0041)]

private def clearedChunk0410 : Poly :=
  [(ce1887,cq0006),(ce1888,cq0113),(ce1889,cq0207),(ce1890,cq0208),(ce1891,cq0171),(ce1892,cq0137),(ce1893,cq0106),(ce1894,cq0191),(ce1895,cq0209),(ce1896,cq0210),(ce1897,cq0190),(ce1898,cq0183),(ce1899,cq0097),(ce1900,cq0211),(ce1901,cq0212),(ce1902,cq0213),(ce1903,cq0214),(ce1904,cq0215),(ce1905,cq0048),(ce1906,cq0216),(ce1907,cq0217),(ce1908,cq0218),(ce1909,cq0219),(ce1910,cq0220),(ce1911,cq0097),(ce1912,cq0221),(ce1913,cq0222),(ce1914,cq0223),(ce1915,cq0224),(ce1916,cq0225),(ce1917,cq0106),(ce1918,cq0226),(ce1919,cq0227),(ce1920,cq0228),(ce1921,cq0126),(ce1922,cq0015),(ce1923,cq0032),(ce1924,cq0060),(ce1925,cq0051),(ce1926,cq0013),(ce1927,cq0113),(ce1928,cq0207),(ce1929,cq0208),(ce1930,cq0171),(ce1931,cq0137),(ce1932,cq0106),(ce1933,cq0229),(ce1934,cq0230),(ce1935,cq0231),(ce1936,cq0232),(ce1937,cq0073),(ce1938,cq0097),(ce1939,cq0233),(ce1940,cq0234),(ce1941,cq0235),(ce1942,cq0236),(ce1943,cq0237),(ce1944,cq0048),(ce1945,cq0238),(ce1946,cq0239),(ce1947,cq0240),(ce1948,cq0241),(ce1949,cq0242),(ce1950,cq0097)]

private def clearedChunk0411 : Poly :=
  [(ce1951,cq0243),(ce1952,cq0244),(ce1953,cq0245),(ce1954,cq0246),(ce1955,cq0247),(ce1956,cq0106),(ce1957,cq0248),(ce1958,cq0249),(ce1959,cq0250),(ce1960,cq0251),(ce1961,cq0018),(ce1962,cq0252),(ce1963,cq0253),(ce1964,cq0254),(ce1965,cq0019),(ce1966,cq0021),(ce1967,cq0058),(ce1968,cq0015),(ce1969,cq0029),(ce1970,cq0171),(ce1971,cq0070),(ce1972,cq0188),(ce1973,cq0151),(ce1974,cq0175),(ce1975,cq0255),(ce1976,cq0256),(ce1977,cq0257),(ce1978,cq0258),(ce1979,cq0149),(ce1980,cq0105),(ce1981,cq0259),(ce1982,cq0260),(ce1983,cq0261),(ce1984,cq0262),(ce1985,cq0263),(ce1986,cq0107),(ce1987,cq0264),(ce1988,cq0265),(ce1989,cq0266),(ce1990,cq0256),(ce1991,cq0267),(ce1992,cq0105),(ce1993,cq0268),(ce1994,cq0269),(ce1995,cq0270),(ce1996,cq0271),(ce1997,cq0272),(ce1998,cq0175),(ce1999,cq0273),(ce2000,cq0274),(ce2001,cq0275),(ce2002,cq0276),(ce2003,cq0015),(ce2004,cq0191),(ce2005,cq0232),(ce2006,cq0242),(ce2007,cq0019),(ce2008,cq0089),(ce2009,cq0124),(ce2010,cq0036),(ce2011,cq0015),(ce2012,cq0039),(ce2013,cq0015),(ce2014,cq0035)]

private def clearedChunk0412 : Poly :=
  [(ce2015,cq0023),(ce2016,cq0097),(ce2017,cq0146),(ce2018,cq0000),(ce2019,cq0108),(ce2020,cq0277),(ce2021,cq0186),(ce2022,cq0069),(ce2023,cq0018),(ce2024,cq0004),(ce2025,cq0278),(ce2026,cq0279),(ce2027,cq0280),(ce2028,cq0281),(ce2029,cq0129),(ce2030,cq0008),(ce2031,cq0191),(ce2032,cq0199),(ce2033,cq0282),(ce2034,cq0170),(ce2035,cq0031),(ce2036,cq0004),(ce2037,cq0283),(ce2038,cq0284),(ce2039,cq0285),(ce2040,cq0286),(ce2041,cq0155),(ce2042,cq0000),(ce2043,cq0191),(ce2044,cq0287),(ce2045,cq0288),(ce2046,cq0055),(ce2047,cq0006),(ce2048,cq0278),(ce2049,cq0289),(ce2050,cq0123),(ce2051,cq0013),(ce2052,cq0108),(ce2053,cq0077),(ce2054,cq0015),(ce2055,cq0015),(ce2056,cq0039)]

private def clearedChunk0413 : Poly :=
  [(ce2057,cq0041),(ce2058,cq0029),(ce2059,cq0055),(ce2060,cq0023),(ce2061,cq0105),(ce2062,cq0002),(ce2063,cq0121),(ce2064,cq0290),(ce2065,cq0170),(ce2066,cq0113),(ce2067,cq0035),(ce2068,cq0006),(ce2069,cq0084),(ce2070,cq0288),(ce2071,cq0291),(ce2072,cq0185),(ce2073,cq0092),(ce2074,cq0014),(ce2075,cq0121),(ce2076,cq0290),(ce2077,cq0170),(ce2078,cq0113),(ce2079,cq0035),(ce2080,cq0006),(ce2081,cq0041),(ce2082,cq0029),(ce2083,cq0055),(ce2084,cq0023),(ce2085,cq0105),(ce2086,cq0002),(ce2087,cq0121),(ce2088,cq0290),(ce2089,cq0170),(ce2090,cq0113),(ce2091,cq0035),(ce2092,cq0006),(ce2093,cq0292),(ce2094,cq0250),(ce2095,cq0293),(ce2096,cq0198),(ce2097,cq0294),(ce2098,cq0015),(ce2099,cq0295),(ce2100,cq0296),(ce2101,cq0297),(ce2102,cq0298),(ce2103,cq0276),(ce2104,cq0018),(ce2105,cq0295),(ce2106,cq0299),(ce2107,cq0300),(ce2108,cq0229),(ce2109,cq0109),(ce2110,cq0015),(ce2111,cq0292),(ce2112,cq0301),(ce2113,cq0227),(ce2114,cq0302),(ce2115,cq0044),(ce2116,cq0006),(ce2117,cq0121),(ce2118,cq0186),(ce2119,cq0084),(ce2120,cq0021)]

private def clearedChunk0414 : Poly :=
  [(ce2121,cq0039),(ce2122,cq0084),(ce2123,cq0288),(ce2124,cq0291),(ce2125,cq0185),(ce2126,cq0092),(ce2127,cq0014),(ce2128,cq0303),(ce2129,cq0304),(ce2130,cq0305),(ce2131,cq0306),(ce2132,cq0162),(ce2133,cq0018),(ce2134,cq0249),(ce2135,cq0307),(ce2136,cq0308),(ce2137,cq0309),(ce2138,cq0310),(ce2139,cq0042),(ce2140,cq0311),(ce2141,cq0312),(ce2142,cq0313),(ce2143,cq0314),(ce2144,cq0315),(ce2145,cq0018),(ce2146,cq0249),(ce2147,cq0316),(ce2148,cq0317),(ce2149,cq0306),(ce2150,cq0142),(ce2151,cq0014),(ce2152,cq0303),(ce2153,cq0248),(ce2154,cq0303),(ce2155,cq0318),(ce2156,cq0016),(ce2157,cq0084),(ce2158,cq0318),(ce2159,cq0060),(ce2160,cq0018),(ce2161,cq0121),(ce2162,cq0290),(ce2163,cq0170),(ce2164,cq0113),(ce2165,cq0035),(ce2166,cq0006),(ce2167,cq0279),(ce2168,cq0319),(ce2169,cq0320),(ce2170,cq0321),(ce2171,cq0187),(ce2172,cq0015),(ce2173,cq0297),(ce2174,cq0322),(ce2175,cq0323),(ce2176,cq0324),(ce2177,cq0251),(ce2178,cq0018),(ce2179,cq0325),(ce2180,cq0326),(ce2181,cq0327),(ce2182,cq0210),(ce2183,cq0328),(ce2184,cq0015)]

private def clearedChunk0415 : Poly :=
  [(ce2185,cq0325),(ce2186,cq0329),(ce2187,cq0325),(ce2188,cq0298),(ce2189,cq0127),(ce2190,cq0006),(ce2191,cq0297),(ce2192,cq0330),(ce2193,cq0331),(ce2194,cq0189),(ce2195,cq0016),(ce2196,cq0279),(ce2197,cq0332),(ce2198,cq0333),(ce2199,cq0034),(ce2200,cq0121),(ce2201,cq0108),(ce2202,cq0041),(ce2203,cq0041),(ce2204,cq0029),(ce2205,cq0055),(ce2206,cq0023),(ce2207,cq0105),(ce2208,cq0002),(ce2209,cq0116),(ce2210,cq0255),(ce2211,cq0334),(ce2212,cq0073),(ce2213,cq0037),(ce2214,cq0006),(ce2215,cq0279),(ce2216,cq0259),(ce2217,cq0335),(ce2218,cq0336),(ce2219,cq0180),(ce2220,cq0014),(ce2221,cq0337),(ce2222,cq0264),(ce2223,cq0338),(ce2224,cq0226),(ce2225,cq0022),(ce2226,cq0006),(ce2227,cq0339),(ce2228,cq0268),(ce2229,cq0340),(ce2230,cq0341),(ce2231,cq0045),(ce2232,cq0002),(ce2233,cq0337),(ce2234,cq0273),(ce2235,cq0342),(ce2236,cq0113),(ce2237,cq0039),(ce2238,cq0279),(ce2239,cq0191),(ce2240,cq0276),(ce2241,cq0018),(ce2242,cq0116),(ce2243,cq0089),(ce2244,cq0041),(ce2245,cq0041),(ce2246,cq0015)]

private def clearedChunk0416 : Poly :=
  [(ce2247,cq0041),(ce2248,cq0059),(ce2249,cq0124),(ce2250,cq0117),(ce2251,cq0182),(ce2252,cq0145),(ce2253,cq0001),(ce2254,cq0121),(ce2255,cq0278),(ce2256,cq0292),(ce2257,cq0288),(ce2258,cq0171),(ce2259,cq0031),(ce2260,cq0007),(ce2261,cq0084),(ce2262,cq0228),(ce2263,cq0342),(ce2264,cq0343),(ce2265,cq0344),(ce2266,cq0152),(ce2267,cq0024),(ce2268,cq0121),(ce2269,cq0278),(ce2270,cq0292),(ce2271,cq0288),(ce2272,cq0171),(ce2273,cq0031),(ce2274,cq0007),(ce2275,cq0041),(ce2276,cq0059),(ce2277,cq0124),(ce2278,cq0117),(ce2279,cq0182),(ce2280,cq0145),(ce2281,cq0001),(ce2282,cq0124),(ce2283,cq0036),(ce2284,cq0345),(ce2285,cq0055),(ce2286,cq0346),(ce2287,cq0029),(ce2288,cq0347),(ce2289,cq0035),(ce2290,cq0348),(ce2291,cq0079),(ce2292,cq0349),(ce2293,cq0001),(ce2294,cq0106),(ce2295,cq0350),(ce2296,cq0108),(ce2297,cq0351),(ce2298,cq0170),(ce2299,cq0317),(ce2300,cq0290),(ce2301,cq0352),(ce2302,cq0124),(ce2303,cq0353),(ce2304,cq0023),(ce2305,cq0354),(ce2306,cq0007),(ce2307,cq0097),(ce2308,cq0293),(ce1081,cq0089),(ce2309,cq0355)]

private def clearedChunk0417 : Poly :=
  [(ce2310,cq0291),(ce2311,cq0356),(ce2312,cq0288),(ce2313,cq0357),(ce2314,cq0148),(ce2315,cq0358),(ce2316,cq0087),(ce2317,cq0359),(ce2318,cq0024),(ce2319,cq0048),(ce2320,cq0360),(ce1084,cq0108),(ce2321,cq0361),(ce2322,cq0170),(ce2323,cq0362),(ce2324,cq0290),(ce2325,cq0363),(ce2326,cq0124),(ce2327,cq0364),(ce2328,cq0023),(ce2329,cq0365),(ce2330,cq0007),(ce2331,cq0097),(ce2332,cq0366),(ce1087,cq0036),(ce2333,cq0367),(ce2334,cq0055),(ce2335,cq0368),(ce2336,cq0029),(ce2337,cq0369),(ce2338,cq0035),(ce2339,cq0370),(ce2340,cq0079),(ce2341,cq0371),(ce2342,cq0001),(ce2343,cq0106),(ce2344,cq0121),(ce2345,cq0189),(ce2346,cq0289),(ce2347,cq0186),(ce2348,cq0044),(ce2349,cq0012),(ce2057,cq0041),(ce2058,cq0029),(ce2059,cq0055),(ce2060,cq0023),(ce2061,cq0105),(ce2062,cq0002),(ce2063,cq0121),(ce2064,cq0290),(ce2065,cq0170),(ce2066,cq0113),(ce2067,cq0035),(ce2068,cq0006),(ce2069,cq0084),(ce2070,cq0288),(ce2071,cq0291),(ce2072,cq0185),(ce2073,cq0092),(ce2074,cq0014),(ce2075,cq0121),(ce2076,cq0290),(ce2077,cq0170),(ce2078,cq0113)]

private def clearedChunk0418 : Poly :=
  [(ce2079,cq0035),(ce2080,cq0006),(ce2081,cq0041),(ce2082,cq0029),(ce2083,cq0055),(ce2084,cq0023),(ce2085,cq0105),(ce2086,cq0002),(ce2350,cq0170),(ce2351,cq0108),(ce2352,cq0283),(ce2353,cq0170),(ce2354,cq0372),(ce2355,cq0290),(ce2356,cq0373),(ce2357,cq0124),(ce2358,cq0374),(ce2359,cq0023),(ce2360,cq0375),(ce2361,cq0007),(ce2362,cq0105),(ce2363,cq0337),(ce2364,cq0226),(ce2365,cq0376),(ce2366,cq0377),(ce2367,cq0378),(ce2368,cq0379),(ce2369,cq0380),(ce2370,cq0381),(ce2371,cq0382),(ce2372,cq0383),(ce2373,cq0384),(ce2374,cq0028),(ce2375,cq0035),(ce2376,cq0385),(ce1109,cq0386),(ce2377,cq0387),(ce1192,cq0388),(ce2378,cq0389),(ce2379,cq0304),(ce2380,cq0390),(ce2381,cq0391),(ce2382,cq0392),(ce2383,cq0393),(ce2384,cq0394),(ce2385,cq0016),(ce2386,cq0092),(ce2387,cq0395),(ce1112,cq0386),(ce2388,cq0396),(ce1193,cq0397),(ce2389,cq0398),(ce2390,cq0399),(ce2391,cq0400),(ce2392,cq0401),(ce2393,cq0402),(ce2394,cq0125),(ce2395,cq0403),(ce2396,cq0028),(ce2397,cq0035),(ce2398,cq0404),(ce1115,cq0226),(ce2399,cq0405),(ce1194,cq0406)]

private def clearedChunk0419 : Poly :=
  [(ce2400,cq0407),(ce2401,cq0332),(ce2402,cq0408),(ce2403,cq0333),(ce2404,cq0409),(ce2405,cq0051),(ce2406,cq0410),(ce2407,cq0007),(ce2408,cq0105),(ce2409,cq0295),(ce2410,cq0108),(ce2411,cq0411),(ce2412,cq0116),(ce2413,cq0404),(ce2414,cq0089),(ce2415,cq0412),(ce2416,cq0058),(ce2417,cq0315),(ce2418,cq0012),(ce2419,cq0036),(ce2420,cq0084),(ce2421,cq0288),(ce2422,cq0192),(ce2423,cq0383),(ce2424,cq0016),(ce2087,cq0121),(ce2088,cq0290),(ce2089,cq0170),(ce2090,cq0113),(ce2091,cq0035),(ce2092,cq0006),(ce2093,cq0292),(ce2094,cq0250),(ce2095,cq0293),(ce2096,cq0198),(ce2097,cq0294),(ce2098,cq0015),(ce2099,cq0295),(ce2100,cq0296),(ce2101,cq0297),(ce2102,cq0298),(ce2103,cq0276),(ce2104,cq0018),(ce2105,cq0295),(ce2106,cq0299),(ce2107,cq0300),(ce2108,cq0229),(ce2109,cq0109),(ce2110,cq0015),(ce2111,cq0292),(ce2112,cq0301),(ce2113,cq0227),(ce2114,cq0302),(ce2115,cq0044),(ce2116,cq0006),(ce2117,cq0121),(ce2118,cq0186),(ce2119,cq0084),(ce2120,cq0021),(ce2121,cq0039),(ce2425,cq0170),(ce2426,cq0089),(ce2427,cq0283),(ce2428,cq0291)]

private def clearedChunk0420 : Poly :=
  [(ce2429,cq0372),(ce2430,cq0288),(ce2431,cq0373),(ce2432,cq0148),(ce2433,cq0374),(ce2434,cq0087),(ce2435,cq0375),(ce2436,cq0024),(ce2437,cq0105),(ce2438,cq0413),(ce2439,cq0306),(ce2440,cq0414),(ce2441,cq0297),(ce2442,cq0415),(ce2443,cq0416),(ce2444,cq0417),(ce2445,cq0303),(ce2446,cq0300),(ce2447,cq0061),(ce2448,cq0418),(ce2449,cq0016),(ce2450,cq0035),(ce2451,cq0419),(ce1140,cq0420),(ce2452,cq0421),(ce1203,cq0422),(ce2453,cq0423),(ce2454,cq0424),(ce2455,cq0425),(ce2456,cq0426),(ce2457,cq0427),(ce2458,cq0428),(ce2459,cq0429),(ce2460,cq0019),(ce2461,cq0092),(ce2462,cq0430),(ce1143,cq0330),(ce2463,cq0431),(ce1205,cq0432),(ce2464,cq0433),(ce2465,cq0434),(ce2466,cq0435),(ce2467,cq0436),(ce2468,cq0437),(ce2469,cq0189),(ce2470,cq0438),(ce2471,cq0016),(ce2472,cq0035),(ce2473,cq0439),(ce1146,cq0420),(ce2474,cq0440),(ce1207,cq0441),(ce2475,cq0442),(ce2476,cq0443),(ce2477,cq0444),(ce2478,cq0303),(ce2479,cq0445),(ce2480,cq0138),(ce2481,cq0446),(ce2482,cq0024),(ce2483,cq0105),(ce2484,cq0311),(ce1208,cq0306),(ce2485,cq0447)]

private def clearedChunk0421 : Poly :=
  [(ce2486,cq0331),(ce2487,cq0448),(ce2488,cq0306),(ce2489,cq0449),(ce2490,cq0277),(ce2491,cq0450),(ce2492,cq0018),(ce2493,cq0034),(ce2494,cq0227),(ce2495,cq0089),(ce2496,cq0451),(ce2497,cq0277),(ce2498,cq0452),(ce2499,cq0083),(ce2500,cq0403),(ce2501,cq0016),(ce2502,cq0044),(ce2503,cq0121),(ce2504,cq0186),(ce2505,cq0124),(ce2506,cq0036),(ce2122,cq0084),(ce2123,cq0288),(ce2124,cq0291),(ce2125,cq0185),(ce2126,cq0092),(ce2127,cq0014),(ce2128,cq0303),(ce2129,cq0304),(ce2130,cq0305),(ce2131,cq0306),(ce2132,cq0162),(ce2133,cq0018),(ce2134,cq0249),(ce2135,cq0307),(ce2136,cq0308),(ce2137,cq0309),(ce2138,cq0310),(ce2139,cq0042),(ce2140,cq0311),(ce2141,cq0312),(ce2142,cq0313),(ce2143,cq0314),(ce2144,cq0315),(ce2145,cq0018),(ce2146,cq0249),(ce2147,cq0316),(ce2148,cq0317),(ce2149,cq0306),(ce2150,cq0142),(ce2151,cq0014),(ce2152,cq0303),(ce2153,cq0248),(ce2154,cq0303),(ce2155,cq0318),(ce2156,cq0016),(ce2157,cq0084),(ce2158,cq0318),(ce2159,cq0060),(ce2160,cq0018),(ce2507,cq0124),(ce2508,cq0108),(ce2509,cq0345),(ce2510,cq0170)]

private def clearedChunk0422 : Poly :=
  [(ce2511,cq0346),(ce2512,cq0290),(ce2513,cq0347),(ce2514,cq0124),(ce2515,cq0348),(ce2516,cq0023),(ce2517,cq0349),(ce2518,cq0007),(ce2519,cq0106),(ce2520,cq0303),(ce2521,cq0191),(ce2522,cq0453),(ce2523,cq0413),(ce2524,cq0454),(ce2525,cq0455),(ce2526,cq0456),(ce2527,cq0457),(ce2528,cq0458),(ce2529,cq0135),(ce2530,cq0459),(ce2531,cq0028),(ce2532,cq0097),(ce2533,cq0460),(ce1167,cq0304),(ce2534,cq0461),(ce1231,cq0419),(ce2535,cq0462),(ce2536,cq0463),(ce2537,cq0464),(ce2538,cq0465),(ce2539,cq0466),(ce2540,cq0202),(ce2541,cq0467),(ce2542,cq0016),(ce2543,cq0048),(ce2544,cq0468),(ce1170,cq0469),(ce2545,cq0470),(ce1233,cq0430),(ce2546,cq0471),(ce2547,cq0472),(ce2548,cq0473),(ce2549,cq0474),(ce2550,cq0475),(ce2551,cq0476),(ce2552,cq0477),(ce2553,cq0028),(ce2554,cq0097),(ce2555,cq0478),(ce1173,cq0469),(ce2556,cq0479),(ce1235,cq0439),(ce2557,cq0480),(ce2558,cq0469),(ce2559,cq0481),(ce2560,cq0391),(ce2561,cq0482),(ce2562,cq0123),(ce2563,cq0483),(ce2564,cq0007),(ce2565,cq0106),(ce2566,cq0325),(ce1236,cq0304),(ce2567,cq0484)]

private def clearedChunk0423 : Poly :=
  [(ce2568,cq0311),(ce2569,cq0485),(ce2570,cq0248),(ce2571,cq0456),(ce2572,cq0315),(ce2573,cq0486),(ce2574,cq0018),(ce2575,cq0036),(ce2576,cq0337),(ce2577,cq0191),(ce2578,cq0453),(ce2579,cq0227),(ce2580,cq0487),(ce2581,cq0302),(ce2582,cq0488),(ce2583,cq0037),(ce2584,cq0044),(ce2585,cq0315),(ce2586,cq0108),(ce2587,cq0198),(ce2588,cq0121),(ce2589,cq0315),(ce2590,cq0036),(ce2591,cq0021),(ce2592,cq0041),(ce2593,cq0034),(ce2594,cq0028),(ce2161,cq0121),(ce2162,cq0290),(ce2163,cq0170),(ce2164,cq0113),(ce2165,cq0035),(ce2166,cq0006),(ce2167,cq0279),(ce2168,cq0319),(ce2169,cq0320),(ce2170,cq0321),(ce2171,cq0187),(ce2172,cq0015),(ce2173,cq0297),(ce2174,cq0322),(ce2175,cq0323),(ce2176,cq0324),(ce2177,cq0251),(ce2178,cq0018),(ce2179,cq0325),(ce2180,cq0326),(ce2181,cq0327),(ce2182,cq0210),(ce2183,cq0328),(ce2184,cq0015),(ce2185,cq0325),(ce2186,cq0329),(ce2187,cq0325),(ce2188,cq0298),(ce2189,cq0127),(ce2190,cq0006),(ce2191,cq0297),(ce2192,cq0330),(ce2193,cq0331),(ce2194,cq0189),(ce2195,cq0016),(ce2196,cq0279),(ce2197,cq0332)]

private def clearedChunk0424 : Poly :=
  [(ce2198,cq0333),(ce2199,cq0034),(ce2200,cq0121),(ce2201,cq0108),(ce2202,cq0041),(ce2595,cq0041),(ce2596,cq0036),(ce2597,cq0059),(ce2598,cq0055),(ce2599,cq0124),(ce2600,cq0029),(ce2601,cq0117),(ce2602,cq0035),(ce2603,cq0182),(ce2604,cq0079),(ce2605,cq0145),(ce2606,cq0001),(ce2607,cq0001),(ce2608,cq0116),(ce2609,cq0186),(ce2610,cq0321),(ce2611,cq0486),(ce2612,cq0227),(ce2613,cq0489),(ce2614,cq0193),(ce2615,cq0160),(ce2616,cq0276),(ce2617,cq0034),(ce2618,cq0082),(ce2619,cq0007),(ce2620,cq0007),(ce2621,cq0279),(ce1258,cq0191),(ce2622,cq0304),(ce1259,cq0337),(ce2623,cq0490),(ce2624,cq0491),(ce2625,cq0492),(ce2626,cq0493),(ce2627,cq0494),(ce2628,cq0132),(ce2629,cq0495),(ce2630,cq0024),(ce2631,cq0024),(ce2632,cq0337),(ce1263,cq0259),(ce2633,cq0496),(ce1264,cq0497),(ce2634,cq0498),(ce2635,cq0211),(ce2636,cq0499),(ce2637,cq0292),(ce2638,cq0196),(ce2639,cq0067),(ce2640,cq0132),(ce2641,cq0007),(ce2642,cq0007),(ce2643,cq0339),(ce1268,cq0273),(ce2644,cq0500),(ce1270,cq0501),(ce2645,cq0502),(ce2646,cq0503),(ce2647,cq0504)]

private def clearedChunk0425 : Poly :=
  [(ce2648,cq0505),(ce2649,cq0506),(ce2650,cq0141),(ce2651,cq0507),(ce2652,cq0001),(ce2653,cq0001),(ce2654,cq0337),(ce1274,cq0259),(ce2655,cq0508),(ce2656,cq0339),(ce2657,cq0509),(ce2658,cq0510),(ce2659,cq0283),(ce2660,cq0124),(ce2661,cq0294),(ce2662,cq0012),(ce2663,cq0012),(ce2664,cq0279),(ce2665,cq0191),(ce2666,cq0259),(ce2667,cq0279),(ce2668,cq0511),(ce2669,cq0393),(ce2670,cq0220),(ce2671,cq0016),(ce2672,cq0016),(ce2673,cq0116),(ce2674,cq0186),(ce2675,cq0278),(ce2676,cq0084),(ce2677,cq0160),(ce2678,cq0036),(ce2679,cq0036),(ce2680,cq0041),(ce2681,cq0036),(ce2682,cq0034),(ce2683,cq0028),(ce2684,cq0028),(ce2203,cq0041),(ce2204,cq0029),(ce2205,cq0055),(ce2206,cq0023),(ce2207,cq0105),(ce2208,cq0002),(ce2209,cq0116),(ce2210,cq0255),(ce2211,cq0334),(ce2212,cq0073),(ce2213,cq0037),(ce2214,cq0006),(ce2215,cq0279),(ce2216,cq0259),(ce2217,cq0335),(ce2218,cq0336),(ce2219,cq0180),(ce2220,cq0014),(ce2221,cq0337),(ce2222,cq0264),(ce2223,cq0338),(ce2224,cq0226),(ce2225,cq0022),(ce2226,cq0006),(ce2227,cq0339),(ce2228,cq0268)]

private def clearedChunk0426 : Poly :=
  [(ce2229,cq0340),(ce2230,cq0341),(ce2231,cq0045),(ce2232,cq0002),(ce2233,cq0337),(ce2234,cq0273),(ce2235,cq0342),(ce2236,cq0113),(ce2237,cq0039),(ce2238,cq0279),(ce2239,cq0191),(ce2240,cq0276),(ce2241,cq0018),(ce2242,cq0116),(ce2243,cq0089),(ce2244,cq0041),(ce2245,cq0041),(ce2246,cq0015)]

private def clearedChunk0427 : Poly :=
  [(ce2685,cq0015),(ce2686,cq0035),(ce2687,cq0023),(ce2688,cq0097),(ce2689,cq0146),(ce2690,cq0000),(ce2691,cq0021),(ce2692,cq0124),(ce2693,cq0113),(ce2694,cq0055),(ce2695,cq0053),(ce2696,cq0004),(ce2697,cq0032),(ce2698,cq0148),(ce2699,cq0185),(ce2700,cq0104),(ce2701,cq0128),(ce2702,cq0008),(ce2703,cq0021),(ce2704,cq0124),(ce2705,cq0113),(ce2706,cq0055),(ce2707,cq0053),(ce2708,cq0004),(ce2709,cq0015),(ce2710,cq0035),(ce2711,cq0023),(ce2712,cq0097),(ce2713,cq0146),(ce2714,cq0000),(ce2248,cq0028),(ce2249,cq0023),(ce2250,cq0035),(ce2251,cq0053),(ce2252,cq0106),(ce2253,cq0003),(ce2255,cq0058),(ce2256,cq0113),(ce2257,cq0124),(ce2258,cq0029),(ce2259,cq0097),(ce2260,cq0005),(ce2262,cq0077),(ce2263,cq0185),(ce2264,cq0148),(ce2265,cq0117),(ce2266,cq0048),(ce2267,cq0010),(ce2269,cq0058),(ce2270,cq0113),(ce2271,cq0124),(ce2272,cq0029),(ce2273,cq0097),(ce2274,cq0005),(ce2276,cq0028),(ce2277,cq0023),(ce2278,cq0035),(ce2279,cq0053),(ce2280,cq0106),(ce2281,cq0003),(ce2715,cq0029),(ce2716,cq0171),(ce2717,cq0070),(ce2718,cq0188)]

private def clearedChunk0428 : Poly :=
  [(ce2719,cq0151),(ce2720,cq0175),(ce2721,cq0189),(ce2722,cq0190),(ce2723,cq0191),(ce2724,cq0192),(ce2725,cq0075),(ce2726,cq0105),(ce2727,cq0193),(ce2728,cq0194),(ce2729,cq0195),(ce2730,cq0196),(ce2731,cq0197),(ce2732,cq0107),(ce2733,cq0198),(ce2734,cq0199),(ce2735,cq0200),(ce2736,cq0201),(ce2737,cq0110),(ce2738,cq0105),(ce2739,cq0202),(ce2740,cq0203),(ce2741,cq0204),(ce2742,cq0205),(ce2743,cq0206),(ce2744,cq0175),(ce2745,cq0021),(ce2746,cq0121),(ce2747,cq0032),(ce2748,cq0041),(ce2749,cq0006),(ce2284,cq0055),(ce2286,cq0070),(ce2288,cq0171),(ce2290,cq0172),(ce2292,cq0178),(ce2294,cq0512),(ce2297,cq0315),(ce2299,cq0513),(ce2301,cq0279),(ce2303,cq0514),(ce2305,cq0030),(ce2307,cq0079),(ce2309,cq0515),(ce2311,cq0516),(ce2313,cq0517),(ce2315,cq0438),(ce2317,cq0518),(ce2319,cq0153),(ce2321,cq0381),(ce2323,cq0519),(ce2325,cq0520),(ce2327,cq0521),(ce2329,cq0074),(ce2331,cq0079),(ce2333,cq0251),(ce2335,cq0522),(ce2337,cq0523),(ce2339,cq0354),(ce2341,cq0524),(ce2343,cq0512),(ce2345,cq0058),(ce2346,cq0108),(ce2347,cq0077)]

private def clearedChunk0429 : Poly :=
  [(ce2348,cq0036),(ce2349,cq0007),(ce2750,cq0113),(ce2751,cq0207),(ce2752,cq0208),(ce2753,cq0171),(ce2754,cq0137),(ce2755,cq0106),(ce2756,cq0191),(ce2757,cq0209),(ce2758,cq0210),(ce2759,cq0190),(ce2760,cq0183),(ce2761,cq0097),(ce2762,cq0211),(ce2763,cq0212),(ce2764,cq0213),(ce2765,cq0214),(ce2766,cq0215),(ce2767,cq0048),(ce2768,cq0216),(ce2769,cq0217),(ce2770,cq0218),(ce2771,cq0219),(ce2772,cq0220),(ce2773,cq0097),(ce2774,cq0221),(ce2775,cq0222),(ce2776,cq0223),(ce2777,cq0224),(ce2778,cq0225),(ce2779,cq0106),(ce2780,cq0226),(ce2781,cq0227),(ce2782,cq0228),(ce2783,cq0126),(ce2784,cq0015),(ce2785,cq0032),(ce2786,cq0060),(ce2787,cq0051),(ce2788,cq0013),(ce2352,cq0124),(ce2354,cq0208),(ce2356,cq0207),(ce2358,cq0070),(ce2360,cq0182),(ce2362,cq0146),(ce2365,cq0279),(ce2367,cq0525),(ce2369,cq0474),(ce2371,cq0513),(ce2373,cq0173),(ce2375,cq0053),(ce2377,cq0338),(ce2378,cq0526),(ce2380,cq0527),(ce2382,cq0528),(ce2384,cq0529),(ce2386,cq0128),(ce2388,cq0530),(ce2389,cq0531),(ce2391,cq0532),(ce2393,cq0533),(ce2395,cq0534)]

private def clearedChunk0430 : Poly :=
  [(ce2397,cq0053),(ce2399,cq0535),(ce2400,cq0536),(ce2402,cq0230),(ce2404,cq0537),(ce2406,cq0538),(ce2408,cq0146),(ce2411,cq0292),(ce2413,cq0332),(ce2415,cq0366),(ce2417,cq0122),(ce2419,cq0028),(ce2421,cq0077),(ce2422,cq0083),(ce2423,cq0044),(ce2424,cq0017),(ce2789,cq0113),(ce2790,cq0207),(ce2791,cq0208),(ce2792,cq0171),(ce2793,cq0137),(ce2794,cq0106),(ce2795,cq0229),(ce2796,cq0230),(ce2797,cq0231),(ce2798,cq0232),(ce2799,cq0073),(ce2800,cq0097),(ce2801,cq0233),(ce2802,cq0234),(ce2803,cq0235),(ce2804,cq0236),(ce2805,cq0237),(ce2806,cq0048),(ce2807,cq0238),(ce2808,cq0239),(ce2809,cq0240),(ce2810,cq0241),(ce2811,cq0242),(ce2812,cq0097),(ce2813,cq0243),(ce2814,cq0244),(ce2815,cq0245),(ce2816,cq0246),(ce2817,cq0247),(ce2818,cq0106),(ce2819,cq0248),(ce2820,cq0249),(ce2821,cq0250),(ce2822,cq0251),(ce2823,cq0018),(ce2824,cq0252),(ce2825,cq0253),(ce2826,cq0254),(ce2827,cq0019),(ce2828,cq0021),(ce2829,cq0058),(ce2830,cq0015),(ce2427,cq0124),(ce2429,cq0208),(ce2431,cq0207),(ce2433,cq0070),(ce2435,cq0182),(ce2437,cq0146)]

private def clearedChunk0431 : Poly :=
  [(ce2440,cq0401),(ce2442,cq0223),(ce2444,cq0539),(ce2446,cq0540),(ce2448,cq0160),(ce2450,cq0053),(ce2452,cq0541),(ce2453,cq0542),(ce2455,cq0543),(ce2457,cq0544),(ce2459,cq0545),(ce2461,cq0128),(ce2463,cq0385),(ce2464,cq0546),(ce2466,cq0547),(ce2468,cq0367),(ce2470,cq0548),(ce2472,cq0053),(ce2474,cq0260),(ce2475,cq0549),(ce2477,cq0550),(ce2479,cq0257),(ce2481,cq0066),(ce2483,cq0146),(ce2485,cq0331),(ce2487,cq0420),(ce2489,cq0377),(ce2491,cq0202),(ce2493,cq0016),(ce2496,cq0551),(ce2498,cq0552),(ce2500,cq0553),(ce2502,cq0042),(ce2504,cq0058),(ce2505,cq0021),(ce2506,cq0028),(ce2831,cq0029),(ce2832,cq0171),(ce2833,cq0070),(ce2834,cq0188),(ce2835,cq0151),(ce2836,cq0175),(ce2837,cq0255),(ce2838,cq0256),(ce2839,cq0257),(ce2840,cq0258),(ce2841,cq0149),(ce2842,cq0105),(ce2843,cq0259),(ce2844,cq0260),(ce2845,cq0261),(ce2846,cq0262),(ce2847,cq0263),(ce2848,cq0107),(ce2849,cq0264),(ce2850,cq0265),(ce2851,cq0266),(ce2852,cq0256),(ce2853,cq0267),(ce2854,cq0105),(ce2855,cq0268),(ce2856,cq0269),(ce2857,cq0270),(ce2858,cq0271)]

private def clearedChunk0432 : Poly :=
  [(ce2859,cq0272),(ce2860,cq0175),(ce2861,cq0273),(ce2862,cq0274),(ce2863,cq0275),(ce2864,cq0276),(ce2865,cq0015),(ce2866,cq0191),(ce2867,cq0232),(ce2868,cq0242),(ce2869,cq0019),(ce2870,cq0089),(ce2871,cq0124),(ce2872,cq0036),(ce2873,cq0015),(ce2874,cq0039),(ce2509,cq0055),(ce2511,cq0070),(ce2513,cq0171),(ce2515,cq0172),(ce2517,cq0178),(ce2519,cq0512),(ce2522,cq0486),(ce2524,cq0554),(ce2526,cq0246),(ce2528,cq0555),(ce2530,cq0133),(ce2532,cq0079),(ce2534,cq0337),(ce2535,cq0243),(ce2537,cq0556),(ce2539,cq0557),(ce2541,cq0558),(ce2543,cq0153),(ce2545,cq0497),(ce2546,cq0559),(ce2548,cq0560),(ce2550,cq0554),(ce2552,cq0561),(ce2554,cq0079),(ce2556,cq0501),(ce2557,cq0562),(ce2559,cq0563),(ce2561,cq0564),(ce2563,cq0565),(ce2565,cq0512),(ce2567,cq0339),(ce2569,cq0566),(ce2571,cq0567),(ce2573,cq0393),(ce2575,cq0028),(ce2578,cq0279),(ce2580,cq0540),(ce2582,cq0548),(ce2584,cq0042),(ce2587,cq0084),(ce2589,cq0113),(ce2591,cq0041),(ce2593,cq0028),(ce2594,cq0012),(ce2875,cq0015),(ce2876,cq0035),(ce2877,cq0023),(ce2878,cq0097)]

private def clearedChunk0433 : Poly :=
  [(ce2879,cq0146),(ce2880,cq0000),(ce2881,cq0108),(ce2882,cq0277),(ce2883,cq0186),(ce2884,cq0069),(ce2885,cq0018),(ce2886,cq0004),(ce2887,cq0278),(ce2888,cq0279),(ce2889,cq0280),(ce2890,cq0281),(ce2891,cq0129),(ce2892,cq0008),(ce2893,cq0191),(ce2894,cq0199),(ce2895,cq0282),(ce2896,cq0170),(ce2897,cq0031),(ce2898,cq0004),(ce2899,cq0283),(ce2900,cq0284),(ce2901,cq0285),(ce2902,cq0286),(ce2903,cq0155),(ce2904,cq0000),(ce2905,cq0191),(ce2906,cq0287),(ce2907,cq0288),(ce2908,cq0055),(ce2909,cq0006),(ce2910,cq0278),(ce2911,cq0289),(ce2912,cq0123),(ce2913,cq0013),(ce2914,cq0108),(ce2915,cq0077),(ce2916,cq0015),(ce2917,cq0015),(ce2918,cq0039),(ce2597,cq0028),(ce2599,cq0023),(ce2601,cq0035),(ce2603,cq0053),(ce2605,cq0106),(ce2607,cq0003),(ce2610,cq0121),(ce2612,cq0318),(ce2614,cq0116),(ce2616,cq0059),(ce2618,cq0016),(ce2620,cq0005),(ce2622,cq0289),(ce2623,cq0191),(ce2625,cq0568),(ce2627,cq0569),(ce2629,cq0119),(ce2631,cq0010),(ce2633,cq0279),(ce2634,cq0519),(ce2636,cq0570),(ce2638,cq0290),(ce2640,cq0076),(ce2642,cq0005)]

private def clearedChunk0434 : Poly :=
  [(ce2644,cq0287),(ce2645,cq0571),(ce2647,cq0572),(ce2649,cq0161),(ce2651,cq0174),(ce2653,cq0003),(ce2655,cq0279),(ce2657,cq0283),(ce2659,cq0291),(ce2661,cq0029),(ce2663,cq0007),(ce2666,cq0289),(ce2668,cq0278),(ce2670,cq0127),(ce2672,cq0017),(ce2675,cq0121),(ce2677,cq0032),(ce2679,cq0028),(ce2682,cq0028),(ce2684,cq0012)]

private def clearedChunk0435 : Poly :=
  [(ce2247,cq0036),(ce2248,cq0069),(ce2249,cq0113),(ce2250,cq0104),(ce2251,cq0137),(ce2252,cq0131),(ce2253,cq0002),(ce2254,cq0108),(ce2255,cq0289),(ce2256,cq0226),(ce2257,cq0291),(ce2258,cq0070),(ce2259,cq0076),(ce2260,cq0006),(ce2261,cq0089),(ce2262,cq0366),(ce2263,cq0510),(ce2264,cq0450),(ce2265,cq0573),(ce2266,cq0574),(ce2267,cq0014),(ce2268,cq0108),(ce2269,cq0289),(ce2270,cq0226),(ce2271,cq0291),(ce2272,cq0070),(ce2273,cq0076),(ce2274,cq0006),(ce2275,cq0036),(ce2276,cq0069),(ce2277,cq0113),(ce2278,cq0104),(ce2279,cq0137),(ce2280,cq0131),(ce2281,cq0002),(ce2282,cq0113),(ce2283,cq0041),(ce2284,cq0575),(ce2285,cq0029),(ce2286,cq0576),(ce2287,cq0055),(ce2288,cq0577),(ce2289,cq0023),(ce2290,cq0578),(ce2291,cq0105),(ce2292,cq0579),(ce2293,cq0002),(ce2294,cq0146),(ce2295,cq0580),(ce2296,cq0121),(ce2297,cq0581),(ce2298,cq0290),(ce2299,cq0443),(ce2300,cq0170),(ce2301,cq0582),(ce2302,cq0113),(ce2303,cq0583),(ce2304,cq0035),(ce2305,cq0205),(ce2306,cq0006),(ce2307,cq0053),(ce2308,cq0379),(ce1081,cq0084),(ce2309,cq0584)]

private def clearedChunk0436 : Poly :=
  [(ce2310,cq0288),(ce2311,cq0585),(ce2312,cq0291),(ce2313,cq0586),(ce2314,cq0185),(ce2315,cq0587),(ce2316,cq0092),(ce2317,cq0588),(ce2318,cq0014),(ce2319,cq0128),(ce2320,cq0589),(ce1084,cq0121),(ce2321,cq0590),(ce2322,cq0290),(ce2323,cq0591),(ce2324,cq0170),(ce2325,cq0592),(ce2326,cq0113),(ce2327,cq0593),(ce2328,cq0035),(ce2329,cq0594),(ce2330,cq0006),(ce2331,cq0053),(ce2332,cq0228),(ce1087,cq0041),(ce2333,cq0241),(ce2334,cq0029),(ce2335,cq0595),(ce2336,cq0055),(ce2337,cq0596),(ce2338,cq0023),(ce2339,cq0597),(ce2340,cq0105),(ce2341,cq0598),(ce2342,cq0002),(ce2343,cq0146),(ce2344,cq0108),(ce2345,cq0315),(ce2346,cq0278),(ce2347,cq0116),(ce2348,cq0051),(ce2349,cq0039),(ce2057,cq0036),(ce2058,cq0055),(ce2059,cq0029),(ce2060,cq0035),(ce2061,cq0079),(ce2062,cq0001),(ce2063,cq0108),(ce2064,cq0170),(ce2065,cq0290),(ce2066,cq0124),(ce2067,cq0023),(ce2068,cq0007),(ce2069,cq0089),(ce2070,cq0291),(ce2071,cq0288),(ce2072,cq0148),(ce2073,cq0087),(ce2074,cq0024),(ce2075,cq0108),(ce2076,cq0170),(ce2077,cq0290),(ce2078,cq0124)]

private def clearedChunk0437 : Poly :=
  [(ce2079,cq0023),(ce2080,cq0007),(ce2081,cq0036),(ce2082,cq0055),(ce2083,cq0029),(ce2084,cq0035),(ce2085,cq0079),(ce2086,cq0001),(ce2350,cq0290),(ce2351,cq0121),(ce2352,cq0287),(ce2353,cq0290),(ce2354,cq0599),(ce2355,cq0170),(ce2356,cq0600),(ce2357,cq0113),(ce2358,cq0601),(ce2359,cq0035),(ce2360,cq0602),(ce2361,cq0006),(ce2362,cq0079),(ce2363,cq0259),(ce2364,cq0292),(ce2365,cq0603),(ce2366,cq0250),(ce2367,cq0604),(ce2368,cq0293),(ce2369,cq0605),(ce2370,cq0198),(ce2371,cq0606),(ce2372,cq0294),(ce2373,cq0607),(ce2374,cq0015),(ce2375,cq0023),(ce2376,cq0238),(ce1109,cq0295),(ce2377,cq0608),(ce1192,cq0296),(ce2378,cq0609),(ce2379,cq0297),(ce2380,cq0610),(ce2381,cq0298),(ce2382,cq0611),(ce2383,cq0276),(ce2384,cq0612),(ce2385,cq0018),(ce2386,cq0087),(ce2387,cq0613),(ce1112,cq0295),(ce2388,cq0614),(ce1193,cq0299),(ce2389,cq0615),(ce2390,cq0300),(ce2391,cq0616),(ce2392,cq0229),(ce2393,cq0617),(ce2394,cq0109),(ce2395,cq0618),(ce2396,cq0015),(ce2397,cq0023),(ce2398,cq0619),(ce1115,cq0292),(ce2399,cq0620),(ce1194,cq0301)]

private def clearedChunk0438 : Poly :=
  [(ce2400,cq0621),(ce2401,cq0227),(ce2402,cq0622),(ce2403,cq0302),(ce2404,cq0623),(ce2405,cq0044),(ce2406,cq0624),(ce2407,cq0006),(ce2408,cq0079),(ce2409,cq0386),(ce2410,cq0121),(ce2411,cq0625),(ce2412,cq0186),(ce2413,cq0619),(ce2414,cq0084),(ce2415,cq0626),(ce2416,cq0021),(ce2417,cq0189),(ce2418,cq0039),(ce2419,cq0041),(ce2420,cq0089),(ce2421,cq0291),(ce2422,cq0514),(ce2423,cq0294),(ce2424,cq0018),(ce2087,cq0108),(ce2088,cq0170),(ce2089,cq0290),(ce2090,cq0124),(ce2091,cq0023),(ce2092,cq0007),(ce2093,cq0226),(ce2094,cq0377),(ce2095,cq0379),(ce2096,cq0381),(ce2097,cq0383),(ce2098,cq0028),(ce2099,cq0386),(ce2100,cq0388),(ce2101,cq0304),(ce2102,cq0391),(ce2103,cq0393),(ce2104,cq0016),(ce2105,cq0386),(ce2106,cq0397),(ce2107,cq0399),(ce2108,cq0401),(ce2109,cq0125),(ce2110,cq0028),(ce2111,cq0226),(ce2112,cq0406),(ce2113,cq0332),(ce2114,cq0333),(ce2115,cq0051),(ce2116,cq0007),(ce2117,cq0108),(ce2118,cq0116),(ce2119,cq0089),(ce2120,cq0058),(ce2121,cq0012),(ce2425,cq0290),(ce2426,cq0084),(ce2427,cq0287),(ce2428,cq0288)]

private def clearedChunk0439 : Poly :=
  [(ce2429,cq0599),(ce2430,cq0291),(ce2431,cq0600),(ce2432,cq0185),(ce2433,cq0601),(ce2434,cq0092),(ce2435,cq0602),(ce2436,cq0014),(ce2437,cq0079),(ce2438,cq0319),(ce2439,cq0303),(ce2440,cq0627),(ce2441,cq0304),(ce2442,cq0628),(ce2443,cq0305),(ce2444,cq0629),(ce2445,cq0306),(ce2446,cq0399),(ce2447,cq0162),(ce2448,cq0630),(ce2449,cq0018),(ce2450,cq0023),(ce2451,cq0322),(ce1140,cq0249),(ce2452,cq0631),(ce1203,cq0307),(ce2453,cq0632),(ce2454,cq0308),(ce2455,cq0633),(ce2456,cq0309),(ce2457,cq0634),(ce2458,cq0310),(ce2459,cq0635),(ce2460,cq0042),(ce2461,cq0087),(ce2462,cq0326),(ce1143,cq0311),(ce2463,cq0636),(ce1205,cq0312),(ce2464,cq0637),(ce2465,cq0313),(ce2466,cq0638),(ce2467,cq0314),(ce2468,cq0639),(ce2469,cq0315),(ce2470,cq0196),(ce2471,cq0018),(ce2472,cq0023),(ce2473,cq0329),(ce1146,cq0249),(ce2474,cq0640),(ce1207,cq0316),(ce2475,cq0641),(ce2476,cq0317),(ce2477,cq0642),(ce2478,cq0306),(ce2479,cq0643),(ce2480,cq0142),(ce2481,cq0644),(ce2482,cq0014),(ce2483,cq0079),(ce2484,cq0330),(ce1208,cq0303),(ce2485,cq0645)]

private def clearedChunk0440 : Poly :=
  [(ce2486,cq0248),(ce2487,cq0646),(ce2488,cq0303),(ce2489,cq0647),(ce2490,cq0318),(ce2491,cq0343),(ce2492,cq0016),(ce2493,cq0037),(ce2494,cq0332),(ce2495,cq0084),(ce2496,cq0648),(ce2497,cq0318),(ce2498,cq0649),(ce2499,cq0060),(ce2500,cq0618),(ce2501,cq0018),(ce2502,cq0051),(ce2503,cq0108),(ce2504,cq0116),(ce2505,cq0113),(ce2506,cq0041),(ce2122,cq0089),(ce2123,cq0291),(ce2124,cq0288),(ce2125,cq0148),(ce2126,cq0087),(ce2127,cq0024),(ce2128,cq0306),(ce2129,cq0297),(ce2130,cq0416),(ce2131,cq0303),(ce2132,cq0061),(ce2133,cq0016),(ce2134,cq0420),(ce2135,cq0422),(ce2136,cq0424),(ce2137,cq0426),(ce2138,cq0428),(ce2139,cq0019),(ce2140,cq0330),(ce2141,cq0432),(ce2142,cq0434),(ce2143,cq0436),(ce2144,cq0189),(ce2145,cq0016),(ce2146,cq0420),(ce2147,cq0441),(ce2148,cq0443),(ce2149,cq0303),(ce2150,cq0138),(ce2151,cq0024),(ce2152,cq0306),(ce2153,cq0331),(ce2154,cq0306),(ce2155,cq0277),(ce2156,cq0018),(ce2157,cq0089),(ce2158,cq0277),(ce2159,cq0083),(ce2160,cq0016),(ce2507,cq0113),(ce2508,cq0121),(ce2509,cq0575),(ce2510,cq0290)]

private def clearedChunk0441 : Poly :=
  [(ce2511,cq0576),(ce2512,cq0170),(ce2513,cq0577),(ce2514,cq0113),(ce2515,cq0578),(ce2516,cq0035),(ce2517,cq0579),(ce2518,cq0006),(ce2519,cq0146),(ce2520,cq0306),(ce2521,cq0279),(ce2522,cq0650),(ce2523,cq0319),(ce2524,cq0651),(ce2525,cq0320),(ce2526,cq0652),(ce2527,cq0321),(ce2528,cq0653),(ce2529,cq0187),(ce2530,cq0654),(ce2531,cq0015),(ce2532,cq0053),(ce2533,cq0655),(ce1167,cq0297),(ce2534,cq0656),(ce1231,cq0322),(ce2535,cq0657),(ce2536,cq0323),(ce2537,cq0658),(ce2538,cq0324),(ce2539,cq0659),(ce2540,cq0251),(ce2541,cq0660),(ce2542,cq0018),(ce2543,cq0128),(ce2544,cq0661),(ce1170,cq0325),(ce2545,cq0662),(ce1233,cq0326),(ce2546,cq0663),(ce2547,cq0327),(ce2548,cq0664),(ce2549,cq0210),(ce2550,cq0665),(ce2551,cq0328),(ce2552,cq0666),(ce2553,cq0015),(ce2554,cq0053),(ce2555,cq0667),(ce1173,cq0325),(ce2556,cq0668),(ce1235,cq0329),(ce2557,cq0669),(ce2558,cq0325),(ce2559,cq0670),(ce2560,cq0298),(ce2561,cq0671),(ce2562,cq0127),(ce2563,cq0672),(ce2564,cq0006),(ce2565,cq0146),(ce2566,cq0469),(ce1236,cq0297),(ce2567,cq0673)]

private def clearedChunk0442 : Poly :=
  [(ce2568,cq0330),(ce2569,cq0674),(ce2570,cq0331),(ce2571,cq0652),(ce2572,cq0189),(ce2573,cq0255),(ce2574,cq0016),(ce2575,cq0041),(ce2576,cq0259),(ce2577,cq0279),(ce2578,cq0650),(ce2579,cq0332),(ce2580,cq0675),(ce2581,cq0333),(ce2582,cq0676),(ce2583,cq0034),(ce2584,cq0051),(ce2585,cq0189),(ce2586,cq0121),(ce2587,cq0381),(ce2588,cq0108),(ce2589,cq0189),(ce2590,cq0041),(ce2591,cq0058),(ce2592,cq0036),(ce2593,cq0037),(ce2594,cq0015),(ce2161,cq0108),(ce2162,cq0170),(ce2163,cq0290),(ce2164,cq0124),(ce2165,cq0023),(ce2166,cq0007),(ce2167,cq0191),(ce2168,cq0413),(ce2169,cq0455),(ce2170,cq0457),(ce2171,cq0135),(ce2172,cq0028),(ce2173,cq0304),(ce2174,cq0419),(ce2175,cq0463),(ce2176,cq0465),(ce2177,cq0202),(ce2178,cq0016),(ce2179,cq0469),(ce2180,cq0430),(ce2181,cq0472),(ce2182,cq0474),(ce2183,cq0476),(ce2184,cq0028),(ce2185,cq0469),(ce2186,cq0439),(ce2187,cq0469),(ce2188,cq0391),(ce2189,cq0123),(ce2190,cq0007),(ce2191,cq0304),(ce2192,cq0311),(ce2193,cq0248),(ce2194,cq0315),(ce2195,cq0018),(ce2196,cq0191),(ce2197,cq0227)]

private def clearedChunk0443 : Poly :=
  [(ce2198,cq0302),(ce2199,cq0037),(ce2200,cq0108),(ce2201,cq0121),(ce2202,cq0036),(ce2595,cq0036),(ce2596,cq0041),(ce2597,cq0069),(ce2598,cq0029),(ce2599,cq0113),(ce2600,cq0055),(ce2601,cq0104),(ce2602,cq0023),(ce2603,cq0137),(ce2604,cq0105),(ce2605,cq0131),(ce2606,cq0002),(ce2607,cq0002),(ce2608,cq0186),(ce2609,cq0116),(ce2610,cq0457),(ce2611,cq0255),(ce2612,cq0332),(ce2613,cq0334),(ce2614,cq0515),(ce2615,cq0073),(ce2616,cq0393),(ce2617,cq0037),(ce2618,cq0088),(ce2619,cq0006),(ce2620,cq0006),(ce2621,cq0191),(ce1258,cq0279),(ce2622,cq0297),(ce1259,cq0259),(ce2623,cq0677),(ce2624,cq0335),(ce2625,cq0678),(ce2626,cq0336),(ce2627,cq0679),(ce2628,cq0180),(ce2629,cq0167),(ce2630,cq0014),(ce2631,cq0014),(ce2632,cq0259),(ce1263,cq0337),(ce2633,cq0680),(ce1264,cq0264),(ce2634,cq0681),(ce2635,cq0338),(ce2636,cq0682),(ce2637,cq0226),(ce2638,cq0438),(ce2639,cq0022),(ce2640,cq0180),(ce2641,cq0006),(ce2642,cq0006),(ce2643,cq0273),(ce1268,cq0339),(ce2644,cq0683),(ce1270,cq0268),(ce2645,cq0684),(ce2646,cq0340),(ce2647,cq0685)]

private def clearedChunk0444 : Poly :=
  [(ce2648,cq0341),(ce2649,cq0686),(ce2650,cq0045),(ce2651,cq0687),(ce2652,cq0002),(ce2653,cq0002),(ce2654,cq0259),(ce1274,cq0337),(ce2655,cq0688),(ce2656,cq0273),(ce2657,cq0689),(ce2658,cq0342),(ce2659,cq0287),(ce2660,cq0113),(ce2661,cq0383),(ce2662,cq0039),(ce2663,cq0039),(ce2664,cq0191),(ce2665,cq0279),(ce2666,cq0337),(ce2667,cq0191),(ce2668,cq0690),(ce2669,cq0276),(ce2670,cq0534),(ce2671,cq0018),(ce2672,cq0018),(ce2673,cq0186),(ce2674,cq0116),(ce2675,cq0289),(ce2676,cq0089),(ce2677,cq0073),(ce2678,cq0041),(ce2679,cq0041),(ce2680,cq0036),(ce2681,cq0041),(ce2682,cq0037),(ce2683,cq0015),(ce2684,cq0015),(ce2203,cq0036),(ce2204,cq0055),(ce2205,cq0029),(ce2206,cq0035),(ce2207,cq0079),(ce2208,cq0001),(ce2209,cq0186),(ce2210,cq0486),(ce2211,cq0489),(ce2212,cq0160),(ce2213,cq0034),(ce2214,cq0007),(ce2215,cq0191),(ce2216,cq0337),(ce2217,cq0491),(ce2218,cq0493),(ce2219,cq0132),(ce2220,cq0024),(ce2221,cq0259),(ce2222,cq0497),(ce2223,cq0211),(ce2224,cq0292),(ce2225,cq0067),(ce2226,cq0007),(ce2227,cq0273),(ce2228,cq0501)]

private def clearedChunk0445 : Poly :=
  [(ce2229,cq0503),(ce2230,cq0505),(ce2231,cq0141),(ce2232,cq0001),(ce2233,cq0259),(ce2234,cq0339),(ce2235,cq0510),(ce2236,cq0124),(ce2237,cq0012),(ce2238,cq0191),(ce2239,cq0279),(ce2240,cq0393),(ce2241,cq0016),(ce2242,cq0186),(ce2243,cq0084),(ce2244,cq0036),(ce2245,cq0036),(ce2246,cq0028)]

private def clearedChunk0446 : Poly :=
  [(ce2285,cq0028),(ce2287,cq0036),(ce2289,cq0016),(ce2291,cq0012),(ce2293,cq0001),(ce2298,cq0058),(ce2300,cq0108),(ce2302,cq0077),(ce2304,cq0036),(ce2306,cq0007),(ce2310,cq0077),(ce2312,cq0089),(ce2314,cq0060),(ce2316,cq0034),(ce2318,cq0024),(ce2322,cq0058),(ce2324,cq0108),(ce2326,cq0077),(ce2328,cq0036),(ce2330,cq0007),(ce2334,cq0028),(ce2336,cq0036),(ce2338,cq0016),(ce2340,cq0012),(ce2342,cq0001),(ce2058,cq0015),(ce2059,cq0041),(ce2060,cq0018),(ce2061,cq0039),(ce2062,cq0002),(ce2064,cq0021),(ce2065,cq0121),(ce2066,cq0032),(ce2067,cq0041),(ce2068,cq0006),(ce2070,cq0032),(ce2071,cq0084),(ce2072,cq0083),(ce2073,cq0037),(ce2074,cq0014),(ce2076,cq0021),(ce2077,cq0121),(ce2078,cq0032),(ce2079,cq0041),(ce2080,cq0006),(ce2082,cq0015),(ce2083,cq0041),(ce2084,cq0018),(ce2085,cq0039),(ce2086,cq0002),(ce2353,cq0058),(ce2355,cq0108),(ce2357,cq0077),(ce2359,cq0036),(ce2361,cq0007),(ce2366,cq0170),(ce2368,cq0691),(ce2370,cq0192),(ce2372,cq0123),(ce2374,cq0028),(ce1192,cq0292),(ce2379,cq0306),(ce2381,cq0350),(ce2383,cq0073)]

private def clearedChunk0447 : Poly :=
  [(ce2385,cq0016),(ce1193,cq0292),(ce2390,cq0332),(ce2392,cq0366),(ce2394,cq0122),(ce2396,cq0028),(ce1194,cq0170),(ce2401,cq0489),(ce2403,cq0277),(ce2405,cq0021),(ce2407,cq0007),(ce2412,cq0058),(ce2414,cq0032),(ce2416,cq0037),(ce2418,cq0012),(ce2088,cq0021),(ce2089,cq0121),(ce2090,cq0032),(ce2091,cq0041),(ce2092,cq0006),(ce2094,cq0290),(ce2095,cq0692),(ce2096,cq0514),(ce2097,cq0127),(ce2098,cq0015),(ce2100,cq0226),(ce2101,cq0303),(ce2102,cq0580),(ce2103,cq0160),(ce2104,cq0018),(ce2106,cq0226),(ce2107,cq0227),(ce2108,cq0228),(ce2109,cq0126),(ce2110,cq0015),(ce2112,cq0290),(ce2113,cq0334),(ce2114,cq0318),(ce2115,cq0058),(ce2116,cq0006),(ce2118,cq0021),(ce2119,cq0077),(ce2120,cq0034),(ce2121,cq0039),(ce2428,cq0077),(ce2430,cq0089),(ce2432,cq0060),(ce2434,cq0034),(ce2436,cq0024),(ce2441,cq0486),(ce2443,cq0693),(ce2445,cq0450),(ce2447,cq0183),(ce2449,cq0016),(ce1203,cq0567),(ce2454,cq0694),(ce2456,cq0695),(ce2458,cq0189),(ce2460,cq0019),(ce1205,cq0331),(ce2465,cq0420),(ce2467,cq0377),(ce2469,cq0202),(ce2471,cq0016)]

private def clearedChunk0448 : Poly :=
  [(ce1207,cq0567),(ce2476,cq0248),(ce2478,cq0696),(ce2480,cq0083),(ce2482,cq0024),(ce2486,cq0486),(ce2488,cq0228),(ce2490,cq0148),(ce2492,cq0018),(ce2497,cq0077),(ce2499,cq0032),(ce2501,cq0016),(ce2123,cq0032),(ce2124,cq0084),(ce2125,cq0083),(ce2126,cq0037),(ce2127,cq0014),(ce2129,cq0255),(ce2130,cq0697),(ce2131,cq0343),(ce2132,cq0173),(ce2133,cq0018),(ce2135,cq0275),(ce2136,cq0698),(ce2137,cq0699),(ce2138,cq0315),(ce2139,cq0042),(ce2141,cq0248),(ce2142,cq0249),(ce2143,cq0250),(ce2144,cq0251),(ce2145,cq0018),(ce2147,cq0275),(ce2148,cq0331),(ce2149,cq0700),(ce2150,cq0060),(ce2151,cq0014),(ce2153,cq0255),(ce2154,cq0366),(ce2155,cq0185),(ce2156,cq0016),(ce2158,cq0032),(ce2159,cq0077),(ce2160,cq0018),(ce2510,cq0058),(ce2512,cq0108),(ce2514,cq0077),(ce2516,cq0036),(ce2518,cq0007),(ce2523,cq0289),(ce2525,cq0576),(ce2527,cq0258),(ce2529,cq0056),(ce2531,cq0028),(ce1231,cq0406),(ce2536,cq0525),(ce2538,cq0600),(ce2540,cq0318),(ce2542,cq0016),(ce1233,cq0339),(ce2547,cq0566),(ce2549,cq0567),(ce2551,cq0393),(ce2553,cq0028)]

private def clearedChunk0449 : Poly :=
  [(ce1235,cq0339),(ce2558,cq0216),(ce2560,cq0342),(ce2562,cq0108),(ce2564,cq0007),(ce2568,cq0406),(ce2570,cq0701),(ce2572,cq0251),(ce2574,cq0018),(ce2579,cq0289),(ce2581,cq0290),(ce2583,cq0037),(ce2588,cq0058),(ce2590,cq0036),(ce2162,cq0021),(ce2163,cq0121),(ce2164,cq0032),(ce2165,cq0041),(ce2166,cq0006),(ce2168,cq0278),(ce2169,cq0346),(ce2170,cq0555),(ce2171,cq0064),(ce2172,cq0015),(ce2174,cq0301),(ce2175,cq0209),(ce2176,cq0373),(ce2177,cq0277),(ce2178,cq0018),(ce2180,cq0273),(ce2181,cq0274),(ce2182,cq0275),(ce2183,cq0276),(ce2184,cq0015),(ce2186,cq0273),(ce2187,cq0530),(ce2188,cq0510),(ce2189,cq0121),(ce2190,cq0006),(ce2192,cq0301),(ce2193,cq0702),(ce2194,cq0202),(ce2195,cq0016),(ce2197,cq0278),(ce2198,cq0170),(ce2199,cq0034),(ce2201,cq0021),(ce2202,cq0041),(ce2598,cq0028),(ce2600,cq0036),(ce2602,cq0016),(ce2604,cq0012),(ce2606,cq0001),(ce2611,cq0121),(ce2613,cq0073),(ce2615,cq0060),(ce2617,cq0023),(ce2619,cq0007),(ce1259,cq0289),(ce2624,cq0228),(ce2626,cq0703),(ce2628,cq0029),(ce2630,cq0024),(ce1264,cq0279)]

private def clearedChunk0450 : Poly :=
  [(ce2635,cq0283),(ce2637,cq0291),(ce2639,cq0029),(ce2641,cq0007),(ce1270,cq0287),(ce2646,cq0283),(ce2648,cq0703),(ce2650,cq0023),(ce2652,cq0001),(ce2656,cq0279),(ce2658,cq0228),(ce2660,cq0060),(ce2662,cq0012),(ce2667,cq0289),(ce2669,cq0073),(ce2671,cq0016),(ce2676,cq0121),(ce2678,cq0036),(ce2683,cq0028),(ce2204,cq0015),(ce2205,cq0041),(ce2206,cq0018),(ce2207,cq0039),(ce2208,cq0002),(ce2210,cq0108),(ce2211,cq0160),(ce2212,cq0083),(ce2213,cq0035),(ce2214,cq0006),(ce2216,cq0278),(ce2217,cq0366),(ce2218,cq0704),(ce2219,cq0055),(ce2220,cq0014),(ce2222,cq0191),(ce2223,cq0287),(ce2224,cq0288),(ce2225,cq0055),(ce2226,cq0006),(ce2228,cq0283),(ce2229,cq0287),(ce2230,cq0704),(ce2231,cq0035),(ce2232,cq0002),(ce2234,cq0191),(ce2235,cq0366),(ce2236,cq0083),(ce2237,cq0039),(ce2239,cq0278),(ce2240,cq0160),(ce2241,cq0018),(ce2243,cq0108),(ce2244,cq0041),(ce2246,cq0015)]

private def clearedChunk0451 : Poly :=
  [(ce2285,cq0015),(ce2287,cq0041),(ce2289,cq0018),(ce2291,cq0039),(ce2293,cq0002),(ce2298,cq0021),(ce2300,cq0121),(ce2302,cq0032),(ce2304,cq0041),(ce2306,cq0006),(ce2310,cq0032),(ce2312,cq0084),(ce2314,cq0083),(ce2316,cq0037),(ce2318,cq0014),(ce2322,cq0021),(ce2324,cq0121),(ce2326,cq0032),(ce2328,cq0041),(ce2330,cq0006),(ce2334,cq0015),(ce2336,cq0041),(ce2338,cq0018),(ce2340,cq0039),(ce2342,cq0002),(ce2058,cq0028),(ce2059,cq0036),(ce2060,cq0016),(ce2061,cq0012),(ce2062,cq0001),(ce2064,cq0058),(ce2065,cq0108),(ce2066,cq0077),(ce2067,cq0036),(ce2068,cq0007),(ce2070,cq0077),(ce2071,cq0089),(ce2072,cq0060),(ce2073,cq0034),(ce2074,cq0024),(ce2076,cq0058),(ce2077,cq0108),(ce2078,cq0077),(ce2079,cq0036),(ce2080,cq0007),(ce2082,cq0028),(ce2083,cq0036),(ce2084,cq0016),(ce2085,cq0012),(ce2086,cq0001),(ce2353,cq0021),(ce2355,cq0121),(ce2357,cq0032),(ce2359,cq0041),(ce2361,cq0006),(ce2366,cq0290),(ce2368,cq0692),(ce2370,cq0514),(ce2372,cq0127),(ce2374,cq0015),(ce1192,cq0226),(ce2379,cq0303),(ce2381,cq0580),(ce2383,cq0160)]

private def clearedChunk0452 : Poly :=
  [(ce2385,cq0018),(ce1193,cq0226),(ce2390,cq0227),(ce2392,cq0228),(ce2394,cq0126),(ce2396,cq0015),(ce1194,cq0290),(ce2401,cq0334),(ce2403,cq0318),(ce2405,cq0058),(ce2407,cq0006),(ce2412,cq0021),(ce2414,cq0077),(ce2416,cq0034),(ce2418,cq0039),(ce2088,cq0058),(ce2089,cq0108),(ce2090,cq0077),(ce2091,cq0036),(ce2092,cq0007),(ce2094,cq0170),(ce2095,cq0691),(ce2096,cq0192),(ce2097,cq0123),(ce2098,cq0028),(ce2100,cq0292),(ce2101,cq0306),(ce2102,cq0350),(ce2103,cq0073),(ce2104,cq0016),(ce2106,cq0292),(ce2107,cq0332),(ce2108,cq0366),(ce2109,cq0122),(ce2110,cq0028),(ce2112,cq0170),(ce2113,cq0489),(ce2114,cq0277),(ce2115,cq0021),(ce2116,cq0007),(ce2118,cq0058),(ce2119,cq0032),(ce2120,cq0037),(ce2121,cq0012),(ce2428,cq0032),(ce2430,cq0084),(ce2432,cq0083),(ce2434,cq0037),(ce2436,cq0014),(ce2441,cq0255),(ce2443,cq0697),(ce2445,cq0343),(ce2447,cq0173),(ce2449,cq0018),(ce1203,cq0275),(ce2454,cq0698),(ce2456,cq0699),(ce2458,cq0315),(ce2460,cq0042),(ce1205,cq0248),(ce2465,cq0249),(ce2467,cq0250),(ce2469,cq0251),(ce2471,cq0018)]

private def clearedChunk0453 : Poly :=
  [(ce1207,cq0275),(ce2476,cq0331),(ce2478,cq0700),(ce2480,cq0060),(ce2482,cq0014),(ce2486,cq0255),(ce2488,cq0366),(ce2490,cq0185),(ce2492,cq0016),(ce2497,cq0032),(ce2499,cq0077),(ce2501,cq0018),(ce2123,cq0077),(ce2124,cq0089),(ce2125,cq0060),(ce2126,cq0034),(ce2127,cq0024),(ce2129,cq0486),(ce2130,cq0693),(ce2131,cq0450),(ce2132,cq0183),(ce2133,cq0016),(ce2135,cq0567),(ce2136,cq0694),(ce2137,cq0695),(ce2138,cq0189),(ce2139,cq0019),(ce2141,cq0331),(ce2142,cq0420),(ce2143,cq0377),(ce2144,cq0202),(ce2145,cq0016),(ce2147,cq0567),(ce2148,cq0248),(ce2149,cq0696),(ce2150,cq0083),(ce2151,cq0024),(ce2153,cq0486),(ce2154,cq0228),(ce2155,cq0148),(ce2156,cq0018),(ce2158,cq0077),(ce2159,cq0032),(ce2160,cq0016),(ce2510,cq0021),(ce2512,cq0121),(ce2514,cq0032),(ce2516,cq0041),(ce2518,cq0006),(ce2523,cq0278),(ce2525,cq0346),(ce2527,cq0555),(ce2529,cq0064),(ce2531,cq0015),(ce1231,cq0301),(ce2536,cq0209),(ce2538,cq0373),(ce2540,cq0277),(ce2542,cq0018),(ce1233,cq0273),(ce2547,cq0274),(ce2549,cq0275),(ce2551,cq0276),(ce2553,cq0015)]

private def clearedChunk0454 : Poly :=
  [(ce1235,cq0273),(ce2558,cq0530),(ce2560,cq0510),(ce2562,cq0121),(ce2564,cq0006),(ce2568,cq0301),(ce2570,cq0702),(ce2572,cq0202),(ce2574,cq0016),(ce2579,cq0278),(ce2581,cq0170),(ce2583,cq0034),(ce2588,cq0021),(ce2590,cq0041),(ce2162,cq0058),(ce2163,cq0108),(ce2164,cq0077),(ce2165,cq0036),(ce2166,cq0007),(ce2168,cq0289),(ce2169,cq0576),(ce2170,cq0258),(ce2171,cq0056),(ce2172,cq0028),(ce2174,cq0406),(ce2175,cq0525),(ce2176,cq0600),(ce2177,cq0318),(ce2178,cq0016),(ce2180,cq0339),(ce2181,cq0566),(ce2182,cq0567),(ce2183,cq0393),(ce2184,cq0028),(ce2186,cq0339),(ce2187,cq0216),(ce2188,cq0342),(ce2189,cq0108),(ce2190,cq0007),(ce2192,cq0406),(ce2193,cq0701),(ce2194,cq0251),(ce2195,cq0018),(ce2197,cq0289),(ce2198,cq0290),(ce2199,cq0037),(ce2201,cq0058),(ce2202,cq0036),(ce2598,cq0015),(ce2600,cq0041),(ce2602,cq0018),(ce2604,cq0039),(ce2606,cq0002),(ce2611,cq0108),(ce2613,cq0160),(ce2615,cq0083),(ce2617,cq0035),(ce2619,cq0006),(ce1259,cq0278),(ce2624,cq0366),(ce2626,cq0704),(ce2628,cq0055),(ce2630,cq0014),(ce1264,cq0191)]

private def clearedChunk0455 : Poly :=
  [(ce2635,cq0287),(ce2637,cq0288),(ce2639,cq0055),(ce2641,cq0006),(ce1270,cq0283),(ce2646,cq0287),(ce2648,cq0704),(ce2650,cq0035),(ce2652,cq0002),(ce2656,cq0191),(ce2658,cq0366),(ce2660,cq0083),(ce2662,cq0039),(ce2667,cq0278),(ce2669,cq0160),(ce2671,cq0018),(ce2676,cq0108),(ce2678,cq0041),(ce2683,cq0015),(ce2204,cq0028),(ce2205,cq0036),(ce2206,cq0016),(ce2207,cq0012),(ce2208,cq0001),(ce2210,cq0121),(ce2211,cq0073),(ce2212,cq0060),(ce2213,cq0023),(ce2214,cq0007),(ce2216,cq0289),(ce2217,cq0228),(ce2218,cq0703),(ce2219,cq0029),(ce2220,cq0024),(ce2222,cq0279),(ce2223,cq0283),(ce2224,cq0291),(ce2225,cq0029),(ce2226,cq0007),(ce2228,cq0287),(ce2229,cq0283),(ce2230,cq0703),(ce2231,cq0023),(ce2232,cq0001),(ce2234,cq0279),(ce2235,cq0228),(ce2236,cq0060),(ce2237,cq0012),(ce2239,cq0289),(ce2240,cq0073),(ce2241,cq0016),(ce2243,cq0121),(ce2244,cq0036),(ce2246,cq0028)]

private def clearedChunk0456 : Poly :=
  [(ce2247,cq0041),(ce2248,cq0032),(ce2249,cq0104),(ce2250,cq0029),(ce2251,cq0048),(ce2252,cq0014),(ce2253,cq0000),(ce2254,cq0121),(ce2255,cq0189),(ce2256,cq0291),(ce2257,cq0290),(ce2258,cq0104),(ce2259,cq0018),(ce2260,cq0004),(ce2261,cq0084),(ce2262,cq0255),(ce2263,cq0450),(ce2264,cq0288),(ce2265,cq0062),(ce2266,cq0042),(ce2267,cq0008),(ce2268,cq0121),(ce2269,cq0189),(ce2270,cq0291),(ce2271,cq0290),(ce2272,cq0104),(ce2273,cq0018),(ce2274,cq0004),(ce2275,cq0041),(ce2276,cq0032),(ce2277,cq0104),(ce2278,cq0029),(ce2279,cq0048),(ce2280,cq0014),(ce2281,cq0000),(ce2282,cq0124),(ce2283,cq0036),(ce2284,cq0288),(ce2285,cq0055),(ce2286,cq0577),(ce2287,cq0029),(ce2288,cq0208),(ce2289,cq0035),(ce2290,cq0705),(ce2291,cq0079),(ce2292,cq0128),(ce2293,cq0001),(ce2294,cq0175),(ce2295,cq0350),(ce2296,cq0108),(ce2297,cq0273),(ce2298,cq0170),(ce2299,cq0682),(ce2300,cq0290),(ce2301,cq0221),(ce2302,cq0124),(ce2303,cq0292),(ce2304,cq0023),(ce2305,cq0110),(ce2306,cq0007),(ce2307,cq0105),(ce2308,cq0293),(ce1081,cq0089),(ce2309,cq0238)]

private def clearedChunk0457 : Poly :=
  [(ce2310,cq0291),(ce2311,cq0437),(ce2312,cq0288),(ce2313,cq0566),(ce2314,cq0148),(ce2315,cq0706),(ce2316,cq0087),(ce2317,cq0267),(ce2318,cq0024),(ce2319,cq0107),(ce2320,cq0360),(ce1084,cq0108),(ce2321,cq0330),(ce2322,cq0170),(ce2323,cq0707),(ce2324,cq0290),(ce2325,cq0216),(ce2326,cq0124),(ce2327,cq0708),(ce2328,cq0023),(ce2329,cq0083),(ce2330,cq0007),(ce2331,cq0105),(ce2332,cq0366),(ce1087,cq0036),(ce2333,cq0221),(ce2334,cq0055),(ce2335,cq0709),(ce2336,cq0029),(ce2337,cq0282),(ce2338,cq0035),(ce2339,cq0710),(ce2340,cq0079),(ce2341,cq0129),(ce2342,cq0001),(ce2343,cq0175),(ce2344,cq0121),(ce2345,cq0290),(ce2346,cq0170),(ce2347,cq0113),(ce2348,cq0035),(ce2349,cq0006),(ce2057,cq0041),(ce2058,cq0029),(ce2059,cq0055),(ce2060,cq0023),(ce2061,cq0105),(ce2062,cq0002),(ce2063,cq0121),(ce2064,cq0290),(ce2065,cq0170),(ce2066,cq0113),(ce2067,cq0035),(ce2068,cq0006),(ce2069,cq0084),(ce2070,cq0288),(ce2071,cq0291),(ce2072,cq0185),(ce2073,cq0092),(ce2074,cq0014),(ce2075,cq0121),(ce2076,cq0290),(ce2077,cq0170),(ce2078,cq0113)]

private def clearedChunk0458 : Poly :=
  [(ce2079,cq0035),(ce2080,cq0006),(ce2081,cq0041),(ce2082,cq0029),(ce2083,cq0055),(ce2084,cq0023),(ce2085,cq0105),(ce2086,cq0002),(ce2350,cq0170),(ce2351,cq0108),(ce2352,cq0510),(ce2353,cq0170),(ce2354,cq0600),(ce2355,cq0290),(ce2356,cq0576),(ce2357,cq0124),(ce2358,cq0344),(ce2359,cq0023),(ce2360,cq0087),(ce2361,cq0007),(ce2362,cq0106),(ce2363,cq0337),(ce2364,cq0226),(ce2365,cq0613),(ce2366,cq0377),(ce2367,cq0711),(ce2368,cq0379),(ce2369,cq0330),(ce2370,cq0381),(ce2371,cq0712),(ce2372,cq0383),(ce2373,cq0186),(ce2374,cq0028),(ce2375,cq0097),(ce2376,cq0385),(ce1109,cq0386),(ce2377,cq0713),(ce1192,cq0388),(ce2378,cq0714),(ce2379,cq0304),(ce2380,cq0715),(ce2381,cq0391),(ce2382,cq0716),(ce2383,cq0393),(ce2384,cq0717),(ce2385,cq0016),(ce2386,cq0048),(ce2387,cq0395),(ce1112,cq0386),(ce2388,cq0718),(ce1193,cq0397),(ce2389,cq0719),(ce2390,cq0399),(ce2391,cq0720),(ce2392,cq0401),(ce2393,cq0436),(ce2394,cq0125),(ce2395,cq0202),(ce2396,cq0028),(ce2397,cq0097),(ce2398,cq0404),(ce1115,cq0226),(ce2399,cq0721),(ce1194,cq0406)]

private def clearedChunk0459 : Poly :=
  [(ce2400,cq0722),(ce2401,cq0332),(ce2402,cq0363),(ce2403,cq0333),(ce2404,cq0723),(ce2405,cq0051),(ce2406,cq0110),(ce2407,cq0007),(ce2408,cq0106),(ce2409,cq0295),(ce2410,cq0108),(ce2411,cq0299),(ce2412,cq0116),(ce2413,cq0300),(ce2414,cq0089),(ce2415,cq0229),(ce2416,cq0058),(ce2417,cq0109),(ce2418,cq0012),(ce2419,cq0015),(ce2420,cq0084),(ce2421,cq0189),(ce2422,cq0277),(ce2423,cq0032),(ce2424,cq0013),(ce2087,cq0121),(ce2088,cq0290),(ce2089,cq0170),(ce2090,cq0113),(ce2091,cq0035),(ce2092,cq0006),(ce2093,cq0292),(ce2094,cq0250),(ce2095,cq0293),(ce2096,cq0198),(ce2097,cq0294),(ce2098,cq0015),(ce2099,cq0295),(ce2100,cq0296),(ce2101,cq0297),(ce2102,cq0298),(ce2103,cq0276),(ce2104,cq0018),(ce2105,cq0295),(ce2106,cq0299),(ce2107,cq0300),(ce2108,cq0229),(ce2109,cq0109),(ce2110,cq0015),(ce2111,cq0292),(ce2112,cq0301),(ce2113,cq0227),(ce2114,cq0302),(ce2115,cq0044),(ce2116,cq0006),(ce2117,cq0121),(ce2118,cq0186),(ce2119,cq0084),(ce2120,cq0021),(ce2121,cq0039),(ce2425,cq0170),(ce2426,cq0089),(ce2427,cq0510),(ce2428,cq0291)]

private def clearedChunk0460 : Poly :=
  [(ce2429,cq0600),(ce2430,cq0288),(ce2431,cq0576),(ce2432,cq0148),(ce2433,cq0344),(ce2434,cq0087),(ce2435,cq0087),(ce2436,cq0024),(ce2437,cq0106),(ce2438,cq0413),(ce2439,cq0306),(ce2440,cq0724),(ce2441,cq0297),(ce2442,cq0478),(ce2443,cq0416),(ce2444,cq0238),(ce2445,cq0303),(ce2446,cq0567),(ce2447,cq0061),(ce2448,cq0061),(ce2449,cq0016),(ce2450,cq0097),(ce2451,cq0419),(ce1140,cq0420),(ce2452,cq0725),(ce1203,cq0422),(ce2453,cq0726),(ce2454,cq0424),(ce2455,cq0727),(ce2456,cq0426),(ce2457,cq0728),(ce2458,cq0428),(ce2459,cq0428),(ce2460,cq0019),(ce2461,cq0048),(ce2462,cq0430),(ce1143,cq0330),(ce2463,cq0729),(ce1205,cq0432),(ce2464,cq0730),(ce2465,cq0434),(ce2466,cq0731),(ce2467,cq0436),(ce2468,cq0541),(ce2469,cq0189),(ce2470,cq0189),(ce2471,cq0016),(ce2472,cq0097),(ce2473,cq0439),(ce1146,cq0420),(ce2474,cq0732),(ce1207,cq0441),(ce2475,cq0733),(ce2476,cq0443),(ce2477,cq0734),(ce2478,cq0303),(ce2479,cq0735),(ce2480,cq0138),(ce2481,cq0138),(ce2482,cq0024),(ce2483,cq0106),(ce2484,cq0311),(ce1208,cq0306),(ce2485,cq0312)]

private def clearedChunk0461 : Poly :=
  [(ce2486,cq0331),(ce2487,cq0313),(ce2488,cq0306),(ce2489,cq0314),(ce2490,cq0277),(ce2491,cq0315),(ce2492,cq0018),(ce2493,cq0018),(ce2494,cq0227),(ce2495,cq0089),(ce2496,cq0248),(ce2497,cq0277),(ce2498,cq0702),(ce2499,cq0083),(ce2500,cq0736),(ce2501,cq0016),(ce2502,cq0019),(ce2503,cq0121),(ce2504,cq0089),(ce2505,cq0077),(ce2506,cq0015),(ce2122,cq0084),(ce2123,cq0288),(ce2124,cq0291),(ce2125,cq0185),(ce2126,cq0092),(ce2127,cq0014),(ce2128,cq0303),(ce2129,cq0304),(ce2130,cq0305),(ce2131,cq0306),(ce2132,cq0162),(ce2133,cq0018),(ce2134,cq0249),(ce2135,cq0307),(ce2136,cq0308),(ce2137,cq0309),(ce2138,cq0310),(ce2139,cq0042),(ce2140,cq0311),(ce2141,cq0312),(ce2142,cq0313),(ce2143,cq0314),(ce2144,cq0315),(ce2145,cq0018),(ce2146,cq0249),(ce2147,cq0316),(ce2148,cq0317),(ce2149,cq0306),(ce2150,cq0142),(ce2151,cq0014),(ce2152,cq0303),(ce2153,cq0248),(ce2154,cq0303),(ce2155,cq0318),(ce2156,cq0016),(ce2157,cq0084),(ce2158,cq0318),(ce2159,cq0060),(ce2160,cq0018),(ce2507,cq0124),(ce2508,cq0108),(ce2509,cq0288),(ce2510,cq0170)]

private def clearedChunk0462 : Poly :=
  [(ce2511,cq0577),(ce2512,cq0290),(ce2513,cq0208),(ce2514,cq0124),(ce2515,cq0705),(ce2516,cq0023),(ce2517,cq0128),(ce2518,cq0007),(ce2519,cq0175),(ce2520,cq0303),(ce2521,cq0191),(ce2522,cq0689),(ce2523,cq0413),(ce2524,cq0260),(ce2525,cq0455),(ce2526,cq0273),(ce2527,cq0457),(ce2528,cq0676),(ce2529,cq0135),(ce2530,cq0123),(ce2531,cq0028),(ce2532,cq0105),(ce2533,cq0460),(ce1167,cq0304),(ce2534,cq0737),(ce1231,cq0419),(ce2535,cq0738),(ce2536,cq0463),(ce2537,cq0531),(ce2538,cq0465),(ce2539,cq0739),(ce2540,cq0202),(ce2541,cq0144),(ce2542,cq0016),(ce2543,cq0107),(ce2544,cq0468),(ce1170,cq0469),(ce2545,cq0725),(ce1233,cq0430),(ce2546,cq0740),(ce2547,cq0472),(ce2548,cq0741),(ce2549,cq0474),(ce2550,cq0742),(ce2551,cq0476),(ce2552,cq0183),(ce2553,cq0028),(ce2554,cq0105),(ce2555,cq0478),(ce1173,cq0469),(ce2556,cq0743),(ce1235,cq0439),(ce2557,cq0744),(ce2558,cq0469),(ce2559,cq0745),(ce2560,cq0391),(ce2561,cq0746),(ce2562,cq0123),(ce2563,cq0747),(ce2564,cq0007),(ce2565,cq0175),(ce2566,cq0325),(ce1236,cq0304),(ce2567,cq0326)]

private def clearedChunk0463 : Poly :=
  [(ce2568,cq0311),(ce2569,cq0327),(ce2570,cq0248),(ce2571,cq0210),(ce2572,cq0315),(ce2573,cq0328),(ce2574,cq0018),(ce2575,cq0015),(ce2576,cq0337),(ce2577,cq0191),(ce2578,cq0420),(ce2579,cq0227),(ce2580,cq0284),(ce2581,cq0302),(ce2582,cq0302),(ce2583,cq0037),(ce2584,cq0019),(ce2585,cq0315),(ce2586,cq0108),(ce2587,cq0489),(ce2588,cq0121),(ce2589,cq0160),(ce2590,cq0036),(ce2591,cq0036),(ce2592,cq0041),(ce2593,cq0036),(ce2594,cq0039),(ce2161,cq0121),(ce2162,cq0290),(ce2163,cq0170),(ce2164,cq0113),(ce2165,cq0035),(ce2166,cq0006),(ce2167,cq0279),(ce2168,cq0319),(ce2169,cq0320),(ce2170,cq0321),(ce2171,cq0187),(ce2172,cq0015),(ce2173,cq0297),(ce2174,cq0322),(ce2175,cq0323),(ce2176,cq0324),(ce2177,cq0251),(ce2178,cq0018),(ce2179,cq0325),(ce2180,cq0326),(ce2181,cq0327),(ce2182,cq0210),(ce2183,cq0328),(ce2184,cq0015),(ce2185,cq0325),(ce2186,cq0329),(ce2187,cq0325),(ce2188,cq0298),(ce2189,cq0127),(ce2190,cq0006),(ce2191,cq0297),(ce2192,cq0330),(ce2193,cq0331),(ce2194,cq0189),(ce2195,cq0016),(ce2196,cq0279),(ce2197,cq0332)]

private def clearedChunk0464 : Poly :=
  [(ce2198,cq0333),(ce2199,cq0034),(ce2200,cq0121),(ce2201,cq0108),(ce2202,cq0041),(ce2595,cq0041),(ce2596,cq0036),(ce2597,cq0032),(ce2598,cq0055),(ce2599,cq0104),(ce2600,cq0029),(ce2601,cq0029),(ce2602,cq0035),(ce2603,cq0048),(ce2604,cq0079),(ce2605,cq0014),(ce2606,cq0001),(ce2607,cq0000),(ce2608,cq0116),(ce2609,cq0186),(ce2610,cq0198),(ce2611,cq0486),(ce2612,cq0346),(ce2613,cq0489),(ce2614,cq0288),(ce2615,cq0160),(ce2616,cq0124),(ce2617,cq0034),(ce2618,cq0049),(ce2619,cq0007),(ce2620,cq0004),(ce2621,cq0279),(ce1258,cq0191),(ce2622,cq0273),(ce1259,cq0337),(ce2623,cq0382),(ce2624,cq0491),(ce2625,cq0298),(ce2626,cq0493),(ce2627,cq0748),(ce2628,cq0132),(ce2629,cq0082),(ce2630,cq0024),(ce2631,cq0008),(ce2632,cq0337),(ce1263,cq0259),(ce2633,cq0508),(ce1264,cq0497),(ce2634,cq0317),(ce2635,cq0211),(ce2636,cq0571),(ce2637,cq0292),(ce2638,cq0749),(ce2639,cq0067),(ce2640,cq0034),(ce2641,cq0007),(ce2642,cq0004),(ce2643,cq0339),(ce1268,cq0273),(ce2644,cq0469),(ce1270,cq0501),(ce2645,cq0404),(ce2646,cq0503),(ce2647,cq0750)]

private def clearedChunk0465 : Poly :=
  [(ce2648,cq0505),(ce2649,cq0751),(ce2650,cq0141),(ce2651,cq0095),(ce2652,cq0001),(ce2653,cq0000),(ce2654,cq0337),(ce1274,cq0259),(ce2655,cq0264),(ce2656,cq0339),(ce2657,cq0338),(ce2658,cq0510),(ce2659,cq0226),(ce2660,cq0124),(ce2661,cq0022),(ce2662,cq0012),(ce2663,cq0006),(ce2664,cq0279),(ce2665,cq0191),(ce2666,cq0301),(ce2667,cq0279),(ce2668,cq0450),(ce2669,cq0393),(ce2670,cq0113),(ce2671,cq0016),(ce2672,cq0013),(ce2673,cq0116),(ce2674,cq0186),(ce2675,cq0290),(ce2676,cq0084),(ce2677,cq0121),(ce2678,cq0036),(ce2679,cq0015),(ce2680,cq0041),(ce2681,cq0036),(ce2682,cq0036),(ce2683,cq0028),(ce2684,cq0039),(ce2203,cq0041),(ce2204,cq0029),(ce2205,cq0055),(ce2206,cq0023),(ce2207,cq0105),(ce2208,cq0002),(ce2209,cq0116),(ce2210,cq0255),(ce2211,cq0334),(ce2212,cq0073),(ce2213,cq0037),(ce2214,cq0006),(ce2215,cq0279),(ce2216,cq0259),(ce2217,cq0335),(ce2218,cq0336),(ce2219,cq0180),(ce2220,cq0014),(ce2221,cq0337),(ce2222,cq0264),(ce2223,cq0338),(ce2224,cq0226),(ce2225,cq0022),(ce2226,cq0006),(ce2227,cq0339),(ce2228,cq0268)]

private def clearedChunk0466 : Poly :=
  [(ce2283,cq0021),(ce2285,cq0124),(ce2287,cq0113),(ce2289,cq0055),(ce2291,cq0053),(ce2293,cq0004),(ce2296,cq0186),(ce2298,cq0292),(ce2300,cq0226),(ce2302,cq0170),(ce2304,cq0029),(ce2306,cq0039),(ce1081,cq0189),(ce2310,cq0342),(ce2312,cq0510),(ce2314,cq0291),(ce2316,cq0117),(ce2318,cq0013),(ce1084,cq0186),(ce2322,cq0292),(ce2324,cq0226),(ce2326,cq0170),(ce2328,cq0029),(ce2330,cq0039),(ce1087,cq0021),(ce2334,cq0124),(ce2336,cq0113),(ce2338,cq0055),(ce2340,cq0053),(ce2342,cq0004),(ce2057,cq0041),(ce2058,cq0029),(ce2059,cq0055),(ce2060,cq0023),(ce2061,cq0105),(ce2062,cq0002),(ce2063,cq0121),(ce2064,cq0290),(ce2065,cq0170),(ce2066,cq0113),(ce2067,cq0035),(ce2068,cq0006),(ce2069,cq0084),(ce2070,cq0288),(ce2071,cq0291),(ce2072,cq0185),(ce2073,cq0092),(ce2074,cq0014),(ce2075,cq0121),(ce2076,cq0290),(ce2077,cq0170),(ce2078,cq0113),(ce2079,cq0035),(ce2080,cq0006),(ce2081,cq0041),(ce2082,cq0029),(ce2083,cq0055),(ce2084,cq0023),(ce2085,cq0105),(ce2086,cq0002),(ce2351,cq0186),(ce2353,cq0292),(ce2355,cq0226),(ce2357,cq0170)]

private def clearedChunk0467 : Poly :=
  [(ce2359,cq0029),(ce2361,cq0039),(ce2364,cq0386),(ce2366,cq0752),(ce2368,cq0296),(ce2370,cq0360),(ce2372,cq0202),(ce2374,cq0041),(ce1109,cq0216),(ce1192,cq0362),(ce2379,cq0753),(ce2381,cq0300),(ce2383,cq0252),(ce2385,cq0037),(ce1112,cq0216),(ce1193,cq0754),(ce2390,cq0755),(ce2392,cq0413),(ce2394,cq0302),(ce2396,cq0041),(ce1115,cq0386),(ce1194,cq0297),(ce2401,cq0231),(ce2403,cq0457),(ce2405,cq0083),(ce2407,cq0039),(ce2410,cq0186),(ce2412,cq0334),(ce2414,cq0189),(ce2416,cq0121),(ce2418,cq0015),(ce2087,cq0121),(ce2088,cq0290),(ce2089,cq0170),(ce2090,cq0113),(ce2091,cq0035),(ce2092,cq0006),(ce2093,cq0292),(ce2094,cq0250),(ce2095,cq0293),(ce2096,cq0198),(ce2097,cq0294),(ce2098,cq0015),(ce2099,cq0295),(ce2100,cq0296),(ce2101,cq0297),(ce2102,cq0298),(ce2103,cq0276),(ce2104,cq0018),(ce2105,cq0295),(ce2106,cq0299),(ce2107,cq0300),(ce2108,cq0229),(ce2109,cq0109),(ce2110,cq0015),(ce2111,cq0292),(ce2112,cq0301),(ce2113,cq0227),(ce2114,cq0302),(ce2115,cq0044),(ce2116,cq0006),(ce2117,cq0121),(ce2118,cq0186),(ce2119,cq0084)]

private def clearedChunk0468 : Poly :=
  [(ce2120,cq0021),(ce2121,cq0039),(ce2426,cq0189),(ce2428,cq0342),(ce2430,cq0510),(ce2432,cq0291),(ce2434,cq0117),(ce2436,cq0013),(ce2439,cq0756),(ce2441,cq0757),(ce2443,cq0651),(ce2445,cq0758),(ce2447,cq0555),(ce2449,cq0037),(ce1140,cq0724),(ce1203,cq0759),(ce2454,cq0760),(ce2456,cq0761),(ce2458,cq0762),(ce2460,cq0044),(ce1143,cq0312),(ce1205,cq0763),(ce2465,cq0764),(ce2467,cq0765),(ce2469,cq0580),(ce2471,cq0037),(ce1146,cq0724),(ce1207,cq0673),(ce2476,cq0766),(ce2478,cq0758),(ce2480,cq0767),(ce2482,cq0013),(ce1208,cq0756),(ce2486,cq0311),(ce2488,cq0756),(ce2490,cq0486),(ce2492,cq0034),(ce2495,cq0189),(ce2497,cq0486),(ce2499,cq0318),(ce2501,cq0037),(ce2122,cq0084),(ce2123,cq0288),(ce2124,cq0291),(ce2125,cq0185),(ce2126,cq0092),(ce2127,cq0014),(ce2128,cq0303),(ce2129,cq0304),(ce2130,cq0305),(ce2131,cq0306),(ce2132,cq0162),(ce2133,cq0018),(ce2134,cq0249),(ce2135,cq0307),(ce2136,cq0308),(ce2137,cq0309),(ce2138,cq0310),(ce2139,cq0042),(ce2140,cq0311),(ce2141,cq0312),(ce2142,cq0313),(ce2143,cq0314),(ce2144,cq0315)]

private def clearedChunk0469 : Poly :=
  [(ce2145,cq0018),(ce2146,cq0249),(ce2147,cq0316),(ce2148,cq0317),(ce2149,cq0306),(ce2150,cq0142),(ce2151,cq0014),(ce2152,cq0303),(ce2153,cq0248),(ce2154,cq0303),(ce2155,cq0318),(ce2156,cq0016),(ce2157,cq0084),(ce2158,cq0318),(ce2159,cq0060),(ce2160,cq0018),(ce2508,cq0186),(ce2510,cq0292),(ce2512,cq0226),(ce2514,cq0170),(ce2516,cq0029),(ce2518,cq0039),(ce2521,cq0259),(ce2523,cq0768),(ce2525,cq0769),(ce2527,cq0770),(ce2529,cq0771),(ce2531,cq0041),(ce1167,cq0753),(ce1231,cq0772),(ce2536,cq0773),(ce2538,cq0774),(ce2540,cq0228),(ce2542,cq0037),(ce1170,cq0674),(ce1233,cq0775),(ce2547,cq0776),(ce2549,cq0777),(ce2551,cq0691),(ce2553,cq0041),(ce1173,cq0674),(ce1235,cq0778),(ce2558,cq0674),(ce2560,cq0300),(ce2562,cq0393),(ce2564,cq0039),(ce1236,cq0753),(ce2568,cq0432),(ce2570,cq0330),(ce2572,cq0350),(ce2574,cq0034),(ce2577,cq0259),(ce2579,cq0539),(ce2581,cq0321),(ce2583,cq0077),(ce2586,cq0186),(ce2588,cq0116),(ce2590,cq0021),(ce2161,cq0121),(ce2162,cq0290),(ce2163,cq0170),(ce2164,cq0113),(ce2165,cq0035),(ce2166,cq0006)]

private def clearedChunk0470 : Poly :=
  [(ce2167,cq0279),(ce2168,cq0319),(ce2169,cq0320),(ce2170,cq0321),(ce2171,cq0187),(ce2172,cq0015),(ce2173,cq0297),(ce2174,cq0322),(ce2175,cq0323),(ce2176,cq0324),(ce2177,cq0251),(ce2178,cq0018),(ce2179,cq0325),(ce2180,cq0326),(ce2181,cq0327),(ce2182,cq0210),(ce2183,cq0328),(ce2184,cq0015),(ce2185,cq0325),(ce2186,cq0329),(ce2187,cq0325),(ce2188,cq0298),(ce2189,cq0127),(ce2190,cq0006),(ce2191,cq0297),(ce2192,cq0330),(ce2193,cq0331),(ce2194,cq0189),(ce2195,cq0016),(ce2196,cq0279),(ce2197,cq0332),(ce2198,cq0333),(ce2199,cq0034),(ce2200,cq0121),(ce2201,cq0108),(ce2202,cq0041),(ce2596,cq0021),(ce2598,cq0124),(ce2600,cq0113),(ce2602,cq0055),(ce2604,cq0053),(ce2606,cq0004),(ce2609,cq0489),(ce2611,cq0303),(ce2613,cq0229),(ce2615,cq0289),(ce2617,cq0032),(ce2619,cq0039),(ce1258,cq0259),(ce1259,cq0460),(ce2624,cq0233),(ce2626,cq0570),(ce2628,cq0135),(ce2630,cq0013),(ce1263,cq0655),(ce1264,cq0468),(ce2635,cq0238),(ce2637,cq0295),(ce2639,cq0122),(ce2641,cq0039),(ce1268,cq0469),(ce1270,cq0478),(ce2646,cq0243),(ce2648,cq0779)]

private def clearedChunk0471 : Poly :=
  [(ce2650,cq0085),(ce2652,cq0004),(ce1274,cq0655),(ce2656,cq0325),(ce2658,cq0248),(ce2660,cq0170),(ce2662,cq0015),(ce2665,cq0259),(ce2667,cq0337),(ce2669,cq0252),(ce2671,cq0037),(ce2674,cq0489),(ce2676,cq0315),(ce2678,cq0021),(ce2681,cq0021),(ce2683,cq0041),(ce2203,cq0041),(ce2204,cq0029),(ce2205,cq0055),(ce2206,cq0023),(ce2207,cq0105),(ce2208,cq0002),(ce2209,cq0116),(ce2210,cq0255),(ce2211,cq0334),(ce2212,cq0073),(ce2213,cq0037),(ce2214,cq0006),(ce2215,cq0279),(ce2216,cq0259),(ce2217,cq0335),(ce2218,cq0336),(ce2219,cq0180),(ce2220,cq0014),(ce2221,cq0337),(ce2222,cq0264),(ce2223,cq0338),(ce2224,cq0226),(ce2225,cq0022),(ce2226,cq0006),(ce2227,cq0339),(ce2228,cq0268),(ce2229,cq0340),(ce2230,cq0341),(ce2231,cq0045),(ce2232,cq0002),(ce2233,cq0337),(ce2234,cq0273),(ce2235,cq0342),(ce2236,cq0113),(ce2237,cq0039),(ce2238,cq0279),(ce2239,cq0191),(ce2240,cq0276),(ce2241,cq0018),(ce2242,cq0116),(ce2243,cq0089),(ce2244,cq0041),(ce2245,cq0041),(ce2246,cq0015)]

private def clearedChunk0472 : Poly :=
  [(ce2919,cq0041),(ce1823,cq0029),(ce1824,cq0055),(ce1825,cq0023),(ce1826,cq0105),(ce1827,cq0002),(ce2920,cq0121),(ce1829,cq0290),(ce1830,cq0170),(ce1831,cq0113),(ce1832,cq0035),(ce1833,cq0006),(ce2921,cq0084),(ce1835,cq0288),(ce1836,cq0291),(ce1837,cq0185),(ce1838,cq0092),(ce1839,cq0014),(ce2922,cq0121),(ce1841,cq0290),(ce1842,cq0170),(ce1843,cq0113),(ce1844,cq0035),(ce1845,cq0006),(ce2923,cq0041),(ce1847,cq0029),(ce1848,cq0055),(ce1849,cq0023),(ce1850,cq0105),(ce1851,cq0002),(ce2924,cq0124),(ce1853,cq0208),(ce1854,cq0207),(ce1855,cq0070),(ce1856,cq0182),(ce1857,cq0146),(ce2925,cq0350),(ce1859,cq0455),(ce1860,cq0337),(ce1861,cq0700),(ce1862,cq0109),(ce1863,cq0053),(ce2926,cq0293),(ce1865,cq0456),(ce1866,cq0780),(ce1867,cq0781),(ce1868,cq0782),(ce1869,cq0128),(ce2927,cq0360),(ce1871,cq0264),(ce1872,cq0783),(ce1873,cq0257),(ce1874,cq0114),(ce1875,cq0053),(ce2928,cq0366),(ce1877,cq0784),(ce1878,cq0511),(ce1879,cq0428),(ce1880,cq0785),(ce1881,cq0146),(ce2929,cq0121),(ce1883,cq0186),(ce1884,cq0084),(ce1885,cq0021)]

private def clearedChunk0473 : Poly :=
  [(ce1886,cq0039),(ce2930,cq0170),(ce1888,cq0576),(ce1889,cq0346),(ce1890,cq0208),(ce1891,cq0188),(ce1892,cq0079),(ce2931,cq0337),(ce1894,cq0786),(ce1895,cq0777),(ce1896,cq0455),(ce1897,cq0192),(ce1898,cq0023),(ce2932,cq0385),(ce1900,cq0787),(ce1901,cq0788),(ce1902,cq0789),(ce1903,cq0196),(ce1904,cq0087),(ce2933,cq0395),(ce1906,cq0444),(ce1907,cq0790),(ce1908,cq0791),(ce1909,cq0201),(ce1910,cq0023),(ce2934,cq0404),(ce1912,cq0741),(ce1913,cq0792),(ce1914,cq0519),(ce1915,cq0205),(ce1916,cq0079),(ce2935,cq0295),(ce1918,cq0231),(ce1919,cq0406),(ce1920,cq0736),(ce1921,cq0041),(ce2936,cq0084),(ce1923,cq0318),(ce1924,cq0060),(ce1925,cq0018),(ce2937,cq0170),(ce1927,cq0576),(ce1928,cq0346),(ce1929,cq0208),(ce1930,cq0188),(ce1931,cq0079),(ce2938,cq0413),(ce1933,cq0793),(ce1934,cq0794),(ce1935,cq0210),(ce1936,cq0289),(ce1937,cq0023),(ce2939,cq0419),(ce1939,cq0795),(ce1940,cq0796),(ce1941,cq0213),(ce1942,cq0797),(ce1943,cq0087),(ce2940,cq0430),(ce1945,cq0798),(ce1946,cq0799),(ce1947,cq0218),(ce1948,cq0253),(ce1949,cq0023)]

private def clearedChunk0474 : Poly :=
  [(ce2941,cq0439),(ce1951,cq0800),(ce1952,cq0801),(ce1953,cq0223),(ce1954,cq0802),(ce1955,cq0079),(ce2942,cq0311),(ce1957,cq0724),(ce1958,cq0752),(ce1959,cq0228),(ce1960,cq0037),(ce2943,cq0227),(ce1962,cq0200),(ce1963,cq0575),(ce1964,cq0051),(ce2944,cq0121),(ce1966,cq0108),(ce1967,cq0041),(ce2945,cq0124),(ce1969,cq0208),(ce1970,cq0207),(ce1971,cq0070),(ce1972,cq0182),(ce1973,cq0146),(ce2946,cq0303),(ce1975,cq0351),(ce1976,cq0230),(ce1977,cq0693),(ce1978,cq0147),(ce1979,cq0053),(ce2947,cq0460),(ce1981,cq0329),(ce1982,cq0234),(ce1983,cq0803),(ce1984,cq0804),(ce1985,cq0128),(ce2948,cq0468),(ce1987,cq0805),(ce1988,cq0239),(ce1989,cq0351),(ce1990,cq0806),(ce1991,cq0053),(ce2949,cq0478),(ce1993,cq0807),(ce1994,cq0244),(ce1995,cq0808),(ce1996,cq0809),(ce1997,cq0146),(ce2950,cq0325),(ce1999,cq0810),(ce2000,cq0249),(ce2001,cq0252),(ce2002,cq0041),(ce2951,cq0337),(ce2004,cq0210),(ce2005,cq0253),(ce2006,cq0051),(ce2952,cq0315),(ce2008,cq0290),(ce2009,cq0058),(ce2953,cq0041),(ce2011,cq0015),(ce2954,cq0041),(ce2013,cq0029)]

private def clearedChunk0475 : Poly :=
  [(ce2014,cq0055),(ce2015,cq0023),(ce2016,cq0105),(ce2017,cq0002),(ce2955,cq0116),(ce2019,cq0255),(ce2020,cq0334),(ce2021,cq0073),(ce2022,cq0037),(ce2023,cq0006),(ce2956,cq0279),(ce2025,cq0259),(ce2026,cq0335),(ce2027,cq0336),(ce2028,cq0180),(ce2029,cq0014),(ce2957,cq0337),(ce2031,cq0264),(ce2032,cq0338),(ce2033,cq0226),(ce2034,cq0022),(ce2035,cq0006),(ce2958,cq0339),(ce2037,cq0268),(ce2038,cq0340),(ce2039,cq0341),(ce2040,cq0045),(ce2041,cq0002),(ce2959,cq0337),(ce2043,cq0273),(ce2044,cq0342),(ce2045,cq0113),(ce2046,cq0039),(ce2960,cq0279),(ce2048,cq0191),(ce2049,cq0276),(ce2050,cq0018),(ce2961,cq0116),(ce2052,cq0089),(ce2053,cq0041),(ce2962,cq0041),(ce2055,cq0015)]

private def clearedChunk0476 : Poly :=
  [(ce2919,cq0036),(ce1823,cq0077),(ce1824,cq0117),(ce1825,cq0055),(ce1826,cq0128),(ce1827,cq0024),(ce1828,cq0003),(ce2920,cq0108),(ce1829,cq0315),(ce1830,cq0288),(ce1831,cq0170),(ce1832,cq0117),(ce1833,cq0016),(ce1834,cq0005),(ce2921,cq0089),(ce1835,cq0486),(ce1836,cq0343),(ce1837,cq0291),(ce1838,cq0164),(ce1839,cq0019),(ce1840,cq0010),(ce2922,cq0108),(ce1841,cq0315),(ce1842,cq0288),(ce1843,cq0170),(ce1844,cq0117),(ce1845,cq0016),(ce1846,cq0005),(ce2923,cq0036),(ce1847,cq0077),(ce1848,cq0117),(ce1849,cq0055),(ce1850,cq0128),(ce1851,cq0024),(ce1852,cq0003),(ce2924,cq0113),(ce1853,cq0291),(ce1854,cq0347),(ce1855,cq0207),(ce1856,cq0811),(ce1857,cq0048),(ce1858,cq0512),(ce2925,cq0580),(ce1859,cq0339),(ce1860,cq0499),(ce1861,cq0535),(ce1862,cq0226),(ce1863,cq0074),(ce1864,cq0079),(ce2926,cq0379),(ce1865,cq0385),(ce1866,cq0639),(ce1867,cq0274),(ce1868,cq0812),(ce1869,cq0561),(ce1870,cq0153),(ce2927,cq0589),(ce1871,cq0311),(ce1872,cq0813),(ce1873,cq0530),(ce1874,cq0814),(ce1875,cq0060),(ce1876,cq0079),(ce2928,cq0228)]

private def clearedChunk0477 : Poly :=
  [(ce1877,cq0535),(ce1878,cq0815),(ce1879,cq0570),(ce1880,cq0816),(ce1881,cq0119),(ce1882,cq0512),(ce2929,cq0108),(ce1883,cq0170),(ce1884,cq0290),(ce1885,cq0124),(ce1886,cq0023),(ce1887,cq0007),(ce2930,cq0290),(ce1888,cq0342),(ce1889,cq0373),(ce1890,cq0346),(ce1891,cq0573),(ce1892,cq0092),(ce1893,cq0146),(ce2931,cq0259),(ce1894,cq0395),(ce1895,cq0810),(ce1896,cq0311),(ce1897,cq0750),(ce1898,cq0116),(ce1899,cq0053),(ce2932,cq0238),(ce1900,cq0817),(ce1901,cq0818),(ce1902,cq0819),(ce1903,cq0820),(ce1904,cq0821),(ce1905,cq0128),(ce2933,cq0613),(ce1906,cq0822),(ce1907,cq0823),(ce1908,cq0824),(ce1909,cq0314),(ce1910,cq0251),(ce1911,cq0053),(ce2934,cq0619),(ce1912,cq0790),(ce1913,cq0825),(ce1914,cq0592),(ce1915,cq0826),(ce1916,cq0074),(ce1917,cq0146),(ce2935,cq0386),(ce1918,cq0397),(ce1919,cq0399),(ce1920,cq0401),(ce1921,cq0125),(ce1922,cq0028),(ce2936,cq0089),(ce1923,cq0315),(ce1924,cq0318),(ce1925,cq0077),(ce1926,cq0017),(ce2937,cq0290),(ce1927,cq0342),(ce1928,cq0373),(ce1929,cq0346),(ce1930,cq0573),(ce1931,cq0092)]

private def clearedChunk0478 : Poly :=
  [(ce1932,cq0146),(ce2938,cq0319),(ce1933,cq0827),(ce1934,cq0667),(ce1935,cq0385),(ce1936,cq0275),(ce1937,cq0162),(ce1938,cq0053),(ce2939,cq0322),(ce1939,cq0828),(ce1940,cq0829),(ce1941,cq0830),(ce1942,cq0831),(ce1943,cq0310),(ce1944,cq0128),(ce2940,cq0326),(ce1945,cq0832),(ce1946,cq0833),(ce1947,cq0834),(ce1948,cq0233),(ce1949,cq0315),(ce1950,cq0053),(ce2941,cq0329),(ce1951,cq0835),(ce1952,cq0836),(ce1953,cq0837),(ce1954,cq0838),(ce1955,cq0142),(ce1956,cq0146),(ce2942,cq0330),(ce1957,cq0432),(ce1958,cq0434),(ce1959,cq0436),(ce1960,cq0189),(ce1961,cq0016),(ce2943,cq0332),(ce1962,cq0331),(ce1963,cq0701),(ce1964,cq0748),(ce1965,cq0042),(ce2944,cq0108),(ce1966,cq0084),(ce1967,cq0032),(ce1968,cq0028),(ce2945,cq0113),(ce1969,cq0291),(ce1970,cq0347),(ce1971,cq0207),(ce1972,cq0811),(ce1973,cq0048),(ce1974,cq0512),(ce2946,cq0306),(ce1975,cq0509),(ce1976,cq0243),(ce1977,cq0339),(ce1978,cq0488),(ce1979,cq0127),(ce1980,cq0079),(ce2947,cq0655),(ce1981,cq0839),(ce1982,cq0840),(ce1983,cq0217),(ce1984,cq0841),(ce1985,cq0842)]

private def clearedChunk0479 : Poly :=
  [(ce1986,cq0153),(ce2948,cq0661),(ce1987,cq0828),(ce1988,cq0843),(ce1989,cq0844),(ce1990,cq0845),(ce1991,cq0173),(ce1992,cq0079),(ce2949,cq0667),(ce1993,cq0846),(ce1994,cq0847),(ce1995,cq0848),(ce1996,cq0849),(ce1997,cq0850),(ce1998,cq0512),(ce2950,cq0469),(ce1999,cq0430),(ce2000,cq0472),(ce2001,cq0474),(ce2002,cq0476),(ce2003,cq0028),(ce2951,cq0259),(ce2004,cq0249),(ce2005,cq0571),(ce2006,cq0333),(ce2007,cq0042),(ce2952,cq0189),(ce2008,cq0334),(ce2009,cq0073),(ce2010,cq0041),(ce2953,cq0036),(ce2011,cq0041),(ce2012,cq0012),(ce2954,cq0036),(ce2013,cq0077),(ce2014,cq0117),(ce2015,cq0055),(ce2016,cq0128),(ce2017,cq0024),(ce2018,cq0003),(ce2955,cq0186),(ce2019,cq0381),(ce2020,cq0576),(ce2021,cq0291),(ce2022,cq0113),(ce2023,cq0100),(ce2024,cq0005),(ce2956,cq0191),(ce2025,cq0339),(ce2026,cq0606),(ce2027,cq0391),(ce2028,cq0736),(ce2029,cq0088),(ce2030,cq0010),(ce2957,cq0259),(ce2031,cq0688),(ce2032,cq0443),(ce2033,cq0284),(ce2034,cq0851),(ce2035,cq0037),(ce2036,cq0005),(ce2958,cq0273),(ce2037,cq0325),(ce2038,cq0619)]

private def clearedChunk0480 : Poly :=
  [(ce2039,cq0712),(ce2040,cq0852),(ce2041,cq0102),(ce2042,cq0003),(ce2959,cq0259),(ce2043,cq0497),(ce2044,cq0211),(ce2045,cq0292),(ce2046,cq0067),(ce2047,cq0007),(ce2960,cq0191),(ce2048,cq0406),(ce2049,cq0343),(ce2050,cq0124),(ce2051,cq0017),(ce2961,cq0186),(ce2052,cq0170),(ce2053,cq0108),(ce2054,cq0028),(ce2962,cq0036),(ce2055,cq0041),(ce2056,cq0012)]

private def clearedChunk0481 : Poly :=
  [(ce2919,cq0041),(ce1823,cq0029),(ce1824,cq0055),(ce1825,cq0023),(ce1826,cq0105),(ce1827,cq0002),(ce2920,cq0121),(ce1829,cq0290),(ce1830,cq0170),(ce1831,cq0113),(ce1832,cq0035),(ce1833,cq0006),(ce2921,cq0084),(ce1835,cq0288),(ce1836,cq0291),(ce1837,cq0185),(ce1838,cq0092),(ce1839,cq0014),(ce2922,cq0121),(ce1841,cq0290),(ce1842,cq0170),(ce1843,cq0113),(ce1844,cq0035),(ce1845,cq0006),(ce2923,cq0041),(ce1847,cq0029),(ce1848,cq0055),(ce1849,cq0023),(ce1850,cq0105),(ce1851,cq0002),(ce2283,cq0041),(ce2285,cq0029),(ce2287,cq0055),(ce2289,cq0023),(ce2291,cq0105),(ce2293,cq0002),(ce2296,cq0121),(ce2298,cq0290),(ce2300,cq0170),(ce2302,cq0113),(ce2304,cq0035),(ce2306,cq0006),(ce1081,cq0084),(ce2310,cq0288),(ce2312,cq0291),(ce2314,cq0185),(ce2316,cq0092),(ce2318,cq0014),(ce1084,cq0121),(ce2322,cq0290),(ce2324,cq0170),(ce2326,cq0113),(ce2328,cq0035),(ce2330,cq0006),(ce1087,cq0041),(ce2334,cq0029),(ce2336,cq0055),(ce2338,cq0023),(ce2340,cq0105),(ce2342,cq0002),(ce2924,cq0124),(ce2057,cq0036),(ce1853,cq0208),(ce2058,cq0055)]

private def clearedChunk0482 : Poly :=
  [(ce1854,cq0207),(ce2059,cq0029),(ce1855,cq0070),(ce2060,cq0035),(ce1856,cq0182),(ce2061,cq0079),(ce1857,cq0146),(ce2062,cq0001),(ce2925,cq0350),(ce2063,cq0108),(ce1859,cq0455),(ce2064,cq0170),(ce1860,cq0337),(ce2065,cq0290),(ce1861,cq0700),(ce2066,cq0124),(ce1862,cq0109),(ce2067,cq0023),(ce1863,cq0053),(ce2068,cq0007),(ce2926,cq0293),(ce2069,cq0089),(ce1865,cq0456),(ce2070,cq0291),(ce1866,cq0780),(ce2071,cq0288),(ce1867,cq0781),(ce2072,cq0148),(ce1868,cq0782),(ce2073,cq0087),(ce1869,cq0128),(ce2074,cq0024),(ce2927,cq0360),(ce2075,cq0108),(ce1871,cq0264),(ce2076,cq0170),(ce1872,cq0783),(ce2077,cq0290),(ce1873,cq0257),(ce2078,cq0124),(ce1874,cq0114),(ce2079,cq0023),(ce1875,cq0053),(ce2080,cq0007),(ce2928,cq0366),(ce2081,cq0036),(ce1877,cq0784),(ce2082,cq0055),(ce1878,cq0511),(ce2083,cq0029),(ce1879,cq0428),(ce2084,cq0035),(ce1880,cq0785),(ce2085,cq0079),(ce1881,cq0146),(ce2086,cq0001),(ce2929,cq0121),(ce1883,cq0186),(ce1884,cq0084),(ce1885,cq0021),(ce1886,cq0039),(ce2351,cq0121),(ce2353,cq0290),(ce2355,cq0170)]

private def clearedChunk0483 : Poly :=
  [(ce2357,cq0113),(ce2359,cq0035),(ce2361,cq0006),(ce2364,cq0292),(ce2366,cq0250),(ce2368,cq0293),(ce2370,cq0198),(ce2372,cq0294),(ce2374,cq0015),(ce1109,cq0295),(ce1192,cq0296),(ce2379,cq0297),(ce2381,cq0298),(ce2383,cq0276),(ce2385,cq0018),(ce1112,cq0295),(ce1193,cq0299),(ce2390,cq0300),(ce2392,cq0229),(ce2394,cq0109),(ce2396,cq0015),(ce1115,cq0292),(ce1194,cq0301),(ce2401,cq0227),(ce2403,cq0302),(ce2405,cq0044),(ce2407,cq0006),(ce2410,cq0121),(ce2412,cq0186),(ce2414,cq0084),(ce2416,cq0021),(ce2418,cq0039),(ce2930,cq0170),(ce2087,cq0108),(ce1888,cq0576),(ce2088,cq0170),(ce1889,cq0346),(ce2089,cq0290),(ce1890,cq0208),(ce2090,cq0124),(ce1891,cq0188),(ce2091,cq0023),(ce1892,cq0079),(ce2092,cq0007),(ce2931,cq0337),(ce2093,cq0226),(ce1894,cq0786),(ce2094,cq0377),(ce1895,cq0777),(ce2095,cq0379),(ce1896,cq0455),(ce2096,cq0381),(ce1897,cq0192),(ce2097,cq0383),(ce1898,cq0023),(ce2098,cq0028),(ce2932,cq0385),(ce2099,cq0386),(ce1900,cq0787),(ce2100,cq0388),(ce1901,cq0788),(ce2101,cq0304),(ce1902,cq0789),(ce2102,cq0391)]

private def clearedChunk0484 : Poly :=
  [(ce1903,cq0196),(ce2103,cq0393),(ce1904,cq0087),(ce2104,cq0016),(ce2933,cq0395),(ce2105,cq0386),(ce1906,cq0444),(ce2106,cq0397),(ce1907,cq0790),(ce2107,cq0399),(ce1908,cq0791),(ce2108,cq0401),(ce1909,cq0201),(ce2109,cq0125),(ce1910,cq0023),(ce2110,cq0028),(ce2934,cq0404),(ce2111,cq0226),(ce1912,cq0741),(ce2112,cq0406),(ce1913,cq0792),(ce2113,cq0332),(ce1914,cq0519),(ce2114,cq0333),(ce1915,cq0205),(ce2115,cq0051),(ce1916,cq0079),(ce2116,cq0007),(ce2935,cq0295),(ce2117,cq0108),(ce1918,cq0231),(ce2118,cq0116),(ce1919,cq0406),(ce2119,cq0089),(ce1920,cq0736),(ce2120,cq0058),(ce1921,cq0041),(ce2121,cq0012),(ce2936,cq0084),(ce1923,cq0318),(ce1924,cq0060),(ce1925,cq0018),(ce2426,cq0084),(ce2428,cq0288),(ce2430,cq0291),(ce2432,cq0185),(ce2434,cq0092),(ce2436,cq0014),(ce2439,cq0303),(ce2441,cq0304),(ce2443,cq0305),(ce2445,cq0306),(ce2447,cq0162),(ce2449,cq0018),(ce1140,cq0249),(ce1203,cq0307),(ce2454,cq0308),(ce2456,cq0309),(ce2458,cq0310),(ce2460,cq0042),(ce1143,cq0311),(ce1205,cq0312),(ce2465,cq0313),(ce2467,cq0314)]

private def clearedChunk0485 : Poly :=
  [(ce2469,cq0315),(ce2471,cq0018),(ce1146,cq0249),(ce1207,cq0316),(ce2476,cq0317),(ce2478,cq0306),(ce2480,cq0142),(ce2482,cq0014),(ce1208,cq0303),(ce2486,cq0248),(ce2488,cq0303),(ce2490,cq0318),(ce2492,cq0016),(ce2495,cq0084),(ce2497,cq0318),(ce2499,cq0060),(ce2501,cq0018),(ce2937,cq0170),(ce2122,cq0089),(ce1927,cq0576),(ce2123,cq0291),(ce1928,cq0346),(ce2124,cq0288),(ce1929,cq0208),(ce2125,cq0148),(ce1930,cq0188),(ce2126,cq0087),(ce1931,cq0079),(ce2127,cq0024),(ce2938,cq0413),(ce2128,cq0306),(ce1933,cq0793),(ce2129,cq0297),(ce1934,cq0794),(ce2130,cq0416),(ce1935,cq0210),(ce2131,cq0303),(ce1936,cq0289),(ce2132,cq0061),(ce1937,cq0023),(ce2133,cq0016),(ce2939,cq0419),(ce2134,cq0420),(ce1939,cq0795),(ce2135,cq0422),(ce1940,cq0796),(ce2136,cq0424),(ce1941,cq0213),(ce2137,cq0426),(ce1942,cq0797),(ce2138,cq0428),(ce1943,cq0087),(ce2139,cq0019),(ce2940,cq0430),(ce2140,cq0330),(ce1945,cq0798),(ce2141,cq0432),(ce1946,cq0799),(ce2142,cq0434),(ce1947,cq0218),(ce2143,cq0436),(ce1948,cq0253),(ce2144,cq0189),(ce1949,cq0023)]

private def clearedChunk0486 : Poly :=
  [(ce2145,cq0016),(ce2941,cq0439),(ce2146,cq0420),(ce1951,cq0800),(ce2147,cq0441),(ce1952,cq0801),(ce2148,cq0443),(ce1953,cq0223),(ce2149,cq0303),(ce1954,cq0802),(ce2150,cq0138),(ce1955,cq0079),(ce2151,cq0024),(ce2942,cq0311),(ce2152,cq0306),(ce1957,cq0724),(ce2153,cq0331),(ce1958,cq0752),(ce2154,cq0306),(ce1959,cq0228),(ce2155,cq0277),(ce1960,cq0037),(ce2156,cq0018),(ce2943,cq0227),(ce2157,cq0089),(ce1962,cq0200),(ce2158,cq0277),(ce1963,cq0575),(ce2159,cq0083),(ce1964,cq0051),(ce2160,cq0016),(ce2944,cq0121),(ce1966,cq0108),(ce1967,cq0041),(ce2508,cq0121),(ce2510,cq0290),(ce2512,cq0170),(ce2514,cq0113),(ce2516,cq0035),(ce2518,cq0006),(ce2521,cq0279),(ce2523,cq0319),(ce2525,cq0320),(ce2527,cq0321),(ce2529,cq0187),(ce2531,cq0015),(ce1167,cq0297),(ce1231,cq0322),(ce2536,cq0323),(ce2538,cq0324),(ce2540,cq0251),(ce2542,cq0018),(ce1170,cq0325),(ce1233,cq0326),(ce2547,cq0327),(ce2549,cq0210),(ce2551,cq0328),(ce2553,cq0015),(ce1173,cq0325),(ce1235,cq0329),(ce2558,cq0325),(ce2560,cq0298),(ce2562,cq0127),(ce2564,cq0006)]

private def clearedChunk0487 : Poly :=
  [(ce1236,cq0297),(ce2568,cq0330),(ce2570,cq0331),(ce2572,cq0189),(ce2574,cq0016),(ce2577,cq0279),(ce2579,cq0332),(ce2581,cq0333),(ce2583,cq0034),(ce2586,cq0121),(ce2588,cq0108),(ce2590,cq0041),(ce2945,cq0124),(ce2161,cq0108),(ce1969,cq0208),(ce2162,cq0170),(ce1970,cq0207),(ce2163,cq0290),(ce1971,cq0070),(ce2164,cq0124),(ce1972,cq0182),(ce2165,cq0023),(ce1973,cq0146),(ce2166,cq0007),(ce2946,cq0303),(ce2167,cq0191),(ce1975,cq0351),(ce2168,cq0413),(ce1976,cq0230),(ce2169,cq0455),(ce1977,cq0693),(ce2170,cq0457),(ce1978,cq0147),(ce2171,cq0135),(ce1979,cq0053),(ce2172,cq0028),(ce2947,cq0460),(ce2173,cq0304),(ce1981,cq0329),(ce2174,cq0419),(ce1982,cq0234),(ce2175,cq0463),(ce1983,cq0803),(ce2176,cq0465),(ce1984,cq0804),(ce2177,cq0202),(ce1985,cq0128),(ce2178,cq0016),(ce2948,cq0468),(ce2179,cq0469),(ce1987,cq0805),(ce2180,cq0430),(ce1988,cq0239),(ce2181,cq0472),(ce1989,cq0351),(ce2182,cq0474),(ce1990,cq0806),(ce2183,cq0476),(ce1991,cq0053),(ce2184,cq0028),(ce2949,cq0478),(ce2185,cq0469),(ce1993,cq0807),(ce2186,cq0439)]

private def clearedChunk0488 : Poly :=
  [(ce1994,cq0244),(ce2187,cq0469),(ce1995,cq0808),(ce2188,cq0391),(ce1996,cq0809),(ce2189,cq0123),(ce1997,cq0146),(ce2190,cq0007),(ce2950,cq0325),(ce2191,cq0304),(ce1999,cq0810),(ce2192,cq0311),(ce2000,cq0249),(ce2193,cq0248),(ce2001,cq0252),(ce2194,cq0315),(ce2002,cq0041),(ce2195,cq0018),(ce2951,cq0337),(ce2196,cq0191),(ce2004,cq0210),(ce2197,cq0227),(ce2005,cq0253),(ce2198,cq0302),(ce2006,cq0051),(ce2199,cq0037),(ce2952,cq0315),(ce2200,cq0108),(ce2008,cq0290),(ce2201,cq0121),(ce2009,cq0058),(ce2202,cq0036),(ce2953,cq0041),(ce2011,cq0015),(ce2596,cq0041),(ce2598,cq0029),(ce2600,cq0055),(ce2602,cq0023),(ce2604,cq0105),(ce2606,cq0002),(ce2609,cq0116),(ce2611,cq0255),(ce2613,cq0334),(ce2615,cq0073),(ce2617,cq0037),(ce2619,cq0006),(ce1258,cq0279),(ce1259,cq0259),(ce2624,cq0335),(ce2626,cq0336),(ce2628,cq0180),(ce2630,cq0014),(ce1263,cq0337),(ce1264,cq0264),(ce2635,cq0338),(ce2637,cq0226),(ce2639,cq0022),(ce2641,cq0006),(ce1268,cq0339),(ce1270,cq0268),(ce2646,cq0340),(ce2648,cq0341),(ce2650,cq0045),(ce2652,cq0002)]

private def clearedChunk0489 : Poly :=
  [(ce1274,cq0337),(ce2656,cq0273),(ce2658,cq0342),(ce2660,cq0113),(ce2662,cq0039),(ce2665,cq0279),(ce2667,cq0191),(ce2669,cq0276),(ce2671,cq0018),(ce2674,cq0116),(ce2676,cq0089),(ce2678,cq0041),(ce2681,cq0041),(ce2683,cq0015),(ce2954,cq0041),(ce2203,cq0036),(ce2013,cq0029),(ce2204,cq0055),(ce2014,cq0055),(ce2205,cq0029),(ce2015,cq0023),(ce2206,cq0035),(ce2016,cq0105),(ce2207,cq0079),(ce2017,cq0002),(ce2208,cq0001),(ce2955,cq0116),(ce2209,cq0186),(ce2019,cq0255),(ce2210,cq0486),(ce2020,cq0334),(ce2211,cq0489),(ce2021,cq0073),(ce2212,cq0160),(ce2022,cq0037),(ce2213,cq0034),(ce2023,cq0006),(ce2214,cq0007),(ce2956,cq0279),(ce2215,cq0191),(ce2025,cq0259),(ce2216,cq0337),(ce2026,cq0335),(ce2217,cq0491),(ce2027,cq0336),(ce2218,cq0493),(ce2028,cq0180),(ce2219,cq0132),(ce2029,cq0014),(ce2220,cq0024),(ce2957,cq0337),(ce2221,cq0259),(ce2031,cq0264),(ce2222,cq0497),(ce2032,cq0338),(ce2223,cq0211),(ce2033,cq0226),(ce2224,cq0292),(ce2034,cq0022),(ce2225,cq0067),(ce2035,cq0006),(ce2226,cq0007),(ce2958,cq0339),(ce2227,cq0273)]

private def clearedChunk0490 : Poly :=
  [(ce2037,cq0268),(ce2228,cq0501),(ce2038,cq0340),(ce2229,cq0503),(ce2039,cq0341),(ce2230,cq0505),(ce2040,cq0045),(ce2231,cq0141),(ce2041,cq0002),(ce2232,cq0001),(ce2959,cq0337),(ce2233,cq0259),(ce2043,cq0273),(ce2234,cq0339),(ce2044,cq0342),(ce2235,cq0510),(ce2045,cq0113),(ce2236,cq0124),(ce2046,cq0039),(ce2237,cq0012),(ce2960,cq0279),(ce2238,cq0191),(ce2048,cq0191),(ce2239,cq0279),(ce2049,cq0276),(ce2240,cq0393),(ce2050,cq0018),(ce2241,cq0016),(ce2961,cq0116),(ce2242,cq0186),(ce2052,cq0089),(ce2243,cq0084),(ce2053,cq0041),(ce2244,cq0036),(ce2962,cq0041),(ce2245,cq0036),(ce2055,cq0015),(ce2246,cq0028)]

private def clearedChunk0491 : Poly :=
  [(ce2283,cq0041),(ce2285,cq0021),(ce2287,cq0037),(ce2289,cq0015),(ce2291,cq0004),(ce2296,cq0121),(ce2298,cq0186),(ce2300,cq0084),(ce2302,cq0021),(ce2304,cq0039),(ce1081,cq0084),(ce2310,cq0189),(ce2312,cq0277),(ce2314,cq0032),(ce2316,cq0013),(ce1084,cq0121),(ce2322,cq0186),(ce2324,cq0084),(ce2326,cq0021),(ce2328,cq0039),(ce1087,cq0041),(ce2334,cq0021),(ce2336,cq0037),(ce2338,cq0015),(ce2340,cq0004),(ce2057,cq0036),(ce2058,cq0058),(ce2059,cq0034),(ce2060,cq0028),(ce2061,cq0005),(ce2063,cq0108),(ce2064,cq0116),(ce2065,cq0089),(ce2066,cq0058),(ce2067,cq0012),(ce2069,cq0089),(ce2070,cq0315),(ce2071,cq0318),(ce2072,cq0077),(ce2073,cq0017),(ce2075,cq0108),(ce2076,cq0116),(ce2077,cq0089),(ce2078,cq0058),(ce2079,cq0012),(ce2081,cq0036),(ce2082,cq0058),(ce2083,cq0034),(ce2084,cq0028),(ce2085,cq0005),(ce2351,cq0121),(ce2353,cq0186),(ce2355,cq0084),(ce2357,cq0021),(ce2359,cq0039),(ce2364,cq0292),(ce2366,cq0298),(ce2368,cq0696),(ce2370,cq0393),(ce2372,cq0041),(ce1109,cq0295),(ce1192,cq0756),(ce2379,cq0377),(ce2381,cq0278)]

private def clearedChunk0492 : Poly :=
  [(ce2383,cq0037),(ce1112,cq0295),(ce1193,cq0231),(ce2390,cq0406),(ce2392,cq0736),(ce2394,cq0041),(ce1115,cq0292),(ce1194,cq0229),(ce2401,cq0486),(ce2403,cq0108),(ce2405,cq0039),(ce2410,cq0121),(ce2412,cq0089),(ce2414,cq0077),(ce2416,cq0015),(ce2087,cq0108),(ce2088,cq0116),(ce2089,cq0089),(ce2090,cq0058),(ce2091,cq0012),(ce2093,cq0226),(ce2094,cq0391),(ce2095,cq0700),(ce2096,cq0276),(ce2097,cq0036),(ce2099,cq0386),(ce2100,cq0758),(ce2101,cq0250),(ce2102,cq0289),(ce2103,cq0034),(ce2105,cq0386),(ce2106,cq0539),(ce2107,cq0301),(ce2108,cq0748),(ce2109,cq0036),(ce2111,cq0226),(ce2112,cq0401),(ce2113,cq0255),(ce2114,cq0121),(ce2115,cq0012),(ce2117,cq0108),(ce2118,cq0084),(ce2119,cq0032),(ce2120,cq0028),(ce2426,cq0084),(ce2428,cq0189),(ce2430,cq0277),(ce2432,cq0032),(ce2434,cq0013),(ce2439,cq0303),(ce2441,cq0525),(ce2443,cq0567),(ce2445,cq0514),(ce2447,cq0037),(ce1140,cq0249),(ce1203,cq0634),(ce2454,cq0853),(ce2456,cq0580),(ce2458,cq0044),(ce1143,cq0311),(ce1205,cq0724),(ce2465,cq0752),(ce2467,cq0228),(ce2469,cq0037)]

private def clearedChunk0493 : Poly :=
  [(ce1146,cq0249),(ce1207,cq0330),(ce2476,cq0854),(ce2478,cq0318),(ce2480,cq0013),(ce1208,cq0303),(ce2486,cq0301),(ce2488,cq0291),(ce2490,cq0034),(ce2495,cq0084),(ce2497,cq0089),(ce2499,cq0037),(ce2122,cq0089),(ce2123,cq0315),(ce2124,cq0318),(ce2125,cq0077),(ce2126,cq0017),(ce2128,cq0306),(ce2129,cq0209),(ce2130,cq0275),(ce2131,cq0192),(ce2132,cq0034),(ce2134,cq0420),(ce2135,cq0427),(ce2136,cq0855),(ce2137,cq0350),(ce2138,cq0051),(ce2140,cq0330),(ce2141,cq0827),(ce2142,cq0856),(ce2143,cq0366),(ce2144,cq0034),(ce2146,cq0420),(ce2147,cq0311),(ce2148,cq0857),(ce2149,cq0277),(ce2150,cq0017),(ce2152,cq0306),(ce2153,cq0406),(ce2154,cq0288),(ce2155,cq0037),(ce2157,cq0089),(ce2158,cq0084),(ce2159,cq0034),(ce2508,cq0121),(ce2510,cq0186),(ce2512,cq0084),(ce2514,cq0021),(ce2516,cq0039),(ce2521,cq0279),(ce2523,cq0599),(ce2525,cq0697),(ce2527,cq0476),(ce2529,cq0041),(ce1167,cq0297),(ce1231,cq0786),(ce2536,cq0698),(ce2538,cq0255),(ce2540,cq0037),(ce1170,cq0325),(ce1233,cq0810),(ce2547,cq0249),(ce2549,cq0252),(ce2551,cq0041)]

private def clearedChunk0494 : Poly :=
  [(ce1173,cq0325),(ce1235,cq0613),(ce2558,cq0331),(ce2560,cq0186),(ce2562,cq0039),(ce1236,cq0297),(ce2568,cq0416),(ce2570,cq0366),(ce2572,cq0034),(ce2577,cq0279),(ce2579,cq0226),(ce2581,cq0077),(ce2586,cq0121),(ce2588,cq0021),(ce2161,cq0108),(ce2162,cq0116),(ce2163,cq0089),(ce2164,cq0058),(ce2165,cq0012),(ce2167,cq0191),(ce2168,cq0372),(ce2169,cq0693),(ce2170,cq0328),(ce2171,cq0036),(ce2173,cq0304),(ce2174,cq0858),(ce2175,cq0694),(ce2176,cq0486),(ce2177,cq0034),(ce2179,cq0469),(ce2180,cq0711),(ce2181,cq0420),(ce2182,cq0551),(ce2183,cq0036),(ce2185,cq0469),(ce2186,cq0395),(ce2187,cq0248),(ce2188,cq0116),(ce2189,cq0012),(ce2191,cq0304),(ce2192,cq0305),(ce2193,cq0228),(ce2194,cq0037),(ce2196,cq0191),(ce2197,cq0292),(ce2198,cq0032),(ce2200,cq0108),(ce2201,cq0058),(ce2596,cq0041),(ce2598,cq0021),(ce2600,cq0037),(ce2602,cq0015),(ce2604,cq0004),(ce2609,cq0116),(ce2611,cq0278),(ce2613,cq0277),(ce2615,cq0029),(ce2617,cq0039),(ce1258,cq0279),(ce1259,cq0301),(ce2624,cq0450),(ce2626,cq0113),(ce2628,cq0013),(ce1263,cq0337)]

private def clearedChunk0495 : Poly :=
  [(ce1264,cq0273),(ce2635,cq0342),(ce2637,cq0113),(ce2639,cq0039),(ce1268,cq0339),(ce1270,cq0273),(ce2646,cq0450),(ce2648,cq0029),(ce2650,cq0004),(ce1274,cq0337),(ce2656,cq0301),(ce2658,cq0277),(ce2660,cq0015),(ce2665,cq0279),(ce2667,cq0278),(ce2669,cq0037),(ce2674,cq0116),(ce2676,cq0021),(ce2681,cq0041),(ce2203,cq0036),(ce2204,cq0058),(ce2205,cq0034),(ce2206,cq0028),(ce2207,cq0005),(ce2209,cq0186),(ce2210,cq0289),(ce2211,cq0318),(ce2212,cq0055),(ce2213,cq0012),(ce2215,cq0191),(ce2216,cq0406),(ce2217,cq0343),(ce2218,cq0124),(ce2219,cq0017),(ce2221,cq0259),(ce2222,cq0339),(ce2223,cq0510),(ce2224,cq0124),(ce2225,cq0012),(ce2227,cq0273),(ce2228,cq0339),(ce2229,cq0343),(ce2230,cq0055),(ce2231,cq0005),(ce2233,cq0259),(ce2234,cq0406),(ce2235,cq0318),(ce2236,cq0028),(ce2238,cq0191),(ce2239,cq0289),(ce2240,cq0034),(ce2242,cq0186),(ce2243,cq0058),(ce2245,cq0036)]

private def clearedChunk0496 : Poly :=
  [(ce2283,cq0036),(ce2285,cq0058),(ce2287,cq0034),(ce2289,cq0028),(ce2291,cq0005),(ce2296,cq0108),(ce2298,cq0116),(ce2300,cq0089),(ce2302,cq0058),(ce2304,cq0012),(ce1081,cq0089),(ce2310,cq0315),(ce2312,cq0318),(ce2314,cq0077),(ce2316,cq0017),(ce1084,cq0108),(ce2322,cq0116),(ce2324,cq0089),(ce2326,cq0058),(ce2328,cq0012),(ce1087,cq0036),(ce2334,cq0058),(ce2336,cq0034),(ce2338,cq0028),(ce2340,cq0005),(ce2057,cq0041),(ce2058,cq0021),(ce2059,cq0037),(ce2060,cq0015),(ce2061,cq0004),(ce2063,cq0121),(ce2064,cq0186),(ce2065,cq0084),(ce2066,cq0021),(ce2067,cq0039),(ce2069,cq0084),(ce2070,cq0189),(ce2071,cq0277),(ce2072,cq0032),(ce2073,cq0013),(ce2075,cq0121),(ce2076,cq0186),(ce2077,cq0084),(ce2078,cq0021),(ce2079,cq0039),(ce2081,cq0041),(ce2082,cq0021),(ce2083,cq0037),(ce2084,cq0015),(ce2085,cq0004),(ce2351,cq0108),(ce2353,cq0116),(ce2355,cq0089),(ce2357,cq0058),(ce2359,cq0012),(ce2364,cq0226),(ce2366,cq0391),(ce2368,cq0700),(ce2370,cq0276),(ce2372,cq0036),(ce1109,cq0386),(ce1192,cq0758),(ce2379,cq0250),(ce2381,cq0289)]

private def clearedChunk0497 : Poly :=
  [(ce2383,cq0034),(ce1112,cq0386),(ce1193,cq0539),(ce2390,cq0301),(ce2392,cq0748),(ce2394,cq0036),(ce1115,cq0226),(ce1194,cq0401),(ce2401,cq0255),(ce2403,cq0121),(ce2405,cq0012),(ce2410,cq0108),(ce2412,cq0084),(ce2414,cq0032),(ce2416,cq0028),(ce2087,cq0121),(ce2088,cq0186),(ce2089,cq0084),(ce2090,cq0021),(ce2091,cq0039),(ce2093,cq0292),(ce2094,cq0298),(ce2095,cq0696),(ce2096,cq0393),(ce2097,cq0041),(ce2099,cq0295),(ce2100,cq0756),(ce2101,cq0377),(ce2102,cq0278),(ce2103,cq0037),(ce2105,cq0295),(ce2106,cq0231),(ce2107,cq0406),(ce2108,cq0736),(ce2109,cq0041),(ce2111,cq0292),(ce2112,cq0229),(ce2113,cq0486),(ce2114,cq0108),(ce2115,cq0039),(ce2117,cq0121),(ce2118,cq0089),(ce2119,cq0077),(ce2120,cq0015),(ce2426,cq0089),(ce2428,cq0315),(ce2430,cq0318),(ce2432,cq0077),(ce2434,cq0017),(ce2439,cq0306),(ce2441,cq0209),(ce2443,cq0275),(ce2445,cq0192),(ce2447,cq0034),(ce1140,cq0420),(ce1203,cq0427),(ce2454,cq0855),(ce2456,cq0350),(ce2458,cq0051),(ce1143,cq0330),(ce1205,cq0827),(ce2465,cq0856),(ce2467,cq0366),(ce2469,cq0034)]

private def clearedChunk0498 : Poly :=
  [(ce1146,cq0420),(ce1207,cq0311),(ce2476,cq0857),(ce2478,cq0277),(ce2480,cq0017),(ce1208,cq0306),(ce2486,cq0406),(ce2488,cq0288),(ce2490,cq0037),(ce2495,cq0089),(ce2497,cq0084),(ce2499,cq0034),(ce2122,cq0084),(ce2123,cq0189),(ce2124,cq0277),(ce2125,cq0032),(ce2126,cq0013),(ce2128,cq0303),(ce2129,cq0525),(ce2130,cq0567),(ce2131,cq0514),(ce2132,cq0037),(ce2134,cq0249),(ce2135,cq0634),(ce2136,cq0853),(ce2137,cq0580),(ce2138,cq0044),(ce2140,cq0311),(ce2141,cq0724),(ce2142,cq0752),(ce2143,cq0228),(ce2144,cq0037),(ce2146,cq0249),(ce2147,cq0330),(ce2148,cq0854),(ce2149,cq0318),(ce2150,cq0013),(ce2152,cq0303),(ce2153,cq0301),(ce2154,cq0291),(ce2155,cq0034),(ce2157,cq0084),(ce2158,cq0089),(ce2159,cq0037),(ce2508,cq0108),(ce2510,cq0116),(ce2512,cq0089),(ce2514,cq0058),(ce2516,cq0012),(ce2521,cq0191),(ce2523,cq0372),(ce2525,cq0693),(ce2527,cq0328),(ce2529,cq0036),(ce1167,cq0304),(ce1231,cq0858),(ce2536,cq0694),(ce2538,cq0486),(ce2540,cq0034),(ce1170,cq0469),(ce1233,cq0711),(ce2547,cq0420),(ce2549,cq0551),(ce2551,cq0036)]

private def clearedChunk0499 : Poly :=
  [(ce1173,cq0469),(ce1235,cq0395),(ce2558,cq0248),(ce2560,cq0116),(ce2562,cq0012),(ce1236,cq0304),(ce2568,cq0305),(ce2570,cq0228),(ce2572,cq0037),(ce2577,cq0191),(ce2579,cq0292),(ce2581,cq0032),(ce2586,cq0108),(ce2588,cq0058),(ce2161,cq0121),(ce2162,cq0186),(ce2163,cq0084),(ce2164,cq0021),(ce2165,cq0039),(ce2167,cq0279),(ce2168,cq0599),(ce2169,cq0697),(ce2170,cq0476),(ce2171,cq0041),(ce2173,cq0297),(ce2174,cq0786),(ce2175,cq0698),(ce2176,cq0255),(ce2177,cq0037),(ce2179,cq0325),(ce2180,cq0810),(ce2181,cq0249),(ce2182,cq0252),(ce2183,cq0041),(ce2185,cq0325),(ce2186,cq0613),(ce2187,cq0331),(ce2188,cq0186),(ce2189,cq0039),(ce2191,cq0297),(ce2192,cq0416),(ce2193,cq0366),(ce2194,cq0034),(ce2196,cq0279),(ce2197,cq0226),(ce2198,cq0077),(ce2200,cq0121),(ce2201,cq0021),(ce2596,cq0036),(ce2598,cq0058),(ce2600,cq0034),(ce2602,cq0028),(ce2604,cq0005),(ce2609,cq0186),(ce2611,cq0289),(ce2613,cq0318),(ce2615,cq0055),(ce2617,cq0012),(ce1258,cq0191),(ce1259,cq0406),(ce2624,cq0343),(ce2626,cq0124),(ce2628,cq0017),(ce1263,cq0259)]

private def clearedChunk0500 : Poly :=
  [(ce1264,cq0339),(ce2635,cq0510),(ce2637,cq0124),(ce2639,cq0012),(ce1268,cq0273),(ce1270,cq0339),(ce2646,cq0343),(ce2648,cq0055),(ce2650,cq0005),(ce1274,cq0259),(ce2656,cq0406),(ce2658,cq0318),(ce2660,cq0028),(ce2665,cq0191),(ce2667,cq0289),(ce2669,cq0034),(ce2674,cq0186),(ce2676,cq0058),(ce2681,cq0036),(ce2203,cq0041),(ce2204,cq0021),(ce2205,cq0037),(ce2206,cq0015),(ce2207,cq0004),(ce2209,cq0116),(ce2210,cq0278),(ce2211,cq0277),(ce2212,cq0029),(ce2213,cq0039),(ce2215,cq0279),(ce2216,cq0301),(ce2217,cq0450),(ce2218,cq0113),(ce2219,cq0013),(ce2221,cq0337),(ce2222,cq0273),(ce2223,cq0342),(ce2224,cq0113),(ce2225,cq0039),(ce2227,cq0339),(ce2228,cq0273),(ce2229,cq0450),(ce2230,cq0029),(ce2231,cq0004),(ce2233,cq0337),(ce2234,cq0301),(ce2235,cq0277),(ce2236,cq0015),(ce2238,cq0279),(ce2239,cq0278),(ce2240,cq0037),(ce2242,cq0116),(ce2243,cq0021),(ce2245,cq0041)]

private def clearedChunk0501 : Poly :=
  [(ce2283,cq0036),(ce2285,cq0055),(ce2287,cq0029),(ce2289,cq0035),(ce2291,cq0079),(ce2293,cq0001),(ce2296,cq0108),(ce2298,cq0170),(ce2300,cq0290),(ce2302,cq0124),(ce2304,cq0023),(ce2306,cq0007),(ce1081,cq0089),(ce2310,cq0291),(ce2312,cq0288),(ce2314,cq0148),(ce2316,cq0087),(ce2318,cq0024),(ce1084,cq0108),(ce2322,cq0170),(ce2324,cq0290),(ce2326,cq0124),(ce2328,cq0023),(ce2330,cq0007),(ce1087,cq0036),(ce2334,cq0055),(ce2336,cq0029),(ce2338,cq0035),(ce2340,cq0079),(ce2342,cq0001),(ce2057,cq0041),(ce2058,cq0029),(ce2059,cq0055),(ce2060,cq0023),(ce2061,cq0105),(ce2062,cq0002),(ce2063,cq0121),(ce2064,cq0290),(ce2065,cq0170),(ce2066,cq0113),(ce2067,cq0035),(ce2068,cq0006),(ce2069,cq0084),(ce2070,cq0288),(ce2071,cq0291),(ce2072,cq0185),(ce2073,cq0092),(ce2074,cq0014),(ce2075,cq0121),(ce2076,cq0290),(ce2077,cq0170),(ce2078,cq0113),(ce2079,cq0035),(ce2080,cq0006),(ce2081,cq0041),(ce2082,cq0029),(ce2083,cq0055),(ce2084,cq0023),(ce2085,cq0105),(ce2086,cq0002),(ce2351,cq0108),(ce2353,cq0170),(ce2355,cq0290),(ce2357,cq0124)]

private def clearedChunk0502 : Poly :=
  [(ce2359,cq0023),(ce2361,cq0007),(ce2364,cq0226),(ce2366,cq0377),(ce2368,cq0379),(ce2370,cq0381),(ce2372,cq0383),(ce2374,cq0028),(ce1109,cq0386),(ce1192,cq0388),(ce2379,cq0304),(ce2381,cq0391),(ce2383,cq0393),(ce2385,cq0016),(ce1112,cq0386),(ce1193,cq0397),(ce2390,cq0399),(ce2392,cq0401),(ce2394,cq0125),(ce2396,cq0028),(ce1115,cq0226),(ce1194,cq0406),(ce2401,cq0332),(ce2403,cq0333),(ce2405,cq0051),(ce2407,cq0007),(ce2410,cq0108),(ce2412,cq0116),(ce2414,cq0089),(ce2416,cq0058),(ce2418,cq0012),(ce2087,cq0121),(ce2088,cq0290),(ce2089,cq0170),(ce2090,cq0113),(ce2091,cq0035),(ce2092,cq0006),(ce2093,cq0292),(ce2094,cq0250),(ce2095,cq0293),(ce2096,cq0198),(ce2097,cq0294),(ce2098,cq0015),(ce2099,cq0295),(ce2100,cq0296),(ce2101,cq0297),(ce2102,cq0298),(ce2103,cq0276),(ce2104,cq0018),(ce2105,cq0295),(ce2106,cq0299),(ce2107,cq0300),(ce2108,cq0229),(ce2109,cq0109),(ce2110,cq0015),(ce2111,cq0292),(ce2112,cq0301),(ce2113,cq0227),(ce2114,cq0302),(ce2115,cq0044),(ce2116,cq0006),(ce2117,cq0121),(ce2118,cq0186),(ce2119,cq0084)]

private def clearedChunk0503 : Poly :=
  [(ce2120,cq0021),(ce2121,cq0039),(ce2426,cq0089),(ce2428,cq0291),(ce2430,cq0288),(ce2432,cq0148),(ce2434,cq0087),(ce2436,cq0024),(ce2439,cq0306),(ce2441,cq0297),(ce2443,cq0416),(ce2445,cq0303),(ce2447,cq0061),(ce2449,cq0016),(ce1140,cq0420),(ce1203,cq0422),(ce2454,cq0424),(ce2456,cq0426),(ce2458,cq0428),(ce2460,cq0019),(ce1143,cq0330),(ce1205,cq0432),(ce2465,cq0434),(ce2467,cq0436),(ce2469,cq0189),(ce2471,cq0016),(ce1146,cq0420),(ce1207,cq0441),(ce2476,cq0443),(ce2478,cq0303),(ce2480,cq0138),(ce2482,cq0024),(ce1208,cq0306),(ce2486,cq0331),(ce2488,cq0306),(ce2490,cq0277),(ce2492,cq0018),(ce2495,cq0089),(ce2497,cq0277),(ce2499,cq0083),(ce2501,cq0016),(ce2122,cq0084),(ce2123,cq0288),(ce2124,cq0291),(ce2125,cq0185),(ce2126,cq0092),(ce2127,cq0014),(ce2128,cq0303),(ce2129,cq0304),(ce2130,cq0305),(ce2131,cq0306),(ce2132,cq0162),(ce2133,cq0018),(ce2134,cq0249),(ce2135,cq0307),(ce2136,cq0308),(ce2137,cq0309),(ce2138,cq0310),(ce2139,cq0042),(ce2140,cq0311),(ce2141,cq0312),(ce2142,cq0313),(ce2143,cq0314),(ce2144,cq0315)]

private def clearedChunk0504 : Poly :=
  [(ce2145,cq0018),(ce2146,cq0249),(ce2147,cq0316),(ce2148,cq0317),(ce2149,cq0306),(ce2150,cq0142),(ce2151,cq0014),(ce2152,cq0303),(ce2153,cq0248),(ce2154,cq0303),(ce2155,cq0318),(ce2156,cq0016),(ce2157,cq0084),(ce2158,cq0318),(ce2159,cq0060),(ce2160,cq0018),(ce2508,cq0108),(ce2510,cq0170),(ce2512,cq0290),(ce2514,cq0124),(ce2516,cq0023),(ce2518,cq0007),(ce2521,cq0191),(ce2523,cq0413),(ce2525,cq0455),(ce2527,cq0457),(ce2529,cq0135),(ce2531,cq0028),(ce1167,cq0304),(ce1231,cq0419),(ce2536,cq0463),(ce2538,cq0465),(ce2540,cq0202),(ce2542,cq0016),(ce1170,cq0469),(ce1233,cq0430),(ce2547,cq0472),(ce2549,cq0474),(ce2551,cq0476),(ce2553,cq0028),(ce1173,cq0469),(ce1235,cq0439),(ce2558,cq0469),(ce2560,cq0391),(ce2562,cq0123),(ce2564,cq0007),(ce1236,cq0304),(ce2568,cq0311),(ce2570,cq0248),(ce2572,cq0315),(ce2574,cq0018),(ce2577,cq0191),(ce2579,cq0227),(ce2581,cq0302),(ce2583,cq0037),(ce2586,cq0108),(ce2588,cq0121),(ce2590,cq0036),(ce2161,cq0121),(ce2162,cq0290),(ce2163,cq0170),(ce2164,cq0113),(ce2165,cq0035),(ce2166,cq0006)]

private def clearedChunk0505 : Poly :=
  [(ce2167,cq0279),(ce2168,cq0319),(ce2169,cq0320),(ce2170,cq0321),(ce2171,cq0187),(ce2172,cq0015),(ce2173,cq0297),(ce2174,cq0322),(ce2175,cq0323),(ce2176,cq0324),(ce2177,cq0251),(ce2178,cq0018),(ce2179,cq0325),(ce2180,cq0326),(ce2181,cq0327),(ce2182,cq0210),(ce2183,cq0328),(ce2184,cq0015),(ce2185,cq0325),(ce2186,cq0329),(ce2187,cq0325),(ce2188,cq0298),(ce2189,cq0127),(ce2190,cq0006),(ce2191,cq0297),(ce2192,cq0330),(ce2193,cq0331),(ce2194,cq0189),(ce2195,cq0016),(ce2196,cq0279),(ce2197,cq0332),(ce2198,cq0333),(ce2199,cq0034),(ce2200,cq0121),(ce2201,cq0108),(ce2202,cq0041),(ce2596,cq0036),(ce2598,cq0055),(ce2600,cq0029),(ce2602,cq0035),(ce2604,cq0079),(ce2606,cq0001),(ce2609,cq0186),(ce2611,cq0486),(ce2613,cq0489),(ce2615,cq0160),(ce2617,cq0034),(ce2619,cq0007),(ce1258,cq0191),(ce1259,cq0337),(ce2624,cq0491),(ce2626,cq0493),(ce2628,cq0132),(ce2630,cq0024),(ce1263,cq0259),(ce1264,cq0497),(ce2635,cq0211),(ce2637,cq0292),(ce2639,cq0067),(ce2641,cq0007),(ce1268,cq0273),(ce1270,cq0501),(ce2646,cq0503),(ce2648,cq0505)]

private def clearedChunk0506 : Poly :=
  [(ce2650,cq0141),(ce2652,cq0001),(ce1274,cq0259),(ce2656,cq0339),(ce2658,cq0510),(ce2660,cq0124),(ce2662,cq0012),(ce2665,cq0191),(ce2667,cq0279),(ce2669,cq0393),(ce2671,cq0016),(ce2674,cq0186),(ce2676,cq0084),(ce2678,cq0036),(ce2681,cq0036),(ce2683,cq0028),(ce2203,cq0041),(ce2204,cq0029),(ce2205,cq0055),(ce2206,cq0023),(ce2207,cq0105),(ce2208,cq0002),(ce2209,cq0116),(ce2210,cq0255),(ce2211,cq0334),(ce2212,cq0073),(ce2213,cq0037),(ce2214,cq0006),(ce2215,cq0279),(ce2216,cq0259),(ce2217,cq0335),(ce2218,cq0336),(ce2219,cq0180),(ce2220,cq0014),(ce2221,cq0337),(ce2222,cq0264),(ce2223,cq0338),(ce2224,cq0226),(ce2225,cq0022),(ce2226,cq0006),(ce2227,cq0339),(ce2228,cq0268),(ce2229,cq0340),(ce2230,cq0341),(ce2231,cq0045),(ce2232,cq0002),(ce2233,cq0337),(ce2234,cq0273),(ce2235,cq0342),(ce2236,cq0113),(ce2237,cq0039),(ce2238,cq0279),(ce2239,cq0191),(ce2240,cq0276),(ce2241,cq0018),(ce2242,cq0116),(ce2243,cq0089),(ce2244,cq0041),(ce2245,cq0041),(ce2246,cq0015)]

private def clearedChunk0507 : Poly :=
  [(ce2919,cq0036),(ce1823,cq0055),(ce1824,cq0029),(ce1825,cq0035),(ce1826,cq0079),(ce1827,cq0001),(ce2920,cq0108),(ce1829,cq0170),(ce1830,cq0290),(ce1831,cq0124),(ce1832,cq0023),(ce1833,cq0007),(ce2921,cq0089),(ce1835,cq0291),(ce1836,cq0288),(ce1837,cq0148),(ce1838,cq0087),(ce1839,cq0024),(ce2922,cq0108),(ce1841,cq0170),(ce1842,cq0290),(ce1843,cq0124),(ce1844,cq0023),(ce1845,cq0007),(ce2923,cq0036),(ce1847,cq0055),(ce1848,cq0029),(ce1849,cq0035),(ce1850,cq0079),(ce1851,cq0001),(ce2924,cq0113),(ce1853,cq0207),(ce1854,cq0208),(ce1855,cq0171),(ce1856,cq0137),(ce1857,cq0106),(ce2925,cq0580),(ce1859,cq0320),(ce1860,cq0259),(ce1861,cq0696),(ce1862,cq0125),(ce1863,cq0097),(ce2926,cq0379),(ce1865,cq0652),(ce1866,cq0859),(ce1867,cq0860),(ce1868,cq0861),(ce1869,cq0048),(ce2927,cq0589),(ce1871,cq0497),(ce1872,cq0862),(ce1873,cq0246),(ce1874,cq0065),(ce1875,cq0097),(ce2928,cq0228),(ce1877,cq0863),(ce1878,cq0690),(ce1879,cq0310),(ce1880,cq0864),(ce1881,cq0106),(ce2929,cq0108),(ce1883,cq0116),(ce1884,cq0089),(ce1885,cq0058)]

private def clearedChunk0508 : Poly :=
  [(ce1886,cq0012),(ce2930,cq0290),(ce1888,cq0346),(ce1889,cq0576),(ce1890,cq0207),(ce1891,cq0172),(ce1892,cq0105),(ce2931,cq0259),(ce1894,cq0858),(ce1895,cq0865),(ce1896,cq0320),(ce1897,cq0514),(ce1898,cq0035),(ce2932,cq0238),(ce1900,cq0866),(ce1901,cq0867),(ce1902,cq0868),(ce1903,cq0438),(ce1904,cq0092),(ce2933,cq0613),(ce1906,cq0642),(ce1907,cq0721),(ce1908,cq0869),(ce1909,cq0521),(ce1910,cq0035),(ce2934,cq0619),(ce1912,cq0844),(ce1913,cq0793),(ce1914,cq0199),(ce1915,cq0354),(ce1916,cq0105),(ce2935,cq0386),(ce1918,cq0539),(ce1919,cq0301),(ce1920,cq0748),(ce1921,cq0036),(ce2936,cq0089),(ce1923,cq0277),(ce1924,cq0083),(ce1925,cq0016),(ce2937,cq0290),(ce1927,cq0346),(ce1928,cq0576),(ce1929,cq0207),(ce1930,cq0172),(ce1931,cq0105),(ce2938,cq0319),(ce1933,cq0792),(ce1934,cq0870),(ce1935,cq0474),(ce1936,cq0278),(ce1937,cq0035),(ce2939,cq0322),(ce1939,cq0871),(ce1940,cq0872),(ce1941,cq0527),(ce1942,cq0873),(ce1943,cq0092),(ce2940,cq0326),(ce1945,cq0874),(ce1946,cq0875),(ce1947,cq0532),(ce1948,cq0552),(ce1949,cq0035)]

private def clearedChunk0509 : Poly :=
  [(ce2941,cq0329),(ce1951,cq0876),(ce1952,cq0877),(ce1953,cq0230),(ce1954,cq0878),(ce1955,cq0105),(ce2942,cq0330),(ce1957,cq0827),(ce1958,cq0856),(ce1959,cq0366),(ce1960,cq0034),(ce2943,cq0332),(ce1962,cq0520),(ce1963,cq0345),(ce1964,cq0044),(ce2944,cq0108),(ce1966,cq0121),(ce1967,cq0036),(ce2945,cq0113),(ce1969,cq0207),(ce1970,cq0208),(ce1971,cq0171),(ce1972,cq0137),(ce1973,cq0106),(ce2946,cq0306),(ce1975,cq0581),(ce1976,cq0223),(ce1977,cq0697),(ce1978,cq0184),(ce1979,cq0097),(ce2947,cq0655),(ce1981,cq0439),(ce1982,cq0542),(ce1983,cq0879),(ce1984,cq0880),(ce1985,cq0048),(ce2948,cq0661),(ce1987,cq0881),(ce1988,cq0546),(ce1989,cq0581),(ce1990,cq0882),(ce1991,cq0097),(ce2949,cq0667),(ce1993,cq0883),(ce1994,cq0549),(ce1995,cq0884),(ce1996,cq0885),(ce1997,cq0106),(ce2950,cq0469),(ce1999,cq0711),(ce2000,cq0420),(ce2001,cq0551),(ce2002,cq0036),(ce2951,cq0259),(ce2004,cq0474),(ce2005,cq0552),(ce2006,cq0044),(ce2952,cq0189),(ce2008,cq0170),(ce2009,cq0021),(ce2953,cq0036),(ce2011,cq0028),(ce2954,cq0036),(ce2013,cq0055)]

private def clearedChunk0510 : Poly :=
  [(ce2014,cq0029),(ce2015,cq0035),(ce2016,cq0079),(ce2017,cq0001),(ce2955,cq0186),(ce2019,cq0486),(ce2020,cq0489),(ce2021,cq0160),(ce2022,cq0034),(ce2023,cq0007),(ce2956,cq0191),(ce2025,cq0337),(ce2026,cq0491),(ce2027,cq0493),(ce2028,cq0132),(ce2029,cq0024),(ce2957,cq0259),(ce2031,cq0497),(ce2032,cq0211),(ce2033,cq0292),(ce2034,cq0067),(ce2035,cq0007),(ce2958,cq0273),(ce2037,cq0501),(ce2038,cq0503),(ce2039,cq0505),(ce2040,cq0141),(ce2041,cq0001),(ce2959,cq0259),(ce2043,cq0339),(ce2044,cq0510),(ce2045,cq0124),(ce2046,cq0012),(ce2960,cq0191),(ce2048,cq0279),(ce2049,cq0393),(ce2050,cq0016),(ce2961,cq0186),(ce2052,cq0084),(ce2053,cq0036),(ce2962,cq0036),(ce2055,cq0028)]

private def clearedChunk0511 : Poly :=
  [(ce2247,cq0015),(ce2248,cq0035),(ce2249,cq0023),(ce2250,cq0097),(ce2251,cq0146),(ce2252,cq0000),(ce2254,cq0021),(ce2255,cq0124),(ce2256,cq0113),(ce2257,cq0055),(ce2258,cq0053),(ce2259,cq0004),(ce2261,cq0032),(ce2262,cq0148),(ce2263,cq0185),(ce2264,cq0104),(ce2265,cq0128),(ce2266,cq0008),(ce2268,cq0021),(ce2269,cq0124),(ce2270,cq0113),(ce2271,cq0055),(ce2272,cq0053),(ce2273,cq0004),(ce2275,cq0015),(ce2276,cq0035),(ce2277,cq0023),(ce2278,cq0097),(ce2279,cq0146),(ce2280,cq0000),(ce2919,cq0028),(ce1823,cq0023),(ce1824,cq0035),(ce1825,cq0053),(ce1826,cq0106),(ce1827,cq0003),(ce2920,cq0058),(ce1829,cq0113),(ce1830,cq0124),(ce1831,cq0029),(ce1832,cq0097),(ce1833,cq0005),(ce2921,cq0077),(ce1835,cq0185),(ce1836,cq0148),(ce1837,cq0117),(ce1838,cq0048),(ce1839,cq0010),(ce2922,cq0058),(ce1841,cq0113),(ce1842,cq0124),(ce1843,cq0029),(ce1844,cq0097),(ce1845,cq0005),(ce2923,cq0028),(ce1847,cq0023),(ce1848,cq0035),(ce1849,cq0053),(ce1850,cq0106),(ce1851,cq0003),(ce2282,cq0029),(ce2284,cq0171),(ce2286,cq0070),(ce2288,cq0188)]

private def clearedChunk0512 : Poly :=
  [(ce2290,cq0151),(ce2292,cq0175),(ce2295,cq0189),(ce2297,cq0190),(ce2299,cq0191),(ce2301,cq0192),(ce2303,cq0075),(ce2305,cq0105),(ce2308,cq0193),(ce2309,cq0194),(ce2311,cq0195),(ce2313,cq0196),(ce2315,cq0197),(ce2317,cq0107),(ce2320,cq0198),(ce2321,cq0199),(ce2323,cq0200),(ce2325,cq0201),(ce2327,cq0110),(ce2329,cq0105),(ce2332,cq0202),(ce2333,cq0203),(ce2335,cq0204),(ce2337,cq0205),(ce2339,cq0206),(ce2341,cq0175),(ce2344,cq0021),(ce2345,cq0121),(ce2346,cq0032),(ce2347,cq0041),(ce2348,cq0006),(ce2924,cq0055),(ce1853,cq0070),(ce1854,cq0171),(ce1855,cq0172),(ce1856,cq0178),(ce1857,cq0512),(ce2925,cq0315),(ce1859,cq0513),(ce1860,cq0279),(ce1861,cq0514),(ce1862,cq0030),(ce1863,cq0079),(ce2926,cq0515),(ce1865,cq0516),(ce1866,cq0517),(ce1867,cq0438),(ce1868,cq0518),(ce1869,cq0153),(ce2927,cq0381),(ce1871,cq0519),(ce1872,cq0520),(ce1873,cq0521),(ce1874,cq0074),(ce1875,cq0079),(ce2928,cq0251),(ce1877,cq0522),(ce1878,cq0523),(ce1879,cq0354),(ce1880,cq0524),(ce1881,cq0512),(ce2929,cq0058),(ce1883,cq0108),(ce1884,cq0077)]

private def clearedChunk0513 : Poly :=
  [(ce1885,cq0036),(ce1886,cq0007),(ce2350,cq0113),(ce2352,cq0207),(ce2354,cq0208),(ce2356,cq0171),(ce2358,cq0137),(ce2360,cq0106),(ce2363,cq0191),(ce2365,cq0209),(ce2367,cq0210),(ce2369,cq0190),(ce2371,cq0183),(ce2373,cq0097),(ce2376,cq0211),(ce2377,cq0212),(ce2378,cq0213),(ce2380,cq0214),(ce2382,cq0215),(ce2384,cq0048),(ce2387,cq0216),(ce2388,cq0217),(ce2389,cq0218),(ce2391,cq0219),(ce2393,cq0220),(ce2395,cq0097),(ce2398,cq0221),(ce2399,cq0222),(ce2400,cq0223),(ce2402,cq0224),(ce2404,cq0225),(ce2406,cq0106),(ce2409,cq0226),(ce2411,cq0227),(ce2413,cq0228),(ce2415,cq0126),(ce2417,cq0015),(ce2420,cq0032),(ce2421,cq0060),(ce2422,cq0051),(ce2423,cq0013),(ce2930,cq0124),(ce1888,cq0208),(ce1889,cq0207),(ce1890,cq0070),(ce1891,cq0182),(ce1892,cq0146),(ce2931,cq0279),(ce1894,cq0525),(ce1895,cq0474),(ce1896,cq0513),(ce1897,cq0173),(ce1898,cq0053),(ce2932,cq0338),(ce1900,cq0526),(ce1901,cq0527),(ce1902,cq0528),(ce1903,cq0529),(ce1904,cq0128),(ce2933,cq0530),(ce1906,cq0531),(ce1907,cq0532),(ce1908,cq0533),(ce1909,cq0534)]

private def clearedChunk0514 : Poly :=
  [(ce1910,cq0053),(ce2934,cq0535),(ce1912,cq0536),(ce1913,cq0230),(ce1914,cq0537),(ce1915,cq0538),(ce1916,cq0146),(ce2935,cq0292),(ce1918,cq0332),(ce1919,cq0366),(ce1920,cq0122),(ce1921,cq0028),(ce2936,cq0077),(ce1923,cq0083),(ce1924,cq0044),(ce1925,cq0017),(ce2425,cq0113),(ce2427,cq0207),(ce2429,cq0208),(ce2431,cq0171),(ce2433,cq0137),(ce2435,cq0106),(ce2438,cq0229),(ce2440,cq0230),(ce2442,cq0231),(ce2444,cq0232),(ce2446,cq0073),(ce2448,cq0097),(ce2451,cq0233),(ce2452,cq0234),(ce2453,cq0235),(ce2455,cq0236),(ce2457,cq0237),(ce2459,cq0048),(ce2462,cq0238),(ce2463,cq0239),(ce2464,cq0240),(ce2466,cq0241),(ce2468,cq0242),(ce2470,cq0097),(ce2473,cq0243),(ce2474,cq0244),(ce2475,cq0245),(ce2477,cq0246),(ce2479,cq0247),(ce2481,cq0106),(ce2484,cq0248),(ce2485,cq0249),(ce2487,cq0250),(ce2489,cq0251),(ce2491,cq0018),(ce2494,cq0252),(ce2496,cq0253),(ce2498,cq0254),(ce2500,cq0019),(ce2503,cq0021),(ce2504,cq0058),(ce2505,cq0015),(ce2937,cq0124),(ce1927,cq0208),(ce1928,cq0207),(ce1929,cq0070),(ce1930,cq0182),(ce1931,cq0146)]

private def clearedChunk0515 : Poly :=
  [(ce2938,cq0401),(ce1933,cq0223),(ce1934,cq0539),(ce1935,cq0540),(ce1936,cq0160),(ce1937,cq0053),(ce2939,cq0541),(ce1939,cq0542),(ce1940,cq0543),(ce1941,cq0544),(ce1942,cq0545),(ce1943,cq0128),(ce2940,cq0385),(ce1945,cq0546),(ce1946,cq0547),(ce1947,cq0367),(ce1948,cq0548),(ce1949,cq0053),(ce2941,cq0260),(ce1951,cq0549),(ce1952,cq0550),(ce1953,cq0257),(ce1954,cq0066),(ce1955,cq0146),(ce2942,cq0331),(ce1957,cq0420),(ce1958,cq0377),(ce1959,cq0202),(ce1960,cq0016),(ce2943,cq0551),(ce1962,cq0552),(ce1963,cq0553),(ce1964,cq0042),(ce2944,cq0058),(ce1966,cq0021),(ce1967,cq0028),(ce2507,cq0029),(ce2509,cq0171),(ce2511,cq0070),(ce2513,cq0188),(ce2515,cq0151),(ce2517,cq0175),(ce2520,cq0255),(ce2522,cq0256),(ce2524,cq0257),(ce2526,cq0258),(ce2528,cq0149),(ce2530,cq0105),(ce2533,cq0259),(ce2534,cq0260),(ce2535,cq0261),(ce2537,cq0262),(ce2539,cq0263),(ce2541,cq0107),(ce2544,cq0264),(ce2545,cq0265),(ce2546,cq0266),(ce2548,cq0256),(ce2550,cq0267),(ce2552,cq0105),(ce2555,cq0268),(ce2556,cq0269),(ce2557,cq0270),(ce2559,cq0271)]

private def clearedChunk0516 : Poly :=
  [(ce2561,cq0272),(ce2563,cq0175),(ce2566,cq0273),(ce2567,cq0274),(ce2569,cq0275),(ce2571,cq0276),(ce2573,cq0015),(ce2576,cq0191),(ce2578,cq0232),(ce2580,cq0242),(ce2582,cq0019),(ce2585,cq0089),(ce2587,cq0124),(ce2589,cq0036),(ce2592,cq0015),(ce2593,cq0039),(ce2945,cq0055),(ce1969,cq0070),(ce1970,cq0171),(ce1971,cq0172),(ce1972,cq0178),(ce1973,cq0512),(ce2946,cq0486),(ce1975,cq0554),(ce1976,cq0246),(ce1977,cq0555),(ce1978,cq0133),(ce1979,cq0079),(ce2947,cq0337),(ce1981,cq0243),(ce1982,cq0556),(ce1983,cq0557),(ce1984,cq0558),(ce1985,cq0153),(ce2948,cq0497),(ce1987,cq0559),(ce1988,cq0560),(ce1989,cq0554),(ce1990,cq0561),(ce1991,cq0079),(ce2949,cq0501),(ce1993,cq0562),(ce1994,cq0563),(ce1995,cq0564),(ce1996,cq0565),(ce1997,cq0512),(ce2950,cq0339),(ce1999,cq0566),(ce2000,cq0567),(ce2001,cq0393),(ce2002,cq0028),(ce2951,cq0279),(ce2004,cq0540),(ce2005,cq0548),(ce2006,cq0042),(ce2952,cq0084),(ce2008,cq0113),(ce2009,cq0041),(ce2953,cq0028),(ce2011,cq0012),(ce2595,cq0015),(ce2597,cq0035),(ce2599,cq0023),(ce2601,cq0097)]

private def clearedChunk0517 : Poly :=
  [(ce2603,cq0146),(ce2605,cq0000),(ce2608,cq0108),(ce2610,cq0277),(ce2612,cq0186),(ce2614,cq0069),(ce2616,cq0018),(ce2618,cq0004),(ce2621,cq0278),(ce2622,cq0279),(ce2623,cq0280),(ce2625,cq0281),(ce2627,cq0129),(ce2629,cq0008),(ce2632,cq0191),(ce2633,cq0199),(ce2634,cq0282),(ce2636,cq0170),(ce2638,cq0031),(ce2640,cq0004),(ce2643,cq0283),(ce2644,cq0284),(ce2645,cq0285),(ce2647,cq0286),(ce2649,cq0155),(ce2651,cq0000),(ce2654,cq0191),(ce2655,cq0287),(ce2657,cq0288),(ce2659,cq0055),(ce2661,cq0006),(ce2664,cq0278),(ce2666,cq0289),(ce2668,cq0123),(ce2670,cq0013),(ce2673,cq0108),(ce2675,cq0077),(ce2677,cq0015),(ce2680,cq0015),(ce2682,cq0039),(ce2954,cq0028),(ce2013,cq0023),(ce2014,cq0035),(ce2015,cq0053),(ce2016,cq0106),(ce2017,cq0003),(ce2955,cq0121),(ce2019,cq0318),(ce2020,cq0116),(ce2021,cq0059),(ce2022,cq0016),(ce2023,cq0005),(ce2956,cq0289),(ce2025,cq0191),(ce2026,cq0568),(ce2027,cq0569),(ce2028,cq0119),(ce2029,cq0010),(ce2957,cq0279),(ce2031,cq0519),(ce2032,cq0570),(ce2033,cq0290),(ce2034,cq0076),(ce2035,cq0005)]

private def clearedChunk0518 : Poly :=
  [(ce2958,cq0287),(ce2037,cq0571),(ce2038,cq0572),(ce2039,cq0161),(ce2040,cq0174),(ce2041,cq0003),(ce2959,cq0279),(ce2043,cq0283),(ce2044,cq0291),(ce2045,cq0029),(ce2046,cq0007),(ce2960,cq0289),(ce2048,cq0278),(ce2049,cq0127),(ce2050,cq0017),(ce2961,cq0121),(ce2052,cq0032),(ce2053,cq0028),(ce2962,cq0028),(ce2055,cq0012)]

private def clearedChunk0519 : Poly :=
  [(ce1823,cq0039),(ce1824,cq0015),(ce1825,cq0013),(ce1826,cq0006),(ce1827,cq0000),(ce1829,cq0041),(ce1830,cq0021),(ce1831,cq0037),(ce1832,cq0015),(ce1833,cq0004),(ce1835,cq0037),(ce1836,cq0032),(ce1837,cq0044),(ce1838,cq0018),(ce1839,cq0008),(ce1841,cq0041),(ce1842,cq0021),(ce1843,cq0037),(ce1844,cq0015),(ce1845,cq0004),(ce1847,cq0039),(ce1848,cq0015),(ce1849,cq0013),(ce1850,cq0006),(ce1851,cq0000),(ce1853,cq0035),(ce1854,cq0029),(ce1855,cq0092),(ce1856,cq0053),(ce1857,cq0175),(ce1859,cq0084),(ce1860,cq0771),(ce1861,cq0162),(ce1862,cq0085),(ce1863,cq0105),(ce1865,cq0886),(ce1866,cq0228),(ce1867,cq0310),(ce1868,cq0123),(ce1869,cq0107),(ce1871,cq0748),(ce1872,cq0691),(ce1873,cq0315),(ce1874,cq0075),(ce1875,cq0105),(ce1877,cq0294),(ce1878,cq0393),(ce1879,cq0142),(ce1880,cq0042),(ce1881,cq0175),(ce1883,cq0041),(ce1884,cq0034),(ce1885,cq0016),(ce1886,cq0006),(ce1888,cq0055),(ce1889,cq0113),(ce1890,cq0104),(ce1891,cq0023),(ce1892,cq0106),(ce1894,cq0289),(ce1895,cq0321),(ce1896,cq0486),(ce1897,cq0122),(ce1898,cq0097)]

private def clearedChunk0520 : Poly :=
  [(ce1900,cq0570),(ce1901,cq0324),(ce1902,cq0887),(ce1903,cq0476),(ce1904,cq0048),(ce1906,cq0295),(ce1907,cq0210),(ce1908,cq0888),(ce1909,cq0186),(ce1910,cq0097),(ce1912,cq0779),(ce1913,cq0298),(ce1914,cq0486),(ce1915,cq0075),(ce1916,cq0106),(ce1918,cq0170),(ce1919,cq0189),(ce1920,cq0060),(ce1921,cq0015),(ce1923,cq0037),(ce1924,cq0034),(ce1925,cq0013),(ce1927,cq0055),(ce1928,cq0113),(ce1929,cq0104),(ce1930,cq0023),(ce1931,cq0106),(ce1933,cq0334),(ce1934,cq0513),(ce1935,cq0889),(ce1936,cq0135),(ce1937,cq0097),(ce1939,cq0335),(ce1940,cq0890),(ce1941,cq0891),(ce1942,cq0202),(ce1943,cq0048),(ce1945,cq0338),(ce1946,cq0892),(ce1947,cq0893),(ce1948,cq0476),(ce1949,cq0097),(ce1951,cq0340),(ce1952,cq0273),(ce1953,cq0894),(ce1954,cq0123),(ce1955,cq0106),(ce1957,cq0342),(ce1958,cq0510),(ce1959,cq0277),(ce1960,cq0018),(ce1962,cq0276),(ce1963,cq0125),(ce1964,cq0019),(ce1966,cq0041),(ce1967,cq0015),(ce1969,cq0035),(ce1970,cq0029),(ce1971,cq0092),(ce1972,cq0053),(ce1973,cq0175),(ce1975,cq0277),(ce1976,cq0489),(ce1977,cq0251)]

private def clearedChunk0521 : Poly :=
  [(ce1978,cq0032),(ce1979,cq0105),(ce1981,cq0279),(ce1982,cq0491),(ce1983,cq0895),(ce1984,cq0135),(ce1985,cq0107),(ce1987,cq0199),(ce1988,cq0211),(ce1989,cq0342),(ce1990,cq0122),(ce1991,cq0105),(ce1993,cq0284),(ce1994,cq0503),(ce1995,cq0896),(ce1996,cq0085),(ce1997,cq0175),(ce1999,cq0287),(ce2000,cq0510),(ce2001,cq0148),(ce2002,cq0015),(ce2004,cq0289),(ce2005,cq0393),(ce2006,cq0019),(ce2008,cq0077),(ce2009,cq0036),(ce2011,cq0039),(ce2013,cq0039),(ce2014,cq0015),(ce2015,cq0013),(ce2016,cq0006),(ce2017,cq0000),(ce2019,cq0058),(ce2020,cq0059),(ce2021,cq0044),(ce2022,cq0053),(ce2023,cq0004),(ce2025,cq0160),(ce2026,cq0202),(ce2027,cq0062),(ce2028,cq0023),(ce2029,cq0008),(ce2031,cq0289),(ce2032,cq0345),(ce2033,cq0148),(ce2034,cq0023),(ce2035,cq0004),(ce2037,cq0575),(ce2038,cq0345),(ce2039,cq0062),(ce2040,cq0053),(ce2041,cq0000),(ce2043,cq0289),(ce2044,cq0202),(ce2045,cq0044),(ce2046,cq0006),(ce2048,cq0160),(ce2049,cq0059),(ce2050,cq0013),(ce2052,cq0058),(ce2053,cq0015),(ce2055,cq0039)]

private def clearedChunk0522 : Poly :=
  [(ce2919,cq0015),(ce1823,cq0041),(ce1824,cq0018),(ce1825,cq0039),(ce1826,cq0002),(ce2920,cq0021),(ce1829,cq0121),(ce1830,cq0032),(ce1831,cq0041),(ce1832,cq0006),(ce2921,cq0032),(ce1835,cq0084),(ce1836,cq0083),(ce1837,cq0037),(ce1838,cq0014),(ce2922,cq0021),(ce1841,cq0121),(ce1842,cq0032),(ce1843,cq0041),(ce1844,cq0006),(ce2923,cq0015),(ce1847,cq0041),(ce1848,cq0018),(ce1849,cq0039),(ce1850,cq0002),(ce2924,cq0029),(ce1853,cq0124),(ce1854,cq0117),(ce1855,cq0035),(ce1856,cq0146),(ce2925,cq0189),(ce1859,cq0515),(ce1860,cq0555),(ce1861,cq0294),(ce1862,cq0053),(ce2926,cq0193),(ce1865,cq0406),(ce1866,cq0762),(ce1867,cq0276),(ce1868,cq0128),(ce2927,cq0198),(ce1871,cq0391),(ce1872,cq0580),(ce1873,cq0109),(ce1874,cq0053),(ce2928,cq0202),(ce1877,cq0551),(ce1878,cq0767),(ce1879,cq0044),(ce1880,cq0146),(ce2929,cq0021),(ce1883,cq0077),(ce1884,cq0034),(ce1885,cq0039),(ce2930,cq0113),(ce1888,cq0170),(ce1889,cq0185),(ce1890,cq0055),(ce1891,cq0079),(ce2931,cq0191),(ce1894,cq0770),(ce1895,cq0306),(ce1896,cq0748),(ce1897,cq0023)]

private def clearedChunk0523 : Poly :=
  [(ce2932,cq0211),(ce1900,cq0774),(ce1901,cq0309),(ce1902,cq0692),(ce1903,cq0087),(ce2933,cq0216),(ce1906,cq0777),(ce1907,cq0314),(ce1908,cq0334),(ce1909,cq0023),(ce2934,cq0221),(ce1912,cq0300),(ce1913,cq0306),(ce1914,cq0109),(ce1915,cq0079),(ce2935,cq0226),(ce1918,cq0350),(ce1919,cq0318),(ce1920,cq0041),(ce2936,cq0032),(ce1923,cq0077),(ce1924,cq0018),(ce2937,cq0113),(ce1927,cq0170),(ce1928,cq0185),(ce1929,cq0055),(ce1930,cq0079),(ce2938,cq0229),(ce1933,cq0320),(ce1934,cq0701),(ce1935,cq0886),(ce1936,cq0023),(ce2939,cq0233),(ce1939,cq0323),(ce1940,cq0897),(ce1941,cq0366),(ce1942,cq0087),(ce2940,cq0238),(ce1945,cq0327),(ce1946,cq0898),(ce1947,cq0692),(ce1948,cq0023),(ce2941,cq0243),(ce1951,cq0325),(ce1952,cq0899),(ce1953,cq0276),(ce1954,cq0079),(ce2942,cq0248),(ce1957,cq0331),(ce1958,cq0255),(ce1959,cq0037),(ce2943,cq0252),(ce1962,cq0333),(ce1963,cq0051),(ce2944,cq0021),(ce1966,cq0041),(ce2945,cq0029),(ce1969,cq0124),(ce1970,cq0117),(ce1971,cq0035),(ce1972,cq0146),(ce2946,cq0255),(ce1975,cq0401),(ce1976,cq0228)]

private def clearedChunk0524 : Poly :=
  [(ce1977,cq0084),(ce1978,cq0053),(ce2947,cq0259),(ce1981,cq0541),(ce1982,cq0900),(ce1983,cq0886),(ce1984,cq0128),(ce2948,cq0264),(ce1987,cq0385),(ce1988,cq0248),(ce1989,cq0748),(ce1990,cq0053),(ce2949,cq0268),(ce1993,cq0260),(ce1994,cq0901),(ce1995,cq0294),(ce1996,cq0146),(ce2950,cq0273),(ce1999,cq0331),(ce2000,cq0288),(ce2001,cq0041),(ce2951,cq0191),(ce2004,cq0551),(ce2005,cq0051),(ce2952,cq0089),(ce2008,cq0058),(ce2953,cq0015),(ce2954,cq0015),(ce2013,cq0041),(ce2014,cq0018),(ce2015,cq0039),(ce2016,cq0002),(ce2955,cq0108),(ce2019,cq0160),(ce2020,cq0083),(ce2021,cq0035),(ce2022,cq0006),(ce2956,cq0278),(ce2025,cq0366),(ce2026,cq0704),(ce2027,cq0055),(ce2028,cq0014),(ce2957,cq0191),(ce2031,cq0287),(ce2032,cq0288),(ce2033,cq0055),(ce2034,cq0006),(ce2958,cq0283),(ce2037,cq0287),(ce2038,cq0704),(ce2039,cq0035),(ce2040,cq0002),(ce2959,cq0191),(ce2043,cq0366),(ce2044,cq0083),(ce2045,cq0039),(ce2960,cq0278),(ce2048,cq0160),(ce2049,cq0018),(ce2961,cq0108),(ce2052,cq0041),(ce2962,cq0015)]

private def clearedChunk0525 : Poly :=
  [(ce2919,cq0015),(ce1823,cq0035),(ce1824,cq0023),(ce1825,cq0097),(ce1826,cq0146),(ce1827,cq0000),(ce2920,cq0021),(ce1829,cq0124),(ce1830,cq0113),(ce1831,cq0055),(ce1832,cq0053),(ce1833,cq0004),(ce2921,cq0032),(ce1835,cq0148),(ce1836,cq0185),(ce1837,cq0104),(ce1838,cq0128),(ce1839,cq0008),(ce2922,cq0021),(ce1841,cq0124),(ce1842,cq0113),(ce1843,cq0055),(ce1844,cq0053),(ce1845,cq0004),(ce2923,cq0015),(ce1847,cq0035),(ce1848,cq0023),(ce1849,cq0097),(ce1850,cq0146),(ce1851,cq0000),(ce2924,cq0029),(ce1853,cq0171),(ce1854,cq0070),(ce1855,cq0188),(ce1856,cq0151),(ce1857,cq0175),(ce2925,cq0189),(ce1859,cq0190),(ce1860,cq0191),(ce1861,cq0192),(ce1862,cq0075),(ce1863,cq0105),(ce2926,cq0193),(ce1865,cq0194),(ce1866,cq0195),(ce1867,cq0196),(ce1868,cq0197),(ce1869,cq0107),(ce2927,cq0198),(ce1871,cq0199),(ce1872,cq0200),(ce1873,cq0201),(ce1874,cq0110),(ce1875,cq0105),(ce2928,cq0202),(ce1877,cq0203),(ce1878,cq0204),(ce1879,cq0205),(ce1880,cq0206),(ce1881,cq0175),(ce2929,cq0021),(ce1883,cq0121),(ce1884,cq0032),(ce1885,cq0041)]

private def clearedChunk0526 : Poly :=
  [(ce1886,cq0006),(ce2930,cq0113),(ce1888,cq0207),(ce1889,cq0208),(ce1890,cq0171),(ce1891,cq0137),(ce1892,cq0106),(ce2931,cq0191),(ce1894,cq0209),(ce1895,cq0210),(ce1896,cq0190),(ce1897,cq0183),(ce1898,cq0097),(ce2932,cq0211),(ce1900,cq0212),(ce1901,cq0213),(ce1902,cq0214),(ce1903,cq0215),(ce1904,cq0048),(ce2933,cq0216),(ce1906,cq0217),(ce1907,cq0218),(ce1908,cq0219),(ce1909,cq0220),(ce1910,cq0097),(ce2934,cq0221),(ce1912,cq0222),(ce1913,cq0223),(ce1914,cq0224),(ce1915,cq0225),(ce1916,cq0106),(ce2935,cq0226),(ce1918,cq0227),(ce1919,cq0228),(ce1920,cq0126),(ce1921,cq0015),(ce2936,cq0032),(ce1923,cq0060),(ce1924,cq0051),(ce1925,cq0013),(ce2937,cq0113),(ce1927,cq0207),(ce1928,cq0208),(ce1929,cq0171),(ce1930,cq0137),(ce1931,cq0106),(ce2938,cq0229),(ce1933,cq0230),(ce1934,cq0231),(ce1935,cq0232),(ce1936,cq0073),(ce1937,cq0097),(ce2939,cq0233),(ce1939,cq0234),(ce1940,cq0235),(ce1941,cq0236),(ce1942,cq0237),(ce1943,cq0048),(ce2940,cq0238),(ce1945,cq0239),(ce1946,cq0240),(ce1947,cq0241),(ce1948,cq0242),(ce1949,cq0097)]

private def clearedChunk0527 : Poly :=
  [(ce2941,cq0243),(ce1951,cq0244),(ce1952,cq0245),(ce1953,cq0246),(ce1954,cq0247),(ce1955,cq0106),(ce2942,cq0248),(ce1957,cq0249),(ce1958,cq0250),(ce1959,cq0251),(ce1960,cq0018),(ce2943,cq0252),(ce1962,cq0253),(ce1963,cq0254),(ce1964,cq0019),(ce2944,cq0021),(ce1966,cq0058),(ce1967,cq0015),(ce2945,cq0029),(ce1969,cq0171),(ce1970,cq0070),(ce1971,cq0188),(ce1972,cq0151),(ce1973,cq0175),(ce2946,cq0255),(ce1975,cq0256),(ce1976,cq0257),(ce1977,cq0258),(ce1978,cq0149),(ce1979,cq0105),(ce2947,cq0259),(ce1981,cq0260),(ce1982,cq0261),(ce1983,cq0262),(ce1984,cq0263),(ce1985,cq0107),(ce2948,cq0264),(ce1987,cq0265),(ce1988,cq0266),(ce1989,cq0256),(ce1990,cq0267),(ce1991,cq0105),(ce2949,cq0268),(ce1993,cq0269),(ce1994,cq0270),(ce1995,cq0271),(ce1996,cq0272),(ce1997,cq0175),(ce2950,cq0273),(ce1999,cq0274),(ce2000,cq0275),(ce2001,cq0276),(ce2002,cq0015),(ce2951,cq0191),(ce2004,cq0232),(ce2005,cq0242),(ce2006,cq0019),(ce2952,cq0089),(ce2008,cq0124),(ce2009,cq0036),(ce2953,cq0015),(ce2011,cq0039),(ce2954,cq0015),(ce2013,cq0035)]

private def clearedChunk0528 : Poly :=
  [(ce2014,cq0023),(ce2015,cq0097),(ce2016,cq0146),(ce2017,cq0000),(ce2955,cq0108),(ce2019,cq0277),(ce2020,cq0186),(ce2021,cq0069),(ce2022,cq0018),(ce2023,cq0004),(ce2956,cq0278),(ce2025,cq0279),(ce2026,cq0280),(ce2027,cq0281),(ce2028,cq0129),(ce2029,cq0008),(ce2957,cq0191),(ce2031,cq0199),(ce2032,cq0282),(ce2033,cq0170),(ce2034,cq0031),(ce2035,cq0004),(ce2958,cq0283),(ce2037,cq0284),(ce2038,cq0285),(ce2039,cq0286),(ce2040,cq0155),(ce2041,cq0000),(ce2959,cq0191),(ce2043,cq0287),(ce2044,cq0288),(ce2045,cq0055),(ce2046,cq0006),(ce2960,cq0278),(ce2048,cq0289),(ce2049,cq0123),(ce2050,cq0013),(ce2961,cq0108),(ce2052,cq0077),(ce2053,cq0015),(ce2962,cq0015),(ce2055,cq0039)]

private def clearedChunk0529 : Poly :=
  [(ce2248,cq0015),(ce2249,cq0035),(ce2250,cq0023),(ce2251,cq0097),(ce2252,cq0146),(ce2253,cq0000),(ce2255,cq0021),(ce2256,cq0124),(ce2257,cq0113),(ce2258,cq0055),(ce2259,cq0053),(ce2260,cq0004),(ce2262,cq0032),(ce2263,cq0148),(ce2264,cq0185),(ce2265,cq0104),(ce2266,cq0128),(ce2267,cq0008),(ce2269,cq0021),(ce2270,cq0124),(ce2271,cq0113),(ce2272,cq0055),(ce2273,cq0053),(ce2274,cq0004),(ce2276,cq0015),(ce2277,cq0035),(ce2278,cq0023),(ce2279,cq0097),(ce2280,cq0146),(ce2281,cq0000),(ce2284,cq0029),(ce2286,cq0171),(ce2288,cq0070),(ce2290,cq0188),(ce2292,cq0151),(ce2294,cq0175),(ce2297,cq0189),(ce2299,cq0190),(ce2301,cq0191),(ce2303,cq0192),(ce2305,cq0075),(ce2307,cq0105),(ce2309,cq0193),(ce2311,cq0194),(ce2313,cq0195),(ce2315,cq0196),(ce2317,cq0197),(ce2319,cq0107),(ce2321,cq0198),(ce2323,cq0199),(ce2325,cq0200),(ce2327,cq0201),(ce2329,cq0110),(ce2331,cq0105),(ce2333,cq0202),(ce2335,cq0203),(ce2337,cq0204),(ce2339,cq0205),(ce2341,cq0206),(ce2343,cq0175),(ce2345,cq0021),(ce2346,cq0121),(ce2347,cq0032),(ce2348,cq0041)]

private def clearedChunk0530 : Poly :=
  [(ce2349,cq0006),(ce2352,cq0113),(ce2354,cq0207),(ce2356,cq0208),(ce2358,cq0171),(ce2360,cq0137),(ce2362,cq0106),(ce2365,cq0191),(ce2367,cq0209),(ce2369,cq0210),(ce2371,cq0190),(ce2373,cq0183),(ce2375,cq0097),(ce2377,cq0211),(ce2378,cq0212),(ce2380,cq0213),(ce2382,cq0214),(ce2384,cq0215),(ce2386,cq0048),(ce2388,cq0216),(ce2389,cq0217),(ce2391,cq0218),(ce2393,cq0219),(ce2395,cq0220),(ce2397,cq0097),(ce2399,cq0221),(ce2400,cq0222),(ce2402,cq0223),(ce2404,cq0224),(ce2406,cq0225),(ce2408,cq0106),(ce2411,cq0226),(ce2413,cq0227),(ce2415,cq0228),(ce2417,cq0126),(ce2419,cq0015),(ce2421,cq0032),(ce2422,cq0060),(ce2423,cq0051),(ce2424,cq0013),(ce2427,cq0113),(ce2429,cq0207),(ce2431,cq0208),(ce2433,cq0171),(ce2435,cq0137),(ce2437,cq0106),(ce2440,cq0229),(ce2442,cq0230),(ce2444,cq0231),(ce2446,cq0232),(ce2448,cq0073),(ce2450,cq0097),(ce2452,cq0233),(ce2453,cq0234),(ce2455,cq0235),(ce2457,cq0236),(ce2459,cq0237),(ce2461,cq0048),(ce2463,cq0238),(ce2464,cq0239),(ce2466,cq0240),(ce2468,cq0241),(ce2470,cq0242),(ce2472,cq0097)]

private def clearedChunk0531 : Poly :=
  [(ce2474,cq0243),(ce2475,cq0244),(ce2477,cq0245),(ce2479,cq0246),(ce2481,cq0247),(ce2483,cq0106),(ce2485,cq0248),(ce2487,cq0249),(ce2489,cq0250),(ce2491,cq0251),(ce2493,cq0018),(ce2496,cq0252),(ce2498,cq0253),(ce2500,cq0254),(ce2502,cq0019),(ce2504,cq0021),(ce2505,cq0058),(ce2506,cq0015),(ce2509,cq0029),(ce2511,cq0171),(ce2513,cq0070),(ce2515,cq0188),(ce2517,cq0151),(ce2519,cq0175),(ce2522,cq0255),(ce2524,cq0256),(ce2526,cq0257),(ce2528,cq0258),(ce2530,cq0149),(ce2532,cq0105),(ce2534,cq0259),(ce2535,cq0260),(ce2537,cq0261),(ce2539,cq0262),(ce2541,cq0263),(ce2543,cq0107),(ce2545,cq0264),(ce2546,cq0265),(ce2548,cq0266),(ce2550,cq0256),(ce2552,cq0267),(ce2554,cq0105),(ce2556,cq0268),(ce2557,cq0269),(ce2559,cq0270),(ce2561,cq0271),(ce2563,cq0272),(ce2565,cq0175),(ce2567,cq0273),(ce2569,cq0274),(ce2571,cq0275),(ce2573,cq0276),(ce2575,cq0015),(ce2578,cq0191),(ce2580,cq0232),(ce2582,cq0242),(ce2584,cq0019),(ce2587,cq0089),(ce2589,cq0124),(ce2591,cq0036),(ce2593,cq0015),(ce2594,cq0039),(ce2597,cq0015),(ce2599,cq0035)]

private def clearedChunk0532 : Poly :=
  [(ce2601,cq0023),(ce2603,cq0097),(ce2605,cq0146),(ce2607,cq0000),(ce2610,cq0108),(ce2612,cq0277),(ce2614,cq0186),(ce2616,cq0069),(ce2618,cq0018),(ce2620,cq0004),(ce2622,cq0278),(ce2623,cq0279),(ce2625,cq0280),(ce2627,cq0281),(ce2629,cq0129),(ce2631,cq0008),(ce2633,cq0191),(ce2634,cq0199),(ce2636,cq0282),(ce2638,cq0170),(ce2640,cq0031),(ce2642,cq0004),(ce2644,cq0283),(ce2645,cq0284),(ce2647,cq0285),(ce2649,cq0286),(ce2651,cq0155),(ce2653,cq0000),(ce2655,cq0191),(ce2657,cq0287),(ce2659,cq0288),(ce2661,cq0055),(ce2663,cq0006),(ce2666,cq0278),(ce2668,cq0289),(ce2670,cq0123),(ce2672,cq0013),(ce2675,cq0108),(ce2677,cq0077),(ce2679,cq0015),(ce2682,cq0015),(ce2684,cq0039)]

private def clearedChunk0533 : Poly :=
  [(ce2248,cq0028),(ce2249,cq0023),(ce2250,cq0035),(ce2251,cq0053),(ce2252,cq0106),(ce2253,cq0003),(ce2255,cq0058),(ce2256,cq0113),(ce2257,cq0124),(ce2258,cq0029),(ce2259,cq0097),(ce2260,cq0005),(ce2262,cq0077),(ce2263,cq0185),(ce2264,cq0148),(ce2265,cq0117),(ce2266,cq0048),(ce2267,cq0010),(ce2269,cq0058),(ce2270,cq0113),(ce2271,cq0124),(ce2272,cq0029),(ce2273,cq0097),(ce2274,cq0005),(ce2276,cq0028),(ce2277,cq0023),(ce2278,cq0035),(ce2279,cq0053),(ce2280,cq0106),(ce2281,cq0003),(ce1823,cq0015),(ce1824,cq0035),(ce1825,cq0023),(ce1826,cq0097),(ce1827,cq0146),(ce1828,cq0000),(ce1829,cq0021),(ce1830,cq0124),(ce1831,cq0113),(ce1832,cq0055),(ce1833,cq0053),(ce1834,cq0004),(ce1835,cq0032),(ce1836,cq0148),(ce1837,cq0185),(ce1838,cq0104),(ce1839,cq0128),(ce1840,cq0008),(ce1841,cq0021),(ce1842,cq0124),(ce1843,cq0113),(ce1844,cq0055),(ce1845,cq0053),(ce1846,cq0004),(ce1847,cq0015),(ce1848,cq0035),(ce1849,cq0023),(ce1850,cq0097),(ce1851,cq0146),(ce1852,cq0000),(ce2284,cq0055),(ce2286,cq0070),(ce2288,cq0171),(ce2290,cq0172)]

private def clearedChunk0534 : Poly :=
  [(ce2292,cq0178),(ce2294,cq0512),(ce2297,cq0315),(ce2299,cq0513),(ce2301,cq0279),(ce2303,cq0514),(ce2305,cq0030),(ce2307,cq0079),(ce2309,cq0515),(ce2311,cq0516),(ce2313,cq0517),(ce2315,cq0438),(ce2317,cq0518),(ce2319,cq0153),(ce2321,cq0381),(ce2323,cq0519),(ce2325,cq0520),(ce2327,cq0521),(ce2329,cq0074),(ce2331,cq0079),(ce2333,cq0251),(ce2335,cq0522),(ce2337,cq0523),(ce2339,cq0354),(ce2341,cq0524),(ce2343,cq0512),(ce2345,cq0058),(ce2346,cq0108),(ce2347,cq0077),(ce2348,cq0036),(ce2349,cq0007),(ce1853,cq0029),(ce1854,cq0171),(ce1855,cq0070),(ce1856,cq0188),(ce1857,cq0151),(ce1858,cq0175),(ce1859,cq0189),(ce1860,cq0190),(ce1861,cq0191),(ce1862,cq0192),(ce1863,cq0075),(ce1864,cq0105),(ce1865,cq0193),(ce1866,cq0194),(ce1867,cq0195),(ce1868,cq0196),(ce1869,cq0197),(ce1870,cq0107),(ce1871,cq0198),(ce1872,cq0199),(ce1873,cq0200),(ce1874,cq0201),(ce1875,cq0110),(ce1876,cq0105),(ce1877,cq0202),(ce1878,cq0203),(ce1879,cq0204),(ce1880,cq0205),(ce1881,cq0206),(ce1882,cq0175),(ce1883,cq0021),(ce1884,cq0121),(ce1885,cq0032)]

private def clearedChunk0535 : Poly :=
  [(ce1886,cq0041),(ce1887,cq0006),(ce2352,cq0124),(ce2354,cq0208),(ce2356,cq0207),(ce2358,cq0070),(ce2360,cq0182),(ce2362,cq0146),(ce2365,cq0279),(ce2367,cq0525),(ce2369,cq0474),(ce2371,cq0513),(ce2373,cq0173),(ce2375,cq0053),(ce2377,cq0338),(ce2378,cq0526),(ce2380,cq0527),(ce2382,cq0528),(ce2384,cq0529),(ce2386,cq0128),(ce2388,cq0530),(ce2389,cq0531),(ce2391,cq0532),(ce2393,cq0533),(ce2395,cq0534),(ce2397,cq0053),(ce2399,cq0535),(ce2400,cq0536),(ce2402,cq0230),(ce2404,cq0537),(ce2406,cq0538),(ce2408,cq0146),(ce2411,cq0292),(ce2413,cq0332),(ce2415,cq0366),(ce2417,cq0122),(ce2419,cq0028),(ce2421,cq0077),(ce2422,cq0083),(ce2423,cq0044),(ce2424,cq0017),(ce1888,cq0113),(ce1889,cq0207),(ce1890,cq0208),(ce1891,cq0171),(ce1892,cq0137),(ce1893,cq0106),(ce1894,cq0191),(ce1895,cq0209),(ce1896,cq0210),(ce1897,cq0190),(ce1898,cq0183),(ce1899,cq0097),(ce1900,cq0211),(ce1901,cq0212),(ce1902,cq0213),(ce1903,cq0214),(ce1904,cq0215),(ce1905,cq0048),(ce1906,cq0216),(ce1907,cq0217),(ce1908,cq0218),(ce1909,cq0219),(ce1910,cq0220)]

private def clearedChunk0536 : Poly :=
  [(ce1911,cq0097),(ce1912,cq0221),(ce1913,cq0222),(ce1914,cq0223),(ce1915,cq0224),(ce1916,cq0225),(ce1917,cq0106),(ce1918,cq0226),(ce1919,cq0227),(ce1920,cq0228),(ce1921,cq0126),(ce1922,cq0015),(ce1923,cq0032),(ce1924,cq0060),(ce1925,cq0051),(ce1926,cq0013),(ce2427,cq0124),(ce2429,cq0208),(ce2431,cq0207),(ce2433,cq0070),(ce2435,cq0182),(ce2437,cq0146),(ce2440,cq0401),(ce2442,cq0223),(ce2444,cq0539),(ce2446,cq0540),(ce2448,cq0160),(ce2450,cq0053),(ce2452,cq0541),(ce2453,cq0542),(ce2455,cq0543),(ce2457,cq0544),(ce2459,cq0545),(ce2461,cq0128),(ce2463,cq0385),(ce2464,cq0546),(ce2466,cq0547),(ce2468,cq0367),(ce2470,cq0548),(ce2472,cq0053),(ce2474,cq0260),(ce2475,cq0549),(ce2477,cq0550),(ce2479,cq0257),(ce2481,cq0066),(ce2483,cq0146),(ce2485,cq0331),(ce2487,cq0420),(ce2489,cq0377),(ce2491,cq0202),(ce2493,cq0016),(ce2496,cq0551),(ce2498,cq0552),(ce2500,cq0553),(ce2502,cq0042),(ce2504,cq0058),(ce2505,cq0021),(ce2506,cq0028),(ce1927,cq0113),(ce1928,cq0207),(ce1929,cq0208),(ce1930,cq0171),(ce1931,cq0137),(ce1932,cq0106)]

private def clearedChunk0537 : Poly :=
  [(ce1933,cq0229),(ce1934,cq0230),(ce1935,cq0231),(ce1936,cq0232),(ce1937,cq0073),(ce1938,cq0097),(ce1939,cq0233),(ce1940,cq0234),(ce1941,cq0235),(ce1942,cq0236),(ce1943,cq0237),(ce1944,cq0048),(ce1945,cq0238),(ce1946,cq0239),(ce1947,cq0240),(ce1948,cq0241),(ce1949,cq0242),(ce1950,cq0097),(ce1951,cq0243),(ce1952,cq0244),(ce1953,cq0245),(ce1954,cq0246),(ce1955,cq0247),(ce1956,cq0106),(ce1957,cq0248),(ce1958,cq0249),(ce1959,cq0250),(ce1960,cq0251),(ce1961,cq0018),(ce1962,cq0252),(ce1963,cq0253),(ce1964,cq0254),(ce1965,cq0019),(ce1966,cq0021),(ce1967,cq0058),(ce1968,cq0015),(ce2509,cq0055),(ce2511,cq0070),(ce2513,cq0171),(ce2515,cq0172),(ce2517,cq0178),(ce2519,cq0512),(ce2522,cq0486),(ce2524,cq0554),(ce2526,cq0246),(ce2528,cq0555),(ce2530,cq0133),(ce2532,cq0079),(ce2534,cq0337),(ce2535,cq0243),(ce2537,cq0556),(ce2539,cq0557),(ce2541,cq0558),(ce2543,cq0153),(ce2545,cq0497),(ce2546,cq0559),(ce2548,cq0560),(ce2550,cq0554),(ce2552,cq0561),(ce2554,cq0079),(ce2556,cq0501),(ce2557,cq0562),(ce2559,cq0563),(ce2561,cq0564)]

private def clearedChunk0538 : Poly :=
  [(ce2563,cq0565),(ce2565,cq0512),(ce2567,cq0339),(ce2569,cq0566),(ce2571,cq0567),(ce2573,cq0393),(ce2575,cq0028),(ce2578,cq0279),(ce2580,cq0540),(ce2582,cq0548),(ce2584,cq0042),(ce2587,cq0084),(ce2589,cq0113),(ce2591,cq0041),(ce2593,cq0028),(ce2594,cq0012),(ce1969,cq0029),(ce1970,cq0171),(ce1971,cq0070),(ce1972,cq0188),(ce1973,cq0151),(ce1974,cq0175),(ce1975,cq0255),(ce1976,cq0256),(ce1977,cq0257),(ce1978,cq0258),(ce1979,cq0149),(ce1980,cq0105),(ce1981,cq0259),(ce1982,cq0260),(ce1983,cq0261),(ce1984,cq0262),(ce1985,cq0263),(ce1986,cq0107),(ce1987,cq0264),(ce1988,cq0265),(ce1989,cq0266),(ce1990,cq0256),(ce1991,cq0267),(ce1992,cq0105),(ce1993,cq0268),(ce1994,cq0269),(ce1995,cq0270),(ce1996,cq0271),(ce1997,cq0272),(ce1998,cq0175),(ce1999,cq0273),(ce2000,cq0274),(ce2001,cq0275),(ce2002,cq0276),(ce2003,cq0015),(ce2004,cq0191),(ce2005,cq0232),(ce2006,cq0242),(ce2007,cq0019),(ce2008,cq0089),(ce2009,cq0124),(ce2010,cq0036),(ce2011,cq0015),(ce2012,cq0039),(ce2597,cq0028),(ce2599,cq0023),(ce2601,cq0035),(ce2603,cq0053)]

private def clearedChunk0539 : Poly :=
  [(ce2605,cq0106),(ce2607,cq0003),(ce2610,cq0121),(ce2612,cq0318),(ce2614,cq0116),(ce2616,cq0059),(ce2618,cq0016),(ce2620,cq0005),(ce2622,cq0289),(ce2623,cq0191),(ce2625,cq0568),(ce2627,cq0569),(ce2629,cq0119),(ce2631,cq0010),(ce2633,cq0279),(ce2634,cq0519),(ce2636,cq0570),(ce2638,cq0290),(ce2640,cq0076),(ce2642,cq0005),(ce2644,cq0287),(ce2645,cq0571),(ce2647,cq0572),(ce2649,cq0161),(ce2651,cq0174),(ce2653,cq0003),(ce2655,cq0279),(ce2657,cq0283),(ce2659,cq0291),(ce2661,cq0029),(ce2663,cq0007),(ce2666,cq0289),(ce2668,cq0278),(ce2670,cq0127),(ce2672,cq0017),(ce2675,cq0121),(ce2677,cq0032),(ce2679,cq0028),(ce2682,cq0028),(ce2684,cq0012),(ce2013,cq0015),(ce2014,cq0035),(ce2015,cq0023),(ce2016,cq0097),(ce2017,cq0146),(ce2018,cq0000),(ce2019,cq0108),(ce2020,cq0277),(ce2021,cq0186),(ce2022,cq0069),(ce2023,cq0018),(ce2024,cq0004),(ce2025,cq0278),(ce2026,cq0279),(ce2027,cq0280),(ce2028,cq0281),(ce2029,cq0129),(ce2030,cq0008),(ce2031,cq0191),(ce2032,cq0199),(ce2033,cq0282),(ce2034,cq0170),(ce2035,cq0031),(ce2036,cq0004)]

private def clearedChunk0540 : Poly :=
  [(ce2037,cq0283),(ce2038,cq0284),(ce2039,cq0285),(ce2040,cq0286),(ce2041,cq0155),(ce2042,cq0000),(ce2043,cq0191),(ce2044,cq0287),(ce2045,cq0288),(ce2046,cq0055),(ce2047,cq0006),(ce2048,cq0278),(ce2049,cq0289),(ce2050,cq0123),(ce2051,cq0013),(ce2052,cq0108),(ce2053,cq0077),(ce2054,cq0015),(ce2055,cq0015),(ce2056,cq0039)]

private def clearedChunk0541 : Poly :=
  [(ce2248,cq0015),(ce2249,cq0035),(ce2250,cq0023),(ce2251,cq0097),(ce2252,cq0146),(ce2253,cq0000),(ce2255,cq0021),(ce2256,cq0124),(ce2257,cq0113),(ce2258,cq0055),(ce2259,cq0053),(ce2260,cq0004),(ce2262,cq0032),(ce2263,cq0148),(ce2264,cq0185),(ce2265,cq0104),(ce2266,cq0128),(ce2267,cq0008),(ce2269,cq0021),(ce2270,cq0124),(ce2271,cq0113),(ce2272,cq0055),(ce2273,cq0053),(ce2274,cq0004),(ce2276,cq0015),(ce2277,cq0035),(ce2278,cq0023),(ce2279,cq0097),(ce2280,cq0146),(ce2281,cq0000),(ce1823,cq0028),(ce1824,cq0023),(ce1825,cq0035),(ce1826,cq0053),(ce1827,cq0106),(ce1828,cq0003),(ce1829,cq0058),(ce1830,cq0113),(ce1831,cq0124),(ce1832,cq0029),(ce1833,cq0097),(ce1834,cq0005),(ce1835,cq0077),(ce1836,cq0185),(ce1837,cq0148),(ce1838,cq0117),(ce1839,cq0048),(ce1840,cq0010),(ce1841,cq0058),(ce1842,cq0113),(ce1843,cq0124),(ce1844,cq0029),(ce1845,cq0097),(ce1846,cq0005),(ce1847,cq0028),(ce1848,cq0023),(ce1849,cq0035),(ce1850,cq0053),(ce1851,cq0106),(ce1852,cq0003),(ce2284,cq0029),(ce2286,cq0171),(ce2288,cq0070),(ce2290,cq0188)]

private def clearedChunk0542 : Poly :=
  [(ce2292,cq0151),(ce2294,cq0175),(ce2297,cq0189),(ce2299,cq0190),(ce2301,cq0191),(ce2303,cq0192),(ce2305,cq0075),(ce2307,cq0105),(ce2309,cq0193),(ce2311,cq0194),(ce2313,cq0195),(ce2315,cq0196),(ce2317,cq0197),(ce2319,cq0107),(ce2321,cq0198),(ce2323,cq0199),(ce2325,cq0200),(ce2327,cq0201),(ce2329,cq0110),(ce2331,cq0105),(ce2333,cq0202),(ce2335,cq0203),(ce2337,cq0204),(ce2339,cq0205),(ce2341,cq0206),(ce2343,cq0175),(ce2345,cq0021),(ce2346,cq0121),(ce2347,cq0032),(ce2348,cq0041),(ce2349,cq0006),(ce1853,cq0055),(ce1854,cq0070),(ce1855,cq0171),(ce1856,cq0172),(ce1857,cq0178),(ce1858,cq0512),(ce1859,cq0315),(ce1860,cq0513),(ce1861,cq0279),(ce1862,cq0514),(ce1863,cq0030),(ce1864,cq0079),(ce1865,cq0515),(ce1866,cq0516),(ce1867,cq0517),(ce1868,cq0438),(ce1869,cq0518),(ce1870,cq0153),(ce1871,cq0381),(ce1872,cq0519),(ce1873,cq0520),(ce1874,cq0521),(ce1875,cq0074),(ce1876,cq0079),(ce1877,cq0251),(ce1878,cq0522),(ce1879,cq0523),(ce1880,cq0354),(ce1881,cq0524),(ce1882,cq0512),(ce1883,cq0058),(ce1884,cq0108),(ce1885,cq0077)]

private def clearedChunk0543 : Poly :=
  [(ce1886,cq0036),(ce1887,cq0007),(ce2352,cq0113),(ce2354,cq0207),(ce2356,cq0208),(ce2358,cq0171),(ce2360,cq0137),(ce2362,cq0106),(ce2365,cq0191),(ce2367,cq0209),(ce2369,cq0210),(ce2371,cq0190),(ce2373,cq0183),(ce2375,cq0097),(ce2377,cq0211),(ce2378,cq0212),(ce2380,cq0213),(ce2382,cq0214),(ce2384,cq0215),(ce2386,cq0048),(ce2388,cq0216),(ce2389,cq0217),(ce2391,cq0218),(ce2393,cq0219),(ce2395,cq0220),(ce2397,cq0097),(ce2399,cq0221),(ce2400,cq0222),(ce2402,cq0223),(ce2404,cq0224),(ce2406,cq0225),(ce2408,cq0106),(ce2411,cq0226),(ce2413,cq0227),(ce2415,cq0228),(ce2417,cq0126),(ce2419,cq0015),(ce2421,cq0032),(ce2422,cq0060),(ce2423,cq0051),(ce2424,cq0013),(ce1888,cq0124),(ce1889,cq0208),(ce1890,cq0207),(ce1891,cq0070),(ce1892,cq0182),(ce1893,cq0146),(ce1894,cq0279),(ce1895,cq0525),(ce1896,cq0474),(ce1897,cq0513),(ce1898,cq0173),(ce1899,cq0053),(ce1900,cq0338),(ce1901,cq0526),(ce1902,cq0527),(ce1903,cq0528),(ce1904,cq0529),(ce1905,cq0128),(ce1906,cq0530),(ce1907,cq0531),(ce1908,cq0532),(ce1909,cq0533),(ce1910,cq0534)]

private def clearedChunk0544 : Poly :=
  [(ce1911,cq0053),(ce1912,cq0535),(ce1913,cq0536),(ce1914,cq0230),(ce1915,cq0537),(ce1916,cq0538),(ce1917,cq0146),(ce1918,cq0292),(ce1919,cq0332),(ce1920,cq0366),(ce1921,cq0122),(ce1922,cq0028),(ce1923,cq0077),(ce1924,cq0083),(ce1925,cq0044),(ce1926,cq0017),(ce2427,cq0113),(ce2429,cq0207),(ce2431,cq0208),(ce2433,cq0171),(ce2435,cq0137),(ce2437,cq0106),(ce2440,cq0229),(ce2442,cq0230),(ce2444,cq0231),(ce2446,cq0232),(ce2448,cq0073),(ce2450,cq0097),(ce2452,cq0233),(ce2453,cq0234),(ce2455,cq0235),(ce2457,cq0236),(ce2459,cq0237),(ce2461,cq0048),(ce2463,cq0238),(ce2464,cq0239),(ce2466,cq0240),(ce2468,cq0241),(ce2470,cq0242),(ce2472,cq0097),(ce2474,cq0243),(ce2475,cq0244),(ce2477,cq0245),(ce2479,cq0246),(ce2481,cq0247),(ce2483,cq0106),(ce2485,cq0248),(ce2487,cq0249),(ce2489,cq0250),(ce2491,cq0251),(ce2493,cq0018),(ce2496,cq0252),(ce2498,cq0253),(ce2500,cq0254),(ce2502,cq0019),(ce2504,cq0021),(ce2505,cq0058),(ce2506,cq0015),(ce1927,cq0124),(ce1928,cq0208),(ce1929,cq0207),(ce1930,cq0070),(ce1931,cq0182),(ce1932,cq0146)]

private def clearedChunk0545 : Poly :=
  [(ce1933,cq0401),(ce1934,cq0223),(ce1935,cq0539),(ce1936,cq0540),(ce1937,cq0160),(ce1938,cq0053),(ce1939,cq0541),(ce1940,cq0542),(ce1941,cq0543),(ce1942,cq0544),(ce1943,cq0545),(ce1944,cq0128),(ce1945,cq0385),(ce1946,cq0546),(ce1947,cq0547),(ce1948,cq0367),(ce1949,cq0548),(ce1950,cq0053),(ce1951,cq0260),(ce1952,cq0549),(ce1953,cq0550),(ce1954,cq0257),(ce1955,cq0066),(ce1956,cq0146),(ce1957,cq0331),(ce1958,cq0420),(ce1959,cq0377),(ce1960,cq0202),(ce1961,cq0016),(ce1962,cq0551),(ce1963,cq0552),(ce1964,cq0553),(ce1965,cq0042),(ce1966,cq0058),(ce1967,cq0021),(ce1968,cq0028),(ce2509,cq0029),(ce2511,cq0171),(ce2513,cq0070),(ce2515,cq0188),(ce2517,cq0151),(ce2519,cq0175),(ce2522,cq0255),(ce2524,cq0256),(ce2526,cq0257),(ce2528,cq0258),(ce2530,cq0149),(ce2532,cq0105),(ce2534,cq0259),(ce2535,cq0260),(ce2537,cq0261),(ce2539,cq0262),(ce2541,cq0263),(ce2543,cq0107),(ce2545,cq0264),(ce2546,cq0265),(ce2548,cq0266),(ce2550,cq0256),(ce2552,cq0267),(ce2554,cq0105),(ce2556,cq0268),(ce2557,cq0269),(ce2559,cq0270),(ce2561,cq0271)]

private def clearedChunk0546 : Poly :=
  [(ce2563,cq0272),(ce2565,cq0175),(ce2567,cq0273),(ce2569,cq0274),(ce2571,cq0275),(ce2573,cq0276),(ce2575,cq0015),(ce2578,cq0191),(ce2580,cq0232),(ce2582,cq0242),(ce2584,cq0019),(ce2587,cq0089),(ce2589,cq0124),(ce2591,cq0036),(ce2593,cq0015),(ce2594,cq0039),(ce1969,cq0055),(ce1970,cq0070),(ce1971,cq0171),(ce1972,cq0172),(ce1973,cq0178),(ce1974,cq0512),(ce1975,cq0486),(ce1976,cq0554),(ce1977,cq0246),(ce1978,cq0555),(ce1979,cq0133),(ce1980,cq0079),(ce1981,cq0337),(ce1982,cq0243),(ce1983,cq0556),(ce1984,cq0557),(ce1985,cq0558),(ce1986,cq0153),(ce1987,cq0497),(ce1988,cq0559),(ce1989,cq0560),(ce1990,cq0554),(ce1991,cq0561),(ce1992,cq0079),(ce1993,cq0501),(ce1994,cq0562),(ce1995,cq0563),(ce1996,cq0564),(ce1997,cq0565),(ce1998,cq0512),(ce1999,cq0339),(ce2000,cq0566),(ce2001,cq0567),(ce2002,cq0393),(ce2003,cq0028),(ce2004,cq0279),(ce2005,cq0540),(ce2006,cq0548),(ce2007,cq0042),(ce2008,cq0084),(ce2009,cq0113),(ce2010,cq0041),(ce2011,cq0028),(ce2012,cq0012),(ce2597,cq0015),(ce2599,cq0035),(ce2601,cq0023),(ce2603,cq0097)]

private def clearedChunk0547 : Poly :=
  [(ce2605,cq0146),(ce2607,cq0000),(ce2610,cq0108),(ce2612,cq0277),(ce2614,cq0186),(ce2616,cq0069),(ce2618,cq0018),(ce2620,cq0004),(ce2622,cq0278),(ce2623,cq0279),(ce2625,cq0280),(ce2627,cq0281),(ce2629,cq0129),(ce2631,cq0008),(ce2633,cq0191),(ce2634,cq0199),(ce2636,cq0282),(ce2638,cq0170),(ce2640,cq0031),(ce2642,cq0004),(ce2644,cq0283),(ce2645,cq0284),(ce2647,cq0285),(ce2649,cq0286),(ce2651,cq0155),(ce2653,cq0000),(ce2655,cq0191),(ce2657,cq0287),(ce2659,cq0288),(ce2661,cq0055),(ce2663,cq0006),(ce2666,cq0278),(ce2668,cq0289),(ce2670,cq0123),(ce2672,cq0013),(ce2675,cq0108),(ce2677,cq0077),(ce2679,cq0015),(ce2682,cq0015),(ce2684,cq0039),(ce2013,cq0028),(ce2014,cq0023),(ce2015,cq0035),(ce2016,cq0053),(ce2017,cq0106),(ce2018,cq0003),(ce2019,cq0121),(ce2020,cq0318),(ce2021,cq0116),(ce2022,cq0059),(ce2023,cq0016),(ce2024,cq0005),(ce2025,cq0289),(ce2026,cq0191),(ce2027,cq0568),(ce2028,cq0569),(ce2029,cq0119),(ce2030,cq0010),(ce2031,cq0279),(ce2032,cq0519),(ce2033,cq0570),(ce2034,cq0290),(ce2035,cq0076),(ce2036,cq0005)]

private def clearedChunk0548 : Poly :=
  [(ce2037,cq0287),(ce2038,cq0571),(ce2039,cq0572),(ce2040,cq0161),(ce2041,cq0174),(ce2042,cq0003),(ce2043,cq0279),(ce2044,cq0283),(ce2045,cq0291),(ce2046,cq0029),(ce2047,cq0007),(ce2048,cq0289),(ce2049,cq0278),(ce2050,cq0127),(ce2051,cq0017),(ce2052,cq0121),(ce2053,cq0032),(ce2054,cq0028),(ce2055,cq0028),(ce2056,cq0012)]

private def clearedChunk0549 : Poly :=
  [(ce2685,cq0028),(ce2686,cq0023),(ce2687,cq0035),(ce2688,cq0053),(ce2689,cq0106),(ce2690,cq0003),(ce2691,cq0058),(ce2692,cq0113),(ce2693,cq0124),(ce2694,cq0029),(ce2695,cq0097),(ce2696,cq0005),(ce2697,cq0077),(ce2698,cq0185),(ce2699,cq0148),(ce2700,cq0117),(ce2701,cq0048),(ce2702,cq0010),(ce2703,cq0058),(ce2704,cq0113),(ce2705,cq0124),(ce2706,cq0029),(ce2707,cq0097),(ce2708,cq0005),(ce2709,cq0028),(ce2710,cq0023),(ce2711,cq0035),(ce2712,cq0053),(ce2713,cq0106),(ce2714,cq0003),(ce2248,cq0015),(ce2249,cq0035),(ce2250,cq0023),(ce2251,cq0097),(ce2252,cq0146),(ce2253,cq0000),(ce2255,cq0021),(ce2256,cq0124),(ce2257,cq0113),(ce2258,cq0055),(ce2259,cq0053),(ce2260,cq0004),(ce2262,cq0032),(ce2263,cq0148),(ce2264,cq0185),(ce2265,cq0104),(ce2266,cq0128),(ce2267,cq0008),(ce2269,cq0021),(ce2270,cq0124),(ce2271,cq0113),(ce2272,cq0055),(ce2273,cq0053),(ce2274,cq0004),(ce2276,cq0015),(ce2277,cq0035),(ce2278,cq0023),(ce2279,cq0097),(ce2280,cq0146),(ce2281,cq0000),(ce2715,cq0055),(ce2716,cq0070),(ce2717,cq0171),(ce2718,cq0172)]

private def clearedChunk0550 : Poly :=
  [(ce2719,cq0178),(ce2720,cq0512),(ce2721,cq0315),(ce2722,cq0513),(ce2723,cq0279),(ce2724,cq0514),(ce2725,cq0030),(ce2726,cq0079),(ce2727,cq0515),(ce2728,cq0516),(ce2729,cq0517),(ce2730,cq0438),(ce2731,cq0518),(ce2732,cq0153),(ce2733,cq0381),(ce2734,cq0519),(ce2735,cq0520),(ce2736,cq0521),(ce2737,cq0074),(ce2738,cq0079),(ce2739,cq0251),(ce2740,cq0522),(ce2741,cq0523),(ce2742,cq0354),(ce2743,cq0524),(ce2744,cq0512),(ce2745,cq0058),(ce2746,cq0108),(ce2747,cq0077),(ce2748,cq0036),(ce2749,cq0007),(ce2284,cq0029),(ce2286,cq0171),(ce2288,cq0070),(ce2290,cq0188),(ce2292,cq0151),(ce2294,cq0175),(ce2297,cq0189),(ce2299,cq0190),(ce2301,cq0191),(ce2303,cq0192),(ce2305,cq0075),(ce2307,cq0105),(ce2309,cq0193),(ce2311,cq0194),(ce2313,cq0195),(ce2315,cq0196),(ce2317,cq0197),(ce2319,cq0107),(ce2321,cq0198),(ce2323,cq0199),(ce2325,cq0200),(ce2327,cq0201),(ce2329,cq0110),(ce2331,cq0105),(ce2333,cq0202),(ce2335,cq0203),(ce2337,cq0204),(ce2339,cq0205),(ce2341,cq0206),(ce2343,cq0175),(ce2345,cq0021),(ce2346,cq0121),(ce2347,cq0032)]

private def clearedChunk0551 : Poly :=
  [(ce2348,cq0041),(ce2349,cq0006),(ce2750,cq0124),(ce2751,cq0208),(ce2752,cq0207),(ce2753,cq0070),(ce2754,cq0182),(ce2755,cq0146),(ce2756,cq0279),(ce2757,cq0525),(ce2758,cq0474),(ce2759,cq0513),(ce2760,cq0173),(ce2761,cq0053),(ce2762,cq0338),(ce2763,cq0526),(ce2764,cq0527),(ce2765,cq0528),(ce2766,cq0529),(ce2767,cq0128),(ce2768,cq0530),(ce2769,cq0531),(ce2770,cq0532),(ce2771,cq0533),(ce2772,cq0534),(ce2773,cq0053),(ce2774,cq0535),(ce2775,cq0536),(ce2776,cq0230),(ce2777,cq0537),(ce2778,cq0538),(ce2779,cq0146),(ce2780,cq0292),(ce2781,cq0332),(ce2782,cq0366),(ce2783,cq0122),(ce2784,cq0028),(ce2785,cq0077),(ce2786,cq0083),(ce2787,cq0044),(ce2788,cq0017),(ce2352,cq0113),(ce2354,cq0207),(ce2356,cq0208),(ce2358,cq0171),(ce2360,cq0137),(ce2362,cq0106),(ce2365,cq0191),(ce2367,cq0209),(ce2369,cq0210),(ce2371,cq0190),(ce2373,cq0183),(ce2375,cq0097),(ce2377,cq0211),(ce2378,cq0212),(ce2380,cq0213),(ce2382,cq0214),(ce2384,cq0215),(ce2386,cq0048),(ce2388,cq0216),(ce2389,cq0217),(ce2391,cq0218),(ce2393,cq0219),(ce2395,cq0220)]

private def clearedChunk0552 : Poly :=
  [(ce2397,cq0097),(ce2399,cq0221),(ce2400,cq0222),(ce2402,cq0223),(ce2404,cq0224),(ce2406,cq0225),(ce2408,cq0106),(ce2411,cq0226),(ce2413,cq0227),(ce2415,cq0228),(ce2417,cq0126),(ce2419,cq0015),(ce2421,cq0032),(ce2422,cq0060),(ce2423,cq0051),(ce2424,cq0013),(ce2789,cq0124),(ce2790,cq0208),(ce2791,cq0207),(ce2792,cq0070),(ce2793,cq0182),(ce2794,cq0146),(ce2795,cq0401),(ce2796,cq0223),(ce2797,cq0539),(ce2798,cq0540),(ce2799,cq0160),(ce2800,cq0053),(ce2801,cq0541),(ce2802,cq0542),(ce2803,cq0543),(ce2804,cq0544),(ce2805,cq0545),(ce2806,cq0128),(ce2807,cq0385),(ce2808,cq0546),(ce2809,cq0547),(ce2810,cq0367),(ce2811,cq0548),(ce2812,cq0053),(ce2813,cq0260),(ce2814,cq0549),(ce2815,cq0550),(ce2816,cq0257),(ce2817,cq0066),(ce2818,cq0146),(ce2819,cq0331),(ce2820,cq0420),(ce2821,cq0377),(ce2822,cq0202),(ce2823,cq0016),(ce2824,cq0551),(ce2825,cq0552),(ce2826,cq0553),(ce2827,cq0042),(ce2828,cq0058),(ce2829,cq0021),(ce2830,cq0028),(ce2427,cq0113),(ce2429,cq0207),(ce2431,cq0208),(ce2433,cq0171),(ce2435,cq0137),(ce2437,cq0106)]

private def clearedChunk0553 : Poly :=
  [(ce2440,cq0229),(ce2442,cq0230),(ce2444,cq0231),(ce2446,cq0232),(ce2448,cq0073),(ce2450,cq0097),(ce2452,cq0233),(ce2453,cq0234),(ce2455,cq0235),(ce2457,cq0236),(ce2459,cq0237),(ce2461,cq0048),(ce2463,cq0238),(ce2464,cq0239),(ce2466,cq0240),(ce2468,cq0241),(ce2470,cq0242),(ce2472,cq0097),(ce2474,cq0243),(ce2475,cq0244),(ce2477,cq0245),(ce2479,cq0246),(ce2481,cq0247),(ce2483,cq0106),(ce2485,cq0248),(ce2487,cq0249),(ce2489,cq0250),(ce2491,cq0251),(ce2493,cq0018),(ce2496,cq0252),(ce2498,cq0253),(ce2500,cq0254),(ce2502,cq0019),(ce2504,cq0021),(ce2505,cq0058),(ce2506,cq0015),(ce2831,cq0055),(ce2832,cq0070),(ce2833,cq0171),(ce2834,cq0172),(ce2835,cq0178),(ce2836,cq0512),(ce2837,cq0486),(ce2838,cq0554),(ce2839,cq0246),(ce2840,cq0555),(ce2841,cq0133),(ce2842,cq0079),(ce2843,cq0337),(ce2844,cq0243),(ce2845,cq0556),(ce2846,cq0557),(ce2847,cq0558),(ce2848,cq0153),(ce2849,cq0497),(ce2850,cq0559),(ce2851,cq0560),(ce2852,cq0554),(ce2853,cq0561),(ce2854,cq0079),(ce2855,cq0501),(ce2856,cq0562),(ce2857,cq0563),(ce2858,cq0564)]

private def clearedChunk0554 : Poly :=
  [(ce2859,cq0565),(ce2860,cq0512),(ce2861,cq0339),(ce2862,cq0566),(ce2863,cq0567),(ce2864,cq0393),(ce2865,cq0028),(ce2866,cq0279),(ce2867,cq0540),(ce2868,cq0548),(ce2869,cq0042),(ce2870,cq0084),(ce2871,cq0113),(ce2872,cq0041),(ce2873,cq0028),(ce2874,cq0012),(ce2509,cq0029),(ce2511,cq0171),(ce2513,cq0070),(ce2515,cq0188),(ce2517,cq0151),(ce2519,cq0175),(ce2522,cq0255),(ce2524,cq0256),(ce2526,cq0257),(ce2528,cq0258),(ce2530,cq0149),(ce2532,cq0105),(ce2534,cq0259),(ce2535,cq0260),(ce2537,cq0261),(ce2539,cq0262),(ce2541,cq0263),(ce2543,cq0107),(ce2545,cq0264),(ce2546,cq0265),(ce2548,cq0266),(ce2550,cq0256),(ce2552,cq0267),(ce2554,cq0105),(ce2556,cq0268),(ce2557,cq0269),(ce2559,cq0270),(ce2561,cq0271),(ce2563,cq0272),(ce2565,cq0175),(ce2567,cq0273),(ce2569,cq0274),(ce2571,cq0275),(ce2573,cq0276),(ce2575,cq0015),(ce2578,cq0191),(ce2580,cq0232),(ce2582,cq0242),(ce2584,cq0019),(ce2587,cq0089),(ce2589,cq0124),(ce2591,cq0036),(ce2593,cq0015),(ce2594,cq0039),(ce2875,cq0028),(ce2876,cq0023),(ce2877,cq0035),(ce2878,cq0053)]

private def clearedChunk0555 : Poly :=
  [(ce2879,cq0106),(ce2880,cq0003),(ce2881,cq0121),(ce2882,cq0318),(ce2883,cq0116),(ce2884,cq0059),(ce2885,cq0016),(ce2886,cq0005),(ce2887,cq0289),(ce2888,cq0191),(ce2889,cq0568),(ce2890,cq0569),(ce2891,cq0119),(ce2892,cq0010),(ce2893,cq0279),(ce2894,cq0519),(ce2895,cq0570),(ce2896,cq0290),(ce2897,cq0076),(ce2898,cq0005),(ce2899,cq0287),(ce2900,cq0571),(ce2901,cq0572),(ce2902,cq0161),(ce2903,cq0174),(ce2904,cq0003),(ce2905,cq0279),(ce2906,cq0283),(ce2907,cq0291),(ce2908,cq0029),(ce2909,cq0007),(ce2910,cq0289),(ce2911,cq0278),(ce2912,cq0127),(ce2913,cq0017),(ce2914,cq0121),(ce2915,cq0032),(ce2916,cq0028),(ce2917,cq0028),(ce2918,cq0012),(ce2597,cq0015),(ce2599,cq0035),(ce2601,cq0023),(ce2603,cq0097),(ce2605,cq0146),(ce2607,cq0000),(ce2610,cq0108),(ce2612,cq0277),(ce2614,cq0186),(ce2616,cq0069),(ce2618,cq0018),(ce2620,cq0004),(ce2622,cq0278),(ce2623,cq0279),(ce2625,cq0280),(ce2627,cq0281),(ce2629,cq0129),(ce2631,cq0008),(ce2633,cq0191),(ce2634,cq0199),(ce2636,cq0282),(ce2638,cq0170),(ce2640,cq0031),(ce2642,cq0004)]

private def clearedChunk0556 : Poly :=
  [(ce2644,cq0283),(ce2645,cq0284),(ce2647,cq0285),(ce2649,cq0286),(ce2651,cq0155),(ce2653,cq0000),(ce2655,cq0191),(ce2657,cq0287),(ce2659,cq0288),(ce2661,cq0055),(ce2663,cq0006),(ce2666,cq0278),(ce2668,cq0289),(ce2670,cq0123),(ce2672,cq0013),(ce2675,cq0108),(ce2677,cq0077),(ce2679,cq0015),(ce2682,cq0015),(ce2684,cq0039)]

private def clearedChunk0557 : Poly :=
  [(ce1823,cq0015),(ce1824,cq0035),(ce1825,cq0023),(ce1826,cq0097),(ce1827,cq0146),(ce1828,cq0000),(ce1829,cq0021),(ce1830,cq0124),(ce1831,cq0113),(ce1832,cq0055),(ce1833,cq0053),(ce1834,cq0004),(ce1835,cq0032),(ce1836,cq0148),(ce1837,cq0185),(ce1838,cq0104),(ce1839,cq0128),(ce1840,cq0008),(ce1841,cq0021),(ce1842,cq0124),(ce1843,cq0113),(ce1844,cq0055),(ce1845,cq0053),(ce1846,cq0004),(ce1847,cq0015),(ce1848,cq0035),(ce1849,cq0023),(ce1850,cq0097),(ce1851,cq0146),(ce1852,cq0000),(ce2963,cq0028),(ce2964,cq0023),(ce2965,cq0035),(ce2966,cq0053),(ce2967,cq0106),(ce2968,cq0003),(ce2969,cq0058),(ce2970,cq0113),(ce2971,cq0124),(ce2972,cq0029),(ce2973,cq0097),(ce2974,cq0005),(ce2975,cq0077),(ce2976,cq0185),(ce2977,cq0148),(ce2978,cq0117),(ce2979,cq0048),(ce2980,cq0010),(ce2981,cq0058),(ce2982,cq0113),(ce2983,cq0124),(ce2984,cq0029),(ce2985,cq0097),(ce2986,cq0005),(ce2987,cq0028),(ce2988,cq0023),(ce2989,cq0035),(ce2990,cq0053),(ce2991,cq0106),(ce2992,cq0003),(ce1853,cq0029),(ce1854,cq0171),(ce1855,cq0070),(ce1856,cq0188)]

private def clearedChunk0558 : Poly :=
  [(ce1857,cq0151),(ce1858,cq0175),(ce1859,cq0189),(ce1860,cq0190),(ce1861,cq0191),(ce1862,cq0192),(ce1863,cq0075),(ce1864,cq0105),(ce1865,cq0193),(ce1866,cq0194),(ce1867,cq0195),(ce1868,cq0196),(ce1869,cq0197),(ce1870,cq0107),(ce1871,cq0198),(ce1872,cq0199),(ce1873,cq0200),(ce1874,cq0201),(ce1875,cq0110),(ce1876,cq0105),(ce1877,cq0202),(ce1878,cq0203),(ce1879,cq0204),(ce1880,cq0205),(ce1881,cq0206),(ce1882,cq0175),(ce1883,cq0021),(ce1884,cq0121),(ce1885,cq0032),(ce1886,cq0041),(ce1887,cq0006),(ce2993,cq0055),(ce2994,cq0070),(ce2995,cq0171),(ce2996,cq0172),(ce2997,cq0178),(ce2998,cq0512),(ce2999,cq0315),(ce3000,cq0513),(ce3001,cq0279),(ce3002,cq0514),(ce3003,cq0030),(ce3004,cq0079),(ce3005,cq0515),(ce3006,cq0516),(ce3007,cq0517),(ce3008,cq0438),(ce3009,cq0518),(ce3010,cq0153),(ce3011,cq0381),(ce3012,cq0519),(ce3013,cq0520),(ce3014,cq0521),(ce3015,cq0074),(ce3016,cq0079),(ce3017,cq0251),(ce3018,cq0522),(ce3019,cq0523),(ce3020,cq0354),(ce3021,cq0524),(ce3022,cq0512),(ce3023,cq0058),(ce3024,cq0108),(ce3025,cq0077)]

private def clearedChunk0559 : Poly :=
  [(ce3026,cq0036),(ce3027,cq0007),(ce1888,cq0113),(ce1889,cq0207),(ce1890,cq0208),(ce1891,cq0171),(ce1892,cq0137),(ce1893,cq0106),(ce1894,cq0191),(ce1895,cq0209),(ce1896,cq0210),(ce1897,cq0190),(ce1898,cq0183),(ce1899,cq0097),(ce1900,cq0211),(ce1901,cq0212),(ce1902,cq0213),(ce1903,cq0214),(ce1904,cq0215),(ce1905,cq0048),(ce1906,cq0216),(ce1907,cq0217),(ce1908,cq0218),(ce1909,cq0219),(ce1910,cq0220),(ce1911,cq0097),(ce1912,cq0221),(ce1913,cq0222),(ce1914,cq0223),(ce1915,cq0224),(ce1916,cq0225),(ce1917,cq0106),(ce1918,cq0226),(ce1919,cq0227),(ce1920,cq0228),(ce1921,cq0126),(ce1922,cq0015),(ce1923,cq0032),(ce1924,cq0060),(ce1925,cq0051),(ce1926,cq0013),(ce3028,cq0124),(ce3029,cq0208),(ce3030,cq0207),(ce3031,cq0070),(ce3032,cq0182),(ce3033,cq0146),(ce3034,cq0279),(ce3035,cq0525),(ce3036,cq0474),(ce3037,cq0513),(ce3038,cq0173),(ce3039,cq0053),(ce3040,cq0338),(ce3041,cq0526),(ce3042,cq0527),(ce3043,cq0528),(ce3044,cq0529),(ce3045,cq0128),(ce3046,cq0530),(ce3047,cq0531),(ce3048,cq0532),(ce3049,cq0533),(ce3050,cq0534)]

private def clearedChunk0560 : Poly :=
  [(ce3051,cq0053),(ce3052,cq0535),(ce3053,cq0536),(ce3054,cq0230),(ce3055,cq0537),(ce3056,cq0538),(ce3057,cq0146),(ce3058,cq0292),(ce3059,cq0332),(ce3060,cq0366),(ce3061,cq0122),(ce3062,cq0028),(ce3063,cq0077),(ce3064,cq0083),(ce3065,cq0044),(ce3066,cq0017),(ce1927,cq0113),(ce1928,cq0207),(ce1929,cq0208),(ce1930,cq0171),(ce1931,cq0137),(ce1932,cq0106),(ce1933,cq0229),(ce1934,cq0230),(ce1935,cq0231),(ce1936,cq0232),(ce1937,cq0073),(ce1938,cq0097),(ce1939,cq0233),(ce1940,cq0234),(ce1941,cq0235),(ce1942,cq0236),(ce1943,cq0237),(ce1944,cq0048),(ce1945,cq0238),(ce1946,cq0239),(ce1947,cq0240),(ce1948,cq0241),(ce1949,cq0242),(ce1950,cq0097),(ce1951,cq0243),(ce1952,cq0244),(ce1953,cq0245),(ce1954,cq0246),(ce1955,cq0247),(ce1956,cq0106),(ce1957,cq0248),(ce1958,cq0249),(ce1959,cq0250),(ce1960,cq0251),(ce1961,cq0018),(ce1962,cq0252),(ce1963,cq0253),(ce1964,cq0254),(ce1965,cq0019),(ce1966,cq0021),(ce1967,cq0058),(ce1968,cq0015),(ce3067,cq0124),(ce3068,cq0208),(ce3069,cq0207),(ce3070,cq0070),(ce3071,cq0182),(ce3072,cq0146)]

private def clearedChunk0561 : Poly :=
  [(ce3073,cq0401),(ce3074,cq0223),(ce3075,cq0539),(ce3076,cq0540),(ce3077,cq0160),(ce3078,cq0053),(ce3079,cq0541),(ce3080,cq0542),(ce3081,cq0543),(ce3082,cq0544),(ce3083,cq0545),(ce3084,cq0128),(ce3085,cq0385),(ce3086,cq0546),(ce3087,cq0547),(ce3088,cq0367),(ce3089,cq0548),(ce3090,cq0053),(ce3091,cq0260),(ce3092,cq0549),(ce3093,cq0550),(ce3094,cq0257),(ce3095,cq0066),(ce3096,cq0146),(ce3097,cq0331),(ce3098,cq0420),(ce3099,cq0377),(ce3100,cq0202),(ce3101,cq0016),(ce3102,cq0551),(ce3103,cq0552),(ce3104,cq0553),(ce3105,cq0042),(ce3106,cq0058),(ce3107,cq0021),(ce3108,cq0028),(ce1969,cq0029),(ce1970,cq0171),(ce1971,cq0070),(ce1972,cq0188),(ce1973,cq0151),(ce1974,cq0175),(ce1975,cq0255),(ce1976,cq0256),(ce1977,cq0257),(ce1978,cq0258),(ce1979,cq0149),(ce1980,cq0105),(ce1981,cq0259),(ce1982,cq0260),(ce1983,cq0261),(ce1984,cq0262),(ce1985,cq0263),(ce1986,cq0107),(ce1987,cq0264),(ce1988,cq0265),(ce1989,cq0266),(ce1990,cq0256),(ce1991,cq0267),(ce1992,cq0105),(ce1993,cq0268),(ce1994,cq0269),(ce1995,cq0270),(ce1996,cq0271)]

private def clearedChunk0562 : Poly :=
  [(ce1997,cq0272),(ce1998,cq0175),(ce1999,cq0273),(ce2000,cq0274),(ce2001,cq0275),(ce2002,cq0276),(ce2003,cq0015),(ce2004,cq0191),(ce2005,cq0232),(ce2006,cq0242),(ce2007,cq0019),(ce2008,cq0089),(ce2009,cq0124),(ce2010,cq0036),(ce2011,cq0015),(ce2012,cq0039),(ce3109,cq0055),(ce3110,cq0070),(ce3111,cq0171),(ce3112,cq0172),(ce3113,cq0178),(ce3114,cq0512),(ce3115,cq0486),(ce3116,cq0554),(ce3117,cq0246),(ce3118,cq0555),(ce3119,cq0133),(ce3120,cq0079),(ce3121,cq0337),(ce3122,cq0243),(ce3123,cq0556),(ce3124,cq0557),(ce3125,cq0558),(ce3126,cq0153),(ce3127,cq0497),(ce3128,cq0559),(ce3129,cq0560),(ce3130,cq0554),(ce3131,cq0561),(ce3132,cq0079),(ce3133,cq0501),(ce3134,cq0562),(ce3135,cq0563),(ce3136,cq0564),(ce3137,cq0565),(ce3138,cq0512),(ce3139,cq0339),(ce3140,cq0566),(ce3141,cq0567),(ce3142,cq0393),(ce3143,cq0028),(ce3144,cq0279),(ce3145,cq0540),(ce3146,cq0548),(ce3147,cq0042),(ce3148,cq0084),(ce3149,cq0113),(ce3150,cq0041),(ce3151,cq0028),(ce3152,cq0012),(ce2013,cq0015),(ce2014,cq0035),(ce2015,cq0023),(ce2016,cq0097)]

private def clearedChunk0563 : Poly :=
  [(ce2017,cq0146),(ce2018,cq0000),(ce2019,cq0108),(ce2020,cq0277),(ce2021,cq0186),(ce2022,cq0069),(ce2023,cq0018),(ce2024,cq0004),(ce2025,cq0278),(ce2026,cq0279),(ce2027,cq0280),(ce2028,cq0281),(ce2029,cq0129),(ce2030,cq0008),(ce2031,cq0191),(ce2032,cq0199),(ce2033,cq0282),(ce2034,cq0170),(ce2035,cq0031),(ce2036,cq0004),(ce2037,cq0283),(ce2038,cq0284),(ce2039,cq0285),(ce2040,cq0286),(ce2041,cq0155),(ce2042,cq0000),(ce2043,cq0191),(ce2044,cq0287),(ce2045,cq0288),(ce2046,cq0055),(ce2047,cq0006),(ce2048,cq0278),(ce2049,cq0289),(ce2050,cq0123),(ce2051,cq0013),(ce2052,cq0108),(ce2053,cq0077),(ce2054,cq0015),(ce2055,cq0015),(ce2056,cq0039),(ce3153,cq0028),(ce3154,cq0023),(ce3155,cq0035),(ce3156,cq0053),(ce3157,cq0106),(ce3158,cq0003),(ce3159,cq0121),(ce3160,cq0318),(ce3161,cq0116),(ce3162,cq0059),(ce3163,cq0016),(ce3164,cq0005),(ce3165,cq0289),(ce3166,cq0191),(ce3167,cq0568),(ce3168,cq0569),(ce3169,cq0119),(ce3170,cq0010),(ce3171,cq0279),(ce3172,cq0519),(ce3173,cq0570),(ce3174,cq0290),(ce3175,cq0076),(ce3176,cq0005)]

private def clearedChunk0564 : Poly :=
  [(ce3177,cq0287),(ce3178,cq0571),(ce3179,cq0572),(ce3180,cq0161),(ce3181,cq0174),(ce3182,cq0003),(ce3183,cq0279),(ce3184,cq0283),(ce3185,cq0291),(ce3186,cq0029),(ce3187,cq0007),(ce3188,cq0289),(ce3189,cq0278),(ce3190,cq0127),(ce3191,cq0017),(ce3192,cq0121),(ce3193,cq0032),(ce3194,cq0028),(ce3195,cq0028),(ce3196,cq0012)]

private def clearedChunk0565 : Poly :=
  [(ce2963,cq0015),(ce2964,cq0035),(ce2965,cq0023),(ce2966,cq0097),(ce2967,cq0146),(ce2968,cq0000),(ce2969,cq0021),(ce2970,cq0124),(ce2971,cq0113),(ce2972,cq0055),(ce2973,cq0053),(ce2974,cq0004),(ce2975,cq0032),(ce2976,cq0148),(ce2977,cq0185),(ce2978,cq0104),(ce2979,cq0128),(ce2980,cq0008),(ce2981,cq0021),(ce2982,cq0124),(ce2983,cq0113),(ce2984,cq0055),(ce2985,cq0053),(ce2986,cq0004),(ce2987,cq0015),(ce2988,cq0035),(ce2989,cq0023),(ce2990,cq0097),(ce2991,cq0146),(ce2992,cq0000),(ce2993,cq0029),(ce2994,cq0171),(ce2995,cq0070),(ce2996,cq0188),(ce2997,cq0151),(ce2998,cq0175),(ce2999,cq0189),(ce3000,cq0190),(ce3001,cq0191),(ce3002,cq0192),(ce3003,cq0075),(ce3004,cq0105),(ce3005,cq0193),(ce3006,cq0194),(ce3007,cq0195),(ce3008,cq0196),(ce3009,cq0197),(ce3010,cq0107),(ce3011,cq0198),(ce3012,cq0199),(ce3013,cq0200),(ce3014,cq0201),(ce3015,cq0110),(ce3016,cq0105),(ce3017,cq0202),(ce3018,cq0203),(ce3019,cq0204),(ce3020,cq0205),(ce3021,cq0206),(ce3022,cq0175),(ce3023,cq0021),(ce3024,cq0121),(ce3025,cq0032),(ce3026,cq0041)]

private def clearedChunk0566 : Poly :=
  [(ce3027,cq0006),(ce3028,cq0113),(ce3029,cq0207),(ce3030,cq0208),(ce3031,cq0171),(ce3032,cq0137),(ce3033,cq0106),(ce3034,cq0191),(ce3035,cq0209),(ce3036,cq0210),(ce3037,cq0190),(ce3038,cq0183),(ce3039,cq0097),(ce3040,cq0211),(ce3041,cq0212),(ce3042,cq0213),(ce3043,cq0214),(ce3044,cq0215),(ce3045,cq0048),(ce3046,cq0216),(ce3047,cq0217),(ce3048,cq0218),(ce3049,cq0219),(ce3050,cq0220),(ce3051,cq0097),(ce3052,cq0221),(ce3053,cq0222),(ce3054,cq0223),(ce3055,cq0224),(ce3056,cq0225),(ce3057,cq0106),(ce3058,cq0226),(ce3059,cq0227),(ce3060,cq0228),(ce3061,cq0126),(ce3062,cq0015),(ce3063,cq0032),(ce3064,cq0060),(ce3065,cq0051),(ce3066,cq0013),(ce3067,cq0113),(ce3068,cq0207),(ce3069,cq0208),(ce3070,cq0171),(ce3071,cq0137),(ce3072,cq0106),(ce3073,cq0229),(ce3074,cq0230),(ce3075,cq0231),(ce3076,cq0232),(ce3077,cq0073),(ce3078,cq0097),(ce3079,cq0233),(ce3080,cq0234),(ce3081,cq0235),(ce3082,cq0236),(ce3083,cq0237),(ce3084,cq0048),(ce3085,cq0238),(ce3086,cq0239),(ce3087,cq0240),(ce3088,cq0241),(ce3089,cq0242),(ce3090,cq0097)]

private def clearedChunk0567 : Poly :=
  [(ce3091,cq0243),(ce3092,cq0244),(ce3093,cq0245),(ce3094,cq0246),(ce3095,cq0247),(ce3096,cq0106),(ce3097,cq0248),(ce3098,cq0249),(ce3099,cq0250),(ce3100,cq0251),(ce3101,cq0018),(ce3102,cq0252),(ce3103,cq0253),(ce3104,cq0254),(ce3105,cq0019),(ce3106,cq0021),(ce3107,cq0058),(ce3108,cq0015),(ce3109,cq0029),(ce3110,cq0171),(ce3111,cq0070),(ce3112,cq0188),(ce3113,cq0151),(ce3114,cq0175),(ce3115,cq0255),(ce3116,cq0256),(ce3117,cq0257),(ce3118,cq0258),(ce3119,cq0149),(ce3120,cq0105),(ce3121,cq0259),(ce3122,cq0260),(ce3123,cq0261),(ce3124,cq0262),(ce3125,cq0263),(ce3126,cq0107),(ce3127,cq0264),(ce3128,cq0265),(ce3129,cq0266),(ce3130,cq0256),(ce3131,cq0267),(ce3132,cq0105),(ce3133,cq0268),(ce3134,cq0269),(ce3135,cq0270),(ce3136,cq0271),(ce3137,cq0272),(ce3138,cq0175),(ce3139,cq0273),(ce3140,cq0274),(ce3141,cq0275),(ce3142,cq0276),(ce3143,cq0015),(ce3144,cq0191),(ce3145,cq0232),(ce3146,cq0242),(ce3147,cq0019),(ce3148,cq0089),(ce3149,cq0124),(ce3150,cq0036),(ce3151,cq0015),(ce3152,cq0039),(ce3153,cq0015),(ce3154,cq0035)]

private def clearedChunk0568 : Poly :=
  [(ce3155,cq0023),(ce3156,cq0097),(ce3157,cq0146),(ce3158,cq0000),(ce3159,cq0108),(ce3160,cq0277),(ce3161,cq0186),(ce3162,cq0069),(ce3163,cq0018),(ce3164,cq0004),(ce3165,cq0278),(ce3166,cq0279),(ce3167,cq0280),(ce3168,cq0281),(ce3169,cq0129),(ce3170,cq0008),(ce3171,cq0191),(ce3172,cq0199),(ce3173,cq0282),(ce3174,cq0170),(ce3175,cq0031),(ce3176,cq0004),(ce3177,cq0283),(ce3178,cq0284),(ce3179,cq0285),(ce3180,cq0286),(ce3181,cq0155),(ce3182,cq0000),(ce3183,cq0191),(ce3184,cq0287),(ce3185,cq0288),(ce3186,cq0055),(ce3187,cq0006),(ce3188,cq0278),(ce3189,cq0289),(ce3190,cq0123),(ce3191,cq0013),(ce3192,cq0108),(ce3193,cq0077),(ce3194,cq0015),(ce3195,cq0015),(ce3196,cq0039)]

private def clearedChunk0569 : Poly :=
  [(ce3197,cq0000),(ce3198,cq0004),(ce3199,cq0008),(ce3200,cq0004),(ce3201,cq0000),(ce3202,cq0001),(ce3203,cq0007),(ce3204,cq0024),(ce3205,cq0007),(ce3206,cq0001),(ce3207,cq0000),(ce3208,cq0004),(ce3209,cq0008),(ce3210,cq0004),(ce3211,cq0000)]

private def clearedChunk0570 : Poly :=
  [(ce3212,cq0002),(ce3213,cq0006),(ce3214,cq0014),(ce3215,cq0006),(ce3216,cq0002),(ce3197,cq0001),(ce3198,cq0007),(ce3199,cq0024),(ce3200,cq0007),(ce3201,cq0001),(ce3217,cq0002),(ce3218,cq0006),(ce3219,cq0014),(ce3220,cq0006),(ce3221,cq0002),(ce3202,cq0004),(ce3203,cq0039),(ce3204,cq0013),(ce3205,cq0039),(ce3206,cq0004),(ce3207,cq0001),(ce3208,cq0007),(ce3209,cq0024),(ce3210,cq0007),(ce3211,cq0001)]

private def clearedChunk0571 : Poly :=
  [(ce3217,cq0002),(ce3218,cq0006),(ce3219,cq0014),(ce3220,cq0006),(ce3221,cq0002),(ce3202,cq0001),(ce3203,cq0007),(ce3204,cq0024),(ce3205,cq0007),(ce3206,cq0001),(ce3222,cq0002),(ce3223,cq0006),(ce3224,cq0014),(ce3225,cq0006),(ce3226,cq0002),(ce3207,cq0004),(ce3208,cq0039),(ce3209,cq0013),(ce3210,cq0039),(ce3211,cq0004),(ce3227,cq0001),(ce3228,cq0007),(ce3229,cq0024),(ce3230,cq0007),(ce3231,cq0001)]

private def clearedChunk0572 : Poly :=
  [(ce3232,cq0002),(ce3233,cq0006),(ce3234,cq0014),(ce3235,cq0006),(ce3236,cq0002),(ce3212,cq0004),(ce3213,cq0039),(ce3214,cq0013),(ce3215,cq0039),(ce3216,cq0004),(ce3197,cq0002),(ce3198,cq0006),(ce3199,cq0014),(ce3200,cq0006),(ce3201,cq0002),(ce3237,cq0002),(ce3238,cq0006),(ce3239,cq0014),(ce3240,cq0006),(ce3241,cq0002),(ce3217,cq0008),(ce3218,cq0013),(ce3219,cq0043),(ce3220,cq0013),(ce3221,cq0008),(ce3202,cq0005),(ce3203,cq0012),(ce3204,cq0017),(ce3205,cq0012),(ce3206,cq0005),(ce3222,cq0001),(ce3223,cq0007),(ce3224,cq0024),(ce3225,cq0007),(ce3226,cq0001),(ce3207,cq0002),(ce3208,cq0006),(ce3209,cq0014),(ce3210,cq0006),(ce3211,cq0002)]

private def clearedChunk0573 : Poly :=
  [(ce3237,cq0001),(ce3238,cq0007),(ce3239,cq0024),(ce3240,cq0007),(ce3241,cq0001),(ce3217,cq0002),(ce3218,cq0006),(ce3219,cq0014),(ce3220,cq0006),(ce3221,cq0002),(ce3242,cq0001),(ce3243,cq0007),(ce3244,cq0024),(ce3245,cq0007),(ce3246,cq0001),(ce3222,cq0005),(ce3223,cq0012),(ce3224,cq0017),(ce3225,cq0012),(ce3226,cq0005),(ce3247,cq0002),(ce3248,cq0006),(ce3249,cq0014),(ce3250,cq0006),(ce3251,cq0002)]

private def clearedChunk0574 : Poly :=
  [(ce3237,cq0002),(ce3238,cq0006),(ce3239,cq0014),(ce3240,cq0006),(ce3241,cq0002),(ce3217,cq0001),(ce3218,cq0007),(ce3219,cq0024),(ce3220,cq0007),(ce3221,cq0001),(ce3242,cq0002),(ce3243,cq0006),(ce3244,cq0014),(ce3245,cq0006),(ce3246,cq0002),(ce3222,cq0004),(ce3223,cq0039),(ce3224,cq0013),(ce3225,cq0039),(ce3226,cq0004),(ce3247,cq0001),(ce3248,cq0007),(ce3249,cq0024),(ce3250,cq0007),(ce3251,cq0001)]

private def clearedChunk0575 : Poly :=
  [(ce3252,cq0003),(ce3253,cq0005),(ce3254,cq0010),(ce3255,cq0005),(ce3256,cq0003),(ce3257,cq0001),(ce3258,cq0007),(ce3259,cq0024),(ce3260,cq0007),(ce3261,cq0001),(ce3262,cq0003),(ce3263,cq0005),(ce3264,cq0010),(ce3265,cq0005),(ce3266,cq0003),(ce3267,cq0002),(ce3268,cq0006),(ce3269,cq0014),(ce3270,cq0006),(ce3271,cq0002),(ce3272,cq0175),(ce3273,cq0105),(ce3274,cq0107),(ce3275,cq0105),(ce3276,cq0175),(ce3277,cq0009),(ce3278,cq0014),(ce3279,cq0093),(ce3280,cq0014),(ce3281,cq0009),(ce3282,cq0003),(ce3283,cq0005),(ce3284,cq0010),(ce3285,cq0005),(ce3286,cq0003),(ce3287,cq0004),(ce3288,cq0039),(ce3289,cq0013),(ce3290,cq0039),(ce3291,cq0004),(ce3292,cq0009),(ce3293,cq0014),(ce3294,cq0093),(ce3295,cq0014),(ce3296,cq0009),(ce3297,cq0000),(ce3298,cq0004),(ce3299,cq0008),(ce3300,cq0004),(ce3301,cq0000),(ce3302,cq0003),(ce3303,cq0005),(ce3304,cq0010),(ce3305,cq0005),(ce3306,cq0003)]

private def clearedChunk0576 : Poly :=
  [(ce3257,cq0003),(ce3258,cq0005),(ce3259,cq0010),(ce3260,cq0005),(ce3261,cq0003),(ce3262,cq0000),(ce3263,cq0004),(ce3264,cq0008),(ce3265,cq0004),(ce3266,cq0000),(ce3272,cq0002),(ce3273,cq0006),(ce3274,cq0014),(ce3275,cq0006),(ce3276,cq0002),(ce3277,cq0011),(ce3278,cq0024),(ce3279,cq0099),(ce3280,cq0024),(ce3281,cq0011),(ce3287,cq0003),(ce3288,cq0005),(ce3289,cq0010),(ce3290,cq0005),(ce3291,cq0003),(ce3292,cq0011),(ce3293,cq0024),(ce3294,cq0099),(ce3295,cq0024),(ce3296,cq0011),(ce3302,cq0000),(ce3303,cq0004),(ce3304,cq0008),(ce3305,cq0004),(ce3306,cq0000)]

private def clearedChunk0577 : Poly :=
  [(ce3237,cq0001),(ce3238,cq0007),(ce3239,cq0024),(ce3240,cq0007),(ce3241,cq0001),(ce3217,cq0005),(ce3218,cq0012),(ce3219,cq0017),(ce3220,cq0012),(ce3221,cq0005),(ce3202,cq0001),(ce3203,cq0007),(ce3204,cq0024),(ce3205,cq0007),(ce3206,cq0001),(ce3242,cq0001),(ce3243,cq0007),(ce3244,cq0024),(ce3245,cq0007),(ce3246,cq0001),(ce3222,cq0010),(ce3223,cq0017),(ce3224,cq0020),(ce3225,cq0017),(ce3226,cq0010),(ce3207,cq0004),(ce3208,cq0039),(ce3209,cq0013),(ce3210,cq0039),(ce3211,cq0004),(ce3247,cq0002),(ce3248,cq0006),(ce3249,cq0014),(ce3250,cq0006),(ce3251,cq0002),(ce3227,cq0001),(ce3228,cq0007),(ce3229,cq0024),(ce3230,cq0007),(ce3231,cq0001)]

private def clearedChunk0578 : Poly :=
  [(ce3237,cq0002),(ce3238,cq0006),(ce3239,cq0014),(ce3240,cq0006),(ce3241,cq0002),(ce3217,cq0004),(ce3218,cq0039),(ce3219,cq0013),(ce3220,cq0039),(ce3221,cq0004),(ce3202,cq0002),(ce3203,cq0006),(ce3204,cq0014),(ce3205,cq0006),(ce3206,cq0002),(ce3242,cq0002),(ce3243,cq0006),(ce3244,cq0014),(ce3245,cq0006),(ce3246,cq0002),(ce3222,cq0008),(ce3223,cq0013),(ce3224,cq0043),(ce3225,cq0013),(ce3226,cq0008),(ce3207,cq0005),(ce3208,cq0012),(ce3209,cq0017),(ce3210,cq0012),(ce3211,cq0005),(ce3247,cq0001),(ce3248,cq0007),(ce3249,cq0024),(ce3250,cq0007),(ce3251,cq0001),(ce3227,cq0002),(ce3228,cq0006),(ce3229,cq0014),(ce3230,cq0006),(ce3231,cq0002)]

private def clearedChunk0579 : Poly :=
  [(ce3237,cq0005),(ce3238,cq0012),(ce3239,cq0017),(ce3240,cq0012),(ce3241,cq0005),(ce3217,cq0004),(ce3218,cq0039),(ce3219,cq0013),(ce3220,cq0039),(ce3221,cq0004),(ce3222,cq0004),(ce3223,cq0039),(ce3224,cq0013),(ce3225,cq0039),(ce3226,cq0004)]

private def clearedChunk0580 : Poly :=
  [(ce3272,cq0002),(ce3237,cq0004),(ce3273,cq0006),(ce3238,cq0039),(ce3274,cq0014),(ce3239,cq0013),(ce3275,cq0006),(ce3240,cq0039),(ce3276,cq0002),(ce3241,cq0004),(ce3277,cq0001),(ce3217,cq0005),(ce3278,cq0007),(ce3218,cq0012),(ce3279,cq0024),(ce3219,cq0017),(ce3280,cq0007),(ce3220,cq0012),(ce3281,cq0001),(ce3221,cq0005),(ce3287,cq0002),(ce3242,cq0004),(ce3288,cq0006),(ce3243,cq0039),(ce3289,cq0014),(ce3244,cq0013),(ce3290,cq0006),(ce3245,cq0039),(ce3291,cq0002),(ce3246,cq0004),(ce3292,cq0004),(ce3222,cq0006),(ce3293,cq0039),(ce3223,cq0015),(ce3294,cq0013),(ce3224,cq0018),(ce3295,cq0039),(ce3225,cq0015),(ce3296,cq0004),(ce3226,cq0006),(ce3302,cq0001),(ce3247,cq0005),(ce3303,cq0007),(ce3248,cq0012),(ce3304,cq0024),(ce3249,cq0017),(ce3305,cq0007),(ce3250,cq0012),(ce3306,cq0001),(ce3251,cq0005)]

private def clearedChunk0581 : Poly :=
  [(ce3272,cq0001),(ce3237,cq0005),(ce3273,cq0007),(ce3238,cq0012),(ce3274,cq0024),(ce3239,cq0017),(ce3275,cq0007),(ce3240,cq0012),(ce3276,cq0001),(ce3241,cq0005),(ce3277,cq0005),(ce3217,cq0004),(ce3278,cq0012),(ce3218,cq0039),(ce3279,cq0017),(ce3219,cq0013),(ce3280,cq0012),(ce3220,cq0039),(ce3281,cq0005),(ce3221,cq0004),(ce3307,cq0001),(ce3308,cq0007),(ce3309,cq0024),(ce3310,cq0007),(ce3311,cq0001),(ce3287,cq0001),(ce3242,cq0005),(ce3288,cq0007),(ce3243,cq0012),(ce3289,cq0024),(ce3244,cq0017),(ce3290,cq0007),(ce3245,cq0012),(ce3291,cq0001),(ce3246,cq0005),(ce3292,cq0010),(ce3222,cq0007),(ce3293,cq0017),(ce3223,cq0028),(ce3294,cq0020),(ce3224,cq0016),(ce3295,cq0017),(ce3225,cq0028),(ce3296,cq0010),(ce3226,cq0007),(ce3312,cq0004),(ce3313,cq0039),(ce3314,cq0013),(ce3315,cq0039),(ce3316,cq0004),(ce3302,cq0002),(ce3247,cq0004),(ce3303,cq0006),(ce3248,cq0039),(ce3304,cq0014),(ce3249,cq0013),(ce3305,cq0006),(ce3250,cq0039),(ce3306,cq0002),(ce3251,cq0004),(ce3317,cq0001),(ce3318,cq0007),(ce3319,cq0024),(ce3320,cq0007)]

private def clearedChunk0582 : Poly :=
  [(ce3321,cq0001)]

private def clearedChunk0583 : Poly :=
  [(ce3272,cq0002),(ce3237,cq0004),(ce3273,cq0006),(ce3238,cq0039),(ce3274,cq0014),(ce3239,cq0013),(ce3275,cq0006),(ce3240,cq0039),(ce3276,cq0002),(ce3241,cq0004),(ce3277,cq0004),(ce3217,cq0005),(ce3278,cq0039),(ce3218,cq0012),(ce3279,cq0013),(ce3219,cq0017),(ce3280,cq0039),(ce3220,cq0012),(ce3281,cq0004),(ce3221,cq0005),(ce3307,cq0002),(ce3308,cq0006),(ce3309,cq0014),(ce3310,cq0006),(ce3311,cq0002),(ce3287,cq0002),(ce3288,cq0006),(ce3289,cq0014),(ce3290,cq0006),(ce3291,cq0002),(ce3292,cq0008),(ce3222,cq0005),(ce3293,cq0013),(ce3223,cq0012),(ce3294,cq0043),(ce3224,cq0017),(ce3295,cq0013),(ce3225,cq0012),(ce3296,cq0008),(ce3226,cq0005),(ce3312,cq0005),(ce3313,cq0012),(ce3314,cq0017),(ce3315,cq0012),(ce3316,cq0005),(ce3302,cq0001),(ce3303,cq0007),(ce3304,cq0024),(ce3305,cq0007),(ce3306,cq0001),(ce3317,cq0002),(ce3318,cq0006),(ce3319,cq0014),(ce3320,cq0006),(ce3321,cq0002)]

private def clearedChunk0584 : Poly :=
  [(ce3262,cq0003),(ce3263,cq0005),(ce3264,cq0010),(ce3265,cq0005),(ce3266,cq0003),(ce3322,cq0000),(ce3323,cq0004),(ce3324,cq0008),(ce3325,cq0004),(ce3326,cq0000),(ce3277,cq0002),(ce3278,cq0006),(ce3279,cq0014),(ce3280,cq0006),(ce3281,cq0002),(ce3307,cq0011),(ce3308,cq0024),(ce3309,cq0099),(ce3310,cq0024),(ce3311,cq0011),(ce3292,cq0003),(ce3293,cq0005),(ce3294,cq0010),(ce3295,cq0005),(ce3296,cq0003),(ce3312,cq0011),(ce3313,cq0024),(ce3314,cq0099),(ce3315,cq0024),(ce3316,cq0011),(ce3317,cq0000),(ce3318,cq0004),(ce3319,cq0008),(ce3320,cq0004),(ce3321,cq0000)]

private def clearedChunk0585 : Poly :=
  [(ce3262,cq0001),(ce3263,cq0007),(ce3264,cq0024),(ce3265,cq0007),(ce3266,cq0001),(ce3322,cq0002),(ce3323,cq0006),(ce3324,cq0014),(ce3325,cq0006),(ce3326,cq0002),(ce3277,cq0001),(ce3278,cq0007),(ce3279,cq0024),(ce3280,cq0007),(ce3281,cq0001),(ce3307,cq0005),(ce3308,cq0012),(ce3309,cq0017),(ce3310,cq0012),(ce3311,cq0005),(ce3312,cq0002),(ce3313,cq0006),(ce3314,cq0014),(ce3315,cq0006),(ce3316,cq0002)]

private def clearedChunk0586 : Poly :=
  [(ce3257,cq0001),(ce3258,cq0007),(ce3259,cq0024),(ce3260,cq0007),(ce3261,cq0001),(ce3262,cq0005),(ce3263,cq0012),(ce3264,cq0017),(ce3265,cq0012),(ce3266,cq0005),(ce3322,cq0001),(ce3323,cq0007),(ce3324,cq0024),(ce3325,cq0007),(ce3326,cq0001),(ce3272,cq0001),(ce3273,cq0007),(ce3274,cq0024),(ce3275,cq0007),(ce3276,cq0001),(ce3277,cq0010),(ce3278,cq0017),(ce3279,cq0020),(ce3280,cq0017),(ce3281,cq0010),(ce3307,cq0004),(ce3308,cq0039),(ce3309,cq0013),(ce3310,cq0039),(ce3311,cq0004),(ce3292,cq0002),(ce3293,cq0006),(ce3294,cq0014),(ce3295,cq0006),(ce3296,cq0002),(ce3312,cq0001),(ce3313,cq0007),(ce3314,cq0024),(ce3315,cq0007),(ce3316,cq0001)]

private def clearedChunk0587 : Poly :=
  [(ce3277,cq0001),(ce3278,cq0007),(ce3279,cq0024),(ce3280,cq0007),(ce3281,cq0001),(ce3307,cq0002),(ce3308,cq0006),(ce3309,cq0014),(ce3310,cq0006),(ce3311,cq0002),(ce3292,cq0001),(ce3293,cq0007),(ce3294,cq0024),(ce3295,cq0007),(ce3296,cq0001),(ce3312,cq0005),(ce3313,cq0012),(ce3314,cq0017),(ce3315,cq0012),(ce3316,cq0005),(ce3317,cq0002),(ce3318,cq0006),(ce3319,cq0014),(ce3320,cq0006),(ce3321,cq0002)]

private def clearedChunk0588 : Poly :=
  [(ce3327,cq0000),(ce3328,cq0004),(ce3329,cq0008),(ce3330,cq0004),(ce3331,cq0000),(ce3332,cq0002),(ce3333,cq0006),(ce3334,cq0014),(ce3335,cq0006),(ce3336,cq0002),(ce3337,cq0000),(ce3262,cq0002),(ce3338,cq0004),(ce3263,cq0006),(ce3339,cq0008),(ce3264,cq0014),(ce3340,cq0004),(ce3265,cq0006),(ce3341,cq0000),(ce3266,cq0002),(ce3322,cq0001),(ce3323,cq0007),(ce3324,cq0024),(ce3325,cq0007),(ce3326,cq0001),(ce3342,cq0001),(ce3343,cq0007),(ce3344,cq0024),(ce3345,cq0007),(ce3346,cq0001),(ce3347,cq0512),(ce3348,cq0079),(ce3349,cq0153),(ce3350,cq0079),(ce3351,cq0512),(ce3352,cq0011),(ce3277,cq0002),(ce3353,cq0024),(ce3278,cq0006),(ce3354,cq0099),(ce3279,cq0014),(ce3355,cq0024),(ce3280,cq0006),(ce3356,cq0011),(ce3281,cq0002),(ce3307,cq0004),(ce3308,cq0039),(ce3309,cq0013),(ce3310,cq0039),(ce3311,cq0004),(ce3357,cq0000),(ce3358,cq0004),(ce3359,cq0008),(ce3360,cq0004),(ce3361,cq0000),(ce3362,cq0005),(ce3363,cq0012),(ce3364,cq0017),(ce3365,cq0012),(ce3366,cq0005),(ce3367,cq0011),(ce3368,cq0024),(ce3369,cq0099),(ce3370,cq0024)]

private def clearedChunk0589 : Poly :=
  [(ce3371,cq0011),(ce3312,cq0001),(ce3313,cq0007),(ce3314,cq0024),(ce3315,cq0007),(ce3316,cq0001),(ce3372,cq0003),(ce3373,cq0005),(ce3374,cq0010),(ce3375,cq0005),(ce3376,cq0003),(ce3377,cq0000),(ce3378,cq0004),(ce3379,cq0008),(ce3380,cq0004),(ce3381,cq0000)]

private def clearedChunk0590 : Poly :=
  [(ce3332,cq0000),(ce3333,cq0004),(ce3334,cq0008),(ce3335,cq0004),(ce3336,cq0000),(ce3337,cq0003),(ce3262,cq0002),(ce3338,cq0005),(ce3263,cq0006),(ce3339,cq0010),(ce3264,cq0014),(ce3340,cq0005),(ce3265,cq0006),(ce3341,cq0003),(ce3266,cq0002),(ce3322,cq0001),(ce3323,cq0007),(ce3324,cq0024),(ce3325,cq0007),(ce3326,cq0001),(ce3347,cq0001),(ce3348,cq0007),(ce3349,cq0024),(ce3350,cq0007),(ce3351,cq0001),(ce3352,cq0009),(ce3277,cq0005),(ce3353,cq0014),(ce3278,cq0012),(ce3354,cq0093),(ce3279,cq0017),(ce3355,cq0014),(ce3280,cq0012),(ce3356,cq0009),(ce3281,cq0005),(ce3307,cq0008),(ce3308,cq0013),(ce3309,cq0043),(ce3310,cq0013),(ce3311,cq0008),(ce3362,cq0000),(ce3363,cq0004),(ce3364,cq0008),(ce3365,cq0004),(ce3366,cq0000),(ce3367,cq0009),(ce3292,cq0002),(ce3368,cq0014),(ce3293,cq0006),(ce3369,cq0093),(ce3294,cq0014),(ce3370,cq0014),(ce3295,cq0006),(ce3371,cq0009),(ce3296,cq0002),(ce3312,cq0008),(ce3313,cq0013),(ce3314,cq0043),(ce3315,cq0013),(ce3316,cq0008),(ce3377,cq0003),(ce3378,cq0005),(ce3379,cq0010),(ce3380,cq0005)]

private def clearedChunk0591 : Poly :=
  [(ce3381,cq0003),(ce3317,cq0001),(ce3318,cq0007),(ce3319,cq0024),(ce3320,cq0007),(ce3321,cq0001)]

private def clearedChunk0592 : Poly :=
  [(ce3262,cq0002),(ce3263,cq0006),(ce3264,cq0014),(ce3265,cq0006),(ce3266,cq0002),(ce3322,cq0001),(ce3323,cq0007),(ce3324,cq0024),(ce3325,cq0007),(ce3326,cq0001),(ce3277,cq0005),(ce3278,cq0012),(ce3279,cq0017),(ce3280,cq0012),(ce3281,cq0005),(ce3307,cq0008),(ce3308,cq0013),(ce3309,cq0043),(ce3310,cq0013),(ce3311,cq0008),(ce3292,cq0002),(ce3293,cq0006),(ce3294,cq0014),(ce3295,cq0006),(ce3296,cq0002),(ce3312,cq0008),(ce3313,cq0013),(ce3314,cq0043),(ce3315,cq0013),(ce3316,cq0008),(ce3317,cq0001),(ce3318,cq0007),(ce3319,cq0024),(ce3320,cq0007),(ce3321,cq0001)]

private def clearedChunk0593 : Poly :=
  [(ce3272,cq0001),(ce3273,cq0007),(ce3274,cq0024),(ce3275,cq0007),(ce3276,cq0001),(ce3277,cq0005),(ce3278,cq0012),(ce3279,cq0017),(ce3280,cq0012),(ce3281,cq0005),(ce3307,cq0001),(ce3308,cq0007),(ce3309,cq0024),(ce3310,cq0007),(ce3311,cq0001),(ce3287,cq0001),(ce3288,cq0007),(ce3289,cq0024),(ce3290,cq0007),(ce3291,cq0001),(ce3292,cq0010),(ce3293,cq0017),(ce3294,cq0020),(ce3295,cq0017),(ce3296,cq0010),(ce3312,cq0004),(ce3313,cq0039),(ce3314,cq0013),(ce3315,cq0039),(ce3316,cq0004),(ce3302,cq0002),(ce3303,cq0006),(ce3304,cq0014),(ce3305,cq0006),(ce3306,cq0002),(ce3317,cq0001),(ce3318,cq0007),(ce3319,cq0024),(ce3320,cq0007),(ce3321,cq0001)]

private def clearedChunk0594 : Poly :=
  [(ce3382,cq0039),(ce3383,cq0017),(ce3384,cq0024),(ce3385,cq0002),(ce1189,cq0041),(ce3386,cq0034),(ce3387,cq0016),(ce3388,cq0006),(ce1190,cq0037),(ce3389,cq0051),(ce3390,cq0019),(ce3391,cq0014),(ce1191,cq0041),(ce3392,cq0034),(ce3393,cq0016),(ce3394,cq0006),(ce3395,cq0039),(ce3396,cq0017),(ce3397,cq0024),(ce3398,cq0002),(ce2366,cq0012),(ce2368,cq0013),(ce2370,cq0014),(ce2372,cq0001),(ce1192,cq0036),(ce2379,cq0037),(ce2381,cq0018),(ce2383,cq0007),(ce1193,cq0034),(ce2390,cq0044),(ce2392,cq0042),(ce2394,cq0024),(ce1194,cq0036),(ce2401,cq0037),(ce2403,cq0018),(ce2405,cq0007),(ce2412,cq0012),(ce2414,cq0013),(ce2416,cq0014),(ce2418,cq0001),(ce3399,cq0028),(ce3400,cq0018),(ce3401,cq0013),(ce3402,cq0005),(ce3403,cq0016),(ce1195,cq0058),(ce3404,cq0042),(ce1420,cq0032),(ce3405,cq0043),(ce3406,cq0037),(ce3407,cq0010),(ce3408,cq0012),(ce1196,cq0069),(ce1197,cq0077),(ce3409,cq0113),(ce1422,cq0083),(ce3410,cq0046),(ce3411,cq0044),(ce3412,cq0017),(ce3413,cq0017),(ce1198,cq0109),(ce1199,cq0058),(ce3414,cq0254),(ce1424,cq0032)]

private def clearedChunk0595 : Poly :=
  [(ce3415,cq0074),(ce3416,cq0037),(ce3417,cq0020),(ce3418,cq0012),(ce1200,cq0084),(ce1425,cq0028),(ce3419,cq0185),(ce3420,cq0018),(ce3421,cq0077),(ce3422,cq0013),(ce3423,cq0017),(ce3424,cq0005),(ce3425,cq0022),(ce3426,cq0172),(ce3427,cq0078),(ce3428,cq0010),(ce3429,cq0028),(ce3430,cq0015),(ce3431,cq0007),(ce3432,cq0015),(ce3433,cq0016),(ce3434,cq0017),(ce3435,cq0004),(ce2441,cq0036),(ce1202,cq0021),(ce2443,cq0037),(ce1428,cq0077),(ce2445,cq0018),(ce3436,cq0034),(ce2447,cq0007),(ce3437,cq0039),(ce1203,cq0083),(ce1204,cq0032),(ce2454,cq0109),(ce1430,cq0060),(ce2456,cq0172),(ce3438,cq0051),(ce2458,cq0028),(ce3439,cq0013),(ce1205,cq0186),(ce1206,cq0021),(ce2465,cq0748),(ce1432,cq0077),(ce2467,cq0113),(ce3440,cq0034),(ce2469,cq0016),(ce3441,cq0039),(ce1207,cq0073),(ce1433,cq0015),(ce2476,cq0277),(ce3442,cq0016),(ce2478,cq0117),(ce3443,cq0017),(ce2480,cq0028),(ce3444,cq0004),(ce2486,cq0032),(ce2488,cq0069),(ce2490,cq0023),(ce2492,cq0007),(ce2497,cq0015),(ce2499,cq0028),(ce2501,cq0006),(ce3445,cq0039),(ce3446,cq0017)]

private def clearedChunk0596 : Poly :=
  [(ce3447,cq0024),(ce3448,cq0002),(ce3449,cq0037),(ce0410,cq0041),(ce3450,cq0051),(ce1435,cq0034),(ce3451,cq0019),(ce3452,cq0016),(ce3453,cq0014),(ce3454,cq0006),(ce3455,cq0016),(ce1209,cq0160),(ce3456,cq0042),(ce0415,cq0037),(ce1436,cq0290),(ce3457,cq0043),(ce1437,cq0051),(ce3458,cq0064),(ce3459,cq0010),(ce3460,cq0019),(ce3461,cq0018),(ce3462,cq0014),(ce1213,cq0121),(ce1214,cq0333),(ce3463,cq0122),(ce0420,cq0041),(ce1438,cq0345),(ce3464,cq0055),(ce1439,cq0034),(ce3465,cq0114),(ce3466,cq0017),(ce3467,cq0016),(ce3468,cq0042),(ce3469,cq0006),(ce1218,cq0553),(ce1219,cq0315),(ce3470,cq0902),(ce0949,cq0039),(ce1440,cq0288),(ce3471,cq0156),(ce3472,cq0017),(ce3473,cq0084),(ce3474,cq0020),(ce3475,cq0024),(ce3476,cq0018),(ce3477,cq0002),(ce1224,cq0170),(ce1441,cq0126),(ce3478,cq0736),(ce3479,cq0070),(ce3480,cq0104),(ce3481,cq0026),(ce3482,cq0017),(ce3483,cq0014),(ce3484,cq0171),(ce3485,cq0041),(ce3486,cq0903),(ce3487,cq0036),(ce3488,cq0182),(ce3489,cq0039),(ce3490,cq0010),(ce3491,cq0058),(ce3492,cq0034),(ce3493,cq0039)]

private def clearedChunk0597 : Poly :=
  [(ce3494,cq0039),(ce3495,cq0006),(ce3496,cq0012),(ce3497,cq0013),(ce3498,cq0014),(ce3499,cq0001),(ce3500,cq0021),(ce1318,cq0036),(ce3501,cq0077),(ce1443,cq0037),(ce3502,cq0034),(ce3503,cq0018),(ce3504,cq0039),(ce3505,cq0007),(ce2523,cq0034),(ce1230,cq0318),(ce2525,cq0044),(ce0735,cq0034),(ce1444,cq0333),(ce2527,cq0042),(ce1445,cq0044),(ce3506,cq0070),(ce2529,cq0024),(ce3507,cq0042),(ce3508,cq0041),(ce3509,cq0024),(ce1231,cq0185),(ce1232,cq0489),(ce2536,cq0251),(ce0740,cq0036),(ce1446,cq0381),(ce2538,cq0138),(ce1447,cq0037),(ce3510,cq0290),(ce2540,cq0016),(ce3511,cq0018),(ce3512,cq0037),(ce3513,cq0007),(ce1233,cq0418),(ce1234,cq0278),(ce2547,cq0904),(ce0747,cq0012),(ce1448,cq0486),(ce2549,cq0061),(ce3514,cq0013),(ce3515,cq0185),(ce2551,cq0019),(ce3516,cq0014),(ce3517,cq0041),(ce3518,cq0001),(ce1235,cq0489),(ce1449,cq0089),(ce2558,cq0201),(ce3519,cq0160),(ce2560,cq0183),(ce3520,cq0029),(ce2562,cq0016),(ce3521,cq0039),(ce2568,cq0318),(ce3522,cq0036),(ce2570,cq0277),(ce3523,cq0041),(ce2572,cq0085),(ce3524,cq0012)]

private def clearedChunk0598 : Poly :=
  [(ce2574,cq0024),(ce2579,cq0029),(ce2581,cq0058),(ce2583,cq0017),(ce2588,cq0012),(ce2590,cq0007),(ce3525,cq0016),(ce3526,cq0042),(ce3527,cq0043),(ce3528,cq0010),(ce3529,cq0037),(ce1321,cq0069),(ce3530,cq0051),(ce1451,cq0113),(ce3531,cq0019),(ce3532,cq0046),(ce3533,cq0014),(ce3534,cq0017),(ce3535,cq0039),(ce1241,cq0116),(ce3536,cq0017),(ce1324,cq0109),(ce3537,cq0736),(ce3538,cq0024),(ce1452,cq0254),(ce3539,cq0124),(ce3540,cq0002),(ce3541,cq0074),(ce3542,cq0018),(ce3543,cq0020),(ce3544,cq0037),(ce1245,cq0575),(ce3545,cq0021),(ce1327,cq0084),(ce3546,cq0280),(ce3547,cq0100),(ce1453,cq0185),(ce3548,cq0553),(ce3549,cq0006),(ce3550,cq0077),(ce3551,cq0042),(ce3552,cq0017),(ce3553,cq0104),(ce1249,cq0292),(ce3554,cq0115),(ce1454,cq0022),(ce3555,cq0198),(ce3556,cq0088),(ce3557,cq0172),(ce3558,cq0148),(ce3559,cq0014),(ce3560,cq0078),(ce3561,cq0018),(ce3562,cq0010),(ce3563,cq0124),(ce3564,cq0207),(ce3565,cq0113),(ce3566,cq0028),(ce3567,cq0905),(ce3568,cq0037),(ce3569,cq0015),(ce3570,cq0188),(ce3571,cq0006),(ce3572,cq0007)]

private def clearedChunk0599 : Poly :=
  [(ce3573,cq0014),(ce3574,cq0104),(ce3575,cq0121),(ce3576,cq0172),(ce3577,cq0032),(ce3578,cq0102),(ce3579,cq0028),(ce3580,cq0002),(ce3581,cq0037),(ce3582,cq0028),(ce3583,cq0036),(ce3584,cq0012),(ce3585,cq0007),(ce3586,cq0039),(ce3587,cq0006),(ce3588,cq0036),(ce3589,cq0037),(ce3590,cq0018),(ce3591,cq0007),(ce3592,cq0032),(ce1333,cq0083),(ce3593,cq0060),(ce1456,cq0109),(ce3594,cq0051),(ce3595,cq0172),(ce3596,cq0013),(ce3597,cq0028),(ce2611,cq0036),(ce1255,cq0288),(ce2613,cq0037),(ce1019,cq0186),(ce1457,cq0366),(ce2615,cq0018),(ce1458,cq0748),(ce3598,cq0767),(ce2617,cq0007),(ce3599,cq0113),(ce3600,cq0037),(ce3601,cq0016),(ce1259,cq0122),(ce1260,cq0906),(ce2624,cq0148),(ce1025,cq0073),(ce1459,cq0907),(ce2626,cq0165),(ce1460,cq0277),(ce3602,cq0555),(ce2628,cq0028),(ce3603,cq0117),(ce3604,cq0044),(ce3605,cq0028),(ce1264,cq0208),(ce1265,cq0229),(ce2635,cq0630),(ce1030,cq0032),(ce1461,cq0246),(ce2637,cq0089),(ce3606,cq0069),(ce3607,cq0514),(ce2639,cq0016),(ce3608,cq0023),(ce3609,cq0037),(ce3610,cq0007),(ce1270,cq0288)]

private def clearedChunk0600 : Poly :=
  [(ce1462,cq0255),(ce2646,cq0334),(ce3611,cq0015),(ce3612,cq0486),(ce2648,cq0383),(ce3613,cq0028),(ce3614,cq0383),(ce2650,cq0028),(ce3615,cq0006),(ce3616,cq0013),(ce2656,cq0290),(ce3617,cq0113),(ce2658,cq0277),(ce3618,cq0121),(ce2660,cq0051),(ce3619,cq0018),(ce2662,cq0007),(ce2667,cq0059),(ce3620,cq0015),(ce2669,cq0055),(ce3621,cq0039),(ce2671,cq0017),(ce2676,cq0015),(ce2678,cq0039),(ce3622,cq0016),(ce3623,cq0042),(ce3624,cq0043),(ce3625,cq0010),(ce3626,cq0028),(ce3627,cq0121),(ce3628,cq0018),(ce3629,cq0122),(ce3630,cq0013),(ce3631,cq0055),(ce3632,cq0005),(ce3633,cq0017),(ce3634,cq0077),(ce3635,cq0553),(ce3636,cq0108),(ce3637,cq0902),(ce3638,cq0050),(ce3639,cq0156),(ce3640,cq0012),(ce3641,cq0020),(ce3642,cq0148),(ce3643,cq0170),(ce3644,cq0254),(ce3645,cq0736),(ce3646,cq0030),(ce3647,cq0104),(ce3648,cq0017),(ce3649,cq0017),(ce3650,cq0170),(ce3651,cq0171),(ce3652,cq0290),(ce3653,cq0903),(ce3654,cq0077),(ce3655,cq0182),(ce3656,cq0012),(ce3657,cq0010),(ce3658,cq0148),(ce3659,cq0058),(ce3660,cq0070),(ce3661,cq0034)]

private def clearedChunk0601 : Poly :=
  [(ce3662,cq0076),(ce3663,cq0039),(ce3664,cq0005),(ce3665,cq0077),(ce3666,cq0039),(ce3667,cq0021),(ce3668,cq0006),(ce3669,cq0039),(ce3670,cq0028),(ce3671,cq0012),(ce3672,cq0034),(ce3673,cq0044),(ce3674,cq0042),(ce3675,cq0024),(ce3676,cq0021),(ce1336,cq0185),(ce3677,cq0077),(ce1464,cq0251),(ce3678,cq0034),(ce3679,cq0138),(ce3680,cq0039),(ce3681,cq0016),(ce3682,cq0012),(ce1280,cq0736),(ce3683,cq0013),(ce1339,cq0418),(ce3684,cq0291),(ce3685,cq0014),(ce1465,cq0904),(ce3686,cq0183),(ce3687,cq0001),(ce3688,cq0061),(ce3689,cq0041),(ce3690,cq0019),(ce3691,cq0034),(ce1284,cq0576),(ce3692,cq0058),(ce1342,cq0489),(ce3693,cq0908),(ce3694,cq0049),(ce1466,cq0201),(ce3695,cq0189),(ce3696,cq0007),(ce3697,cq0183),(ce3698,cq0037),(ce3699,cq0016),(ce3700,cq0117),(ce1288,cq0510),(ce3701,cq0156),(ce1467,cq0318),(ce3702,cq0401),(ce3703,cq0082),(ce3704,cq0277),(ce3705,cq0202),(ce3706,cq0024),(ce3707,cq0085),(ce3708,cq0041),(ce3709,cq0024),(ce3710,cq0113),(ce3711,cq0226),(ce3712,cq0124),(ce3713,cq0029),(ce3714,cq0486),(ce3715,cq0034)]

private def clearedChunk0602 : Poly :=
  [(ce3716,cq0058),(ce3717,cq0083),(ce3718,cq0007),(ce3719,cq0017),(ce3720,cq0039),(ce3721,cq0117),(ce3722,cq0073),(ce3723,cq0188),(ce3724,cq0012),(ce3725,cq0124),(ce3726,cq0095),(ce3727,cq0007),(ce3728,cq0018),(ce3729,cq0001),(ce3730,cq0034),(ce3731,cq0036),(ce3732,cq0041),(ce3733,cq0028),(ce3734,cq0006),(ce3735,cq0012),(ce3736,cq0007),(ce3737,cq0039),(ce3738,cq0017),(ce3739,cq0024),(ce3740,cq0002),(ce3741,cq0037),(ce3742,cq0021),(ce3743,cq0100),(ce3744,cq0006),(ce3745,cq0104),(ce3746,cq0115),(ce3747,cq0088),(ce3748,cq0014),(ce3749,cq0124),(ce3750,cq0113),(ce3751,cq0037),(ce3752,cq0006),(ce3753,cq0104),(ce3754,cq0172),(ce3755,cq0102),(ce3756,cq0002),(ce3757,cq0037),(ce3758,cq0036),(ce3759,cq0007),(ce3760,cq0039),(ce3761,cq0006),(ce3762,cq0036),(ce3763,cq0037),(ce3764,cq0018),(ce3765,cq0007),(ce3766,cq0015),(ce3767,cq0122),(ce3768,cq0016),(ce3769,cq0148),(ce3770,cq0017),(ce3771,cq0165),(ce3772,cq0004),(ce3773,cq0028),(ce3774,cq0032),(ce3775,cq0208),(ce3776,cq0121),(ce3777,cq0630),(ce3778,cq0025),(ce3779,cq0089)]

private def clearedChunk0603 : Poly :=
  [(ce3780,cq0039),(ce3781,cq0016),(ce3782,cq0185),(ce3783,cq0288),(ce3784,cq0553),(ce3785,cq0334),(ce3786,cq0075),(ce3787,cq0383),(ce3788,cq0013),(ce3789,cq0028),(ce3790,cq0290),(ce3791,cq0290),(ce3792,cq0170),(ce3793,cq0277),(ce3794,cq0032),(ce3795,cq0051),(ce3796,cq0039),(ce3797,cq0007),(ce3798,cq0185),(ce3799,cq0059),(ce3800,cq0171),(ce3801,cq0055),(ce3802,cq0031),(ce3803,cq0017),(ce3804,cq0004),(ce3805,cq0032),(ce3806,cq0015),(ce3807,cq0058),(ce3808,cq0039),(ce3809,cq0012),(ce3810,cq0015),(ce3811,cq0039),(ce3812,cq0012),(ce3813,cq0013),(ce3814,cq0014),(ce3815,cq0001),(ce3816,cq0034),(ce3817,cq0058),(ce3818,cq0049),(ce3819,cq0007),(ce3820,cq0117),(ce3821,cq0156),(ce3822,cq0082),(ce3823,cq0024),(ce3824,cq0113),(ce3825,cq0124),(ce3826,cq0034),(ce3827,cq0007),(ce3828,cq0117),(ce3829,cq0188),(ce3830,cq0095),(ce3831,cq0001),(ce3832,cq0034),(ce3833,cq0041),(ce3834,cq0006),(ce3835,cq0012),(ce3836,cq0007)]

private def clearedChunk0604 : Poly :=
  [(ce2368,cq0006),(ce2370,cq0024),(ce2372,cq0010),(ce2374,cq0000),(ce2379,cq0015),(ce2381,cq0016),(ce2383,cq0017),(ce2385,cq0004),(ce2390,cq0018),(ce2392,cq0019),(ce2394,cq0020),(ce2396,cq0008),(ce2401,cq0015),(ce2403,cq0016),(ce2405,cq0017),(ce2407,cq0004),(ce2414,cq0006),(ce2416,cq0024),(ce2418,cq0010),(ce3837,cq0000),(ce3433,cq0012),(ce3434,cq0013),(ce3435,cq0014),(ce3838,cq0001),(ce2443,cq0015),(ce1428,cq0036),(ce2445,cq0016),(ce3436,cq0037),(ce2447,cq0017),(ce3437,cq0018),(ce2449,cq0004),(ce3839,cq0007),(ce2454,cq0051),(ce1430,cq0034),(ce2456,cq0030),(ce3438,cq0044),(ce2458,cq0137),(ce3439,cq0042),(ce2460,cq0039),(ce3840,cq0024),(ce2465,cq0108),(ce1432,cq0036),(ce2467,cq0126),(ce3440,cq0037),(ce2469,cq0029),(ce3441,cq0018),(ce2471,cq0013),(ce3841,cq0007),(ce2476,cq0059),(ce3442,cq0012),(ce2478,cq0060),(ce3443,cq0013),(ce2480,cq0087),(ce3444,cq0014),(ce2482,cq0039),(ce3842,cq0001),(ce2488,cq0034),(ce2490,cq0050),(ce2492,cq0053),(ce3843,cq0004),(ce2499,cq0012),(ce2501,cq0039),(ce3844,cq0005),(ce3497,cq0006)]

private def clearedChunk0605 : Poly :=
  [(ce3498,cq0024),(ce3499,cq0010),(ce3845,cq0000),(ce3501,cq0036),(ce1443,cq0015),(ce3502,cq0037),(ce3503,cq0016),(ce3504,cq0018),(ce3505,cq0017),(ce3846,cq0007),(ce3847,cq0004),(ce2525,cq0018),(ce1444,cq0083),(ce2527,cq0019),(ce1445,cq0018),(ce3506,cq0109),(ce2529,cq0020),(ce3507,cq0019),(ce3508,cq0172),(ce2531,cq0008),(ce3509,cq0020),(ce3848,cq0028),(ce3849,cq0008),(ce2536,cq0117),(ce1446,cq0186),(ce2538,cq0294),(ce1447,cq0015),(ce3510,cq0748),(ce2540,cq0134),(ce3511,cq0016),(ce3512,cq0113),(ce2542,cq0013),(ce3513,cq0017),(ce3850,cq0016),(ce3851,cq0004),(ce2547,cq0144),(ce1448,cq0073),(ce2549,cq0909),(ce3514,cq0006),(ce3515,cq0277),(ce2551,cq0169),(ce3516,cq0024),(ce3517,cq0117),(ce2553,cq0043),(ce3518,cq0010),(ce3852,cq0028),(ce3853,cq0000),(ce2558,cq0186),(ce3519,cq0032),(ce2560,cq0534),(ce3520,cq0069),(ce2562,cq0165),(ce3521,cq0023),(ce2564,cq0013),(ce3854,cq0007),(ce2570,cq0083),(ce3523,cq0015),(ce2572,cq0060),(ce3524,cq0028),(ce2574,cq0141),(ce3855,cq0006),(ce3856,cq0008),(ce2581,cq0023),(ce2583,cq0041)]

private def clearedChunk0606 : Poly :=
  [(ce3857,cq0014),(ce2590,cq0006),(ce3858,cq0004),(ce3589,cq0015),(ce3590,cq0016),(ce3591,cq0017),(ce3859,cq0004),(ce3593,cq0034),(ce1456,cq0051),(ce3594,cq0044),(ce3595,cq0030),(ce3596,cq0042),(ce3597,cq0137),(ce3860,cq0024),(ce3861,cq0039),(ce2613,cq0015),(ce1457,cq0185),(ce2615,cq0016),(ce1458,cq0108),(ce3598,cq0251),(ce2617,cq0017),(ce3599,cq0126),(ce3600,cq0138),(ce2619,cq0004),(ce3601,cq0029),(ce3862,cq0016),(ce3863,cq0013),(ce2624,cq0067),(ce1459,cq0418),(ce2626,cq0104),(ce1460,cq0059),(ce3602,cq0904),(ce2628,cq0063),(ce3603,cq0060),(ce3604,cq0061),(ce2630,cq0039),(ce3605,cq0087),(ce3864,cq0019),(ce3865,cq0039),(ce2635,cq0070),(ce1461,cq0489),(ce2637,cq0842),(ce3606,cq0034),(ce3607,cq0201),(ce2639,cq0032),(ce3608,cq0050),(ce3609,cq0183),(ce2641,cq0013),(ce3610,cq0053),(ce3866,cq0016),(ce3867,cq0004),(ce2646,cq0185),(ce3612,cq0318),(ce2648,cq0116),(ce3613,cq0012),(ce3614,cq0277),(ce2650,cq0085),(ce3615,cq0039),(ce3616,cq0085),(ce2652,cq0039),(ce3868,cq0005),(ce3869,cq0024),(ce2658,cq0113),(ce3618,cq0029)]

private def clearedChunk0607 : Poly :=
  [(ce2660,cq0060),(ce3619,cq0058),(ce2662,cq0042),(ce3870,cq0017),(ce3871,cq0004),(ce2669,cq0025),(ce3621,cq0012),(ce2671,cq0035),(ce3872,cq0007),(ce3873,cq0014),(ce2678,cq0012),(ce3874,cq0007),(ce3673,cq0018),(ce3674,cq0019),(ce3675,cq0020),(ce3875,cq0008),(ce3677,cq0036),(ce1464,cq0117),(ce3678,cq0037),(ce3679,cq0294),(ce3680,cq0018),(ce3681,cq0134),(ce3876,cq0007),(ce3877,cq0013),(ce3683,cq0006),(ce3684,cq0122),(ce3685,cq0024),(ce1465,cq0144),(ce3686,cq0148),(ce3687,cq0010),(ce3688,cq0909),(ce3689,cq0165),(ce3878,cq0000),(ce3690,cq0169),(ce3879,cq0028),(ce3880,cq0043),(ce3692,cq0018),(ce3693,cq0208),(ce3694,cq0041),(ce1466,cq0186),(ce3695,cq0630),(ce3696,cq0038),(ce3697,cq0534),(ce3698,cq0089),(ce3881,cq0004),(ce3699,cq0165),(ce3882,cq0016),(ce3883,cq0013),(ce3701,cq0087),(ce3702,cq0288),(ce3703,cq0181),(ce3704,cq0083),(ce3705,cq0334),(ce3706,cq0027),(ce3707,cq0060),(ce3708,cq0383),(ce3884,cq0008),(ce3709,cq0141),(ce3885,cq0028),(ce3886,cq0008),(ce3712,cq0029),(ce3714,cq0290),(ce3715,cq0055),(ce3716,cq0023)]

private def clearedChunk0608 : Poly :=
  [(ce3717,cq0277),(ce3718,cq0018),(ce3719,cq0041),(ce3720,cq0051),(ce3887,cq0004),(ce3888,cq0014),(ce3889,cq0007),(ce3723,cq0087),(ce3725,cq0059),(ce3726,cq0182),(ce3727,cq0006),(ce3728,cq0055),(ce3729,cq0145),(ce3890,cq0004),(ce3891,cq0017),(ce3892,cq0000),(ce3732,cq0018),(ce3733,cq0015),(ce3734,cq0028),(ce3893,cq0039),(ce3894,cq0005),(ce3736,cq0006),(ce3895,cq0004),(ce3763,cq0015),(ce3764,cq0016),(ce3765,cq0017),(ce3896,cq0004),(ce3768,cq0012),(ce3769,cq0067),(ce3770,cq0013),(ce3771,cq0104),(ce3772,cq0014),(ce3773,cq0063),(ce3897,cq0001),(ce3898,cq0039),(ce3776,cq0034),(ce3777,cq0070),(ce3778,cq0058),(ce3779,cq0842),(ce3780,cq0049),(ce3781,cq0032),(ce3899,cq0007),(ce3900,cq0013),(ce3784,cq0117),(ce3785,cq0185),(ce3786,cq0156),(ce3787,cq0116),(ce3788,cq0082),(ce3789,cq0085),(ce3901,cq0024),(ce3902,cq0039),(ce3792,cq0113),(ce3793,cq0113),(ce3794,cq0124),(ce3795,cq0060),(ce3796,cq0034),(ce3797,cq0042),(ce3903,cq0007),(ce3904,cq0004),(ce3800,cq0117),(ce3801,cq0025),(ce3802,cq0188),(ce3803,cq0035),(ce3804,cq0095)]

private def clearedChunk0609 : Poly :=
  [(ce3905,cq0014),(ce3906,cq0001),(ce3807,cq0034),(ce3808,cq0012),(ce3809,cq0041),(ce3907,cq0007),(ce3908,cq0006),(ce3811,cq0012),(ce3909,cq0007),(ce3813,cq0006),(ce3814,cq0024),(ce3815,cq0010),(ce3910,cq0000),(ce3817,cq0018),(ce3818,cq0041),(ce3819,cq0038),(ce3911,cq0004),(ce3821,cq0087),(ce3822,cq0181),(ce3823,cq0027),(ce3912,cq0008),(ce3825,cq0029),(ce3826,cq0055),(ce3827,cq0018),(ce3913,cq0004),(ce3829,cq0087),(ce3830,cq0182),(ce3831,cq0145),(ce3914,cq0000),(ce3833,cq0018),(ce3834,cq0028),(ce3915,cq0005),(ce3836,cq0006),(ce3916,cq0004)]

private def clearedChunk0610 : Poly :=
  [(ce2377,cq0006),(ce2378,cq0007),(ce2380,cq0002),(ce2388,cq0015),(ce2389,cq0028),(ce2391,cq0006),(ce2399,cq0018),(ce2400,cq0016),(ce2402,cq0014),(ce2411,cq0015),(ce2413,cq0028),(ce2415,cq0006),(ce2421,cq0006),(ce2422,cq0007),(ce2423,cq0002),(ce2441,cq0012),(ce2443,cq0039),(ce2445,cq0005),(ce2452,cq0017),(ce1203,cq0036),(ce2453,cq0013),(ce2454,cq0041),(ce2455,cq0010),(ce2456,cq0012),(ce2463,cq0025),(ce1205,cq0034),(ce2464,cq0088),(ce2465,cq0037),(ce2466,cq0017),(ce2467,cq0017),(ce2474,cq0075),(ce1207,cq0036),(ce2475,cq0022),(ce2476,cq0041),(ce2477,cq0020),(ce2478,cq0012),(ce2485,cq0032),(ce2486,cq0012),(ce2487,cq0044),(ce2488,cq0039),(ce2489,cq0017),(ce2490,cq0005),(ce2496,cq0031),(ce2498,cq0100),(ce2500,cq0010),(ce2504,cq0012),(ce2505,cq0007),(ce3500,cq0006),(ce3501,cq0007),(ce3502,cq0002),(ce2523,cq0018),(ce1230,cq0015),(ce2525,cq0016),(ce1444,cq0028),(ce2527,cq0014),(ce3506,cq0006),(ce2534,cq0017),(ce1231,cq0059),(ce2535,cq0013),(ce1232,cq0018),(ce2536,cq0030),(ce2537,cq0010),(ce1446,cq0016),(ce2538,cq0018)]

private def clearedChunk0611 : Poly :=
  [(ce3510,cq0014),(ce2545,cq0021),(ce1233,cq0125),(ce2546,cq0050),(ce1234,cq0015),(ce2547,cq0126),(ce2548,cq0017),(ce1448,cq0028),(ce2549,cq0042),(ce3515,cq0006),(ce2556,cq0115),(ce1235,cq0089),(ce2557,cq0030),(ce1449,cq0006),(ce2558,cq0060),(ce2559,cq0020),(ce3519,cq0007),(ce2560,cq0018),(ce3520,cq0002),(ce2567,cq0113),(ce2568,cq0067),(ce2569,cq0077),(ce2570,cq0050),(ce2571,cq0017),(ce2572,cq0014),(ce2578,cq0172),(ce2579,cq0015),(ce2580,cq0076),(ce2581,cq0039),(ce2582,cq0010),(ce2587,cq0036),(ce2589,cq0039),(ce2593,cq0006),(ce3592,cq0017),(ce3593,cq0013),(ce3594,cq0010),(ce2611,cq0018),(ce1255,cq0025),(ce2613,cq0016),(ce1457,cq0088),(ce2615,cq0014),(ce3598,cq0017),(ce2622,cq0006),(ce1259,cq0108),(ce2623,cq0007),(ce1260,cq0075),(ce2624,cq0069),(ce2625,cq0002),(ce1459,cq0022),(ce2626,cq0018),(ce3602,cq0020),(ce2633,cq0018),(ce1264,cq0254),(ce2634,cq0097),(ce1265,cq0032),(ce2635,cq0109),(ce2636,cq0006),(ce1461,cq0044),(ce2637,cq0042),(ce3607,cq0017),(ce2644,cq0087),(ce1270,cq0290),(ce2645,cq0035),(ce1462,cq0031)]

private def clearedChunk0612 : Poly :=
  [(ce2646,cq0084),(ce2647,cq0014),(ce3612,cq0100),(ce2648,cq0018),(ce3614,cq0010),(ce2655,cq0029),(ce2656,cq0070),(ce2657,cq0035),(ce3617,cq0012),(ce2658,cq0022),(ce2659,cq0006),(ce3618,cq0007),(ce2660,cq0014),(ce2666,cq0087),(ce2667,cq0021),(ce2668,cq0097),(ce2669,cq0028),(ce2670,cq0002),(ce2675,cq0018),(ce2676,cq0012),(ce2677,cq0007),(ce2682,cq0006),(ce3676,cq0017),(ce3677,cq0013),(ce3678,cq0010),(ce3682,cq0012),(ce1280,cq0021),(ce3683,cq0039),(ce3684,cq0050),(ce3685,cq0005),(ce3686,cq0017),(ce3691,cq0034),(ce1284,cq0115),(ce3692,cq0035),(ce3693,cq0030),(ce3694,cq0012),(ce3695,cq0020),(ce3700,cq0117),(ce1288,cq0113),(ce3701,cq0055),(ce3702,cq0077),(ce3703,cq0017),(ce3705,cq0017),(ce3710,cq0113),(ce3711,cq0172),(ce3712,cq0055),(ce3714,cq0076),(ce3715,cq0012),(ce3717,cq0010),(ce3721,cq0117),(ce3722,cq0036),(ce3723,cq0035),(ce3725,cq0039),(ce3726,cq0005),(ce3730,cq0034),(ce3731,cq0006),(ce3732,cq0039),(ce3735,cq0012),(ce3766,cq0006),(ce3768,cq0007),(ce3770,cq0002),(ce3774,cq0018),(ce3776,cq0097),(ce3778,cq0006)]

private def clearedChunk0613 : Poly :=
  [(ce3782,cq0087),(ce3784,cq0035),(ce3786,cq0014),(ce3790,cq0029),(ce3792,cq0035),(ce3794,cq0006),(ce3798,cq0087),(ce3800,cq0097),(ce3802,cq0002),(ce3805,cq0018),(ce3807,cq0007),(ce3810,cq0006)]

private def clearedChunk0614 : Poly :=
  [(ce2300,cq0005),(ce2302,cq0004),(ce2304,cq0003),(ce2312,cq0012),(ce2314,cq0039),(ce2316,cq0005),(ce2324,cq0017),(ce2326,cq0013),(ce2328,cq0010),(ce2336,cq0012),(ce2338,cq0039),(ce2340,cq0005),(ce3917,cq0005),(ce3918,cq0004),(ce3919,cq0003),(ce3920,cq0006),(ce3921,cq0007),(ce3922,cq0002),(ce2368,cq0012),(ce1413,cq0015),(ce2370,cq0039),(ce3923,cq0028),(ce2372,cq0005),(ce3924,cq0006),(ce2379,cq0042),(ce1415,cq0018),(ce2381,cq0078),(ce3925,cq0016),(ce2383,cq0012),(ce3926,cq0014),(ce2390,cq0021),(ce1417,cq0015),(ce2392,cq0050),(ce3927,cq0028),(ce2394,cq0017),(ce3928,cq0006),(ce2401,cq0025),(ce3929,cq0006),(ce2403,cq0076),(ce3930,cq0007),(ce2405,cq0012),(ce3931,cq0002),(ce2414,cq0018),(ce2416,cq0028),(ce2418,cq0005),(ce3932,cq0006),(ce3933,cq0004),(ce3934,cq0005),(ce3935,cq0004),(ce3936,cq0003),(ce3433,cq0015),(ce1427,cq0012),(ce3434,cq0028),(ce3937,cq0039),(ce3435,cq0006),(ce3938,cq0005),(ce2443,cq0017),(ce1428,cq0051),(ce2445,cq0013),(ce1429,cq0017),(ce3436,cq0026),(ce2447,cq0010),(ce3939,cq0013),(ce3437,cq0015)]

private def clearedChunk0615 : Poly :=
  [(ce3940,cq0010),(ce2454,cq0087),(ce1430,cq0108),(ce2456,cq0154),(ce1431,cq0012),(ce3438,cq0069),(ce2458,cq0017),(ce3941,cq0039),(ce3439,cq0018),(ce3942,cq0005),(ce2465,cq0910),(ce1432,cq0059),(ce2467,cq0077),(ce3943,cq0005),(ce3440,cq0022),(ce2469,cq0020),(ce3944,cq0004),(ce3441,cq0015),(ce3945,cq0003),(ce2476,cq0108),(ce3442,cq0034),(ce2478,cq0090),(ce3443,cq0041),(ce2480,cq0017),(ce3444,cq0006),(ce2488,cq0051),(ce3946,cq0012),(ce2490,cq0019),(ce3947,cq0007),(ce2492,cq0010),(ce2499,cq0053),(ce2501,cq0024),(ce3948,cq0005),(ce3497,cq0012),(ce3498,cq0039),(ce3499,cq0005),(ce3501,cq0018),(ce1443,cq0042),(ce3502,cq0016),(ce3503,cq0078),(ce3504,cq0014),(ce3505,cq0012),(ce2525,cq0012),(ce1444,cq0117),(ce2527,cq0039),(ce1445,cq0021),(ce3506,cq0057),(ce2529,cq0005),(ce3507,cq0050),(ce3508,cq0018),(ce3509,cq0017),(ce2536,cq0031),(ce1446,cq0144),(ce2538,cq0080),(ce1447,cq0025),(ce3510,cq0084),(ce2540,cq0012),(ce3511,cq0076),(ce3512,cq0042),(ce3513,cq0012),(ce2547,cq0172),(ce1448,cq0186),(ce2549,cq0044),(ce3514,cq0018)]

private def clearedChunk0616 : Poly :=
  [(ce3515,cq0294),(ce2551,cq0017),(ce3516,cq0028),(ce3517,cq0018),(ce3518,cq0005),(ce2558,cq0117),(ce3519,cq0083),(ce2560,cq0026),(ce3949,cq0006),(ce3520,cq0044),(ce2562,cq0012),(ce3950,cq0004),(ce3521,cq0014),(ce2570,cq0029),(ce3523,cq0023),(ce2572,cq0041),(ce3524,cq0013),(ce2574,cq0005),(ce2581,cq0049),(ce3951,cq0006),(ce2583,cq0024),(ce2590,cq0006),(ce3589,cq0017),(ce3590,cq0013),(ce3591,cq0010),(ce3593,cq0015),(ce1456,cq0087),(ce3594,cq0028),(ce3595,cq0154),(ce3596,cq0006),(ce3597,cq0017),(ce2613,cq0005),(ce1457,cq0067),(ce2615,cq0004),(ce1458,cq0910),(ce3598,cq0046),(ce2617,cq0003),(ce3599,cq0077),(ce3600,cq0015),(ce3601,cq0020),(ce2624,cq0017),(ce1459,cq0070),(ce2626,cq0105),(ce1460,cq0108),(ce3602,cq0060),(ce2628,cq0005),(ce3603,cq0090),(ce3604,cq0018),(ce3605,cq0017),(ce2635,cq0128),(ce1461,cq0185),(ce2637,cq0097),(ce3606,cq0051),(ce3607,cq0127),(ce2639,cq0010),(ce3608,cq0019),(ce3609,cq0015),(ce3610,cq0010),(ce2646,cq0023),(ce3612,cq0113),(ce2648,cq0097),(ce3613,cq0053),(ce3614,cq0058),(ce2650,cq0005)]

private def clearedChunk0617 : Poly :=
  [(ce3615,cq0024),(ce3616,cq0006),(ce2658,cq0128),(ce3618,cq0025),(ce2660,cq0105),(ce3952,cq0005),(ce3619,cq0013),(ce2662,cq0003),(ce2669,cq0017),(ce3621,cq0012),(ce2671,cq0004),(ce2678,cq0005),(ce3673,cq0012),(ce3674,cq0039),(ce3675,cq0005),(ce3677,cq0006),(ce1464,cq0031),(ce3678,cq0007),(ce3679,cq0080),(ce3680,cq0002),(ce3681,cq0012),(ce3684,cq0018),(ce1465,cq0172),(ce3686,cq0097),(ce3688,cq0044),(ce3689,cq0006),(ce3690,cq0017),(ce3693,cq0087),(ce1466,cq0117),(ce3695,cq0035),(ce3697,cq0026),(ce3698,cq0014),(ce3699,cq0012),(ce3702,cq0029),(ce3704,cq0029),(ce3705,cq0035),(ce3707,cq0041),(ce3708,cq0006),(ce3709,cq0005),(ce3714,cq0087),(ce3716,cq0049),(ce3717,cq0097),(ce3719,cq0024),(ce3720,cq0002),(ce3725,cq0018),(ce3727,cq0006),(ce3728,cq0007),(ce3733,cq0006),(ce3763,cq0005),(ce3764,cq0004),(ce3765,cq0003),(ce3769,cq0017),(ce3771,cq0105),(ce3773,cq0005),(ce3777,cq0128),(ce3779,cq0097),(ce3781,cq0010),(ce3785,cq0023),(ce3787,cq0097),(ce3789,cq0005),(ce3793,cq0128),(ce3795,cq0105),(ce3797,cq0003),(ce3801,cq0017)]

private def clearedChunk0618 : Poly :=
  [(ce3803,cq0004),(ce3808,cq0005)]

private def clearedChunk0619 : Poly :=
  [(ce2298,cq0012),(ce2300,cq0039),(ce2302,cq0005),(ce2310,cq0036),(ce2312,cq0041),(ce2314,cq0012),(ce2322,cq0034),(ce2324,cq0037),(ce2326,cq0017),(ce2334,cq0036),(ce2336,cq0041),(ce2338,cq0012),(ce3953,cq0012),(ce3917,cq0039),(ce3918,cq0005),(ce3954,cq0015),(ce3920,cq0028),(ce3921,cq0006),(ce2366,cq0036),(ce1311,cq0025),(ce2368,cq0041),(ce1413,cq0050),(ce2370,cq0012),(ce3923,cq0038),(ce1192,cq0083),(ce1312,cq0021),(ce2379,cq0127),(ce1415,cq0058),(ce2381,cq0036),(ce3925,cq0015),(ce1193,cq0186),(ce1313,cq0015),(ce2390,cq0160),(ce1417,cq0028),(ce2392,cq0034),(ce3927,cq0006),(ce1194,cq0073),(ce1418,cq0028),(ce2401,cq0126),(ce3929,cq0015),(ce2403,cq0036),(ce3930,cq0007),(ce2412,cq0032),(ce3955,cq0039),(ce2414,cq0058),(ce3956,cq0012),(ce2416,cq0012),(ce3957,cq0004),(ce3958,cq0015),(ce3932,cq0039),(ce3959,cq0012),(ce3934,cq0039),(ce3935,cq0005),(ce3432,cq0021),(ce1316,cq0015),(ce3433,cq0058),(ce1427,cq0028),(ce3434,cq0015),(ce3937,cq0006),(ce2441,cq0034),(ce1202,cq0061),(ce2443,cq0037),(ce0712,cq0028),(ce1428,cq0114)]

private def clearedChunk0620 : Poly :=
  [(ce2445,cq0017),(ce1429,cq0015),(ce3436,cq0140),(ce3939,cq0007),(ce1203,cq0185),(ce1204,cq0208),(ce2454,cq0173),(ce0717,cq0058),(ce1430,cq0548),(ce2456,cq0034),(ce1431,cq0021),(ce3438,cq0051),(ce3941,cq0028),(ce1205,cq0418),(ce1206,cq0185),(ce2465,cq0315),(ce0724,cq0050),(ce1432,cq0126),(ce2467,cq0051),(ce3943,cq0025),(ce3440,cq0049),(ce3944,cq0081),(ce1207,cq0489),(ce2476,cq0251),(ce3960,cq0028),(ce3442,cq0015),(ce2478,cq0034),(ce3961,cq0015),(ce3443,cq0039),(ce3962,cq0007),(ce2486,cq0318),(ce3963,cq0050),(ce2488,cq0060),(ce3946,cq0023),(ce2490,cq0017),(ce3947,cq0024),(ce2497,cq0029),(ce3964,cq0028),(ce2499,cq0016),(ce3965,cq0012),(ce3966,cq0012),(ce3496,cq0036),(ce1506,cq0039),(ce3497,cq0041),(ce1507,cq0012),(ce3498,cq0012),(ce3967,cq0004),(ce3500,cq0032),(ce1318,cq0032),(ce3501,cq0077),(ce0734,cq0041),(ce1443,cq0022),(ce3502,cq0018),(ce0962,cq0036),(ce3503,cq0053),(ce3968,cq0039),(ce2523,cq0036),(ce1230,cq0428),(ce2525,cq0041),(ce0735,cq0036),(ce1444,cq0749),(ce2527,cq0012),(ce0736,cq0037),(ce1445,cq0028)]

private def clearedChunk0621 : Poly :=
  [(ce3506,cq0911),(ce0966,cq0034),(ce3969,cq0013),(ce1231,cq0122),(ce1232,cq0912),(ce2536,cq0064),(ce0740,cq0084),(ce1446,cq0913),(ce2538,cq0036),(ce0741,cq0041),(ce1447,cq0122),(ce3510,cq0117),(ce0970,cq0036),(ce3511,cq0035),(ce3970,cq0039),(ce1233,cq0208),(ce1234,cq0914),(ce2547,cq0277),(ce0747,cq0277),(ce1448,cq0915),(ce2549,cq0034),(ce0973,cq0039),(ce3514,cq0073),(ce3515,cq0087),(ce3971,cq0012),(ce3516,cq0035),(ce3972,cq0004),(ce1235,cq0288),(ce1449,cq0186),(ce2558,cq0276),(ce3973,cq0124),(ce3519,cq0077),(ce2560,cq0036),(ce3949,cq0075),(ce3950,cq0013),(ce2568,cq0290),(ce3522,cq0035),(ce2570,cq0121),(ce3974,cq0041),(ce3523,cq0023),(ce2572,cq0012),(ce3975,cq0015),(ce3524,cq0024),(ce2579,cq0059),(ce3976,cq0037),(ce2581,cq0016),(ce3951,cq0015),(ce2588,cq0015),(ce3977,cq0039),(ce3588,cq0034),(ce1514,cq0016),(ce3589,cq0037),(ce1515,cq0018),(ce3590,cq0017),(ce3978,cq0024),(ce3592,cq0021),(ce1333,cq0089),(ce3593,cq0058),(ce0761,cq0069),(ce1456,cq0294),(ce3594,cq0015),(ce1016,cq0075),(ce3595,cq0042),(ce3979,cq0016)]

private def clearedChunk0622 : Poly :=
  [(ce2611,cq0012),(ce1255,cq0242),(ce2613,cq0039),(ce1019,cq0184),(ce1457,cq0534),(ce2615,cq0005),(ce0767,cq0109),(ce1458,cq0124),(ce3598,cq0130),(ce1022,cq0122),(ce3599,cq0018),(ce3980,cq0019),(ce1259,cq0034),(ce1260,cq0916),(ce2624,cq0035),(ce1025,cq0037),(ce1459,cq0917),(ce2626,cq0012),(ce0773,cq0084),(ce1460,cq0029),(ce3602,cq0067),(ce1028,cq0083),(ce3603,cq0016),(ce3981,cq0016),(ce1264,cq0117),(ce1265,cq0814),(ce2635,cq0055),(ce1030,cq0748),(ce1461,cq0915),(ce2637,cq0017),(ce1032,cq0022),(ce3606,cq0185),(ce3607,cq0082),(ce3982,cq0025),(ce3608,cq0019),(ce3983,cq0024),(ce1270,cq0113),(ce1462,cq0288),(ce2646,cq0055),(ce3611,cq0170),(ce3612,cq0126),(ce2648,cq0012),(ce3984,cq0028),(ce3613,cq0056),(ce3614,cq0012),(ce3985,cq0012),(ce3615,cq0013),(ce2656,cq0117),(ce3617,cq0075),(ce2658,cq0035),(ce3986,cq0104),(ce3618,cq0039),(ce2660,cq0005),(ce3952,cq0036),(ce3619,cq0004),(ce2667,cq0034),(ce3620,cq0028),(ce2669,cq0039),(ce3987,cq0028),(ce3621,cq0012),(ce2676,cq0012),(ce3988,cq0039),(ce3672,cq0036),(ce1517,cq0016)]

private def clearedChunk0623 : Poly :=
  [(ce3673,cq0041),(ce1518,cq0018),(ce3674,cq0012),(ce3989,cq0024),(ce3676,cq0015),(ce1336,cq0113),(ce3677,cq0028),(ce1045,cq0121),(ce1464,cq0127),(ce3678,cq0006),(ce1519,cq0059),(ce3679,cq0049),(ce3990,cq0016),(ce1280,cq0032),(ce1339,cq0476),(ce3684,cq0055),(ce1053,cq0553),(ce1465,cq0109),(ce3686,cq0015),(ce1520,cq0125),(ce3688,cq0036),(ce3991,cq0019),(ce1284,cq0185),(ce1342,cq0185),(ce3693,cq0124),(ce1061,cq0170),(ce1466,cq0069),(ce3695,cq0018),(ce1795,cq0089),(ce3697,cq0012),(ce3992,cq0016),(ce1288,cq0290),(ce3702,cq0124),(ce1798,cq0171),(ce3704,cq0036),(ce3705,cq0015),(ce3993,cq0067),(ce3707,cq0039),(ce3994,cq0024),(ce3711,cq0185),(ce3713,cq0121),(ce3714,cq0055),(ce3995,cq0058),(ce3716,cq0025),(ce3717,cq0006),(ce3996,cq0015),(ce3719,cq0007),(ce3722,cq0032),(ce3724,cq0055),(ce3725,cq0028),(ce3997,cq0039),(ce3727,cq0015),(ce3731,cq0015),(ce3998,cq0028),(ce3762,cq0012),(ce3999,cq0039),(ce3763,cq0039),(ce4000,cq0012),(ce3764,cq0005),(ce4001,cq0004),(ce3767,cq0034),(ce1808,cq0037),(ce3769,cq0035),(ce4002,cq0023)]

private def clearedChunk0624 : Poly :=
  [(ce3771,cq0012),(ce4003,cq0039),(ce3775,cq0117),(ce1812,cq0104),(ce3777,cq0055),(ce4004,cq0029),(ce3779,cq0017),(ce4005,cq0013),(ce3783,cq0113),(ce1815,cq0124),(ce3785,cq0055),(ce4006,cq0029),(ce3787,cq0012),(ce4007,cq0039),(ce3791,cq0117),(ce4008,cq0104),(ce3793,cq0035),(ce4009,cq0023),(ce3795,cq0005),(ce4010,cq0004),(ce3799,cq0034),(ce4011,cq0037),(ce3801,cq0039),(ce4012,cq0012),(ce3806,cq0012),(ce4013,cq0039)]

private def clearedChunk0625 : Poly :=
  [(ce4014,cq0005),(ce4015,cq0004),(ce4016,cq0003),(ce4017,cq0012),(ce4018,cq0039),(ce4019,cq0005),(ce4020,cq0017),(ce4021,cq0013),(ce4022,cq0010),(ce4023,cq0012),(ce4024,cq0039),(ce4025,cq0005),(ce4026,cq0005),(ce4027,cq0004),(ce4028,cq0003),(ce4029,cq0006),(ce4030,cq0007),(ce4031,cq0002),(ce4032,cq0079),(ce1487,cq0015),(ce4033,cq0105),(ce4034,cq0028),(ce4035,cq0512),(ce4036,cq0006),(ce1303,cq0007),(ce1402,cq0034),(ce1488,cq0018),(ce4037,cq0687),(ce4038,cq0016),(ce4039,cq0079),(ce4040,cq0014),(ce1304,cq0028),(ce1403,cq0132),(ce1489,cq0015),(ce4041,cq0044),(ce4042,cq0028),(ce4043,cq0153),(ce4044,cq0006),(ce1305,cq0016),(ce1404,cq0067),(ce4045,cq0006),(ce4046,cq0150),(ce4047,cq0007),(ce4048,cq0079),(ce4049,cq0002),(ce4050,cq0028),(ce4051,cq0141),(ce4052,cq0102),(ce4053,cq0512),(ce4054,cq0007),(ce4055,cq0012),(ce4056,cq0008),(ce4057,cq0005),(ce4058,cq0004),(ce4059,cq0003),(ce4060,cq0053),(ce1495,cq0012),(ce4061,cq0097),(ce4062,cq0039),(ce4063,cq0146),(ce4064,cq0005),(ce1310,cq0039),(ce3920,cq0053),(ce1412,cq0032)]

private def clearedChunk0626 : Poly :=
  [(ce3921,cq0097),(ce0880,cq0017),(ce4065,cq0143),(ce3922,cq0146),(ce4066,cq0013),(ce4067,cq0053),(ce4068,cq0010),(ce1311,cq0028),(ce0692,cq0041),(ce1413,cq0059),(ce1414,cq0135),(ce3923,cq0180),(ce0884,cq0012),(ce4069,cq0060),(ce3924,cq0053),(ce4070,cq0039),(ce4071,cq0128),(ce4072,cq0005),(ce1312,cq0044),(ce0697,cq0037),(ce1415,cq0918),(ce1416,cq0122),(ce3925,cq0294),(ce0886,cq0005),(ce4073,cq0133),(ce3926,cq0128),(ce4074,cq0004),(ce4075,cq0053),(ce4076,cq0003),(ce1313,cq0121),(ce0703,cq0041),(ce1417,cq0220),(ce4077,cq0085),(ce3927,cq0064),(ce4078,cq0076),(ce3928,cq0053),(ce4079,cq0146),(ce1418,cq0069),(ce4080,cq0039),(ce3929,cq0135),(ce4081,cq0015),(ce3930,cq0026),(ce4082,cq0024),(ce3931,cq0146),(ce3955,cq0037),(ce3956,cq0025),(ce3957,cq0013),(ce4083,cq0039),(ce4084,cq0014),(ce4085,cq0079),(ce4086,cq0105),(ce4087,cq0512),(ce1500,cq0007),(ce3934,cq0023),(ce1501,cq0034),(ce3935,cq0035),(ce4088,cq0687),(ce3936,cq0079),(ce4089,cq0079),(ce1316,cq0041),(ce3433,cq0053),(ce0711,cq0028),(ce1427,cq0073),(ce3434,cq0097)]

private def clearedChunk0627 : Poly :=
  [(ce0918,cq0132),(ce3937,cq0187),(ce3435,cq0146),(ce4090,cq0044),(ce3938,cq0023),(ce4091,cq0153),(ce1202,cq0016),(ce0712,cq0060),(ce1428,cq0108),(ce0713,cq0016),(ce1429,cq0919),(ce3436,cq0167),(ce0922,cq0067),(ce3939,cq0251),(ce3437,cq0053),(ce4092,cq0150),(ce3940,cq0087),(ce4093,cq0079),(ce1204,cq0104),(ce0717,cq0116),(ce1430,cq0920),(ce0718,cq0028),(ce1431,cq0521),(ce3438,cq0084),(ce0926,cq0141),(ce3941,cq0328),(ce3439,cq0128),(ce4094,cq0102),(ce3942,cq0023),(ce4095,cq0512),(ce1206,cq0842),(ce0724,cq0160),(ce1432,cq0341),(ce0927,cq0007),(ce3943,cq0771),(ce3440,cq0163),(ce4096,cq0012),(ce3944,cq0127),(ce3441,cq0053),(ce4097,cq0008),(ce3945,cq0079),(ce1433,cq0116),(ce3960,cq0077),(ce3442,cq0290),(ce3961,cq0059),(ce3443,cq0180),(ce3962,cq0016),(ce3444,cq0146),(ce3963,cq0060),(ce4098,cq0028),(ce3946,cq0117),(ce4099,cq0017),(ce3947,cq0043),(ce3964,cq0035),(ce3965,cq0020),(ce4100,cq0007),(ce4101,cq0053),(ce4102,cq0097),(ce4103,cq0146),(ce1506,cq0028),(ce3497,cq0023),(ce1507,cq0059),(ce3498,cq0035),(ce3967,cq0180)]

private def clearedChunk0628 : Poly :=
  [(ce3499,cq0079),(ce4104,cq0053),(ce1318,cq0037),(ce3501,cq0079),(ce0734,cq0044),(ce1443,cq0186),(ce3502,cq0105),(ce0962,cq0918),(ce3503,cq0561),(ce3504,cq0512),(ce3968,cq0294),(ce3505,cq0023),(ce4105,cq0128),(ce1230,cq0028),(ce0735,cq0148),(ce1444,cq0051),(ce0736,cq0121),(ce1445,cq0921),(ce3506,cq0088),(ce0966,cq0220),(ce3507,cq0315),(ce3508,cq0079),(ce3969,cq0064),(ce3509,cq0087),(ce4106,cq0053),(ce1232,cq0022),(ce0740,cq0630),(ce1446,cq0922),(ce0741,cq0069),(ce1447,cq0923),(ce3510,cq0057),(ce0970,cq0135),(ce3511,cq0924),(ce3512,cq0153),(ce3970,cq0026),(ce3513,cq0023),(ce4107,cq0146),(ce1234,cq0171),(ce0747,cq0334),(ce1448,cq0476),(ce0973,cq0037),(ce3514,cq0226),(ce3515,cq0069),(ce3971,cq0025),(ce3516,cq0187),(ce3517,cq0079),(ce3972,cq0013),(ce3518,cq0079),(ce1449,cq0148),(ce3973,cq0277),(ce3519,cq0925),(ce4108,cq0039),(ce3949,cq0185),(ce3520,cq0150),(ce4109,cq0014),(ce3950,cq0019),(ce3521,cq0512),(ce3522,cq0124),(ce3974,cq0055),(ce3523,cq0075),(ce3975,cq0042),(ce3524,cq0013),(ce3976,cq0050),(ce4110,cq0039)]

private def clearedChunk0629 : Poly :=
  [(ce3951,cq0020),(ce3977,cq0039),(ce4111,cq0053),(ce4112,cq0097),(ce4113,cq0146),(ce1514,cq0016),(ce3589,cq0053),(ce1515,cq0108),(ce3590,cq0097),(ce3978,cq0167),(ce3591,cq0146),(ce4114,cq0053),(ce1333,cq0041),(ce3593,cq0005),(ce0761,cq0104),(ce1456,cq0083),(ce3594,cq0004),(ce1016,cq0920),(ce3595,cq0030),(ce3596,cq0003),(ce3979,cq0084),(ce3597,cq0053),(ce4115,cq0128),(ce1255,cq0007),(ce1019,cq0126),(ce1457,cq0015),(ce0767,cq0842),(ce1458,cq0477),(ce3598,cq0131),(ce1022,cq0341),(ce3599,cq0173),(ce3600,cq0005),(ce3980,cq0163),(ce3601,cq0128),(ce4116,cq0053),(ce1260,cq0016),(ce1025,cq0207),(ce1459,cq0137),(ce0773,cq0116),(ce1460,cq0691),(ce3602,cq0016),(ce1028,cq0290),(ce3603,cq0160),(ce3604,cq0010),(ce3981,cq0180),(ce3605,cq0053),(ce4117,cq0146),(ce1265,cq0092),(ce1030,cq0291),(ce1461,cq0029),(ce1032,cq0060),(ce3606,cq0926),(ce3607,cq0040),(ce3982,cq0117),(ce3608,cq0133),(ce3609,cq0005),(ce3983,cq0043),(ce3610,cq0146),(ce1462,cq0055),(ce3611,cq0170),(ce3612,cq0927),(ce3984,cq0035),(ce3613,cq0125),(ce3614,cq0081)]

private def clearedChunk0630 : Poly :=
  [(ce3985,cq0020),(ce3615,cq0016),(ce3616,cq0003),(ce3617,cq0092),(ce3986,cq0069),(ce3618,cq0036),(ce4118,cq0007),(ce3952,cq0042),(ce3619,cq0008),(ce3620,cq0016),(ce3987,cq0028),(ce3621,cq0014),(ce3988,cq0007),(ce4119,cq0079),(ce4120,cq0105),(ce4121,cq0512),(ce1517,cq0028),(ce3673,cq0006),(ce1518,cq0051),(ce3674,cq0007),(ce3989,cq0088),(ce3675,cq0002),(ce4122,cq0079),(ce1336,cq0039),(ce1045,cq0022),(ce1464,cq0036),(ce1519,cq0922),(ce3679,cq0102),(ce3990,cq0057),(ce3681,cq0006),(ce4123,cq0153),(ce1339,cq0037),(ce1053,cq0171),(ce1465,cq0172),(ce1520,cq0476),(ce3688,cq0037),(ce3991,cq0069),(ce3690,cq0014),(ce4124,cq0079),(ce1342,cq0104),(ce1061,cq0148),(ce1466,cq0113),(ce1795,cq0925),(ce3697,cq0088),(ce3992,cq0150),(ce3699,cq0006),(ce4125,cq0512),(ce1467,cq0124),(ce1798,cq0124),(ce3704,cq0115),(ce3993,cq0075),(ce3707,cq0100),(ce3994,cq0013),(ce3709,cq0002),(ce3713,cq0104),(ce3995,cq0050),(ce3716,cq0021),(ce3996,cq0020),(ce3719,cq0024),(ce3724,cq0037),(ce3997,cq0039),(ce3727,cq0017),(ce3998,cq0039),(ce4126,cq0005)]

private def clearedChunk0631 : Poly :=
  [(ce4127,cq0004),(ce4128,cq0003),(ce3999,cq0007),(ce4000,cq0015),(ce4001,cq0131),(ce4129,cq0005),(ce1808,cq0016),(ce4002,cq0137),(ce4003,cq0016),(ce4130,cq0010),(ce1812,cq0092),(ce4004,cq0029),(ce4005,cq0040),(ce4131,cq0005),(ce1815,cq0055),(ce4006,cq0927),(ce4007,cq0081),(ce4132,cq0003),(ce4008,cq0092),(ce4009,cq0036),(ce4010,cq0008),(ce4011,cq0016),(ce4012,cq0014),(ce4013,cq0007)]

private def clearedChunk0632 : Poly :=
  [(ce4133,cq0006),(ce4134,cq0007),(ce4135,cq0002),(ce4136,cq0015),(ce4137,cq0028),(ce4138,cq0006),(ce4139,cq0018),(ce4140,cq0016),(ce4141,cq0014),(ce4142,cq0015),(ce4143,cq0028),(ce4144,cq0006),(ce4145,cq0006),(ce4146,cq0007),(ce4147,cq0002),(ce4148,cq0012),(ce4032,cq0039),(ce4033,cq0005),(ce2298,cq0053),(ce1303,cq0049),(ce2300,cq0097),(ce1402,cq0100),(ce2302,cq0146),(ce4037,cq0098),(ce2310,cq0067),(ce1304,cq0036),(ce2312,cq0090),(ce1403,cq0041),(ce2314,cq0053),(ce4041,cq0012),(ce2322,cq0056),(ce1305,cq0012),(ce2324,cq0127),(ce1404,cq0039),(ce2326,cq0128),(ce4046,cq0005),(ce2334,cq0108),(ce4050,cq0039),(ce2336,cq0030),(ce4051,cq0012),(ce2338,cq0053),(ce4052,cq0004),(ce3953,cq0082),(ce4054,cq0007),(ce3917,cq0019),(ce4055,cq0006),(ce3918,cq0146),(ce4056,cq0001),(ce4149,cq0012),(ce4150,cq0007),(ce4151,cq0006),(ce4060,cq0007),(ce4061,cq0002),(ce3954,cq0023),(ce1310,cq0012),(ce3920,cq0035),(ce1412,cq0039),(ce3921,cq0079),(ce4065,cq0005),(ce2366,cq0023),(ce1311,cq0113),(ce2368,cq0035),(ce0692,cq0039),(ce1413,cq0064)]

private def clearedChunk0633 : Poly :=
  [(ce2370,cq0079),(ce1414,cq0012),(ce3923,cq0042),(ce4069,cq0004),(ce1192,cq0089),(ce1312,cq0184),(ce2379,cq0126),(ce0697,cq0041),(ce1415,cq0928),(ce2381,cq0023),(ce1416,cq0036),(ce3925,cq0031),(ce4073,cq0039),(ce1193,cq0929),(ce1313,cq0108),(ce2390,cq0328),(ce0703,cq0100),(ce1417,cq0077),(ce2392,cq0087),(ce4077,cq0049),(ce3927,cq0015),(ce4078,cq0054),(ce1194,cq0771),(ce1418,cq0039),(ce2401,cq0116),(ce4080,cq0039),(ce3929,cq0015),(ce2403,cq0023),(ce4081,cq0012),(ce3930,cq0024),(ce4082,cq0004),(ce2412,cq0089),(ce3955,cq0041),(ce2414,cq0030),(ce3956,cq0018),(ce2416,cq0079),(ce3957,cq0007),(ce3958,cq0034),(ce4083,cq0039),(ce3932,cq0028),(ce4084,cq0006),(ce4152,cq0006),(ce3959,cq0053),(ce1500,cq0007),(ce3934,cq0097),(ce1501,cq0006),(ce3935,cq0146),(ce4088,cq0001),(ce3432,cq0029),(ce1316,cq0025),(ce3433,cq0055),(ce0711,cq0028),(ce1427,cq0088),(ce3434,cq0053),(ce0918,cq0015),(ce3937,cq0017),(ce4090,cq0007),(ce2441,cq0023),(ce1202,cq0704),(ce2443,cq0035),(ce0712,cq0012),(ce1428,cq0930),(ce2445,cq0079),(ce0713,cq0016)]

private def clearedChunk0634 : Poly :=
  [(ce3436,cq0931),(ce0922,cq0018),(ce3939,cq0004),(ce4092,cq0024),(ce1203,cq0125),(ce1204,cq0932),(ce2454,cq0187),(ce0717,cq0121),(ce1430,cq0374),(ce2456,cq0023),(ce0718,cq0028),(ce1431,cq0117),(ce3438,cq0032),(ce0926,cq0015),(ce3941,cq0100),(ce4094,cq0007),(ce1205,cq0933),(ce1206,cq0926),(ce2465,cq0251),(ce0724,cq0086),(ce1432,cq0170),(ce2467,cq0087),(ce0927,cq0007),(ce3943,cq0115),(ce3440,cq0031),(ce4096,cq0006),(ce3944,cq0934),(ce4097,cq0001),(ce1207,cq0935),(ce1433,cq0108),(ce2476,cq0328),(ce3960,cq0022),(ce3442,cq0035),(ce2478,cq0023),(ce3961,cq0087),(ce3443,cq0007),(ce3962,cq0039),(ce2486,cq0476),(ce3963,cq0037),(ce2488,cq0127),(ce4098,cq0028),(ce3946,cq0023),(ce2490,cq0079),(ce4099,cq0012),(ce3947,cq0024),(ce2497,cq0032),(ce3964,cq0041),(ce2499,cq0016),(ce3965,cq0017),(ce3966,cq0017),(ce4100,cq0007),(ce3496,cq0023),(ce1506,cq0028),(ce3497,cq0035),(ce1507,cq0015),(ce3498,cq0079),(ce3967,cq0007),(ce3500,cq0029),(ce1318,cq0083),(ce3501,cq0055),(ce0734,cq0044),(ce1443,cq0121),(ce3502,cq0053),(ce0962,cq0068)]

private def clearedChunk0635 : Poly :=
  [(ce3503,cq0049),(ce3968,cq0028),(ce2523,cq0053),(ce1230,cq0208),(ce2525,cq0097),(ce0735,cq0169),(ce1444,cq0748),(ce2527,cq0146),(ce0736,cq0121),(ce1445,cq0022),(ce3506,cq0052),(ce0966,cq0059),(ce3507,cq0017),(ce3969,cq0016),(ce1231,cq0059),(ce1232,cq0576),(ce2536,cq0077),(ce0740,cq0104),(ce1446,cq0936),(ce2538,cq0053),(ce0741,cq0069),(ce1447,cq0108),(ce3510,cq0075),(ce0970,cq0067),(ce3511,cq0041),(ce3970,cq0028),(ce1233,cq0569),(ce1234,cq0873),(ce2547,cq0187),(ce0747,cq0170),(ce1448,cq0915),(ce2549,cq0128),(ce0973,cq0037),(ce3514,cq0184),(ce3515,cq0025),(ce3971,cq0036),(ce3516,cq0080),(ce3972,cq0007),(ce1235,cq0290),(ce1449,cq0771),(ce2558,cq0126),(ce3973,cq0148),(ce3519,cq0127),(ce2560,cq0053),(ce4108,cq0039),(ce3949,cq0108),(ce3520,cq0006),(ce4109,cq0006),(ce3950,cq0013),(ce2568,cq0161),(ce3522,cq0036),(ce2570,cq0090),(ce3974,cq0046),(ce3523,cq0015),(ce2572,cq0146),(ce3975,cq0018),(ce3524,cq0007),(ce2579,cq0029),(ce3976,cq0041),(ce2581,cq0028),(ce4110,cq0039),(ce3951,cq0017),(ce2588,cq0017),(ce3977,cq0039)]

private def clearedChunk0636 : Poly :=
  [(ce3588,cq0023),(ce1514,cq0016),(ce3589,cq0035),(ce1515,cq0018),(ce3590,cq0079),(ce3978,cq0024),(ce3592,cq0023),(ce1333,cq0122),(ce3593,cq0035),(ce0761,cq0104),(ce1456,cq0064),(ce3594,cq0079),(ce1016,cq0165),(ce3595,cq0036),(ce3979,cq0016),(ce2611,cq0006),(ce1255,cq0161),(ce2613,cq0007),(ce1019,cq0365),(ce1457,cq0163),(ce2615,cq0002),(ce0767,cq0842),(ce1458,cq0187),(ce3598,cq0937),(ce1022,cq0089),(ce3599,cq0049),(ce3980,cq0019),(ce1259,cq0018),(ce1260,cq0935),(ce2624,cq0097),(ce1025,cq0032),(ce1459,cq0938),(ce2626,cq0006),(ce0773,cq0116),(ce1460,cq0028),(ce3602,cq0025),(ce1028,cq0383),(ce3603,cq0039),(ce3981,cq0016),(ce1264,cq0087),(ce1265,cq0939),(ce2635,cq0035),(ce1030,cq0126),(ce1461,cq0940),(ce2637,cq0014),(ce1032,cq0060),(ce3606,cq0123),(ce3607,cq0033),(ce3982,cq0051),(ce3608,cq0102),(ce3983,cq0024),(ce1270,cq0029),(ce1462,cq0704),(ce2646,cq0035),(ce3611,cq0160),(ce3612,cq0121),(ce2648,cq0006),(ce3984,cq0035),(ce3613,cq0075),(ce3614,cq0014),(ce3985,cq0017),(ce3615,cq0039),(ce2656,cq0087),(ce3617,cq0172)]

private def clearedChunk0637 : Poly :=
  [(ce2658,cq0097),(ce3986,cq0188),(ce3618,cq0013),(ce2660,cq0002),(ce4118,cq0007),(ce3952,cq0018),(ce3619,cq0001),(ce2667,cq0018),(ce2669,cq0007),(ce3987,cq0028),(ce3621,cq0006),(ce2676,cq0006),(ce3988,cq0007),(ce3672,cq0053),(ce1517,cq0028),(ce3673,cq0097),(ce1518,cq0015),(ce3674,cq0146),(ce3989,cq0007),(ce3676,cq0012),(ce1336,cq0075),(ce3677,cq0039),(ce1045,cq0022),(ce1464,cq0022),(ce3678,cq0005),(ce1519,cq0052),(ce3679,cq0020),(ce3990,cq0028),(ce1280,cq0034),(ce1339,cq0941),(ce3684,cq0035),(ce1053,cq0171),(ce1465,cq0060),(ce3686,cq0012),(ce1520,cq0083),(ce3688,cq0095),(ce3991,cq0016),(ce1284,cq0117),(ce1342,cq0070),(ce3693,cq0055),(ce1061,cq0148),(ce1466,cq0077),(ce3695,cq0017),(ce1795,cq0123),(ce3697,cq0012),(ce3992,cq0028),(ce1288,cq0113),(ce1467,cq0087),(ce3702,cq0055),(ce1798,cq0124),(ce3704,cq0007),(ce3705,cq0012),(ce3993,cq0021),(ce3707,cq0008),(ce3994,cq0007),(ce3711,cq0117),(ce3713,cq0035),(ce3714,cq0035),(ce3995,cq0050),(ce3716,cq0018),(ce3717,cq0005),(ce3996,cq0017),(ce3719,cq0004),(ce3722,cq0034)]

private def clearedChunk0638 : Poly :=
  [(ce3724,cq0019),(ce3725,cq0039),(ce3997,cq0039),(ce3727,cq0012),(ce3731,cq0012),(ce3998,cq0039),(ce3762,cq0006),(ce3999,cq0007),(ce3763,cq0007),(ce4000,cq0006),(ce3764,cq0002),(ce4001,cq0001),(ce3767,cq0018),(ce1808,cq0016),(ce3769,cq0097),(ce4002,cq0053),(ce3771,cq0006),(ce4003,cq0007),(ce3775,cq0087),(ce1812,cq0092),(ce3777,cq0035),(ce4004,cq0023),(ce3779,cq0014),(ce4005,cq0024),(ce3783,cq0029),(ce1815,cq0055),(ce3785,cq0035),(ce4006,cq0023),(ce3787,cq0006),(ce4007,cq0007),(ce3791,cq0087),(ce4008,cq0092),(ce3793,cq0097),(ce4009,cq0053),(ce3795,cq0002),(ce4010,cq0001),(ce3799,cq0018),(ce4011,cq0016),(ce3801,cq0007),(ce4012,cq0006),(ce3806,cq0006),(ce4013,cq0007)]

private def clearedChunk0639 : Poly :=
  [(ce2298,cq0006),(ce2300,cq0007),(ce2302,cq0002),(ce2310,cq0015),(ce2312,cq0028),(ce2314,cq0006),(ce2322,cq0018),(ce2324,cq0016),(ce2326,cq0014),(ce2334,cq0015),(ce2336,cq0028),(ce2338,cq0006),(ce3953,cq0006),(ce3917,cq0007),(ce3918,cq0002),(ce3954,cq0012),(ce3920,cq0039),(ce3921,cq0005),(ce2366,cq0015),(ce1311,cq0049),(ce2368,cq0028),(ce1413,cq0100),(ce2370,cq0006),(ce3923,cq0098),(ce1192,cq0051),(ce1312,cq0036),(ce2379,cq0026),(ce1415,cq0041),(ce2381,cq0015),(ce3925,cq0012),(ce1193,cq0108),(ce1313,cq0012),(ce2390,cq0069),(ce1417,cq0039),(ce2392,cq0018),(ce3927,cq0005),(ce1194,cq0059),(ce1418,cq0039),(ce2401,cq0022),(ce3929,cq0012),(ce2403,cq0015),(ce3930,cq0004),(ce2412,cq0034),(ce3955,cq0007),(ce2414,cq0041),(ce3956,cq0006),(ce2416,cq0006),(ce3957,cq0001),(ce3958,cq0012),(ce3932,cq0007),(ce3959,cq0006),(ce3934,cq0007),(ce3935,cq0002),(ce3432,cq0036),(ce1316,cq0012),(ce3433,cq0041),(ce1427,cq0039),(ce3434,cq0012),(ce3937,cq0005),(ce2441,cq0018),(ce1202,cq0169),(ce2443,cq0016),(ce0712,cq0039),(ce1428,cq0074)]

private def clearedChunk0640 : Poly :=
  [(ce2445,cq0014),(ce1429,cq0012),(ce3436,cq0942),(ce3939,cq0004),(ce1203,cq0117),(ce1204,cq0070),(ce2454,cq0057),(ce0717,cq0041),(ce1430,cq0086),(ce2456,cq0018),(ce1431,cq0036),(ce3438,cq0042),(ce3941,cq0039),(ce1205,cq0144),(ce1206,cq0117),(ce2465,cq0084),(ce0724,cq0100),(ce1432,cq0022),(ce2467,cq0042),(ce3943,cq0049),(ce3440,cq0038),(ce3944,cq0054),(ce1207,cq0186),(ce2476,cq0294),(ce3960,cq0039),(ce3442,cq0012),(ce2478,cq0018),(ce3961,cq0012),(ce3443,cq0007),(ce3962,cq0004),(ce2486,cq0083),(ce3963,cq0100),(ce2488,cq0044),(ce3946,cq0053),(ce2490,cq0014),(ce3947,cq0008),(ce2497,cq0023),(ce3964,cq0039),(ce2499,cq0013),(ce3965,cq0006),(ce3966,cq0006),(ce3496,cq0015),(ce1506,cq0007),(ce3497,cq0028),(ce1507,cq0006),(ce3498,cq0006),(ce3967,cq0001),(ce3500,cq0034),(ce1318,cq0034),(ce3501,cq0037),(ce0734,cq0028),(ce1443,cq0076),(ce3502,cq0017),(ce0962,cq0015),(ce3503,cq0079),(ce3968,cq0007),(ce2523,cq0015),(ce1230,cq0354),(ce2525,cq0028),(ce0735,cq0015),(ce1444,cq0928),(ce2527,cq0006),(ce0736,cq0016),(ce1445,cq0039)]

private def clearedChunk0641 : Poly :=
  [(ce3506,cq0943),(ce0966,cq0018),(ce3969,cq0024),(ce1231,cq0067),(ce1232,cq0717),(ce2536,cq0046),(ce0740,cq0077),(ce1446,cq0930),(ce2538,cq0015),(ce0741,cq0028),(ce1447,cq0067),(ce3510,cq0087),(ce0970,cq0015),(ce3511,cq0097),(ce3970,cq0007),(ce1233,cq0070),(ce1234,cq0929),(ce2547,cq0060),(ce0747,cq0060),(ce1448,cq0147),(ce2549,cq0018),(ce0973,cq0007),(ce3514,cq0059),(ce3515,cq0128),(ce3971,cq0006),(ce3516,cq0097),(ce3972,cq0001),(ce1235,cq0185),(ce1449,cq0108),(ce2558,cq0127),(ce3973,cq0055),(ce3519,cq0037),(ce2560,cq0015),(ce3949,cq0082),(ce3950,cq0024),(ce2568,cq0113),(ce3522,cq0097),(ce2570,cq0058),(ce3974,cq0028),(ce3523,cq0053),(ce2572,cq0006),(ce3975,cq0012),(ce3524,cq0008),(ce2579,cq0025),(ce3976,cq0016),(ce2581,cq0013),(ce3951,cq0012),(ce2588,cq0012),(ce3977,cq0007),(ce3588,cq0018),(ce1514,cq0013),(ce3589,cq0016),(ce1515,cq0017),(ce3590,cq0014),(ce3978,cq0008),(ce3592,cq0036),(ce1333,cq0032),(ce3593,cq0041),(ce0761,cq0050),(ce1456,cq0090),(ce3594,cq0012),(ce1016,cq0082),(ce3595,cq0020),(ce3979,cq0013)]

private def clearedChunk0642 : Poly :=
  [(ce2611,cq0006),(ce1255,cq0091),(ce2613,cq0007),(ce1019,cq0149),(ce1457,cq0136),(ce2615,cq0002),(ce0767,cq0030),(ce1458,cq0055),(ce3598,cq0166),(ce1022,cq0067),(ce3599,cq0017),(ce3980,cq0043),(ce1259,cq0018),(ce1260,cq0905),(ce2624,cq0097),(ce1025,cq0016),(ce1459,cq0594),(ce2626,cq0006),(ce0773,cq0077),(ce1460,cq0023),(ce3602,cq0031),(ce1028,cq0051),(ce3603,cq0013),(ce3981,cq0013),(ce1264,cq0087),(ce1265,cq0944),(ce2635,cq0035),(ce1030,cq0126),(ce1461,cq0147),(ce2637,cq0014),(ce1032,cq0076),(ce3606,cq0117),(ce3607,cq0027),(ce3982,cq0049),(ce3608,cq0043),(ce3983,cq0008),(ce1270,cq0029),(ce1462,cq0185),(ce2646,cq0035),(ce3611,cq0124),(ce3612,cq0022),(ce2648,cq0006),(ce3984,cq0039),(ce3613,cq0052),(ce3614,cq0006),(ce3985,cq0006),(ce3615,cq0024),(ce2656,cq0087),(ce3617,cq0082),(ce2658,cq0097),(ce3986,cq0092),(ce3618,cq0007),(ce2660,cq0002),(ce3952,cq0015),(ce3619,cq0001),(ce2667,cq0018),(ce3620,cq0039),(ce2669,cq0007),(ce3987,cq0039),(ce3621,cq0006),(ce2676,cq0006),(ce3988,cq0007),(ce3672,cq0015),(ce1517,cq0013)]

private def clearedChunk0643 : Poly :=
  [(ce3673,cq0028),(ce1518,cq0017),(ce3674,cq0006),(ce3989,cq0008),(ce3676,cq0012),(ce1336,cq0029),(ce3677,cq0039),(ce1045,cq0058),(ce1464,cq0026),(ce3678,cq0005),(ce1519,cq0025),(ce3679,cq0038),(ce3990,cq0013),(ce1280,cq0034),(ce1339,cq0056),(ce3684,cq0035),(ce1053,cq0156),(ce1465,cq0030),(ce3686,cq0012),(ce1520,cq0075),(ce3688,cq0015),(ce3991,cq0043),(ce1284,cq0117),(ce1342,cq0117),(ce3693,cq0055),(ce1061,cq0124),(ce1466,cq0050),(ce3695,cq0017),(ce1795,cq0032),(ce3697,cq0006),(ce3992,cq0013),(ce1288,cq0113),(ce3702,cq0055),(ce1798,cq0188),(ce3704,cq0015),(ce3705,cq0012),(ce3993,cq0031),(ce3707,cq0007),(ce3994,cq0008),(ce3711,cq0117),(ce3713,cq0058),(ce3714,cq0035),(ce3995,cq0041),(ce3716,cq0049),(ce3717,cq0005),(ce3996,cq0012),(ce3719,cq0004),(ce3722,cq0034),(ce3724,cq0035),(ce3725,cq0039),(ce3997,cq0007),(ce3727,cq0012),(ce3731,cq0012),(ce3998,cq0039),(ce3762,cq0006),(ce3999,cq0007),(ce3763,cq0007),(ce4000,cq0006),(ce3764,cq0002),(ce4001,cq0001),(ce3767,cq0018),(ce1808,cq0016),(ce3769,cq0097),(ce4002,cq0053)]

private def clearedChunk0644 : Poly :=
  [(ce3771,cq0006),(ce4003,cq0007),(ce3775,cq0087),(ce1812,cq0092),(ce3777,cq0035),(ce4004,cq0023),(ce3779,cq0014),(ce4005,cq0024),(ce3783,cq0029),(ce1815,cq0055),(ce3785,cq0035),(ce4006,cq0023),(ce3787,cq0006),(ce4007,cq0007),(ce3791,cq0087),(ce4008,cq0092),(ce3793,cq0097),(ce4009,cq0053),(ce3795,cq0002),(ce4010,cq0001),(ce3799,cq0018),(ce4011,cq0016),(ce3801,cq0007),(ce4012,cq0006),(ce3806,cq0006),(ce4013,cq0007)]

private def clearedChunk0645 : Poly :=
  [(ce4133,cq0007),(ce4134,cq0006),(ce4135,cq0001),(ce4136,cq0028),(ce4137,cq0015),(ce4138,cq0007),(ce4139,cq0016),(ce4140,cq0018),(ce4141,cq0024),(ce4142,cq0028),(ce4143,cq0015),(ce4144,cq0007),(ce4145,cq0007),(ce4146,cq0006),(ce4147,cq0001),(ce4148,cq0039),(ce4032,cq0012),(ce4033,cq0004),(ce2298,cq0028),(ce1303,cq0041),(ce2300,cq0015),(ce1402,cq0036),(ce2302,cq0007),(ce4037,cq0039),(ce2310,cq0044),(ce1304,cq0037),(ce2312,cq0068),(ce1403,cq0034),(ce2314,cq0028),(ce4041,cq0013),(ce2322,cq0121),(ce1305,cq0041),(ce2324,cq0059),(ce1404,cq0036),(ce2326,cq0016),(ce4046,cq0039),(ce2334,cq0069),(ce4050,cq0039),(ce2336,cq0067),(ce4051,cq0012),(ce2338,cq0028),(ce4052,cq0004),(ce3953,cq0037),(ce3917,cq0036),(ce3918,cq0007),(ce4149,cq0039),(ce4150,cq0006),(ce4151,cq0007),(ce4060,cq0006),(ce4061,cq0001),(ce3954,cq0041),(ce1310,cq0028),(ce3920,cq0036),(ce1412,cq0015),(ce3921,cq0039),(ce4065,cq0007),(ce2366,cq0016),(ce1311,cq0060),(ce2368,cq0018),(ce0692,cq0016),(ce1413,cq0123),(ce2370,cq0024),(ce1414,cq0018),(ce3923,cq0041)]

private def clearedChunk0646 : Poly :=
  [(ce4069,cq0024),(ce1192,cq0104),(ce1312,cq0116),(ce2379,cq0165),(ce0697,cq0028),(ce1415,cq0073),(ce2381,cq0016),(ce1416,cq0015),(ce3925,cq0037),(ce4073,cq0007),(ce1193,cq0842),(ce1313,cq0160),(ce2390,cq0089),(ce0703,cq0007),(ce1417,cq0122),(ce2392,cq0019),(ce4077,cq0006),(ce3927,cq0041),(ce4078,cq0001),(ce1194,cq0116),(ce1418,cq0077),(ce2401,cq0383),(ce3929,cq0021),(ce2403,cq0016),(ce3930,cq0039),(ce2412,cq0060),(ce3955,cq0028),(ce2414,cq0051),(ce3956,cq0012),(ce2416,cq0024),(ce3958,cq0035),(ce3932,cq0017),(ce4152,cq0007),(ce3959,cq0028),(ce3934,cq0015),(ce3935,cq0007),(ce3432,cq0037),(ce1316,cq0044),(ce3433,cq0034),(ce1427,cq0068),(ce3434,cq0013),(ce3937,cq0028),(ce2441,cq0028),(ce1202,cq0148),(ce2443,cq0015),(ce0712,cq0121),(ce1428,cq0183),(ce2445,cq0007),(ce1429,cq0059),(ce3436,cq0037),(ce3939,cq0016),(ce1203,cq0022),(ce1204,cq0630),(ce2454,cq0052),(ce0717,cq0069),(ce1430,cq0189),(ce2456,cq0028),(ce1431,cq0067),(ce3438,cq0044),(ce3941,cq0028),(ce1205,cq0171),(ce1206,cq0334),(ce2465,cq0083),(ce0724,cq0037)]

private def clearedChunk0647 : Poly :=
  [(ce1432,cq0202),(ce2467,cq0016),(ce3943,cq0036),(ce3440,cq0037),(ce3944,cq0007),(ce1207,cq0148),(ce1433,cq0277),(ce2476,cq0123),(ce3960,cq0039),(ce3442,cq0083),(ce2478,cq0028),(ce3961,cq0006),(ce3443,cq0013),(ce2486,cq0124),(ce3963,cq0055),(ce2488,cq0021),(ce3946,cq0018),(ce2490,cq0007),(ce2497,cq0050),(ce3964,cq0039),(ce2499,cq0017),(ce3966,cq0039),(ce3496,cq0016),(ce3497,cq0018),(ce3498,cq0024),(ce3500,cq0041),(ce1318,cq0104),(ce3501,cq0036),(ce1443,cq0165),(ce3502,cq0039),(ce3503,cq0016),(ce2523,cq0007),(ce1230,cq0126),(ce2525,cq0006),(ce0735,cq0842),(ce1444,cq0056),(ce2527,cq0001),(ce1445,cq0089),(ce3506,cq0041),(ce3507,cq0019),(ce1231,cq0016),(ce1232,cq0207),(ce2536,cq0053),(ce0740,cq0116),(ce1446,cq0318),(ce2538,cq0007),(ce1447,cq0383),(ce3510,cq0037),(ce3511,cq0016),(ce1233,cq0092),(ce1234,cq0291),(ce2547,cq0023),(ce0747,cq0060),(ce1448,cq0393),(ce2549,cq0024),(ce3514,cq0051),(ce3515,cq0041),(ce3516,cq0024),(ce1235,cq0055),(ce1449,cq0170),(ce2558,cq0023),(ce3973,cq0035),(ce3519,cq0108),(ce2560,cq0007)]

private def clearedChunk0648 : Poly :=
  [(ce3949,cq0017),(ce3520,cq0039),(ce2568,cq0092),(ce3522,cq0069),(ce2570,cq0053),(ce3974,cq0007),(ce3523,cq0018),(ce2572,cq0001),(ce2579,cq0016),(ce3976,cq0028),(ce2581,cq0006),(ce2588,cq0007),(ce3588,cq0028),(ce3589,cq0015),(ce3590,cq0007),(ce3592,cq0039),(ce1333,cq0022),(ce3593,cq0012),(ce1456,cq0052),(ce3594,cq0004),(ce3595,cq0028),(ce1255,cq0037),(ce1019,cq0171),(ce1457,cq0023),(ce1458,cq0083),(ce3598,cq0039),(ce3599,cq0016),(ce1260,cq0104),(ce1025,cq0148),(ce1459,cq0029),(ce1460,cq0123),(ce3602,cq0013),(ce3603,cq0028),(ce1265,cq0124),(ce1030,cq0124),(ce1461,cq0029),(ce3606,cq0021),(ce3607,cq0039),(ce3608,cq0007),(ce1462,cq0104),(ce3611,cq0050),(ce3612,cq0023),(ce3613,cq0017),(ce3614,cq0004),(ce3617,cq0037),(ce3986,cq0039),(ce3618,cq0012),(ce3620,cq0039),(ce3672,cq0007),(ce3673,cq0006),(ce3674,cq0001),(ce1336,cq0016),(ce1464,cq0053),(ce3679,cq0007),(ce1339,cq0092),(ce1465,cq0023),(ce3688,cq0024),(ce1342,cq0055),(ce1466,cq0023),(ce3697,cq0007),(ce1467,cq0092),(ce3704,cq0053),(ce3707,cq0001),(ce3713,cq0016)]

private def clearedChunk0649 : Poly :=
  [(ce3716,cq0006),(ce3724,cq0007)]

private def clearedChunk0650 : Poly :=
  [(ce4014,cq0006),(ce4015,cq0007),(ce4016,cq0002),(ce4017,cq0015),(ce4018,cq0028),(ce4019,cq0006),(ce4020,cq0018),(ce4021,cq0016),(ce4022,cq0014),(ce4023,cq0015),(ce4024,cq0028),(ce4025,cq0006),(ce4026,cq0006),(ce4027,cq0007),(ce4028,cq0002),(ce4029,cq0012),(ce4030,cq0039),(ce4031,cq0005),(ce4032,cq0053),(ce1487,cq0036),(ce4033,cq0097),(ce4034,cq0041),(ce4035,cq0146),(ce4036,cq0012),(ce1303,cq0007),(ce1402,cq0132),(ce1488,cq0034),(ce4037,cq0945),(ce4038,cq0037),(ce4039,cq0053),(ce4040,cq0017),(ce1304,cq0028),(ce1403,cq0383),(ce1489,cq0036),(ce4041,cq0156),(ce4042,cq0041),(ce4043,cq0128),(ce4044,cq0012),(ce1305,cq0016),(ce1404,cq0056),(ce4045,cq0012),(ce4046,cq0602),(ce4047,cq0039),(ce4048,cq0053),(ce4049,cq0005),(ce4050,cq0028),(ce4051,cq0068),(ce4052,cq0035),(ce4053,cq0146),(ce4054,cq0007),(ce4055,cq0017),(ce4056,cq0106),(ce4057,cq0006),(ce4058,cq0007),(ce4059,cq0002),(ce4060,cq0023),(ce1495,cq0015),(ce4061,cq0035),(ce4062,cq0028),(ce4063,cq0079),(ce4064,cq0006),(ce1310,cq0039),(ce3920,cq0023),(ce1412,cq0135)]

private def clearedChunk0651 : Poly :=
  [(ce3921,cq0035),(ce0880,cq0018),(ce4065,cq0946),(ce3922,cq0079),(ce4066,cq0016),(ce4067,cq0023),(ce4068,cq0014),(ce1311,cq0028),(ce0692,cq0041),(ce1413,cq0125),(ce1414,cq0202),(ce3923,cq0062),(ce0884,cq0015),(ce4069,cq0553),(ce3924,cq0023),(ce4070,cq0028),(ce4071,cq0087),(ce4072,cq0006),(ce1312,cq0044),(ce0697,cq0037),(ce1415,cq0341),(ce1416,cq0476),(ce3925,cq0170),(ce0886,cq0006),(ce4073,cq0286),(ce3926,cq0087),(ce4074,cq0007),(ce4075,cq0023),(ce4076,cq0002),(ce1313,cq0121),(ce0703,cq0041),(ce1417,cq0288),(ce4077,cq0123),(ce3927,cq0553),(ce4078,cq0055),(ce3928,cq0023),(ce4079,cq0079),(ce1418,cq0069),(ce4080,cq0039),(ce3929,cq0254),(ce4081,cq0018),(ce3930,cq0104),(ce4082,cq0105),(ce3931,cq0079),(ce3955,cq0037),(ce3956,cq0029),(ce3957,cq0097),(ce4083,cq0039),(ce4084,cq0012),(ce4085,cq0053),(ce4086,cq0097),(ce4087,cq0146),(ce1500,cq0007),(ce3934,cq0029),(ce1501,cq0132),(ce3935,cq0055),(ce4088,cq0945),(ce3936,cq0053),(ce4089,cq0053),(ce1316,cq0041),(ce3433,cq0023),(ce0711,cq0028),(ce1427,cq0302),(ce3434,cq0035)]

private def clearedChunk0652 : Poly :=
  [(ce0918,cq0383),(ce3937,cq0703),(ce3435,cq0079),(ce4090,cq0156),(ce3938,cq0029),(ce4091,cq0128),(ce1202,cq0016),(ce0712,cq0060),(ce1428,cq0184),(ce0713,cq0016),(ce1429,cq0923),(ce3436,cq0947),(ce0922,cq0056),(ce3939,cq0292),(ce3437,cq0023),(ce4092,cq0602),(ce3940,cq0117),(ce4093,cq0053),(ce1204,cq0104),(ce0717,cq0116),(ce1430,cq0948),(ce0718,cq0028),(ce1431,cq0510),(ce3438,cq0703),(ce0926,cq0068),(ce3941,cq0575),(ce3439,cq0087),(ce4094,cq0035),(ce3942,cq0029),(ce4095,cq0146),(ce1206,cq0842),(ce0724,cq0160),(ce1432,cq0552),(ce0927,cq0007),(ce3943,cq0345),(ce3440,cq0949),(ce4096,cq0017),(ce3944,cq0148),(ce3441,cq0023),(ce4097,cq0106),(ce3945,cq0053),(ce1433,cq0116),(ce3960,cq0077),(ce3442,cq0384),(ce3961,cq0113),(ce3443,cq0124),(ce3962,cq0035),(ce3444,cq0079),(ce3963,cq0060),(ce4098,cq0028),(ce3946,cq0383),(ce4099,cq0015),(ce3947,cq0048),(ce3964,cq0035),(ce3965,cq0018),(ce4100,cq0007),(ce4101,cq0023),(ce4102,cq0035),(ce4103,cq0079),(ce1506,cq0028),(ce3497,cq0029),(ce1507,cq0125),(ce3498,cq0055),(ce3967,cq0062)]

private def clearedChunk0653 : Poly :=
  [(ce3499,cq0053),(ce4104,cq0023),(ce1318,cq0037),(ce3501,cq0053),(ce0734,cq0044),(ce1443,cq0950),(ce3502,cq0097),(ce0962,cq0341),(ce3503,cq0951),(ce3504,cq0146),(ce3968,cq0170),(ce3505,cq0029),(ce4105,cq0087),(ce1230,cq0028),(ce0735,cq0148),(ce1444,cq0108),(ce0736,cq0121),(ce1445,cq0952),(ce3506,cq0188),(ce0966,cq0288),(ce3507,cq0450),(ce3508,cq0053),(ce3969,cq0553),(ce3509,cq0117),(ce4106,cq0023),(ce1232,cq0022),(ce0740,cq0630),(ce1446,cq0202),(ce0741,cq0069),(ce1447,cq0200),(ce3510,cq0171),(ce0970,cq0254),(ce3511,cq0953),(ce3512,cq0128),(ce3970,cq0104),(ce3513,cq0029),(ce4107,cq0079),(ce1234,cq0171),(ce0747,cq0334),(ce1448,cq0950),(ce0973,cq0037),(ce3514,cq0954),(ce3515,cq0171),(ce3971,cq0029),(ce3516,cq0170),(ce3517,cq0053),(ce3972,cq0097),(ce3518,cq0053),(ce1449,cq0148),(ce3973,cq0277),(ce3519,cq0955),(ce4108,cq0039),(ce3949,cq0202),(ce3520,cq0188),(ce4109,cq0012),(ce3950,cq0092),(ce3521,cq0146),(ce3522,cq0124),(ce3974,cq0055),(ce3523,cq0083),(ce3975,cq0034),(ce3524,cq0097),(ce3976,cq0050),(ce4110,cq0039)]

private def clearedChunk0654 : Poly :=
  [(ce3951,cq0018),(ce3977,cq0039),(ce4111,cq0023),(ce4112,cq0035),(ce4113,cq0079),(ce1514,cq0016),(ce3589,cq0023),(ce1515,cq0184),(ce3590,cq0035),(ce3978,cq0947),(ce3591,cq0079),(ce4114,cq0023),(ce1333,cq0041),(ce3593,cq0006),(ce0761,cq0104),(ce1456,cq0186),(ce3594,cq0007),(ce1016,cq0948),(ce3595,cq0171),(ce3596,cq0002),(ce3979,cq0703),(ce3597,cq0023),(ce4115,cq0087),(ce1255,cq0007),(ce1019,cq0126),(ce1457,cq0049),(ce0767,cq0842),(ce1458,cq0228),(ce3598,cq0174),(ce1022,cq0552),(ce3599,cq0207),(ce3600,cq0006),(ce3980,cq0949),(ce3601,cq0087),(ce4116,cq0023),(ce1260,cq0016),(ce1025,cq0207),(ce1459,cq0029),(ce0773,cq0116),(ce1460,cq0513),(ce3602,cq0076),(ce1028,cq0384),(ce3603,cq0207),(ce3604,cq0014),(ce3981,cq0124),(ce3605,cq0023),(ce4117,cq0079),(ce1265,cq0092),(ce1030,cq0291),(ce1461,cq0117),(ce1032,cq0060),(ce3606,cq0522),(ce3607,cq0119),(ce3982,cq0383),(ce3608,cq0171),(ce3609,cq0006),(ce3983,cq0048),(ce3610,cq0079),(ce1462,cq0055),(ce3611,cq0170),(ce3612,cq0172),(ce3984,cq0035),(ce3613,cq0318),(ce3614,cq0016)]

private def clearedChunk0655 : Poly :=
  [(ce3985,cq0018),(ce3615,cq0035),(ce3616,cq0002),(ce3617,cq0092),(ce3986,cq0069),(ce3618,cq0031),(ce4118,cq0007),(ce3952,cq0034),(ce3619,cq0106),(ce3620,cq0016),(ce3987,cq0028),(ce3621,cq0012),(ce3988,cq0007),(ce4119,cq0053),(ce4120,cq0097),(ce4121,cq0146),(ce1517,cq0028),(ce3673,cq0012),(ce1518,cq0108),(ce3674,cq0039),(ce3989,cq0188),(ce3675,cq0005),(ce4122,cq0053),(ce1336,cq0039),(ce1045,cq0022),(ce1464,cq0025),(ce1519,cq0202),(ce3679,cq0045),(ce3990,cq0171),(ce3681,cq0012),(ce4123,cq0128),(ce1339,cq0037),(ce1053,cq0171),(ce1465,cq0113),(ce1520,cq0950),(ce3688,cq0022),(ce3991,cq0171),(ce3690,cq0017),(ce4124,cq0053),(ce1342,cq0104),(ce1061,cq0148),(ce1466,cq0185),(ce1795,cq0955),(ce3697,cq0180),(ce3992,cq0188),(ce3699,cq0012),(ce4125,cq0146),(ce1467,cq0124),(ce1798,cq0124),(ce3704,cq0070),(ce3993,cq0083),(ce3707,cq0037),(ce3994,cq0097),(ce3709,cq0005),(ce3713,cq0104),(ce3995,cq0050),(ce3716,cq0067),(ce3996,cq0018),(ce3719,cq0105),(ce3724,cq0037),(ce3997,cq0039),(ce3727,cq0015),(ce3998,cq0039),(ce4126,cq0006)]

private def clearedChunk0656 : Poly :=
  [(ce4127,cq0007),(ce4128,cq0002),(ce3999,cq0007),(ce4000,cq0049),(ce4001,cq0174),(ce4129,cq0006),(ce1808,cq0016),(ce4002,cq0029),(ce4003,cq0076),(ce4130,cq0014),(ce1812,cq0092),(ce4004,cq0117),(ce4005,cq0119),(ce4131,cq0006),(ce1815,cq0055),(ce4006,cq0172),(ce4007,cq0016),(ce4132,cq0002),(ce4008,cq0092),(ce4009,cq0031),(ce4010,cq0106),(ce4011,cq0016),(ce4012,cq0012),(ce4013,cq0007)]

private def clearedChunk0657 : Poly :=
  [(ce2308,cq0006),(ce2309,cq0024),(ce2311,cq0010),(ce2313,cq0000),(ce2320,cq0015),(ce2321,cq0016),(ce2323,cq0017),(ce2325,cq0004),(ce2332,cq0018),(ce2333,cq0019),(ce2335,cq0020),(ce2337,cq0008),(ce2344,cq0015),(ce2345,cq0016),(ce2346,cq0017),(ce2347,cq0004),(ce4153,cq0006),(ce4154,cq0024),(ce4155,cq0010),(ce4156,cq0000),(ce2364,cq0012),(ce2366,cq0013),(ce2368,cq0014),(ce2370,cq0001),(ce2376,cq0015),(ce1109,cq0036),(ce2377,cq0016),(ce1192,cq0037),(ce2378,cq0017),(ce2379,cq0018),(ce2380,cq0004),(ce2381,cq0007),(ce2387,cq0051),(ce1112,cq0034),(ce2388,cq0030),(ce1193,cq0044),(ce2389,cq0137),(ce2390,cq0042),(ce2391,cq0039),(ce2392,cq0024),(ce2398,cq0108),(ce1115,cq0036),(ce2399,cq0126),(ce1194,cq0037),(ce2400,cq0029),(ce2401,cq0018),(ce2402,cq0013),(ce2403,cq0007),(ce2409,cq0059),(ce2410,cq0012),(ce2411,cq0060),(ce2412,cq0013),(ce2413,cq0087),(ce2414,cq0014),(ce2415,cq0039),(ce2416,cq0001),(ce2420,cq0034),(ce2421,cq0050),(ce2422,cq0053),(ce2423,cq0004),(ce4157,cq0012),(ce4158,cq0039),(ce4159,cq0005),(ce4160,cq0006)]

private def clearedChunk0658 : Poly :=
  [(ce3432,cq0024),(ce3433,cq0010),(ce3434,cq0000),(ce2439,cq0036),(ce1137,cq0015),(ce2441,cq0037),(ce1202,cq0016),(ce2443,cq0018),(ce1428,cq0017),(ce2445,cq0007),(ce3436,cq0004),(ce2451,cq0018),(ce1140,cq0083),(ce2452,cq0019),(ce0716,cq0018),(ce1203,cq0109),(ce2453,cq0020),(ce1204,cq0019),(ce2454,cq0172),(ce2455,cq0008),(ce1430,cq0020),(ce2456,cq0028),(ce3438,cq0008),(ce2462,cq0117),(ce1143,cq0186),(ce2463,cq0294),(ce0721,cq0015),(ce1205,cq0748),(ce2464,cq0134),(ce1206,cq0016),(ce2465,cq0113),(ce2466,cq0013),(ce1432,cq0017),(ce2467,cq0016),(ce3440,cq0004),(ce2473,cq0144),(ce1146,cq0073),(ce2474,cq0909),(ce0728,cq0006),(ce1207,cq0277),(ce2475,cq0169),(ce1433,cq0024),(ce2476,cq0117),(ce2477,cq0043),(ce3442,cq0010),(ce2478,cq0028),(ce3443,cq0000),(ce2484,cq0186),(ce1208,cq0032),(ce2485,cq0534),(ce2486,cq0069),(ce2487,cq0165),(ce2488,cq0023),(ce2489,cq0013),(ce2490,cq0007),(ce2494,cq0083),(ce2495,cq0015),(ce2496,cq0060),(ce2497,cq0028),(ce2498,cq0141),(ce2499,cq0006),(ce2500,cq0008),(ce2503,cq0023),(ce2504,cq0041)]

private def clearedChunk0659 : Poly :=
  [(ce2505,cq0014),(ce4161,cq0006),(ce4162,cq0004),(ce4163,cq0015),(ce3500,cq0016),(ce3501,cq0017),(ce3502,cq0004),(ce2521,cq0034),(ce1164,cq0051),(ce2523,cq0044),(ce1230,cq0030),(ce2525,cq0042),(ce1444,cq0137),(ce2527,cq0024),(ce3506,cq0039),(ce2533,cq0015),(ce1167,cq0185),(ce2534,cq0016),(ce0739,cq0108),(ce1231,cq0251),(ce2535,cq0017),(ce1232,cq0126),(ce2536,cq0138),(ce2537,cq0004),(ce1446,cq0029),(ce2538,cq0016),(ce3510,cq0013),(ce2544,cq0067),(ce1170,cq0418),(ce2545,cq0104),(ce0744,cq0059),(ce1233,cq0904),(ce2546,cq0063),(ce1234,cq0060),(ce2547,cq0061),(ce2548,cq0039),(ce1448,cq0087),(ce2549,cq0019),(ce3515,cq0039),(ce2555,cq0070),(ce1173,cq0489),(ce2556,cq0842),(ce0751,cq0034),(ce1235,cq0201),(ce2557,cq0032),(ce1449,cq0050),(ce2558,cq0183),(ce2559,cq0013),(ce3519,cq0053),(ce2560,cq0016),(ce3520,cq0004),(ce2566,cq0185),(ce1236,cq0318),(ce2567,cq0116),(ce1450,cq0012),(ce2568,cq0277),(ce2569,cq0085),(ce3522,cq0039),(ce2570,cq0085),(ce2571,cq0039),(ce3523,cq0005),(ce2572,cq0024),(ce2576,cq0113),(ce2577,cq0029)]

private def clearedChunk0660 : Poly :=
  [(ce2578,cq0060),(ce2579,cq0058),(ce2580,cq0042),(ce2581,cq0017),(ce2582,cq0004),(ce2585,cq0025),(ce2586,cq0012),(ce2587,cq0035),(ce2588,cq0007),(ce2589,cq0014),(ce2592,cq0012),(ce2593,cq0007),(ce4164,cq0018),(ce3592,cq0019),(ce3593,cq0020),(ce3594,cq0008),(ce2609,cq0036),(ce1179,cq0117),(ce2611,cq0037),(ce1255,cq0294),(ce2613,cq0018),(ce1457,cq0134),(ce2615,cq0007),(ce3598,cq0013),(ce2621,cq0006),(ce1258,cq0122),(ce2622,cq0024),(ce1182,cq0144),(ce1259,cq0148),(ce2623,cq0010),(ce1260,cq0909),(ce2624,cq0165),(ce2625,cq0000),(ce1459,cq0169),(ce2626,cq0028),(ce3602,cq0043),(ce2632,cq0018),(ce1263,cq0208),(ce2633,cq0041),(ce1185,cq0186),(ce1264,cq0630),(ce2634,cq0038),(ce1265,cq0534),(ce2635,cq0089),(ce2636,cq0004),(ce1461,cq0165),(ce2637,cq0016),(ce3607,cq0013),(ce2643,cq0087),(ce1268,cq0288),(ce2644,cq0181),(ce1269,cq0083),(ce1270,cq0334),(ce2645,cq0027),(ce1462,cq0060),(ce2646,cq0383),(ce2647,cq0008),(ce3612,cq0141),(ce2648,cq0028),(ce3614,cq0008),(ce2654,cq0029),(ce1274,cq0290),(ce2655,cq0055),(ce1463,cq0023)]

private def clearedChunk0661 : Poly :=
  [(ce2656,cq0277),(ce2657,cq0018),(ce3617,cq0041),(ce2658,cq0051),(ce2659,cq0004),(ce3618,cq0014),(ce2660,cq0007),(ce2664,cq0087),(ce2665,cq0059),(ce2666,cq0182),(ce4165,cq0006),(ce2667,cq0055),(ce2668,cq0145),(ce3620,cq0004),(ce2669,cq0017),(ce2670,cq0000),(ce2673,cq0018),(ce2674,cq0015),(ce2675,cq0028),(ce2676,cq0039),(ce2677,cq0005),(ce2680,cq0006),(ce2682,cq0004),(ce4166,cq0015),(ce3676,cq0016),(ce3677,cq0017),(ce3678,cq0004),(ce4167,cq0012),(ce1279,cq0067),(ce3682,cq0013),(ce1280,cq0104),(ce3683,cq0014),(ce3684,cq0063),(ce3685,cq0001),(ce3686,cq0039),(ce4168,cq0034),(ce1283,cq0070),(ce3691,cq0058),(ce1284,cq0842),(ce3692,cq0049),(ce3693,cq0032),(ce3694,cq0007),(ce3695,cq0013),(ce4169,cq0117),(ce1287,cq0185),(ce3700,cq0156),(ce1288,cq0116),(ce3701,cq0082),(ce3702,cq0085),(ce3703,cq0024),(ce3705,cq0039),(ce4170,cq0113),(ce1291,cq0113),(ce3710,cq0124),(ce3711,cq0060),(ce3712,cq0034),(ce3714,cq0042),(ce3715,cq0007),(ce3717,cq0004),(ce4171,cq0117),(ce4172,cq0025),(ce3721,cq0188),(ce3722,cq0035),(ce3723,cq0095)]

private def clearedChunk0662 : Poly :=
  [(ce3725,cq0014),(ce3726,cq0001),(ce4173,cq0034),(ce4174,cq0012),(ce3730,cq0041),(ce3731,cq0007),(ce3732,cq0006),(ce4175,cq0012),(ce3735,cq0007),(ce4176,cq0006),(ce3766,cq0024),(ce3768,cq0010),(ce3770,cq0000),(ce4177,cq0018),(ce3774,cq0041),(ce3776,cq0038),(ce3778,cq0004),(ce4178,cq0087),(ce3782,cq0181),(ce3784,cq0027),(ce3786,cq0008),(ce4179,cq0029),(ce3790,cq0055),(ce3792,cq0018),(ce3794,cq0004),(ce4180,cq0087),(ce3798,cq0182),(ce3800,cq0145),(ce3802,cq0000),(ce4181,cq0018),(ce3805,cq0028),(ce3807,cq0005),(ce4182,cq0006),(ce3810,cq0004)]

private def clearedChunk0663 : Poly :=
  [(ce2376,cq0028),(ce2377,cq0018),(ce2378,cq0013),(ce2380,cq0005),(ce2387,cq0058),(ce2388,cq0032),(ce2389,cq0037),(ce2391,cq0012),(ce2398,cq0077),(ce2399,cq0083),(ce2400,cq0044),(ce2402,cq0017),(ce2409,cq0058),(ce2411,cq0032),(ce2413,cq0037),(ce2415,cq0012),(ce2420,cq0028),(ce2421,cq0018),(ce2422,cq0013),(ce2423,cq0005),(ce2439,cq0041),(ce2441,cq0034),(ce2443,cq0016),(ce2445,cq0006),(ce2451,cq0037),(ce1140,cq0104),(ce2452,cq0051),(ce1203,cq0135),(ce2453,cq0019),(ce2454,cq0850),(ce2455,cq0014),(ce2456,cq0015),(ce2462,cq0160),(ce1143,cq0124),(ce2463,cq0290),(ce1205,cq0186),(ce2464,cq0064),(ce2465,cq0127),(ce2466,cq0018),(ce2467,cq0018),(ce2473,cq0333),(ce1146,cq0055),(ce2474,cq0345),(ce1207,cq0083),(ce2475,cq0114),(ce2476,cq0090),(ce2477,cq0042),(ce2478,cq0015),(ce2484,cq0315),(ce2485,cq0288),(ce2486,cq0015),(ce2487,cq0084),(ce2488,cq0028),(ce2489,cq0018),(ce2490,cq0006),(ce2494,cq0126),(ce2495,cq0012),(ce2496,cq0070),(ce2497,cq0039),(ce2498,cq0026),(ce2499,cq0005),(ce2500,cq0014),(ce2503,cq0041),(ce2504,cq0036)]

private def clearedChunk0664 : Poly :=
  [(ce2505,cq0039),(ce4163,cq0028),(ce3500,cq0018),(ce3501,cq0013),(ce3502,cq0005),(ce2521,cq0077),(ce1164,cq0037),(ce2523,cq0083),(ce1230,cq0029),(ce2525,cq0044),(ce1444,cq0076),(ce2527,cq0017),(ce3506,cq0012),(ce2533,cq0037),(ce1167,cq0192),(ce2534,cq0051),(ce0739,cq0041),(ce1231,cq0932),(ce2535,cq0019),(ce1232,cq0029),(ce2536,cq0344),(ce2537,cq0014),(ce1446,cq0050),(ce2538,cq0034),(ce3510,cq0017),(ce2544,cq0116),(ce1170,cq0956),(ce2545,cq0736),(ce0744,cq0036),(ce1233,cq0957),(ce2546,cq0124),(ce2547,cq0291),(ce2548,cq0018),(ce1448,cq0016),(ce2549,cq0051),(ce3515,cq0012),(ce2555,cq0575),(ce1173,cq0692),(ce2556,cq0280),(ce0751,cq0034),(ce1235,cq0321),(ce2557,cq0553),(ce1449,cq0035),(ce2558,cq0703),(ce2559,cq0042),(ce3519,cq0006),(ce2560,cq0034),(ce3520,cq0005),(ce2566,cq0292),(ce1236,cq0084),(ce2567,cq0198),(ce1450,cq0015),(ce2568,cq0318),(ce2569,cq0148),(ce3522,cq0028),(ce2570,cq0104),(ce2571,cq0018),(ce3523,cq0006),(ce2572,cq0017),(ce2576,cq0207),(ce2577,cq0015),(ce2578,cq0905),(ce2579,cq0015),(ce2580,cq0188)]

private def clearedChunk0665 : Poly :=
  [(ce2581,cq0013),(ce2582,cq0014),(ce2585,cq0121),(ce2586,cq0015),(ce2587,cq0032),(ce2588,cq0039),(ce2589,cq0028),(ce2592,cq0028),(ce2593,cq0012),(ce4164,cq0037),(ce1332,cq0012),(ce3592,cq0051),(ce1333,cq0039),(ce3593,cq0019),(ce1456,cq0005),(ce3594,cq0014),(ce2609,cq0077),(ce1179,cq0084),(ce2611,cq0083),(ce0765,cq0036),(ce1255,cq0318),(ce2613,cq0044),(ce1019,cq0041),(ce1457,cq0060),(ce2615,cq0017),(ce1458,cq0012),(ce3598,cq0018),(ce2621,cq0028),(ce1258,cq0958),(ce2622,cq0018),(ce1182,cq0116),(ce1259,cq0280),(ce2623,cq0013),(ce0771,cq0034),(ce1260,cq0302),(ce2624,cq0959),(ce2625,cq0005),(ce1025,cq0037),(ce1459,cq0173),(ce2626,cq0034),(ce1460,cq0017),(ce3602,cq0042),(ce2632,cq0077),(ce1263,cq0353),(ce2633,cq0108),(ce1185,cq0058),(ce1264,cq0960),(ce2634,cq0050),(ce0777,cq0036),(ce1265,cq0073),(ce2635,cq0961),(ce2636,cq0012),(ce1030,cq0041),(ce1461,cq0060),(ce2637,cq0051),(ce3606,cq0012),(ce3607,cq0018),(ce2643,cq0148),(ce1268,cq0962),(ce2644,cq0254),(ce1269,cq0083),(ce1270,cq0963),(ce2645,cq0030),(ce1033,cq0012)]

private def clearedChunk0666 : Poly :=
  [(ce1462,cq0016),(ce2646,cq0964),(ce2647,cq0017),(ce3611,cq0039),(ce3612,cq0019),(ce2648,cq0034),(ce3613,cq0005),(ce3614,cq0014),(ce2654,cq0170),(ce1274,cq0292),(ce2655,cq0290),(ce1463,cq0108),(ce2656,cq0228),(ce2657,cq0077),(ce3617,cq0058),(ce2658,cq0084),(ce2659,cq0012),(ce2660,cq0017),(ce2664,cq0148),(ce2665,cq0127),(ce2666,cq0070),(ce4165,cq0036),(ce2667,cq0056),(ce2668,cq0076),(ce3620,cq0028),(ce2669,cq0048),(ce2670,cq0005),(ce2673,cq0077),(ce2674,cq0015),(ce2675,cq0021),(ce2676,cq0012),(ce2677,cq0039),(ce2680,cq0028),(ce2681,cq0012),(ce2682,cq0012),(ce4166,cq0037),(ce1335,cq0015),(ce3676,cq0051),(ce1336,cq0028),(ce3677,cq0019),(ce1464,cq0006),(ce3678,cq0014),(ce4167,cq0041),(ce1279,cq0148),(ce3682,cq0034),(ce1338,cq0029),(ce1280,cq0202),(ce3683,cq0016),(ce1339,cq0044),(ce3684,cq0142),(ce3685,cq0006),(ce1465,cq0015),(ce3686,cq0018),(ce4168,cq0084),(ce1283,cq0915),(ce3691,cq0186),(ce1341,cq0113),(ce1284,cq0965),(ce3692,cq0069),(ce1342,cq0121),(ce3693,cq0162),(ce3694,cq0015),(ce1466,cq0018),(ce3695,cq0042)]

private def clearedChunk0667 : Poly :=
  [(ce4169,cq0291),(ce1287,cq0207),(ce3700,cq0345),(ce1344,cq0113),(ce1288,cq0252),(ce3701,cq0109),(ce1467,cq0069),(ce3702,cq0173),(ce3703,cq0018),(ce3704,cq0015),(ce3705,cq0018),(ce4170,cq0292),(ce1291,cq0055),(ce3710,cq0226),(ce1468,cq0029),(ce3711,cq0183),(ce3712,cq0084),(ce3713,cq0037),(ce3714,cq0090),(ce3715,cq0015),(ce3716,cq0006),(ce3717,cq0014),(ce4171,cq0291),(ce4172,cq0059),(ce3721,cq0208),(ce4183,cq0015),(ce3722,cq0015),(ce3723,cq0022),(ce3724,cq0039),(ce3725,cq0013),(ce3726,cq0006),(ce4173,cq0084),(ce4174,cq0029),(ce3730,cq0108),(ce3731,cq0039),(ce3732,cq0028),(ce4175,cq0041),(ce4184,cq0015),(ce3735,cq0015),(ce4176,cq0028),(ce4185,cq0012),(ce3766,cq0018),(ce3767,cq0039),(ce3768,cq0013),(ce3769,cq0005),(ce3770,cq0005),(ce4177,cq0077),(ce4186,cq0034),(ce3774,cq0108),(ce3775,cq0035),(ce3776,cq0050),(ce3777,cq0012),(ce3778,cq0012),(ce4178,cq0148),(ce4187,cq0117),(ce3782,cq0254),(ce3783,cq0055),(ce3784,cq0030),(ce3785,cq0017),(ce3786,cq0017),(ce4179,cq0170),(ce4188,cq0113),(ce3790,cq0290),(ce3791,cq0055)]

private def clearedChunk0668 : Poly :=
  [(ce3792,cq0077),(ce3793,cq0012),(ce3794,cq0012),(ce4180,cq0148),(ce4189,cq0117),(ce3798,cq0070),(ce3799,cq0035),(ce3800,cq0076),(ce3801,cq0005),(ce3802,cq0005),(ce4181,cq0077),(ce4190,cq0034),(ce3805,cq0021),(ce3806,cq0039),(ce3807,cq0039),(ce4182,cq0028),(ce4191,cq0012),(ce3810,cq0012)]

private def clearedChunk0669 : Poly :=
  [(ce2298,cq0007),(ce2300,cq0014),(ce2302,cq0008),(ce2304,cq0003),(ce2310,cq0028),(ce2312,cq0018),(ce2314,cq0013),(ce2316,cq0005),(ce2322,cq0016),(ce2324,cq0042),(ce2326,cq0043),(ce2328,cq0010),(ce2334,cq0028),(ce2336,cq0018),(ce2338,cq0013),(ce2340,cq0005),(ce3953,cq0007),(ce3917,cq0014),(ce3918,cq0008),(ce3919,cq0003),(ce3954,cq0039),(ce3920,cq0017),(ce3921,cq0024),(ce3922,cq0002),(ce2366,cq0028),(ce1311,cq0041),(ce2368,cq0018),(ce1413,cq0034),(ce2370,cq0013),(ce3923,cq0016),(ce2372,cq0005),(ce3924,cq0006),(ce1192,cq0044),(ce1312,cq0037),(ce2379,cq0075),(ce1415,cq0051),(ce2381,cq0182),(ce3925,cq0019),(ce2383,cq0012),(ce3926,cq0014),(ce1193,cq0121),(ce1313,cq0041),(ce2390,cq0122),(ce1417,cq0034),(ce2392,cq0055),(ce3927,cq0016),(ce2394,cq0017),(ce3928,cq0006),(ce1194,cq0069),(ce1418,cq0039),(ce2401,cq0083),(ce3929,cq0017),(ce2403,cq0092),(ce3930,cq0024),(ce2405,cq0012),(ce3931,cq0002),(ce2412,cq0037),(ce2414,cq0025),(ce2416,cq0097),(ce2418,cq0005),(ce3958,cq0039),(ce3932,cq0012),(ce3933,cq0004),(ce3959,cq0007)]

private def clearedChunk0670 : Poly :=
  [(ce3934,cq0014),(ce3935,cq0008),(ce3936,cq0003),(ce3432,cq0041),(ce1316,cq0028),(ce3433,cq0034),(ce1427,cq0018),(ce3434,cq0016),(ce3937,cq0013),(ce3435,cq0006),(ce3938,cq0005),(ce2441,cq0016),(ce1202,cq0060),(ce2443,cq0042),(ce0712,cq0016),(ce1428,cq0125),(ce2445,cq0043),(ce1429,cq0042),(ce3436,cq0188),(ce2447,cq0010),(ce3939,cq0043),(ce3437,cq0015),(ce3940,cq0010),(ce1203,cq0104),(ce1204,cq0116),(ce2454,cq0383),(ce0717,cq0028),(ce1430,cq0736),(ce2456,cq0966),(ce1431,cq0018),(ce3438,cq0124),(ce2458,cq0017),(ce3941,cq0013),(ce3439,cq0018),(ce3942,cq0005),(ce1205,cq0842),(ce1206,cq0160),(ce2465,cq0967),(ce0724,cq0007),(ce1432,cq0318),(ce2467,cq0071),(ce3943,cq0014),(ce3440,cq0104),(ce2469,cq0020),(ce3944,cq0008),(ce3441,cq0015),(ce3945,cq0003),(ce1207,cq0116),(ce1433,cq0077),(ce2476,cq0220),(ce3442,cq0059),(ce2478,cq0057),(ce3443,cq0035),(ce2480,cq0017),(ce3444,cq0006),(ce2486,cq0060),(ce3963,cq0028),(ce2488,cq0083),(ce3946,cq0015),(ce2490,cq0045),(ce3947,cq0007),(ce2492,cq0010),(ce2497,cq0035),(ce2499,cq0036)]

private def clearedChunk0671 : Poly :=
  [(ce2501,cq0024),(ce3966,cq0007),(ce3948,cq0005),(ce3496,cq0028),(ce3497,cq0018),(ce3498,cq0013),(ce3499,cq0005),(ce3500,cq0037),(ce1318,cq0044),(ce3501,cq0051),(ce1443,cq0075),(ce3502,cq0019),(ce3503,cq0182),(ce3504,cq0014),(ce3505,cq0012),(ce2523,cq0028),(ce1230,cq0148),(ce2525,cq0018),(ce0735,cq0121),(ce1444,cq0202),(ce2527,cq0013),(ce1445,cq0122),(ce3506,cq0142),(ce2529,cq0005),(ce3507,cq0055),(ce3508,cq0018),(ce3509,cq0017),(ce1231,cq0022),(ce1232,cq0630),(ce2536,cq0117),(ce0740,cq0069),(ce1446,cq0968),(ce2538,cq0154),(ce1447,cq0083),(ce3510,cq0162),(ce2540,cq0012),(ce3511,cq0092),(ce3512,cq0042),(ce3513,cq0012),(ce1233,cq0171),(ce1234,cq0334),(ce2547,cq0144),(ce0747,cq0037),(ce1448,cq0521),(ce2549,cq0077),(ce3514,cq0025),(ce3515,cq0173),(ce2551,cq0017),(ce3516,cq0097),(ce3517,cq0018),(ce3518,cq0005),(ce1235,cq0148),(ce1449,cq0277),(ce2558,cq0186),(ce3973,cq0039),(ce3519,cq0318),(ce2560,cq0090),(ce3949,cq0012),(ce3520,cq0090),(ce2562,cq0012),(ce3950,cq0004),(ce3521,cq0014),(ce2568,cq0124),(ce3522,cq0055)]

private def clearedChunk0672 : Poly :=
  [(ce2570,cq0083),(ce3523,cq0021),(ce2572,cq0019),(ce3524,cq0013),(ce2574,cq0005),(ce2579,cq0050),(ce3976,cq0039),(ce2581,cq0023),(ce3951,cq0006),(ce2583,cq0024),(ce2588,cq0039),(ce2590,cq0006),(ce3588,cq0016),(ce3589,cq0042),(ce3590,cq0043),(ce3591,cq0010),(ce3592,cq0041),(ce1333,cq0104),(ce3593,cq0034),(ce1456,cq0383),(ce3594,cq0016),(ce3595,cq0966),(ce3596,cq0006),(ce3597,cq0017),(ce2611,cq0007),(ce1255,cq0126),(ce2613,cq0014),(ce1019,cq0842),(ce1457,cq0185),(ce2615,cq0008),(ce1458,cq0967),(ce3598,cq0057),(ce2617,cq0003),(ce3599,cq0071),(ce3600,cq0015),(ce3601,cq0020),(ce1259,cq0016),(ce1260,cq0207),(ce2624,cq0036),(ce1025,cq0116),(ce1459,cq0418),(ce2626,cq0081),(ce1460,cq0220),(ce3602,cq0084),(ce2628,cq0005),(ce3603,cq0057),(ce3604,cq0018),(ce3605,cq0017),(ce1264,cq0092),(ce1265,cq0291),(ce2635,cq0927),(ce1030,cq0060),(ce1461,cq0489),(ce2637,cq0040),(ce3606,cq0083),(ce3607,cq0294),(ce2639,cq0010),(ce3608,cq0045),(ce3609,cq0015),(ce3610,cq0010),(ce1270,cq0055),(ce1462,cq0170),(ce2646,cq0029),(ce3611,cq0035)]

private def clearedChunk0673 : Poly :=
  [(ce3612,cq0318),(ce2648,cq0016),(ce3613,cq0036),(ce3614,cq0044),(ce2650,cq0005),(ce3615,cq0024),(ce3616,cq0006),(ce2656,cq0092),(ce3617,cq0069),(ce2658,cq0137),(ce3986,cq0007),(ce3618,cq0029),(ce2660,cq0131),(ce3952,cq0005),(ce3619,cq0013),(ce2662,cq0003),(ce2667,cq0016),(ce3620,cq0028),(ce2669,cq0015),(ce3621,cq0012),(ce2671,cq0004),(ce2676,cq0007),(ce2678,cq0005),(ce3672,cq0028),(ce3673,cq0018),(ce3674,cq0013),(ce3675,cq0005),(ce3676,cq0039),(ce1336,cq0022),(ce3677,cq0017),(ce1464,cq0117),(ce3678,cq0024),(ce3679,cq0154),(ce3680,cq0002),(ce3681,cq0012),(ce1280,cq0037),(ce1339,cq0171),(ce3684,cq0021),(ce1465,cq0144),(ce3686,cq0100),(ce3688,cq0077),(ce3689,cq0006),(ce3690,cq0017),(ce1284,cq0104),(ce1342,cq0148),(ce3693,cq0115),(ce1466,cq0186),(ce3695,cq0088),(ce3697,cq0090),(ce3698,cq0014),(ce3699,cq0012),(ce1288,cq0124),(ce1467,cq0124),(ce3702,cq0113),(ce3704,cq0083),(ce3705,cq0037),(ce3707,cq0019),(ce3708,cq0006),(ce3709,cq0005),(ce3711,cq0104),(ce3713,cq0050),(ce3714,cq0172),(ce3716,cq0023),(ce3717,cq0102)]

private def clearedChunk0674 : Poly :=
  [(ce3719,cq0024),(ce3720,cq0002),(ce3722,cq0037),(ce3724,cq0039),(ce3725,cq0036),(ce3727,cq0006),(ce3728,cq0007),(ce3731,cq0039),(ce3733,cq0006),(ce3762,cq0007),(ce3763,cq0014),(ce3764,cq0008),(ce3765,cq0003),(ce3767,cq0016),(ce3769,cq0036),(ce3771,cq0081),(ce3773,cq0005),(ce3775,cq0092),(ce3777,cq0927),(ce3779,cq0040),(ce3781,cq0010),(ce3783,cq0055),(ce3785,cq0029),(ce3787,cq0016),(ce3789,cq0005),(ce3791,cq0092),(ce3793,cq0137),(ce3795,cq0131),(ce3797,cq0003),(ce3799,cq0016),(ce3801,cq0015),(ce3803,cq0004),(ce3806,cq0007),(ce3808,cq0005)]

private def clearedChunk0675 : Poly :=
  [(ce2308,cq0039),(ce2309,cq0017),(ce2311,cq0024),(ce2313,cq0002),(ce2320,cq0041),(ce2321,cq0034),(ce2323,cq0016),(ce2325,cq0006),(ce2332,cq0037),(ce2333,cq0051),(ce2335,cq0019),(ce2337,cq0014),(ce2344,cq0041),(ce2345,cq0034),(ce2346,cq0016),(ce2347,cq0006),(ce4153,cq0039),(ce4154,cq0017),(ce4155,cq0024),(ce4156,cq0002),(ce2364,cq0028),(ce2366,cq0018),(ce2368,cq0013),(ce2370,cq0005),(ce2376,cq0041),(ce1109,cq0058),(ce2377,cq0034),(ce1192,cq0032),(ce2378,cq0016),(ce2379,cq0037),(ce2380,cq0006),(ce2381,cq0012),(ce2387,cq0060),(ce1112,cq0077),(ce2388,cq0125),(ce1193,cq0083),(ce2389,cq0188),(ce2390,cq0044),(ce2391,cq0015),(ce2392,cq0017),(ce2398,cq0116),(ce1115,cq0058),(ce2399,cq0736),(ce1194,cq0032),(ce2400,cq0124),(ce2401,cq0037),(ce2402,cq0018),(ce2403,cq0012),(ce2409,cq0160),(ce2410,cq0028),(ce2411,cq0318),(ce2412,cq0018),(ce2413,cq0104),(ce2414,cq0013),(ce2415,cq0015),(ce2416,cq0005),(ce2420,cq0077),(ce2421,cq0059),(ce2422,cq0035),(ce2423,cq0006),(ce4157,cq0028),(ce4158,cq0015),(ce4159,cq0007),(ce4160,cq0039)]

private def clearedChunk0676 : Poly :=
  [(ce3432,cq0017),(ce3433,cq0024),(ce3434,cq0002),(ce2439,cq0058),(ce1137,cq0041),(ce2441,cq0032),(ce1202,cq0034),(ce2443,cq0037),(ce1428,cq0016),(ce2445,cq0012),(ce3436,cq0006),(ce2451,cq0037),(ce1140,cq0277),(ce2452,cq0051),(ce0716,cq0037),(ce1203,cq0302),(ce2453,cq0019),(ce1204,cq0051),(ce2454,cq0171),(ce2455,cq0014),(ce1430,cq0019),(ce2456,cq0036),(ce3438,cq0014),(ce2462,cq0148),(ce1143,cq0334),(ce2463,cq0202),(ce0721,cq0041),(ce1205,cq0198),(ce2464,cq0142),(ce1206,cq0034),(ce2465,cq0170),(ce2466,cq0018),(ce1432,cq0016),(ce2467,cq0034),(ce3440,cq0006),(ce2473,cq0630),(ce1146,cq0289),(ce2474,cq0968),(ce0728,cq0039),(ce1207,cq0255),(ce2475,cq0162),(ce1433,cq0017),(ce2476,cq0148),(ce2477,cq0042),(ce3442,cq0024),(ce2478,cq0036),(ce3443,cq0002),(ce2484,cq0334),(ce1208,cq0084),(ce2485,cq0521),(ce2486,cq0073),(ce2487,cq0173),(ce2488,cq0055),(ce2489,cq0018),(ce2490,cq0012),(ce2494,cq0277),(ce2495,cq0041),(ce2496,cq0318),(ce2497,cq0036),(ce2498,cq0090),(ce2499,cq0039),(ce2500,cq0014),(ce2503,cq0055),(ce2504,cq0021)]

private def clearedChunk0677 : Poly :=
  [(ce2505,cq0013),(ce4161,cq0039),(ce4162,cq0006),(ce4163,cq0041),(ce3500,cq0034),(ce3501,cq0016),(ce3502,cq0006),(ce2521,cq0077),(ce1164,cq0060),(ce2523,cq0083),(ce1230,cq0125),(ce2525,cq0044),(ce1444,cq0188),(ce2527,cq0017),(ce3506,cq0015),(ce2533,cq0041),(ce1167,cq0291),(ce2534,cq0034),(ce0739,cq0116),(ce1231,cq0228),(ce2535,cq0016),(ce1232,cq0736),(ce2536,cq0940),(ce2537,cq0006),(ce1446,cq0124),(ce2538,cq0034),(ce3510,cq0018),(ce2544,cq0126),(ce1170,cq0908),(ce2545,cq0185),(ce0744,cq0160),(ce1233,cq0969),(ce2546,cq0057),(ce1234,cq0318),(ce2547,cq0258),(ce2548,cq0015),(ce1448,cq0104),(ce2549,cq0051),(ce3515,cq0015),(ce2555,cq0207),(ce1173,cq0401),(ce2556,cq0418),(ce0751,cq0077),(ce1235,cq0257),(ce2557,cq0084),(ce1449,cq0059),(ce2558,cq0192),(ce2559,cq0018),(ce3519,cq0035),(ce2560,cq0034),(ce3520,cq0006),(ce2566,cq0291),(ce1236,cq0486),(ce2567,cq0489),(ce1450,cq0028),(ce2568,cq0255),(ce2569,cq0294),(ce3522,cq0015),(ce2570,cq0294),(ce2571,cq0015),(ce3523,cq0007),(ce2572,cq0017),(ce2576,cq0170),(ce2577,cq0124)]

private def clearedChunk0678 : Poly :=
  [(ce2578,cq0318),(ce2579,cq0108),(ce2580,cq0044),(ce2581,cq0016),(ce2582,cq0006),(ce2585,cq0069),(ce2586,cq0028),(ce2587,cq0029),(ce2588,cq0012),(ce2589,cq0013),(ce2592,cq0028),(ce2593,cq0012),(ce4164,cq0037),(ce3592,cq0051),(ce3593,cq0019),(ce3594,cq0014),(ce2609,cq0058),(ce1179,cq0148),(ce2611,cq0032),(ce1255,cq0202),(ce2613,cq0037),(ce1457,cq0142),(ce2615,cq0012),(ce3598,cq0018),(ce2621,cq0039),(ce1258,cq0748),(ce2622,cq0017),(ce1182,cq0630),(ce1259,cq0288),(ce2623,cq0024),(ce1260,cq0968),(ce2624,cq0173),(ce2625,cq0002),(ce1459,cq0162),(ce2626,cq0036),(ce3602,cq0042),(ce2632,cq0037),(ce1263,cq0346),(ce2633,cq0021),(ce1185,cq0334),(ce1264,cq0906),(ce2634,cq0100),(ce1265,cq0521),(ce2635,cq0315),(ce2636,cq0006),(ce1461,cq0173),(ce2637,cq0034),(ce3607,cq0018),(ce2643,cq0104),(ce1268,cq0342),(ce2644,cq0115),(ce1269,cq0277),(ce1270,cq0229),(ce2645,cq0088),(ce1462,cq0318),(ce2646,cq0251),(ce2647,cq0014),(ce3612,cq0090),(ce2648,cq0036),(ce3614,cq0014),(ce2654,cq0124),(ce1274,cq0292),(ce2655,cq0113),(ce1463,cq0055)]

private def clearedChunk0679 : Poly :=
  [(ce2656,cq0255),(ce2657,cq0037),(ce3617,cq0021),(ce2658,cq0060),(ce2659,cq0006),(ce3618,cq0013),(ce2660,cq0012),(ce2664,cq0104),(ce2665,cq0160),(ce2666,cq0172),(ce4165,cq0039),(ce2667,cq0113),(ce2668,cq0102),(ce3620,cq0006),(ce2669,cq0016),(ce2670,cq0002),(ce2673,cq0037),(ce2674,cq0041),(ce2675,cq0036),(ce2676,cq0015),(ce2677,cq0007),(ce2680,cq0039),(ce2682,cq0006),(ce4166,cq0041),(ce3676,cq0034),(ce3677,cq0016),(ce3678,cq0006),(ce4167,cq0028),(ce1279,cq0126),(ce3682,cq0018),(ce1280,cq0185),(ce3683,cq0013),(ce3684,cq0057),(ce3685,cq0005),(ce3686,cq0015),(ce4168,cq0077),(ce1283,cq0207),(ce3691,cq0108),(ce1284,cq0418),(ce3692,cq0050),(ce3693,cq0084),(ce3694,cq0012),(ce3695,cq0018),(ce4169,cq0148),(ce1287,cq0291),(ce3700,cq0254),(ce1288,cq0489),(ce3701,cq0030),(ce3702,cq0294),(ce3703,cq0017),(ce3705,cq0015),(ce4170,cq0170),(ce1291,cq0170),(ce3710,cq0290),(ce3711,cq0318),(ce3712,cq0077),(ce3714,cq0044),(ce3715,cq0012),(ce3717,cq0006),(ce4171,cq0148),(ce4172,cq0069),(ce3721,cq0070),(ce3722,cq0029),(ce3723,cq0076)]

private def clearedChunk0680 : Poly :=
  [(ce3725,cq0013),(ce3726,cq0005),(ce4173,cq0077),(ce4174,cq0028),(ce3730,cq0021),(ce3731,cq0012),(ce3732,cq0039),(ce4175,cq0028),(ce3735,cq0012),(ce4176,cq0039),(ce3766,cq0017),(ce3768,cq0024),(ce3770,cq0002),(ce4177,cq0037),(ce3774,cq0021),(ce3776,cq0100),(ce3778,cq0006),(ce4178,cq0104),(ce3782,cq0115),(ce3784,cq0088),(ce3786,cq0014),(ce4179,cq0124),(ce3790,cq0113),(ce3792,cq0037),(ce3794,cq0006),(ce4180,cq0104),(ce3798,cq0172),(ce3800,cq0102),(ce3802,cq0002),(ce4181,cq0037),(ce3805,cq0036),(ce3807,cq0007),(ce4182,cq0039),(ce3810,cq0006)]

private def clearedChunk0681 : Poly :=
  [(ce2376,cq0039),(ce2377,cq0017),(ce2378,cq0024),(ce2380,cq0002),(ce2387,cq0041),(ce2388,cq0034),(ce2389,cq0016),(ce2391,cq0006),(ce2398,cq0037),(ce2399,cq0051),(ce2400,cq0019),(ce2402,cq0014),(ce2409,cq0041),(ce2411,cq0034),(ce2413,cq0016),(ce2415,cq0006),(ce2420,cq0039),(ce2421,cq0017),(ce2422,cq0024),(ce2423,cq0002),(ce2439,cq0028),(ce2441,cq0018),(ce2443,cq0013),(ce2445,cq0005),(ce2451,cq0016),(ce1140,cq0058),(ce2452,cq0042),(ce1203,cq0032),(ce2453,cq0043),(ce2454,cq0037),(ce2455,cq0010),(ce2456,cq0012),(ce2462,cq0069),(ce1143,cq0077),(ce2463,cq0113),(ce1205,cq0083),(ce2464,cq0046),(ce2465,cq0044),(ce2466,cq0017),(ce2467,cq0017),(ce2473,cq0109),(ce1146,cq0058),(ce2474,cq0254),(ce1207,cq0032),(ce2475,cq0074),(ce2476,cq0037),(ce2477,cq0020),(ce2478,cq0012),(ce2484,cq0084),(ce1208,cq0028),(ce2485,cq0185),(ce2486,cq0018),(ce2487,cq0077),(ce2488,cq0013),(ce2489,cq0017),(ce2490,cq0005),(ce2494,cq0022),(ce2496,cq0172),(ce2498,cq0078),(ce2500,cq0010),(ce2503,cq0028),(ce2504,cq0015),(ce2505,cq0007),(ce4163,cq0039)]

private def clearedChunk0682 : Poly :=
  [(ce3500,cq0017),(ce3501,cq0024),(ce3502,cq0002),(ce2521,cq0037),(ce1164,cq0041),(ce2523,cq0051),(ce1230,cq0034),(ce2525,cq0019),(ce1444,cq0016),(ce2527,cq0014),(ce3506,cq0006),(ce2533,cq0016),(ce1167,cq0160),(ce2534,cq0042),(ce0739,cq0037),(ce1231,cq0290),(ce2535,cq0043),(ce1232,cq0051),(ce2536,cq0064),(ce2537,cq0010),(ce1446,cq0019),(ce2538,cq0018),(ce3510,cq0014),(ce2544,cq0121),(ce1170,cq0333),(ce2545,cq0122),(ce0744,cq0041),(ce1233,cq0345),(ce2546,cq0055),(ce1234,cq0034),(ce2547,cq0114),(ce2548,cq0017),(ce1448,cq0016),(ce2549,cq0042),(ce3515,cq0006),(ce2555,cq0553),(ce1173,cq0315),(ce2556,cq0902),(ce0751,cq0039),(ce1235,cq0288),(ce2557,cq0156),(ce1449,cq0017),(ce2558,cq0084),(ce2559,cq0020),(ce3519,cq0024),(ce2560,cq0018),(ce3520,cq0002),(ce2566,cq0170),(ce1236,cq0126),(ce2567,cq0736),(ce2568,cq0070),(ce2569,cq0104),(ce2570,cq0026),(ce2571,cq0017),(ce2572,cq0014),(ce2576,cq0171),(ce2577,cq0041),(ce2578,cq0903),(ce2579,cq0036),(ce2580,cq0182),(ce2581,cq0039),(ce2582,cq0010),(ce2585,cq0058),(ce2587,cq0034)]

private def clearedChunk0683 : Poly :=
  [(ce2589,cq0039),(ce2592,cq0039),(ce2593,cq0006),(ce4164,cq0016),(ce3592,cq0042),(ce3593,cq0043),(ce3594,cq0010),(ce2609,cq0037),(ce1179,cq0069),(ce2611,cq0051),(ce1255,cq0113),(ce2613,cq0019),(ce1457,cq0046),(ce2615,cq0014),(ce3598,cq0017),(ce2621,cq0039),(ce1258,cq0116),(ce2622,cq0017),(ce1182,cq0109),(ce1259,cq0736),(ce2623,cq0024),(ce1260,cq0254),(ce2624,cq0124),(ce2625,cq0002),(ce1459,cq0074),(ce2626,cq0018),(ce3602,cq0020),(ce2632,cq0037),(ce1263,cq0575),(ce2633,cq0021),(ce1185,cq0084),(ce1264,cq0280),(ce2634,cq0100),(ce1265,cq0185),(ce2635,cq0553),(ce2636,cq0006),(ce1461,cq0077),(ce2637,cq0042),(ce3607,cq0017),(ce2643,cq0104),(ce1268,cq0292),(ce2644,cq0115),(ce1269,cq0022),(ce1270,cq0198),(ce2645,cq0088),(ce1462,cq0172),(ce2646,cq0148),(ce2647,cq0014),(ce3612,cq0078),(ce2648,cq0018),(ce3614,cq0010),(ce2654,cq0124),(ce1274,cq0207),(ce2655,cq0113),(ce1463,cq0028),(ce2656,cq0905),(ce2657,cq0037),(ce3617,cq0015),(ce2658,cq0188),(ce2659,cq0006),(ce3618,cq0007),(ce2660,cq0014),(ce2664,cq0104),(ce2665,cq0121)]

private def clearedChunk0684 : Poly :=
  [(ce2666,cq0172),(ce2667,cq0032),(ce2668,cq0102),(ce2669,cq0028),(ce2670,cq0002),(ce2673,cq0037),(ce2674,cq0028),(ce2675,cq0036),(ce2676,cq0012),(ce2677,cq0007),(ce2680,cq0039),(ce2682,cq0006),(ce4166,cq0016),(ce3676,cq0042),(ce3677,cq0043),(ce3678,cq0010),(ce4167,cq0028),(ce1279,cq0121),(ce3682,cq0018),(ce1280,cq0122),(ce3683,cq0013),(ce3684,cq0055),(ce3685,cq0005),(ce3686,cq0017),(ce4168,cq0077),(ce1283,cq0553),(ce3691,cq0108),(ce1284,cq0902),(ce3692,cq0050),(ce3693,cq0156),(ce3694,cq0012),(ce3695,cq0020),(ce4169,cq0148),(ce1287,cq0170),(ce3700,cq0254),(ce1288,cq0736),(ce3701,cq0030),(ce3702,cq0104),(ce3703,cq0017),(ce3705,cq0017),(ce4170,cq0170),(ce1291,cq0171),(ce3710,cq0290),(ce3711,cq0903),(ce3712,cq0077),(ce3714,cq0182),(ce3715,cq0012),(ce3717,cq0010),(ce4171,cq0148),(ce4172,cq0058),(ce3721,cq0070),(ce3722,cq0034),(ce3723,cq0076),(ce3725,cq0039),(ce3726,cq0005),(ce4173,cq0077),(ce4174,cq0039),(ce3730,cq0021),(ce3731,cq0006),(ce3732,cq0039),(ce4175,cq0028),(ce3735,cq0012),(ce4176,cq0039),(ce3766,cq0017)]

private def clearedChunk0685 : Poly :=
  [(ce3768,cq0024),(ce3770,cq0002),(ce4177,cq0037),(ce3774,cq0021),(ce3776,cq0100),(ce3778,cq0006),(ce4178,cq0104),(ce3782,cq0115),(ce3784,cq0088),(ce3786,cq0014),(ce4179,cq0124),(ce3790,cq0113),(ce3792,cq0037),(ce3794,cq0006),(ce4180,cq0104),(ce3798,cq0172),(ce3800,cq0102),(ce3802,cq0002),(ce4181,cq0037),(ce3805,cq0036),(ce3807,cq0007),(ce4182,cq0039),(ce3810,cq0006)]

private def clearedChunk0686 : Poly :=
  [(ce2308,cq0012),(ce2309,cq0013),(ce2311,cq0014),(ce2313,cq0001),(ce2320,cq0036),(ce2321,cq0037),(ce2323,cq0018),(ce2325,cq0007),(ce2332,cq0034),(ce2333,cq0044),(ce2335,cq0042),(ce2337,cq0024),(ce2344,cq0036),(ce2345,cq0037),(ce2346,cq0018),(ce2347,cq0007),(ce4153,cq0012),(ce4154,cq0013),(ce4155,cq0014),(ce4156,cq0001),(ce2364,cq0015),(ce2366,cq0016),(ce2368,cq0017),(ce2370,cq0004),(ce2376,cq0018),(ce1109,cq0021),(ce2377,cq0019),(ce1192,cq0077),(ce2378,cq0020),(ce2379,cq0034),(ce2380,cq0008),(ce2381,cq0039),(ce2387,cq0059),(ce1112,cq0032),(ce2388,cq0124),(ce1193,cq0060),(ce2389,cq0052),(ce2390,cq0051),(ce2391,cq0013),(ce2392,cq0013),(ce2398,cq0125),(ce1115,cq0021),(ce2399,cq0553),(ce1194,cq0077),(ce2400,cq0110),(ce2401,cq0034),(ce2402,cq0043),(ce2403,cq0039),(ce2409,cq0089),(ce2410,cq0015),(ce2411,cq0148),(ce2412,cq0016),(ce2413,cq0032),(ce2414,cq0017),(ce2415,cq0013),(ce2416,cq0004),(ce2420,cq0067),(ce2421,cq0188),(ce2422,cq0033),(ce2423,cq0008),(ce4157,cq0015),(ce4158,cq0028),(ce4159,cq0006),(ce4160,cq0012)]

private def clearedChunk0687 : Poly :=
  [(ce3432,cq0013),(ce3433,cq0014),(ce3434,cq0001),(ce2439,cq0034),(ce1137,cq0036),(ce2441,cq0044),(ce1202,cq0037),(ce2443,cq0042),(ce1428,cq0018),(ce2445,cq0024),(ce3436,cq0007),(ce2451,cq0018),(ce1140,cq0073),(ce2452,cq0019),(ce0716,cq0034),(ce1203,cq0170),(ce2453,cq0020),(ce1204,cq0044),(ce2454,cq0056),(ce2455,cq0008),(ce1430,cq0042),(ce2456,cq0016),(ce3438,cq0024),(ce2462,cq0108),(ce1143,cq0302),(ce2463,cq0126),(ce0721,cq0036),(ce1205,cq0575),(ce2464,cq0029),(ce1206,cq0037),(ce2465,cq0065),(ce2466,cq0013),(ce1432,cq0018),(ce2467,cq0019),(ce3440,cq0007),(ce2473,cq0254),(ce1146,cq0189),(ce2474,cq0938),(ce0728,cq0012),(ce1207,cq0291),(ce2475,cq0115),(ce1433,cq0013),(ce2476,cq0089),(ce2477,cq0043),(ce3442,cq0014),(ce2478,cq0016),(ce3443,cq0001),(ce2484,cq0290),(ce1208,cq0122),(ce2485,cq0748),(ce2486,cq0171),(ce2487,cq0117),(ce2488,cq0068),(ce2489,cq0013),(ce2490,cq0024),(ce2494,cq0070),(ce2495,cq0036),(ce2496,cq0163),(ce2497,cq0041),(ce2498,cq0137),(ce2499,cq0012),(ce2500,cq0008),(ce2503,cq0021),(ce2504,cq0037)]

private def clearedChunk0688 : Poly :=
  [(ce2505,cq0012),(ce4161,cq0012),(ce4162,cq0007),(ce4163,cq0018),(ce3500,cq0019),(ce3501,cq0020),(ce3502,cq0008),(ce2521,cq0034),(ce1164,cq0059),(ce2523,cq0044),(ce1230,cq0124),(ce2525,cq0042),(ce1444,cq0052),(ce2527,cq0024),(ce3506,cq0013),(ce2533,cq0012),(ce1167,cq0186),(ce2534,cq0013),(ce0739,cq0125),(ce1231,cq0748),(ce2535,cq0014),(ce1232,cq0553),(ce2536,cq0113),(ce2537,cq0001),(ce1446,cq0110),(ce2538,cq0016),(ce3510,cq0043),(ce2544,cq0034),(ce1170,cq0345),(ce2545,cq0058),(ce0744,cq0089),(ce1233,cq0568),(ce2546,cq0049),(ce1234,cq0148),(ce2547,cq0254),(ce2548,cq0007),(ce1448,cq0032),(ce2549,cq0019),(ce3515,cq0013),(ce2555,cq0117),(ce1173,cq0226),(ce2556,cq0156),(ce0751,cq0067),(ce1235,cq0381),(ce2557,cq0082),(ce1449,cq0188),(ce2558,cq0185),(ce2559,cq0024),(ce3519,cq0033),(ce2560,cq0016),(ce3520,cq0008),(ce2566,cq0113),(ce1236,cq0208),(ce2567,cq0124),(ce1450,cq0015),(ce2568,cq0924),(ce2569,cq0034),(ce3522,cq0028),(ce2570,cq0172),(ce2571,cq0007),(ce3523,cq0006),(ce2572,cq0024),(ce2576,cq0117),(ce2577,cq0108)]

private def clearedChunk0689 : Poly :=
  [(ce2578,cq0188),(ce2579,cq0077),(ce2580,cq0095),(ce2581,cq0015),(ce2582,cq0001),(ce2585,cq0034),(ce2586,cq0015),(ce2587,cq0041),(ce2588,cq0039),(ce2589,cq0006),(ce2592,cq0012),(ce2593,cq0007),(ce4164,cq0018),(ce3592,cq0019),(ce3593,cq0020),(ce3594,cq0008),(ce2609,cq0015),(ce1179,cq0108),(ce2611,cq0016),(ce1255,cq0126),(ce2613,cq0017),(ce1457,cq0029),(ce2615,cq0004),(ce3598,cq0013),(ce1258,cq0032),(ce1182,cq0254),(ce1259,cq0121),(ce1260,cq0938),(ce2624,cq0025),(ce1459,cq0115),(ce2626,cq0039),(ce3602,cq0043),(ce1263,cq0185),(ce1185,cq0290),(ce1264,cq0553),(ce1265,cq0748),(ce2635,cq0075),(ce1461,cq0117),(ce2637,cq0013),(ce3607,cq0013),(ce1268,cq0290),(ce1269,cq0070),(ce1270,cq0170),(ce1462,cq0163),(ce2646,cq0032),(ce3612,cq0137),(ce2648,cq0039),(ce3614,cq0008),(ce1274,cq0185),(ce1463,cq0021),(ce2656,cq0171),(ce3617,cq0037),(ce2658,cq0031),(ce3618,cq0012),(ce2660,cq0004),(ce2665,cq0032),(ce4165,cq0012),(ce2667,cq0058),(ce3620,cq0007),(ce2669,cq0012),(ce2674,cq0015),(ce2676,cq0039),(ce4166,cq0012),(ce3676,cq0013)]

private def clearedChunk0690 : Poly :=
  [(ce3677,cq0014),(ce3678,cq0001),(ce1279,cq0034),(ce1280,cq0058),(ce3684,cq0049),(ce3686,cq0007),(ce1283,cq0117),(ce1284,cq0156),(ce3693,cq0082),(ce3695,cq0024),(ce1287,cq0113),(ce1288,cq0124),(ce3702,cq0034),(ce3705,cq0007),(ce1291,cq0117),(ce3711,cq0188),(ce3714,cq0095),(ce3717,cq0001),(ce4172,cq0034),(ce3722,cq0041),(ce3725,cq0006),(ce4174,cq0012),(ce3731,cq0007)]

private def clearedChunk0691 : Poly :=
  [(ce2298,cq0039),(ce2300,cq0017),(ce2302,cq0024),(ce2304,cq0002),(ce2310,cq0041),(ce2312,cq0034),(ce2314,cq0016),(ce2316,cq0006),(ce2322,cq0037),(ce2324,cq0051),(ce2326,cq0019),(ce2328,cq0014),(ce2334,cq0041),(ce2336,cq0034),(ce2338,cq0016),(ce2340,cq0006),(ce3953,cq0039),(ce3917,cq0017),(ce3918,cq0024),(ce3919,cq0002),(ce3954,cq0028),(ce3920,cq0018),(ce3921,cq0013),(ce3922,cq0005),(ce2366,cq0041),(ce1311,cq0058),(ce2368,cq0034),(ce1413,cq0032),(ce2370,cq0016),(ce3923,cq0037),(ce2372,cq0006),(ce3924,cq0012),(ce1192,cq0060),(ce1312,cq0077),(ce2379,cq0125),(ce1415,cq0083),(ce2381,cq0188),(ce3925,cq0044),(ce2383,cq0015),(ce3926,cq0017),(ce1193,cq0116),(ce1313,cq0058),(ce2390,cq0736),(ce1417,cq0032),(ce2392,cq0124),(ce3927,cq0037),(ce2394,cq0018),(ce3928,cq0012),(ce1194,cq0160),(ce1418,cq0028),(ce2401,cq0318),(ce3929,cq0018),(ce2403,cq0104),(ce3930,cq0013),(ce2405,cq0015),(ce3931,cq0005),(ce2412,cq0077),(ce2414,cq0059),(ce2416,cq0035),(ce2418,cq0006),(ce3958,cq0028),(ce3932,cq0015),(ce3933,cq0007),(ce3959,cq0039)]

private def clearedChunk0692 : Poly :=
  [(ce3934,cq0017),(ce3935,cq0024),(ce3936,cq0002),(ce3432,cq0058),(ce1316,cq0041),(ce3433,cq0032),(ce1427,cq0034),(ce3434,cq0037),(ce3937,cq0016),(ce3435,cq0012),(ce3938,cq0006),(ce2441,cq0037),(ce1202,cq0277),(ce2443,cq0051),(ce0712,cq0037),(ce1428,cq0302),(ce2445,cq0019),(ce1429,cq0051),(ce3436,cq0171),(ce2447,cq0014),(ce3939,cq0019),(ce3437,cq0036),(ce3940,cq0014),(ce1203,cq0148),(ce1204,cq0334),(ce2454,cq0202),(ce0717,cq0041),(ce1430,cq0198),(ce2456,cq0142),(ce1431,cq0034),(ce3438,cq0170),(ce2458,cq0018),(ce3941,cq0016),(ce3439,cq0034),(ce3942,cq0006),(ce1205,cq0630),(ce1206,cq0289),(ce2465,cq0968),(ce0724,cq0039),(ce1432,cq0255),(ce2467,cq0162),(ce3943,cq0017),(ce3440,cq0148),(ce2469,cq0042),(ce3944,cq0024),(ce3441,cq0036),(ce3945,cq0002),(ce1207,cq0334),(ce1433,cq0084),(ce2476,cq0521),(ce3442,cq0073),(ce2478,cq0173),(ce3443,cq0055),(ce2480,cq0018),(ce3444,cq0012),(ce2486,cq0277),(ce3963,cq0041),(ce2488,cq0318),(ce3946,cq0036),(ce2490,cq0090),(ce3947,cq0039),(ce2492,cq0014),(ce2497,cq0055),(ce2499,cq0021)]

private def clearedChunk0693 : Poly :=
  [(ce2501,cq0013),(ce3966,cq0039),(ce3948,cq0006),(ce3496,cq0041),(ce3497,cq0034),(ce3498,cq0016),(ce3499,cq0006),(ce3500,cq0077),(ce1318,cq0060),(ce3501,cq0083),(ce1443,cq0125),(ce3502,cq0044),(ce3503,cq0188),(ce3504,cq0017),(ce3505,cq0015),(ce2523,cq0041),(ce1230,cq0291),(ce2525,cq0034),(ce0735,cq0116),(ce1444,cq0228),(ce2527,cq0016),(ce1445,cq0736),(ce3506,cq0940),(ce2529,cq0006),(ce3507,cq0124),(ce3508,cq0034),(ce3509,cq0018),(ce1231,cq0126),(ce1232,cq0908),(ce2536,cq0185),(ce0740,cq0160),(ce1446,cq0969),(ce2538,cq0057),(ce1447,cq0318),(ce3510,cq0258),(ce2540,cq0015),(ce3511,cq0104),(ce3512,cq0051),(ce3513,cq0015),(ce1233,cq0207),(ce1234,cq0401),(ce2547,cq0418),(ce0747,cq0077),(ce1448,cq0257),(ce2549,cq0084),(ce3514,cq0059),(ce3515,cq0192),(ce2551,cq0018),(ce3516,cq0035),(ce3517,cq0034),(ce3518,cq0006),(ce1235,cq0291),(ce1449,cq0486),(ce2558,cq0489),(ce3973,cq0028),(ce3519,cq0255),(ce2560,cq0294),(ce3949,cq0015),(ce3520,cq0294),(ce2562,cq0015),(ce3950,cq0007),(ce3521,cq0017),(ce2568,cq0170),(ce3522,cq0124)]

private def clearedChunk0694 : Poly :=
  [(ce2570,cq0318),(ce3523,cq0108),(ce2572,cq0044),(ce3524,cq0016),(ce2574,cq0006),(ce2579,cq0069),(ce3976,cq0028),(ce2581,cq0029),(ce3951,cq0012),(ce2583,cq0013),(ce2588,cq0028),(ce2590,cq0012),(ce3588,cq0037),(ce3589,cq0051),(ce3590,cq0019),(ce3591,cq0014),(ce3592,cq0058),(ce1333,cq0148),(ce3593,cq0032),(ce1456,cq0202),(ce3594,cq0037),(ce3595,cq0142),(ce3596,cq0012),(ce3597,cq0018),(ce2611,cq0039),(ce1255,cq0748),(ce2613,cq0017),(ce1019,cq0630),(ce1457,cq0288),(ce2615,cq0024),(ce1458,cq0968),(ce3598,cq0173),(ce2617,cq0002),(ce3599,cq0162),(ce3600,cq0036),(ce3601,cq0042),(ce1259,cq0037),(ce1260,cq0346),(ce2624,cq0021),(ce1025,cq0334),(ce1459,cq0906),(ce2626,cq0100),(ce1460,cq0521),(ce3602,cq0315),(ce2628,cq0006),(ce3603,cq0173),(ce3604,cq0034),(ce3605,cq0018),(ce1264,cq0104),(ce1265,cq0342),(ce2635,cq0115),(ce1030,cq0277),(ce1461,cq0229),(ce2637,cq0088),(ce3606,cq0318),(ce3607,cq0251),(ce2639,cq0014),(ce3608,cq0090),(ce3609,cq0036),(ce3610,cq0014),(ce1270,cq0124),(ce1462,cq0292),(ce2646,cq0113),(ce3611,cq0055)]

private def clearedChunk0695 : Poly :=
  [(ce3612,cq0255),(ce2648,cq0037),(ce3613,cq0021),(ce3614,cq0060),(ce2650,cq0006),(ce3615,cq0013),(ce3616,cq0012),(ce2656,cq0104),(ce3617,cq0160),(ce2658,cq0172),(ce3986,cq0039),(ce3618,cq0113),(ce2660,cq0102),(ce3952,cq0006),(ce3619,cq0016),(ce2662,cq0002),(ce2667,cq0037),(ce3620,cq0041),(ce2669,cq0036),(ce3621,cq0015),(ce2671,cq0007),(ce2676,cq0039),(ce2678,cq0006),(ce3672,cq0041),(ce3673,cq0034),(ce3674,cq0016),(ce3675,cq0006),(ce3676,cq0028),(ce1336,cq0126),(ce3677,cq0018),(ce1464,cq0185),(ce3678,cq0013),(ce3679,cq0057),(ce3680,cq0005),(ce3681,cq0015),(ce1280,cq0077),(ce1339,cq0207),(ce3684,cq0108),(ce1465,cq0418),(ce3686,cq0050),(ce3688,cq0084),(ce3689,cq0012),(ce3690,cq0018),(ce1284,cq0148),(ce1342,cq0291),(ce3693,cq0254),(ce1466,cq0489),(ce3695,cq0030),(ce3697,cq0294),(ce3698,cq0017),(ce3699,cq0015),(ce1288,cq0170),(ce1467,cq0170),(ce3702,cq0290),(ce3704,cq0318),(ce3705,cq0077),(ce3707,cq0044),(ce3708,cq0012),(ce3709,cq0006),(ce3711,cq0148),(ce3713,cq0069),(ce3714,cq0070),(ce3716,cq0029),(ce3717,cq0076)]

private def clearedChunk0696 : Poly :=
  [(ce3719,cq0013),(ce3720,cq0005),(ce3722,cq0077),(ce3724,cq0028),(ce3725,cq0021),(ce3727,cq0012),(ce3728,cq0039),(ce3731,cq0028),(ce3733,cq0012),(ce3762,cq0039),(ce3763,cq0017),(ce3764,cq0024),(ce3765,cq0002),(ce3767,cq0037),(ce3769,cq0021),(ce3771,cq0100),(ce3773,cq0006),(ce3775,cq0104),(ce3777,cq0115),(ce3779,cq0088),(ce3781,cq0014),(ce3783,cq0124),(ce3785,cq0113),(ce3787,cq0037),(ce3789,cq0006),(ce3791,cq0104),(ce3793,cq0172),(ce3795,cq0102),(ce3797,cq0002),(ce3799,cq0037),(ce3801,cq0036),(ce3803,cq0007),(ce3806,cq0039),(ce3808,cq0006)]

private def clearedChunk0697 : Poly :=
  [(ce2376,cq0039),(ce2377,cq0012),(ce2378,cq0004),(ce2387,cq0041),(ce2388,cq0036),(ce2389,cq0039),(ce2398,cq0037),(ce2399,cq0034),(ce2400,cq0013),(ce2409,cq0041),(ce2411,cq0036),(ce2413,cq0039),(ce2420,cq0039),(ce2421,cq0012),(ce2422,cq0004),(ce2439,cq0028),(ce2441,cq0015),(ce2443,cq0007),(ce2451,cq0016),(ce1140,cq0050),(ce2452,cq0018),(ce1203,cq0025),(ce2453,cq0024),(ce2454,cq0081),(ce2462,cq0069),(ce1143,cq0058),(ce2463,cq0075),(ce1205,cq0021),(ce2464,cq0016),(ce2465,cq0028),(ce2473,cq0109),(ce1146,cq0028),(ce2474,cq0122),(ce1207,cq0015),(ce2475,cq0019),(ce2476,cq0007),(ce2484,cq0084),(ce1208,cq0015),(ce2485,cq0083),(ce2486,cq0028),(ce2487,cq0016),(ce2488,cq0006),(ce2494,cq0022),(ce2495,cq0012),(ce2496,cq0025),(ce2497,cq0039),(ce2498,cq0024),(ce2499,cq0005),(ce2503,cq0028),(ce2504,cq0012),(ce4163,cq0039),(ce3500,cq0012),(ce3501,cq0004),(ce2521,cq0037),(ce1164,cq0028),(ce2523,cq0034),(ce1230,cq0015),(ce2525,cq0013),(ce1444,cq0007),(ce2533,cq0016),(ce1167,cq0109),(ce2534,cq0018),(ce0739,cq0015),(ce1231,cq0089)]

private def clearedChunk0698 : Poly :=
  [(ce2535,cq0024),(ce1232,cq0028),(ce2536,cq0076),(ce1446,cq0006),(ce2544,cq0121),(ce1170,cq0251),(ce2545,cq0059),(ce0744,cq0021),(ce1233,cq0254),(ce2546,cq0016),(ce1234,cq0058),(ce2547,cq0050),(ce1448,cq0015),(ce2555,cq0553),(ce1173,cq0160),(ce2556,cq0125),(ce0751,cq0025),(ce1235,cq0113),(ce2557,cq0019),(ce1449,cq0050),(ce2558,cq0016),(ce3519,cq0038),(ce2566,cq0170),(ce1236,cq0028),(ce2567,cq0089),(ce1450,cq0015),(ce2569,cq0016),(ce3522,cq0028),(ce2570,cq0006),(ce3523,cq0006),(ce2576,cq0171),(ce2577,cq0034),(ce2578,cq0067),(ce2579,cq0041),(ce2580,cq0024),(ce2581,cq0006),(ce2585,cq0058),(ce2586,cq0015),(ce2587,cq0015),(ce2588,cq0039),(ce2592,cq0039),(ce4164,cq0016),(ce1332,cq0012),(ce3592,cq0018),(ce1333,cq0039),(ce3593,cq0024),(ce1456,cq0005),(ce2609,cq0037),(ce1179,cq0055),(ce2611,cq0034),(ce0765,cq0036),(ce1255,cq0051),(ce2613,cq0013),(ce1019,cq0041),(ce1457,cq0028),(ce1458,cq0012),(ce2621,cq0039),(ce1258,cq0114),(ce2622,cq0012),(ce1182,cq0037),(ce1259,cq0183),(ce2623,cq0004),(ce0771,cq0034),(ce1260,cq0036)]

private def clearedChunk0699 : Poly :=
  [(ce2624,cq0119),(ce1025,cq0037),(ce1459,cq0007),(ce1460,cq0017),(ce2632,cq0037),(ce1263,cq0334),(ce2633,cq0023),(ce1185,cq0108),(ce1264,cq0905),(ce2634,cq0039),(ce0777,cq0036),(ce1265,cq0069),(ce2635,cq0058),(ce1030,cq0041),(ce1461,cq0018),(ce3606,cq0012),(ce2643,cq0104),(ce1268,cq0493),(ce2644,cq0029),(ce1269,cq0184),(ce1270,cq0476),(ce2645,cq0013),(ce1033,cq0012),(ce1462,cq0294),(ce2646,cq0019),(ce3611,cq0039),(ce3612,cq0027),(ce3613,cq0005),(ce2654,cq0124),(ce1274,cq0148),(ce2655,cq0029),(ce1463,cq0083),(ce2656,cq0032),(ce2657,cq0039),(ce3617,cq0022),(ce2658,cq0007),(ce3618,cq0012),(ce2664,cq0104),(ce2665,cq0039),(ce2666,cq0023),(ce4165,cq0036),(ce2667,cq0039),(ce2668,cq0004),(ce3620,cq0028),(ce2669,cq0005),(ce2673,cq0037),(ce2674,cq0036),(ce2675,cq0012),(ce2676,cq0039),(ce2680,cq0039),(ce2681,cq0012),(ce4166,cq0016),(ce1335,cq0015),(ce3676,cq0018),(ce1336,cq0028),(ce3677,cq0024),(ce1464,cq0006),(ce4167,cq0028),(ce1279,cq0069),(ce3682,cq0015),(ce1338,cq0029),(ce1280,cq0032),(ce3683,cq0007),(ce1339,cq0044)]

private def clearedChunk0700 : Poly :=
  [(ce3684,cq0097),(ce1465,cq0015),(ce4168,cq0077),(ce1283,cq0187),(ce3691,cq0029),(ce1341,cq0113),(ce1284,cq0108),(ce3692,cq0028),(ce1342,cq0121),(ce3693,cq0097),(ce1466,cq0018),(ce4169,cq0148),(ce1287,cq0055),(ce3700,cq0113),(ce1344,cq0113),(ce1288,cq0036),(ce3701,cq0016),(ce1467,cq0069),(ce3704,cq0015),(ce4170,cq0170),(ce1291,cq0117),(ce3710,cq0113),(ce1468,cq0029),(ce3711,cq0044),(ce3712,cq0028),(ce3713,cq0037),(ce3714,cq0079),(ce3716,cq0006),(ce4171,cq0148),(ce4172,cq0122),(ce3721,cq0029),(ce4183,cq0015),(ce3722,cq0058),(ce3723,cq0007),(ce3724,cq0039),(ce3725,cq0006),(ce4173,cq0077),(ce4174,cq0067),(ce3730,cq0015),(ce3731,cq0028),(ce4175,cq0028),(ce4184,cq0015),(ce4176,cq0039),(ce4185,cq0012),(ce3766,cq0012),(ce3767,cq0039),(ce3768,cq0004),(ce3769,cq0005),(ce4177,cq0037),(ce4186,cq0034),(ce3774,cq0023),(ce3775,cq0035),(ce3776,cq0039),(ce3777,cq0012),(ce4178,cq0104),(ce4187,cq0117),(ce3782,cq0029),(ce3783,cq0055),(ce3784,cq0013),(ce3785,cq0017),(ce4179,cq0124),(ce4188,cq0113),(ce3790,cq0029),(ce3791,cq0055)]

private def clearedChunk0701 : Poly :=
  [(ce3792,cq0039),(ce3793,cq0012),(ce4180,cq0104),(ce4189,cq0117),(ce3798,cq0023),(ce3799,cq0035),(ce3800,cq0004),(ce3801,cq0005),(ce4181,cq0037),(ce4190,cq0034),(ce3805,cq0012),(ce3806,cq0039),(ce4182,cq0039),(ce4191,cq0012)]

private def clearedChunk0702 : Poly :=
  [(ce2298,cq0006),(ce2300,cq0024),(ce2302,cq0010),(ce2304,cq0000),(ce2308,cq0039),(ce2309,cq0017),(ce2310,cq0015),(ce2311,cq0024),(ce2312,cq0016),(ce2313,cq0002),(ce2314,cq0017),(ce2316,cq0004),(ce2320,cq0041),(ce2321,cq0034),(ce2322,cq0018),(ce2323,cq0016),(ce2324,cq0019),(ce2325,cq0006),(ce2326,cq0020),(ce2328,cq0008),(ce2332,cq0037),(ce2333,cq0051),(ce2334,cq0015),(ce2335,cq0019),(ce2336,cq0016),(ce2337,cq0014),(ce2338,cq0017),(ce2340,cq0004),(ce2344,cq0041),(ce2345,cq0034),(ce3953,cq0006),(ce2346,cq0016),(ce3917,cq0024),(ce2347,cq0006),(ce3918,cq0010),(ce3919,cq0000),(ce4153,cq0039),(ce4154,cq0017),(ce4155,cq0024),(ce4156,cq0002),(ce3954,cq0012),(ce3920,cq0013),(ce3921,cq0014),(ce3922,cq0001),(ce2364,cq0028),(ce2366,cq0023),(ce1311,cq0036),(ce2368,cq0019),(ce1413,cq0037),(ce2370,cq0038),(ce3923,cq0018),(ce2372,cq0004),(ce3924,cq0007),(ce2376,cq0041),(ce1109,cq0058),(ce2377,cq0034),(ce1192,cq0383),(ce2378,cq0016),(ce1312,cq0034),(ce2379,cq0064),(ce2380,cq0006),(ce1415,cq0044),(ce2381,cq0140),(ce3925,cq0042)]

private def clearedChunk0703 : Poly :=
  [(ce2383,cq0039),(ce3926,cq0024),(ce2387,cq0060),(ce1112,cq0077),(ce2388,cq0125),(ce1193,cq0393),(ce2389,cq0188),(ce1313,cq0036),(ce2390,cq0114),(ce2391,cq0015),(ce1417,cq0037),(ce2392,cq0132),(ce3927,cq0018),(ce2394,cq0013),(ce3928,cq0007),(ce2398,cq0116),(ce1115,cq0058),(ce2399,cq0736),(ce1194,cq0125),(ce2400,cq0124),(ce1418,cq0012),(ce2401,cq0084),(ce2402,cq0018),(ce3929,cq0013),(ce2403,cq0068),(ce3930,cq0014),(ce2405,cq0039),(ce3931,cq0001),(ce2409,cq0160),(ce2410,cq0028),(ce2411,cq0318),(ce2412,cq0051),(ce2413,cq0104),(ce2414,cq0026),(ce2415,cq0015),(ce2416,cq0095),(ce2418,cq0004),(ce2420,cq0077),(ce2421,cq0059),(ce3958,cq0012),(ce2422,cq0035),(ce3932,cq0039),(ce2423,cq0006),(ce3933,cq0005),(ce4157,cq0028),(ce4158,cq0015),(ce4159,cq0007),(ce3959,cq0006),(ce3934,cq0024),(ce3935,cq0010),(ce3936,cq0000),(ce4160,cq0039),(ce3432,cq0031),(ce1316,cq0015),(ce3433,cq0154),(ce1427,cq0016),(ce3434,cq0151),(ce3937,cq0017),(ce3435,cq0007),(ce3938,cq0004),(ce2439,cq0058),(ce1137,cq0041),(ce2441,cq0117),(ce1202,cq0089)]

private def clearedChunk0704 : Poly :=
  [(ce2443,cq0090),(ce0712,cq0018),(ce1428,cq0147),(ce2445,cq0027),(ce1429,cq0019),(ce3436,cq0075),(ce2447,cq0008),(ce3939,cq0020),(ce3437,cq0028),(ce3940,cq0008),(ce2451,cq0037),(ce1140,cq0277),(ce2452,cq0051),(ce0716,cq0037),(ce1203,cq0970),(ce2453,cq0019),(ce1204,cq0971),(ce2454,cq0886),(ce2455,cq0014),(ce0717,cq0015),(ce1430,cq0972),(ce2456,cq0375),(ce1431,cq0016),(ce3438,cq0197),(ce2458,cq0013),(ce3941,cq0017),(ce3439,cq0016),(ce3942,cq0004),(ce2462,cq0148),(ce1143,cq0334),(ce2463,cq0202),(ce0721,cq0041),(ce1205,cq0973),(ce2464,cq0142),(ce1206,cq0393),(ce2465,cq0974),(ce2466,cq0018),(ce0724,cq0006),(ce1432,cq0940),(ce2467,cq0164),(ce3943,cq0024),(ce3440,cq0110),(ce2469,cq0043),(ce3944,cq0010),(ce3441,cq0028),(ce3945,cq0000),(ce2473,cq0630),(ce1146,cq0289),(ce2474,cq0968),(ce0728,cq0039),(ce1207,cq0321),(ce2475,cq0162),(ce1433,cq0165),(ce2476,cq0917),(ce2477,cq0042),(ce3442,cq0139),(ce2478,cq0115),(ce3443,cq0206),(ce2480,cq0013),(ce3444,cq0007),(ce2484,cq0334),(ce1208,cq0084),(ce2485,cq0521),(ce2486,cq0771)]

private def clearedChunk0705 : Poly :=
  [(ce2487,cq0173),(ce3963,cq0015),(ce2488,cq0160),(ce2489,cq0018),(ce3946,cq0028),(ce2490,cq0137),(ce3947,cq0006),(ce2492,cq0008),(ce2494,cq0277),(ce2495,cq0041),(ce2496,cq0318),(ce2497,cq0051),(ce2498,cq0090),(ce2499,cq0035),(ce2500,cq0014),(ce2501,cq0014),(ce2503,cq0055),(ce2504,cq0021),(ce3966,cq0006),(ce2505,cq0013),(ce3948,cq0004),(ce4161,cq0039),(ce4162,cq0006),(ce3496,cq0015),(ce3497,cq0016),(ce3498,cq0017),(ce3499,cq0004),(ce4163,cq0041),(ce3500,cq0032),(ce1318,cq0051),(ce3501,cq0077),(ce1443,cq0030),(ce3502,cq0023),(ce3503,cq0137),(ce3504,cq0024),(ce3505,cq0039),(ce2521,cq0077),(ce1164,cq0060),(ce2523,cq0113),(ce1230,cq0278),(ce2525,cq0077),(ce0735,cq0108),(ce1444,cq0975),(ce2527,cq0018),(ce1445,cq0126),(ce3506,cq0091),(ce2529,cq0004),(ce3507,cq0029),(ce3508,cq0016),(ce3509,cq0013),(ce2533,cq0041),(ce1167,cq0291),(ce2534,cq0034),(ce0739,cq0116),(ce1231,cq0488),(ce2535,cq0016),(ce1232,cq0814),(ce2536,cq0192),(ce2537,cq0006),(ce0740,cq0059),(ce1446,cq0612),(ce2538,cq0976),(ce1447,cq0060),(ce3510,cq0318)]

private def clearedChunk0706 : Poly :=
  [(ce2540,cq0039),(ce3511,cq0087),(ce3512,cq0019),(ce3513,cq0039),(ce2544,cq0126),(ce1170,cq0908),(ce2545,cq0185),(ce0744,cq0160),(ce1233,cq0781),(ce2546,cq0057),(ce1234,cq0576),(ce2547,cq0977),(ce2548,cq0015),(ce0747,cq0034),(ce1448,cq0203),(ce2549,cq0383),(ce3514,cq0050),(ce3515,cq0184),(ce2551,cq0013),(ce3516,cq0053),(ce3517,cq0016),(ce3518,cq0004),(ce2555,cq0207),(ce1173,cq0401),(ce2556,cq0418),(ce0751,cq0077),(ce1235,cq0784),(ce2557,cq0084),(ce1449,cq0208),(ce2558,cq0253),(ce2559,cq0018),(ce3973,cq0012),(ce3519,cq0930),(ce2560,cq0169),(ce3949,cq0039),(ce3520,cq0067),(ce2562,cq0039),(ce3950,cq0005),(ce3521,cq0024),(ce2566,cq0291),(ce1236,cq0486),(ce2567,cq0489),(ce1450,cq0028),(ce2568,cq0193),(ce2569,cq0294),(ce3522,cq0032),(ce2570,cq0940),(ce2571,cq0015),(ce3523,cq0026),(ce2572,cq0034),(ce3524,cq0017),(ce2574,cq0004),(ce2576,cq0170),(ce2577,cq0124),(ce2578,cq0318),(ce2579,cq0135),(ce2580,cq0044),(ce3976,cq0012),(ce2581,cq0058),(ce2582,cq0006),(ce3951,cq0007),(ce2583,cq0014),(ce2585,cq0069),(ce2586,cq0028)]

private def clearedChunk0707 : Poly :=
  [(ce2587,cq0029),(ce2588,cq0015),(ce2589,cq0013),(ce2590,cq0007),(ce2592,cq0028),(ce2593,cq0012),(ce3588,cq0018),(ce3589,cq0019),(ce3590,cq0020),(ce3591,cq0008),(ce4164,cq0037),(ce3592,cq0075),(ce1333,cq0117),(ce3593,cq0090),(ce1456,cq0294),(ce3594,cq0128),(ce3595,cq0134),(ce3596,cq0007),(ce3597,cq0013),(ce2609,cq0058),(ce1179,cq0148),(ce2611,cq0172),(ce1255,cq0489),(ce2613,cq0154),(ce1019,cq0144),(ce1457,cq0545),(ce2615,cq0145),(ce1458,cq0909),(ce3598,cq0169),(ce2617,cq0000),(ce3599,cq0169),(ce3600,cq0028),(ce3601,cq0043),(ce2621,cq0039),(ce1258,cq0748),(ce2622,cq0017),(ce1182,cq0630),(ce1259,cq0978),(ce2623,cq0024),(ce1260,cq0979),(ce2624,cq0114),(ce2625,cq0002),(ce1025,cq0186),(ce1459,cq0956),(ce2626,cq0129),(ce1460,cq0534),(ce3602,cq0354),(ce2628,cq0004),(ce3603,cq0165),(ce3604,cq0016),(ce3605,cq0013),(ce2632,cq0037),(ce1263,cq0346),(ce2633,cq0021),(ce1185,cq0334),(ce1264,cq0980),(ce2634,cq0100),(ce1265,cq0583),(ce2635,cq0981),(ce2636,cq0006),(ce1030,cq0083),(ce1461,cq0196),(ce2637,cq0931),(ce3606,cq0060)]

private def clearedChunk0708 : Poly :=
  [(ce3607,cq0089),(ce2639,cq0008),(ce3608,cq0141),(ce3609,cq0028),(ce3610,cq0008),(ce2643,cq0104),(ce1268,cq0342),(ce2644,cq0115),(ce1269,cq0277),(ce1270,cq0952),(ce2645,cq0088),(ce1462,cq0691),(ce2646,cq0333),(ce2647,cq0014),(ce3611,cq0023),(ce3612,cq0982),(ce2648,cq0025),(ce3613,cq0041),(ce3614,cq0134),(ce2650,cq0004),(ce3615,cq0014),(ce3616,cq0007),(ce2654,cq0124),(ce1274,cq0292),(ce2655,cq0113),(ce1463,cq0055),(ce2656,cq0983),(ce2657,cq0037),(ce3617,cq0122),(ce2658,cq0984),(ce2659,cq0006),(ce3986,cq0006),(ce3618,cq0180),(ce2660,cq0168),(ce3952,cq0004),(ce3619,cq0017),(ce2662,cq0000),(ce2664,cq0104),(ce2665,cq0160),(ce2666,cq0172),(ce4165,cq0039),(ce2667,cq0135),(ce2668,cq0102),(ce3620,cq0053),(ce2669,cq0035),(ce2670,cq0002),(ce3621,cq0039),(ce2671,cq0005),(ce2673,cq0037),(ce2674,cq0041),(ce2675,cq0036),(ce2676,cq0053),(ce2677,cq0007),(ce2678,cq0004),(ce2680,cq0039),(ce2682,cq0006),(ce3672,cq0015),(ce3673,cq0016),(ce3674,cq0017),(ce3675,cq0004),(ce4166,cq0041),(ce3676,cq0025),(ce1336,cq0067),(ce3677,cq0019)]

private def clearedChunk0709 : Poly :=
  [(ce1464,cq0104),(ce3678,cq0079),(ce3679,cq0063),(ce3680,cq0001),(ce3681,cq0039),(ce4167,cq0028),(ce1279,cq0126),(ce3682,cq0018),(ce1280,cq0318),(ce3683,cq0013),(ce1339,cq0070),(ce3684,cq0086),(ce3685,cq0005),(ce1465,cq0842),(ce3686,cq0031),(ce3688,cq0032),(ce3689,cq0007),(ce3690,cq0013),(ce4168,cq0077),(ce1283,cq0207),(ce3691,cq0108),(ce1284,cq0691),(ce3692,cq0050),(ce1342,cq0185),(ce3693,cq0782),(ce3694,cq0012),(ce1466,cq0116),(ce3695,cq0052),(ce3697,cq0085),(ce3698,cq0024),(ce3699,cq0039),(ce4169,cq0148),(ce1287,cq0291),(ce3700,cq0254),(ce1288,cq0228),(ce3701,cq0030),(ce1467,cq0113),(ce3702,cq0930),(ce3703,cq0017),(ce3704,cq0060),(ce3705,cq0021),(ce3707,cq0042),(ce3708,cq0007),(ce3709,cq0004),(ce4170,cq0170),(ce1291,cq0170),(ce3710,cq0290),(ce3711,cq0851),(ce3712,cq0077),(ce3713,cq0025),(ce3714,cq0086),(ce3715,cq0012),(ce3716,cq0035),(ce3717,cq0027),(ce3719,cq0014),(ce3720,cq0001),(ce4171,cq0148),(ce4172,cq0069),(ce3721,cq0070),(ce3722,cq0108),(ce3723,cq0076),(ce3724,cq0012),(ce3725,cq0076),(ce3726,cq0005)]

private def clearedChunk0710 : Poly :=
  [(ce3727,cq0007),(ce3728,cq0006),(ce4173,cq0077),(ce4174,cq0028),(ce3730,cq0021),(ce3731,cq0015),(ce3732,cq0039),(ce3733,cq0007),(ce4175,cq0028),(ce3735,cq0012),(ce3762,cq0006),(ce3763,cq0024),(ce3764,cq0010),(ce3765,cq0000),(ce4176,cq0039),(ce3766,cq0017),(ce3767,cq0018),(ce3768,cq0024),(ce3769,cq0041),(ce3770,cq0002),(ce3771,cq0038),(ce3773,cq0004),(ce4177,cq0037),(ce3774,cq0021),(ce3775,cq0087),(ce3776,cq0100),(ce3777,cq0181),(ce3778,cq0006),(ce3779,cq0027),(ce3781,cq0008),(ce4178,cq0104),(ce3782,cq0115),(ce3783,cq0029),(ce3784,cq0088),(ce3785,cq0055),(ce3786,cq0014),(ce3787,cq0018),(ce3789,cq0004),(ce4179,cq0124),(ce3790,cq0113),(ce3791,cq0087),(ce3792,cq0037),(ce3793,cq0182),(ce3794,cq0006),(ce3795,cq0145),(ce3797,cq0000),(ce4180,cq0104),(ce3798,cq0172),(ce3799,cq0018),(ce3800,cq0102),(ce3801,cq0028),(ce3802,cq0002),(ce3803,cq0005),(ce4181,cq0037),(ce3805,cq0036),(ce3806,cq0006),(ce3807,cq0007),(ce3808,cq0004),(ce4182,cq0039),(ce3810,cq0006)]

private def clearedPolynomial0000 : Poly :=
  clearedChunk0000

private def clearedPolynomial0001 : Poly :=
  []

private def clearedPolynomial0002 : Poly :=
  clearedChunk0001

private def clearedPolynomial0003 : Poly :=
  clearedChunk0002

private def clearedPolynomial0004 : Poly :=
  clearedChunk0003

private def clearedPolynomial0005 : Poly :=
  clearedChunk0004

private def clearedPolynomial0006 : Poly :=
  clearedChunk0005

private def clearedPolynomial0007 : Poly :=
  clearedChunk0006

private def clearedPolynomial0008 : Poly :=
  clearedChunk0007

private def clearedPolynomial0009 : Poly :=
  clearedChunk0008

private def clearedPolynomial0010 : Poly :=
  clearedChunk0009

private def clearedPolynomial0011 : Poly :=
  clearedChunk0010

private def clearedPolynomial0012 : Poly :=
  clearedChunk0011

private def clearedPolynomial0013 : Poly :=
  clearedChunk0012

private def clearedPolynomial0014 : Poly :=
  clearedChunk0013

private def clearedPolynomial0015 : Poly :=
  clearedChunk0014

private def clearedPolynomial0016 : Poly :=
  clearedChunk0015

private def clearedPolynomial0017 : Poly :=
  clearedChunk0016

private def clearedPolynomial0018 : Poly :=
  clearedChunk0017

private def clearedPolynomial0019 : Poly :=
  clearedChunk0018

private def clearedPolynomial0020 : Poly :=
  clearedChunk0019

private def clearedPolynomial0021 : Poly :=
  clearedChunk0020

private def clearedPolynomial0022 : Poly :=
  clearedChunk0021

private def clearedPolynomial0023 : Poly :=
  clearedChunk0022

private def clearedPolynomial0024 : Poly :=
  clearedChunk0023

private def clearedPolynomial0025 : Poly :=
  clearedChunk0024

private def clearedPolynomial0026 : Poly :=
  clearedChunk0025

private def clearedPolynomial0027 : Poly :=
  clearedChunk0026

private def clearedPolynomial0028 : Poly :=
  clearedChunk0027

private def clearedPolynomial0029 : Poly :=
  clearedChunk0028

private def clearedPolynomial0030 : Poly :=
  clearedChunk0029

private def clearedPolynomial0031 : Poly :=
  clearedChunk0030

private def clearedPolynomial0032 : Poly :=
  clearedChunk0031

private def clearedPolynomial0033 : Poly :=
  clearedChunk0032

private def clearedPolynomial0034 : Poly :=
  clearedChunk0033

private def clearedPolynomial0035 : Poly :=
  clearedChunk0034

private def clearedPolynomial0036 : Poly :=
  clearedChunk0035

private def clearedPolynomial0037 : Poly :=
  clearedChunk0036

private def clearedPolynomial0038 : Poly :=
  clearedChunk0037

private def clearedPolynomial0039 : Poly :=
  clearedChunk0038

private def clearedPolynomial0040 : Poly :=
  clearedChunk0039

private def clearedPolynomial0041 : Poly :=
  clearedChunk0040

private def clearedPolynomial0042 : Poly :=
  clearedChunk0041

private def clearedPolynomial0043 : Poly :=
  clearedChunk0042

private def clearedPolynomial0044 : Poly :=
  clearedChunk0043

private def clearedPolynomial0045 : Poly :=
  clearedChunk0044

private def clearedPolynomial0046 : Poly :=
  clearedChunk0045

private def clearedPolynomial0047 : Poly :=
  clearedChunk0046

private def clearedPolynomial0048 : Poly :=
  clearedChunk0047

private def clearedPolynomial0049 : Poly :=
  clearedChunk0048

private def clearedPolynomial0050 : Poly :=
  clearedChunk0049

private def clearedPolynomial0051 : Poly :=
  clearedChunk0050

private def clearedPolynomial0052 : Poly :=
  clearedChunk0051

private def clearedPolynomial0053 : Poly :=
  clearedChunk0052

private def clearedPolynomial0054 : Poly :=
  clearedChunk0053

private def clearedPolynomial0055 : Poly :=
  clearedChunk0054

private def clearedPolynomial0056 : Poly :=
  clearedChunk0055

private def clearedPolynomial0057 : Poly :=
  clearedChunk0056

private def clearedPolynomial0058 : Poly :=
  clearedChunk0057

private def clearedPolynomial0059 : Poly :=
  clearedChunk0058

private def clearedPolynomial0060 : Poly :=
  clearedChunk0059

private def clearedPolynomial0061 : Poly :=
  clearedChunk0060

private def clearedPolynomial0062 : Poly :=
  clearedChunk0061

private def clearedPolynomial0063 : Poly :=
  clearedChunk0062

private def clearedPolynomial0064 : Poly :=
  clearedChunk0063

private def clearedPolynomial0065 : Poly :=
  clearedChunk0064

private def clearedPolynomial0066 : Poly :=
  clearedChunk0065

private def clearedPolynomial0067 : Poly :=
  clearedChunk0066

private def clearedPolynomial0068 : Poly :=
  clearedChunk0067

private def clearedPolynomial0069 : Poly :=
  clearedChunk0068

private def clearedPolynomial0070 : Poly :=
  clearedChunk0069

private def clearedPolynomial0071 : Poly :=
  clearedChunk0070

private def clearedPolynomial0072 : Poly :=
  clearedChunk0071

private def clearedPolynomial0073 : Poly :=
  clearedChunk0072

private def clearedPolynomial0074 : Poly :=
  clearedChunk0073

private def clearedPolynomial0075 : Poly :=
  clearedChunk0074

private def clearedPolynomial0076 : Poly :=
  clearedChunk0075

private def clearedPolynomial0077 : Poly :=
  clearedChunk0076

private def clearedPolynomial0078 : Poly :=
  clearedChunk0077

private def clearedPolynomial0079 : Poly :=
  clearedChunk0078

private def clearedPolynomial0080 : Poly :=
  clearedChunk0079

private def clearedPolynomial0081 : Poly :=
  clearedChunk0080

private def clearedPolynomial0082 : Poly :=
  clearedChunk0081

private def clearedPolynomial0083 : Poly :=
  clearedChunk0082

private def clearedPolynomial0084 : Poly :=
  clearedChunk0083

private def clearedPolynomial0085 : Poly :=
  clearedChunk0084

private def clearedPolynomial0086 : Poly :=
  clearedChunk0085

private def clearedPolynomial0087 : Poly :=
  clearedChunk0086

private def clearedPolynomial0088 : Poly :=
  clearedChunk0087

private def clearedPolynomial0089 : Poly :=
  clearedChunk0088

private def clearedPolynomial0090 : Poly :=
  clearedChunk0089

private def clearedPolynomial0091 : Poly :=
  clearedChunk0090

private def clearedPolynomial0092 : Poly :=
  clearedChunk0091

private def clearedPolynomial0093 : Poly :=
  clearedChunk0092

private def clearedPolynomial0094 : Poly :=
  clearedChunk0093

private def clearedPolynomial0095 : Poly :=
  clearedChunk0094

private def clearedPolynomial0096 : Poly :=
  clearedChunk0095

private def clearedPolynomial0097 : Poly :=
  clearedChunk0096

private def clearedPolynomial0098 : Poly :=
  clearedChunk0097

private def clearedPolynomial0099 : Poly :=
  clearedChunk0098

private def clearedPolynomial0100 : Poly :=
  clearedChunk0099

private def clearedPolynomial0101 : Poly :=
  clearedChunk0100

private def clearedPolynomial0102 : Poly :=
  clearedChunk0101

private def clearedPolynomial0103 : Poly :=
  clearedChunk0102

private def clearedPolynomial0104 : Poly :=
  clearedChunk0103

private def clearedPolynomial0105 : Poly :=
  clearedChunk0104

private def clearedPolynomial0106 : Poly :=
  clearedChunk0105

private def clearedPolynomial0107 : Poly :=
  clearedChunk0106

private def clearedPolynomial0108 : Poly :=
  clearedChunk0107

private def clearedPolynomial0109 : Poly :=
  clearedChunk0108

private def clearedPolynomial0110 : Poly :=
  clearedChunk0109

private def clearedPolynomial0111 : Poly :=
  clearedChunk0110

private def clearedPolynomial0112 : Poly :=
  clearedChunk0111

private def clearedPolynomial0113 : Poly :=
  clearedChunk0112

private def clearedPolynomial0114 : Poly :=
  clearedChunk0113

private def clearedPolynomial0115 : Poly :=
  clearedChunk0114

private def clearedPolynomial0116 : Poly :=
  clearedChunk0115

private def clearedPolynomial0117 : Poly :=
  clearedChunk0116

private def clearedPolynomial0118 : Poly :=
  clearedChunk0117

private def clearedPolynomial0119 : Poly :=
  clearedChunk0118

private def clearedPolynomial0120 : Poly :=
  clearedChunk0119

private def clearedPolynomial0121 : Poly :=
  clearedChunk0120

private def clearedPolynomial0122 : Poly :=
  clearedChunk0121

private def clearedPolynomial0123 : Poly :=
  clearedChunk0122

private def clearedPolynomial0124 : Poly :=
  clearedChunk0123

private def clearedPolynomial0125 : Poly :=
  clearedChunk0124

private def clearedPolynomial0126 : Poly :=
  clearedChunk0125

private def clearedPolynomial0127 : Poly :=
  clearedChunk0126

private def clearedPolynomial0128 : Poly :=
  clearedChunk0127

private def clearedPolynomial0129 : Poly :=
  clearedChunk0128

private def clearedPolynomial0130 : Poly :=
  clearedChunk0129

private def clearedPolynomial0131 : Poly :=
  clearedChunk0130

private def clearedPolynomial0132 : Poly :=
  clearedChunk0131

private def clearedPolynomial0133 : Poly :=
  clearedChunk0132

private def clearedPolynomial0134 : Poly :=
  clearedChunk0133

private def clearedPolynomial0135 : Poly :=
  clearedChunk0134

private def clearedPolynomial0136 : Poly :=
  clearedChunk0135

private def clearedPolynomial0137 : Poly :=
  clearedChunk0136

private def clearedPolynomial0138 : Poly :=
  clearedChunk0137

private def clearedPolynomial0139 : Poly :=
  clearedChunk0138

private def clearedPolynomial0140 : Poly :=
  clearedChunk0139

private def clearedPolynomial0141 : Poly :=
  clearedChunk0140

private def clearedPolynomial0142 : Poly :=
  clearedChunk0141

private def clearedPolynomial0143 : Poly :=
  clearedChunk0142

private def clearedPolynomial0144 : Poly :=
  clearedChunk0143

private def clearedPolynomial0145 : Poly :=
  clearedChunk0144

private def clearedPolynomial0146 : Poly :=
  clearedChunk0145

private def clearedPolynomial0147 : Poly :=
  clearedChunk0146

private def clearedPolynomial0148 : Poly :=
  clearedChunk0147

private def clearedPolynomial0149 : Poly :=
  clearedChunk0148

private def clearedPolynomial0150 : Poly :=
  clearedChunk0149

private def clearedPolynomial0151 : Poly :=
  clearedChunk0150

private def clearedPolynomial0152 : Poly :=
  clearedChunk0151

private def clearedPolynomial0153 : Poly :=
  clearedChunk0152

private def clearedPolynomial0154 : Poly :=
  clearedChunk0153

private def clearedPolynomial0155 : Poly :=
  clearedChunk0154

private def clearedPolynomial0156 : Poly :=
  clearedChunk0155

private def clearedPolynomial0157 : Poly :=
  clearedChunk0156

private def clearedPolynomial0158 : Poly :=
  clearedChunk0157

private def clearedPolynomial0159 : Poly :=
  clearedChunk0158

private def clearedPolynomial0160 : Poly :=
  clearedChunk0159

private def clearedPolynomial0161 : Poly :=
  clearedChunk0160

private def clearedPolynomial0162 : Poly :=
  clearedChunk0161

private def clearedPolynomial0163 : Poly :=
  clearedChunk0162

private def clearedPolynomial0164 : Poly :=
  clearedChunk0163

private def clearedPolynomial0165 : Poly :=
  clearedChunk0164

private def clearedPolynomial0166 : Poly :=
  clearedChunk0165

private def clearedPolynomial0167 : Poly :=
  clearedChunk0166

private def clearedPolynomial0168 : Poly :=
  clearedChunk0167

private def clearedPolynomial0169 : Poly :=
  clearedChunk0168

private def clearedPolynomial0170 : Poly :=
  clearedChunk0169

private def clearedPolynomial0171 : Poly :=
  clearedChunk0170

private def clearedPolynomial0172 : Poly :=
  clearedChunk0171

private def clearedPolynomial0173 : Poly :=
  clearedChunk0172

private def clearedPolynomial0174 : Poly :=
  clearedChunk0173

private def clearedPolynomial0175 : Poly :=
  clearedChunk0174

private def clearedPolynomial0176 : Poly :=
  clearedChunk0175

private def clearedPolynomial0177 : Poly :=
  clearedChunk0176

private def clearedPolynomial0178 : Poly :=
  clearedChunk0177

private def clearedPolynomial0179 : Poly :=
  clearedChunk0178

private def clearedPolynomial0180 : Poly :=
  clearedChunk0179

private def clearedPolynomial0181 : Poly :=
  clearedChunk0180

private def clearedPolynomial0182 : Poly :=
  clearedChunk0181

private def clearedPolynomial0183 : Poly :=
  clearedChunk0182

private def clearedPolynomial0184 : Poly :=
  clearedChunk0183

private def clearedPolynomial0185 : Poly :=
  clearedChunk0184

private def clearedPolynomial0186 : Poly :=
  clearedChunk0185

private def clearedPolynomial0187 : Poly :=
  clearedChunk0186

private def clearedPolynomial0188 : Poly :=
  clearedChunk0187

private def clearedPolynomial0189 : Poly :=
  clearedChunk0188

private def clearedPolynomial0190 : Poly :=
  clearedChunk0189

private def clearedPolynomial0191 : Poly :=
  clearedChunk0190

private def clearedPolynomial0192 : Poly :=
  clearedChunk0191

private def clearedPolynomial0193 : Poly :=
  clearedChunk0192

private def clearedPolynomial0194 : Poly :=
  clearedChunk0193

private def clearedPolynomial0195 : Poly :=
  clearedChunk0194

private def clearedPolynomial0196 : Poly :=
  clearedChunk0195

private def clearedPolynomial0197 : Poly :=
  clearedChunk0196

private def clearedPolynomial0198 : Poly :=
  clearedChunk0197

private def clearedPolynomial0199 : Poly :=
  clearedChunk0198

private def clearedPolynomial0200 : Poly :=
  clearedChunk0199

private def clearedPolynomial0201 : Poly :=
  clearedChunk0200

private def clearedPolynomial0202 : Poly :=
  clearedChunk0201

private def clearedPolynomial0203 : Poly :=
  clearedChunk0202

private def clearedPolynomial0204 : Poly :=
  clearedChunk0203

private def clearedPolynomial0205 : Poly :=
  clearedChunk0204

private def clearedPolynomial0206 : Poly :=
  clearedChunk0205

private def clearedPolynomial0207 : Poly :=
  clearedChunk0206

private def clearedPolynomial0208 : Poly :=
  clearedChunk0207

private def clearedPolynomial0209 : Poly :=
  clearedChunk0208

private def clearedPolynomial0210 : Poly :=
  clearedChunk0209

private def clearedPolynomial0211 : Poly :=
  clearedChunk0210

private def clearedPolynomial0212 : Poly :=
  clearedChunk0211

private def clearedPolynomial0213 : Poly :=
  clearedChunk0212

private def clearedPolynomial0214 : Poly :=
  clearedChunk0213

private def clearedPolynomial0215 : Poly :=
  clearedChunk0214

private def clearedPolynomial0216 : Poly :=
  clearedChunk0215

private def clearedPolynomial0217 : Poly :=
  clearedChunk0216

private def clearedPolynomial0218 : Poly :=
  clearedChunk0217

private def clearedPolynomial0219 : Poly :=
  clearedChunk0218

private def clearedPolynomial0220 : Poly :=
  clearedChunk0219

private def clearedPolynomial0221 : Poly :=
  (clearedChunk0220 ++ clearedChunk0221)

private def clearedPolynomial0222 : Poly :=
  (clearedChunk0222 ++ clearedChunk0223)

private def clearedPolynomial0223 : Poly :=
  ((clearedChunk0224 ++ clearedChunk0225) ++ (clearedChunk0226 ++ clearedChunk0227))

private def clearedPolynomial0224 : Poly :=
  ((clearedChunk0228 ++ clearedChunk0229) ++ (clearedChunk0230 ++ clearedChunk0231))

private def clearedPolynomial0225 : Poly :=
  ((clearedChunk0232 ++ clearedChunk0233) ++ (clearedChunk0234 ++ clearedChunk0235))

private def clearedPolynomial0226 : Poly :=
  ((clearedChunk0236 ++ clearedChunk0237) ++ (clearedChunk0238 ++ clearedChunk0239))

private def clearedPolynomial0227 : Poly :=
  (clearedChunk0240 ++ clearedChunk0241)

private def clearedPolynomial0228 : Poly :=
  clearedChunk0242

private def clearedPolynomial0229 : Poly :=
  (clearedChunk0243 ++ clearedChunk0244)

private def clearedPolynomial0230 : Poly :=
  clearedChunk0245

private def clearedPolynomial0231 : Poly :=
  clearedChunk0246

private def clearedPolynomial0232 : Poly :=
  clearedChunk0247

private def clearedPolynomial0233 : Poly :=
  (clearedChunk0248 ++ clearedChunk0249)

private def clearedPolynomial0234 : Poly :=
  (clearedChunk0250 ++ (clearedChunk0251 ++ clearedChunk0252))

private def clearedPolynomial0235 : Poly :=
  (clearedChunk0253 ++ clearedChunk0254)

private def clearedPolynomial0236 : Poly :=
  (clearedChunk0255 ++ clearedChunk0256)

private def clearedPolynomial0237 : Poly :=
  clearedChunk0257

private def clearedPolynomial0238 : Poly :=
  clearedChunk0258

private def clearedPolynomial0239 : Poly :=
  (clearedChunk0259 ++ clearedChunk0260)

private def clearedPolynomial0240 : Poly :=
  clearedChunk0261

private def clearedPolynomial0241 : Poly :=
  clearedChunk0262

private def clearedPolynomial0242 : Poly :=
  clearedChunk0263

private def clearedPolynomial0243 : Poly :=
  (clearedChunk0264 ++ clearedChunk0265)

private def clearedPolynomial0244 : Poly :=
  clearedChunk0266

private def clearedPolynomial0245 : Poly :=
  clearedChunk0267

private def clearedPolynomial0246 : Poly :=
  clearedChunk0268

private def clearedPolynomial0247 : Poly :=
  clearedChunk0269

private def clearedPolynomial0248 : Poly :=
  clearedChunk0270

private def clearedPolynomial0249 : Poly :=
  clearedChunk0271

private def clearedPolynomial0250 : Poly :=
  clearedChunk0272

private def clearedPolynomial0251 : Poly :=
  clearedChunk0273

private def clearedPolynomial0252 : Poly :=
  clearedChunk0274

private def clearedPolynomial0253 : Poly :=
  clearedChunk0275

private def clearedPolynomial0254 : Poly :=
  clearedChunk0276

private def clearedPolynomial0255 : Poly :=
  clearedChunk0277

private def clearedPolynomial0256 : Poly :=
  clearedChunk0278

private def clearedPolynomial0257 : Poly :=
  clearedChunk0279

private def clearedPolynomial0258 : Poly :=
  clearedChunk0280

private def clearedPolynomial0259 : Poly :=
  clearedChunk0281

private def clearedPolynomial0260 : Poly :=
  clearedChunk0282

private def clearedPolynomial0261 : Poly :=
  clearedChunk0283

private def clearedPolynomial0262 : Poly :=
  clearedChunk0284

private def clearedPolynomial0263 : Poly :=
  clearedChunk0285

private def clearedPolynomial0264 : Poly :=
  clearedChunk0286

private def clearedPolynomial0265 : Poly :=
  (clearedChunk0287 ++ (clearedChunk0288 ++ clearedChunk0289))

private def clearedPolynomial0266 : Poly :=
  ((clearedChunk0290 ++ clearedChunk0291) ++ (clearedChunk0292 ++ (clearedChunk0293 ++ clearedChunk0294)))

private def clearedPolynomial0267 : Poly :=
  (((clearedChunk0295 ++ clearedChunk0296) ++ (clearedChunk0297 ++ clearedChunk0298)) ++ ((clearedChunk0299 ++ clearedChunk0300) ++ (clearedChunk0301 ++ clearedChunk0302)))

private def clearedPolynomial0268 : Poly :=
  (clearedChunk0303 ++ (clearedChunk0304 ++ clearedChunk0305))

private def clearedPolynomial0269 : Poly :=
  ((clearedChunk0306 ++ clearedChunk0307) ++ (clearedChunk0308 ++ clearedChunk0309))

private def clearedPolynomial0270 : Poly :=
  ((clearedChunk0310 ++ clearedChunk0311) ++ (clearedChunk0312 ++ (clearedChunk0313 ++ clearedChunk0314)))

private def clearedPolynomial0271 : Poly :=
  ((clearedChunk0315 ++ clearedChunk0316) ++ (clearedChunk0317 ++ (clearedChunk0318 ++ clearedChunk0319)))

private def clearedPolynomial0272 : Poly :=
  (clearedChunk0320 ++ (clearedChunk0321 ++ clearedChunk0322))

private def clearedPolynomial0273 : Poly :=
  (clearedChunk0323 ++ (clearedChunk0324 ++ clearedChunk0325))

private def clearedPolynomial0274 : Poly :=
  ((clearedChunk0326 ++ (clearedChunk0327 ++ clearedChunk0328)) ++ (clearedChunk0329 ++ (clearedChunk0330 ++ clearedChunk0331)))

private def clearedPolynomial0275 : Poly :=
  ((clearedChunk0332 ++ clearedChunk0333) ++ (clearedChunk0334 ++ (clearedChunk0335 ++ clearedChunk0336)))

private def clearedPolynomial0276 : Poly :=
  ((clearedChunk0337 ++ clearedChunk0338) ++ (clearedChunk0339 ++ clearedChunk0340))

private def clearedPolynomial0277 : Poly :=
  (((clearedChunk0341 ++ clearedChunk0342) ++ (clearedChunk0343 ++ clearedChunk0344)) ++ ((clearedChunk0345 ++ clearedChunk0346) ++ (clearedChunk0347 ++ clearedChunk0348)))

private def clearedPolynomial0278 : Poly :=
  ((clearedChunk0349 ++ clearedChunk0350) ++ (clearedChunk0351 ++ (clearedChunk0352 ++ clearedChunk0353)))

private def clearedPolynomial0279 : Poly :=
  ((clearedChunk0354 ++ (clearedChunk0355 ++ clearedChunk0356)) ++ (clearedChunk0357 ++ (clearedChunk0358 ++ clearedChunk0359)))

private def clearedPolynomial0280 : Poly :=
  ((clearedChunk0360 ++ clearedChunk0361) ++ (clearedChunk0362 ++ clearedChunk0363))

private def clearedPolynomial0281 : Poly :=
  ((clearedChunk0364 ++ clearedChunk0365) ++ (clearedChunk0366 ++ clearedChunk0367))

private def clearedPolynomial0282 : Poly :=
  (((clearedChunk0368 ++ clearedChunk0369) ++ (clearedChunk0370 ++ clearedChunk0371)) ++ ((clearedChunk0372 ++ clearedChunk0373) ++ (clearedChunk0374 ++ clearedChunk0375)))

private def clearedPolynomial0283 : Poly :=
  (((clearedChunk0376 ++ clearedChunk0377) ++ (clearedChunk0378 ++ clearedChunk0379)) ++ ((clearedChunk0380 ++ clearedChunk0381) ++ (clearedChunk0382 ++ clearedChunk0383)))

private def clearedPolynomial0284 : Poly :=
  ((clearedChunk0384 ++ clearedChunk0385) ++ (clearedChunk0386 ++ (clearedChunk0387 ++ clearedChunk0388)))

private def clearedPolynomial0285 : Poly :=
  ((clearedChunk0389 ++ (clearedChunk0390 ++ clearedChunk0391)) ++ (clearedChunk0392 ++ (clearedChunk0393 ++ clearedChunk0394)))

private def clearedPolynomial0286 : Poly :=
  (((clearedChunk0395 ++ clearedChunk0396) ++ (clearedChunk0397 ++ clearedChunk0398)) ++ ((clearedChunk0399 ++ clearedChunk0400) ++ (clearedChunk0401 ++ clearedChunk0402)))

private def clearedPolynomial0287 : Poly :=
  ((clearedChunk0403 ++ (clearedChunk0404 ++ clearedChunk0405)) ++ (clearedChunk0406 ++ (clearedChunk0407 ++ clearedChunk0408)))

private def clearedPolynomial0288 : Poly :=
  ((clearedChunk0409 ++ clearedChunk0410) ++ (clearedChunk0411 ++ clearedChunk0412))

private def clearedPolynomial0289 : Poly :=
  (clearedChunk0413 ++ (clearedChunk0414 ++ clearedChunk0415))

private def clearedPolynomial0290 : Poly :=
  (((clearedChunk0416 ++ clearedChunk0417) ++ (clearedChunk0418 ++ (clearedChunk0419 ++ clearedChunk0420))) ++ ((clearedChunk0421 ++ (clearedChunk0422 ++ clearedChunk0423)) ++ (clearedChunk0424 ++ (clearedChunk0425 ++ clearedChunk0426))))

private def clearedPolynomial0291 : Poly :=
  (((clearedChunk0427 ++ clearedChunk0428) ++ (clearedChunk0429 ++ clearedChunk0430)) ++ ((clearedChunk0431 ++ clearedChunk0432) ++ (clearedChunk0433 ++ clearedChunk0434)))

private def clearedPolynomial0292 : Poly :=
  (((clearedChunk0435 ++ clearedChunk0436) ++ (clearedChunk0437 ++ (clearedChunk0438 ++ clearedChunk0439))) ++ ((clearedChunk0440 ++ (clearedChunk0441 ++ clearedChunk0442)) ++ (clearedChunk0443 ++ (clearedChunk0444 ++ clearedChunk0445))))

private def clearedPolynomial0293 : Poly :=
  ((clearedChunk0446 ++ clearedChunk0447) ++ (clearedChunk0448 ++ (clearedChunk0449 ++ clearedChunk0450)))

private def clearedPolynomial0294 : Poly :=
  ((clearedChunk0451 ++ clearedChunk0452) ++ (clearedChunk0453 ++ (clearedChunk0454 ++ clearedChunk0455)))

private def clearedPolynomial0295 : Poly :=
  (((clearedChunk0456 ++ clearedChunk0457) ++ (clearedChunk0458 ++ (clearedChunk0459 ++ clearedChunk0460))) ++ ((clearedChunk0461 ++ (clearedChunk0462 ++ clearedChunk0463)) ++ (clearedChunk0464 ++ (clearedChunk0465 ++ clearedChunk0426))))

private def clearedPolynomial0296 : Poly :=
  ((clearedChunk0466 ++ (clearedChunk0467 ++ clearedChunk0468)) ++ (clearedChunk0469 ++ (clearedChunk0470 ++ clearedChunk0471)))

private def clearedPolynomial0297 : Poly :=
  ((clearedChunk0472 ++ clearedChunk0473) ++ (clearedChunk0474 ++ clearedChunk0475))

private def clearedPolynomial0298 : Poly :=
  ((clearedChunk0476 ++ clearedChunk0477) ++ (clearedChunk0478 ++ (clearedChunk0479 ++ clearedChunk0480)))

private def clearedPolynomial0299 : Poly :=
  (((clearedChunk0481 ++ clearedChunk0482) ++ (clearedChunk0483 ++ (clearedChunk0484 ++ clearedChunk0485))) ++ ((clearedChunk0486 ++ clearedChunk0487) ++ (clearedChunk0488 ++ (clearedChunk0489 ++ clearedChunk0490))))

private def clearedPolynomial0300 : Poly :=
  ((clearedChunk0491 ++ clearedChunk0492) ++ (clearedChunk0493 ++ (clearedChunk0494 ++ clearedChunk0495)))

private def clearedPolynomial0301 : Poly :=
  ((clearedChunk0496 ++ clearedChunk0497) ++ (clearedChunk0498 ++ (clearedChunk0499 ++ clearedChunk0500)))

private def clearedPolynomial0302 : Poly :=
  ((clearedChunk0501 ++ (clearedChunk0502 ++ clearedChunk0503)) ++ (clearedChunk0504 ++ (clearedChunk0505 ++ clearedChunk0506)))

private def clearedPolynomial0303 : Poly :=
  ((clearedChunk0507 ++ clearedChunk0508) ++ (clearedChunk0509 ++ clearedChunk0510))

private def clearedPolynomial0304 : Poly :=
  (((clearedChunk0511 ++ clearedChunk0512) ++ (clearedChunk0513 ++ clearedChunk0514)) ++ ((clearedChunk0515 ++ clearedChunk0516) ++ (clearedChunk0517 ++ clearedChunk0518)))

private def clearedPolynomial0305 : Poly :=
  (clearedChunk0519 ++ (clearedChunk0520 ++ clearedChunk0521))

private def clearedPolynomial0306 : Poly :=
  (clearedChunk0522 ++ (clearedChunk0523 ++ clearedChunk0524))

private def clearedPolynomial0307 : Poly :=
  ((clearedChunk0525 ++ clearedChunk0526) ++ (clearedChunk0527 ++ clearedChunk0528))

private def clearedPolynomial0308 : Poly :=
  ((clearedChunk0529 ++ clearedChunk0530) ++ (clearedChunk0531 ++ clearedChunk0532))

private def clearedPolynomial0309 : Poly :=
  (((clearedChunk0533 ++ clearedChunk0534) ++ (clearedChunk0535 ++ clearedChunk0536)) ++ ((clearedChunk0537 ++ clearedChunk0538) ++ (clearedChunk0539 ++ clearedChunk0540)))

private def clearedPolynomial0310 : Poly :=
  (((clearedChunk0541 ++ clearedChunk0542) ++ (clearedChunk0543 ++ clearedChunk0544)) ++ ((clearedChunk0545 ++ clearedChunk0546) ++ (clearedChunk0547 ++ clearedChunk0548)))

private def clearedPolynomial0311 : Poly :=
  (((clearedChunk0549 ++ clearedChunk0550) ++ (clearedChunk0551 ++ clearedChunk0552)) ++ ((clearedChunk0553 ++ clearedChunk0554) ++ (clearedChunk0555 ++ clearedChunk0556)))

private def clearedPolynomial0312 : Poly :=
  (((clearedChunk0557 ++ clearedChunk0558) ++ (clearedChunk0559 ++ clearedChunk0560)) ++ ((clearedChunk0561 ++ clearedChunk0562) ++ (clearedChunk0563 ++ clearedChunk0564)))

private def clearedPolynomial0313 : Poly :=
  ((clearedChunk0565 ++ clearedChunk0566) ++ (clearedChunk0567 ++ clearedChunk0568))

private def clearedPolynomial0314 : Poly :=
  clearedChunk0569

private def clearedPolynomial0315 : Poly :=
  clearedChunk0570

private def clearedPolynomial0316 : Poly :=
  clearedChunk0571

private def clearedPolynomial0317 : Poly :=
  clearedChunk0572

private def clearedPolynomial0318 : Poly :=
  clearedChunk0573

private def clearedPolynomial0319 : Poly :=
  clearedChunk0574

private def clearedPolynomial0320 : Poly :=
  clearedChunk0575

private def clearedPolynomial0321 : Poly :=
  clearedChunk0576

private def clearedPolynomial0322 : Poly :=
  clearedChunk0577

private def clearedPolynomial0323 : Poly :=
  clearedChunk0578

private def clearedPolynomial0324 : Poly :=
  clearedChunk0579

private def clearedPolynomial0325 : Poly :=
  clearedChunk0580

private def clearedPolynomial0326 : Poly :=
  (clearedChunk0581 ++ clearedChunk0582)

private def clearedPolynomial0327 : Poly :=
  clearedChunk0583

private def clearedPolynomial0328 : Poly :=
  clearedChunk0584

private def clearedPolynomial0329 : Poly :=
  clearedChunk0585

private def clearedPolynomial0330 : Poly :=
  clearedChunk0586

private def clearedPolynomial0331 : Poly :=
  clearedChunk0587

private def clearedPolynomial0332 : Poly :=
  (clearedChunk0588 ++ clearedChunk0589)

private def clearedPolynomial0333 : Poly :=
  (clearedChunk0590 ++ clearedChunk0591)

private def clearedPolynomial0334 : Poly :=
  clearedChunk0592

private def clearedPolynomial0335 : Poly :=
  clearedChunk0593

private def clearedPolynomial0336 : Poly :=
  (((clearedChunk0594 ++ clearedChunk0595) ++ (clearedChunk0596 ++ (clearedChunk0597 ++ clearedChunk0598))) ++ ((clearedChunk0599 ++ clearedChunk0600) ++ (clearedChunk0601 ++ (clearedChunk0602 ++ clearedChunk0603))))

private def clearedPolynomial0337 : Poly :=
  ((clearedChunk0604 ++ (clearedChunk0605 ++ clearedChunk0606)) ++ (clearedChunk0607 ++ (clearedChunk0608 ++ clearedChunk0609)))

private def clearedPolynomial0338 : Poly :=
  ((clearedChunk0610 ++ clearedChunk0611) ++ (clearedChunk0612 ++ clearedChunk0613))

private def clearedPolynomial0339 : Poly :=
  ((clearedChunk0614 ++ clearedChunk0615) ++ (clearedChunk0616 ++ (clearedChunk0617 ++ clearedChunk0618)))

private def clearedPolynomial0340 : Poly :=
  ((clearedChunk0619 ++ (clearedChunk0620 ++ clearedChunk0621)) ++ (clearedChunk0622 ++ (clearedChunk0623 ++ clearedChunk0624)))

private def clearedPolynomial0341 : Poly :=
  ((clearedChunk0625 ++ (clearedChunk0626 ++ clearedChunk0627)) ++ ((clearedChunk0628 ++ clearedChunk0629) ++ (clearedChunk0630 ++ clearedChunk0631)))

private def clearedPolynomial0342 : Poly :=
  ((clearedChunk0632 ++ (clearedChunk0633 ++ clearedChunk0634)) ++ ((clearedChunk0635 ++ clearedChunk0636) ++ (clearedChunk0637 ++ clearedChunk0638)))

private def clearedPolynomial0343 : Poly :=
  ((clearedChunk0639 ++ (clearedChunk0640 ++ clearedChunk0641)) ++ (clearedChunk0642 ++ (clearedChunk0643 ++ clearedChunk0644)))

private def clearedPolynomial0344 : Poly :=
  ((clearedChunk0645 ++ clearedChunk0646) ++ (clearedChunk0647 ++ (clearedChunk0648 ++ clearedChunk0649)))

private def clearedPolynomial0345 : Poly :=
  ((clearedChunk0650 ++ (clearedChunk0651 ++ clearedChunk0652)) ++ ((clearedChunk0653 ++ clearedChunk0654) ++ (clearedChunk0655 ++ clearedChunk0656)))

private def clearedPolynomial0346 : Poly :=
  ((clearedChunk0657 ++ (clearedChunk0658 ++ clearedChunk0659)) ++ (clearedChunk0660 ++ (clearedChunk0661 ++ clearedChunk0662)))

private def clearedPolynomial0347 : Poly :=
  ((clearedChunk0663 ++ (clearedChunk0664 ++ clearedChunk0665)) ++ (clearedChunk0666 ++ (clearedChunk0667 ++ clearedChunk0668)))

private def clearedPolynomial0348 : Poly :=
  ((clearedChunk0669 ++ (clearedChunk0670 ++ clearedChunk0671)) ++ (clearedChunk0672 ++ (clearedChunk0673 ++ clearedChunk0674)))

private def clearedPolynomial0349 : Poly :=
  ((clearedChunk0675 ++ (clearedChunk0676 ++ clearedChunk0677)) ++ (clearedChunk0678 ++ (clearedChunk0679 ++ clearedChunk0680)))

private def clearedPolynomial0350 : Poly :=
  ((clearedChunk0681 ++ clearedChunk0682) ++ (clearedChunk0683 ++ (clearedChunk0684 ++ clearedChunk0685)))

private def clearedPolynomial0351 : Poly :=
  ((clearedChunk0686 ++ clearedChunk0687) ++ (clearedChunk0688 ++ (clearedChunk0689 ++ clearedChunk0690)))

private def clearedPolynomial0352 : Poly :=
  ((clearedChunk0691 ++ (clearedChunk0692 ++ clearedChunk0693)) ++ (clearedChunk0694 ++ (clearedChunk0695 ++ clearedChunk0696)))

private def clearedPolynomial0353 : Poly :=
  ((clearedChunk0697 ++ clearedChunk0698) ++ (clearedChunk0699 ++ (clearedChunk0700 ++ clearedChunk0701)))

private def clearedPolynomial0354 : Poly :=
  (((clearedChunk0702 ++ clearedChunk0703) ++ (clearedChunk0704 ++ clearedChunk0705)) ++ ((clearedChunk0706 ++ clearedChunk0707) ++ (clearedChunk0708 ++ (clearedChunk0709 ++ clearedChunk0710))))

private def rawVectorsEntry000 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0003]⟩

private def rawVectorsEntry001 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry002 : Cleared :=
  ⟨clearedPolynomial0004, #[
    clearedPolynomial0001, clearedPolynomial0005, clearedPolynomial0006, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0007, clearedPolynomial0008, clearedPolynomial0008]⟩

private def rawVectorsEntry003 : Cleared :=
  ⟨clearedPolynomial0009, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0010, clearedPolynomial0011, clearedPolynomial0012, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0013]⟩

private def rawVectorsEntry004 : Cleared :=
  ⟨clearedPolynomial0014, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0015, clearedPolynomial0016, clearedPolynomial0001, clearedPolynomial0015, clearedPolynomial0001]⟩

private def rawVectorsEntry005 : Cleared :=
  ⟨clearedPolynomial0017, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0018, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0019]⟩

private def rawVectorsEntry006 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0020]⟩

private def rawVectorsEntry007 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0011, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry008 : Cleared :=
  ⟨clearedPolynomial0021, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0022, clearedPolynomial0007, clearedPolynomial0022, clearedPolynomial0012]⟩

private def rawVectorsEntry009 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry010 : Cleared :=
  ⟨clearedPolynomial0014, #[
    clearedPolynomial0023, clearedPolynomial0015, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0012]⟩

private def rawVectorsEntry011 : Cleared :=
  ⟨clearedPolynomial0024, #[
    clearedPolynomial0025, clearedPolynomial0001, clearedPolynomial0026, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0024, clearedPolynomial0027]⟩

private def rawVectorsEntry012 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry013 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry014 : Cleared :=
  ⟨clearedPolynomial0028, #[
    clearedPolynomial0004, clearedPolynomial0029, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0028, clearedPolynomial0028]⟩

private def rawVectorsEntry015 : Cleared :=
  ⟨clearedPolynomial0005, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0030, clearedPolynomial0001, clearedPolynomial0031]⟩

private def rawVectorsEntry016 : Cleared :=
  ⟨clearedPolynomial0032, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0004, clearedPolynomial0001, clearedPolynomial0033, clearedPolynomial0001]⟩

private def rawVectorsEntry017 : Cleared :=
  ⟨clearedPolynomial0034, #[
    clearedPolynomial0001, clearedPolynomial0035, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0036, clearedPolynomial0001, clearedPolynomial0037, clearedPolynomial0037]⟩

private def rawVectorsEntry018 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0011, clearedPolynomial0038]⟩

private def rawVectorsEntry019 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0011, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry020 : Cleared :=
  ⟨clearedPolynomial0039, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0040, clearedPolynomial0041, clearedPolynomial0042, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry021 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0043]⟩

private def rawVectorsEntry022 : Cleared :=
  ⟨clearedPolynomial0014, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0015, clearedPolynomial0012, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry023 : Cleared :=
  ⟨clearedPolynomial0044, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0045, clearedPolynomial0018, clearedPolynomial0001, clearedPolynomial0046, clearedPolynomial0001, clearedPolynomial0047]⟩

private def rawVectorsEntry024 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0011, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0048]⟩

private def rawVectorsEntry025 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001]⟩

private def rawVectorsEntry026 : Cleared :=
  ⟨clearedPolynomial0049, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0050, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0051, clearedPolynomial0001]⟩

private def rawVectorsEntry027 : Cleared :=
  ⟨clearedPolynomial0024, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0052, clearedPolynomial0053, clearedPolynomial0054]⟩

private def rawVectorsEntry028 : Cleared :=
  ⟨clearedPolynomial0055, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0056, clearedPolynomial0057, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0058, clearedPolynomial0001]⟩

private def rawVectorsEntry029 : Cleared :=
  ⟨clearedPolynomial0034, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0059, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry030 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0002, clearedPolynomial0001]⟩

private def rawVectorsEntry031 : Cleared :=
  ⟨clearedPolynomial0007, #[
    clearedPolynomial0006, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0006, clearedPolynomial0001, clearedPolynomial0060]⟩

private def rawVectorsEntry032 : Cleared :=
  ⟨clearedPolynomial0061, #[
    clearedPolynomial0001, clearedPolynomial0062, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0063, clearedPolynomial0064, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry033 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0048]⟩

private def rawVectorsEntry034 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry035 : Cleared :=
  ⟨clearedPolynomial0048, #[
    clearedPolynomial0012, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0014, clearedPolynomial0015, clearedPolynomial0050, clearedPolynomial0048, clearedPolynomial0001]⟩

private def rawVectorsEntry036 : Cleared :=
  ⟨clearedPolynomial0027, #[
    clearedPolynomial0065, clearedPolynomial0001, clearedPolynomial0053, clearedPolynomial0030, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0065]⟩

private def rawVectorsEntry037 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry038 : Cleared :=
  ⟨clearedPolynomial0057, #[
    clearedPolynomial0066, clearedPolynomial0001, clearedPolynomial0067, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0068, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry039 : Cleared :=
  ⟨clearedPolynomial0069, #[
    clearedPolynomial0001, clearedPolynomial0070, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0071, clearedPolynomial0001]⟩

private def rawVectorsEntry040 : Cleared :=
  ⟨clearedPolynomial0007, #[
    clearedPolynomial0001, clearedPolynomial0072, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0072, clearedPolynomial0001, clearedPolynomial0073]⟩

private def rawVectorsEntry041 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0000, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry042 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0011, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry043 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0002]⟩

private def rawVectorsEntry044 : Cleared :=
  ⟨clearedPolynomial0074, #[
    clearedPolynomial0075, clearedPolynomial0076, clearedPolynomial0077, clearedPolynomial0078, clearedPolynomial0001, clearedPolynomial0079, clearedPolynomial0080, clearedPolynomial0080]⟩

private def rawVectorsEntry045 : Cleared :=
  ⟨clearedPolynomial0024, #[
    clearedPolynomial0052, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0030, clearedPolynomial0053, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry046 : Cleared :=
  ⟨clearedPolynomial0055, #[
    clearedPolynomial0056, clearedPolynomial0057, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0058, clearedPolynomial0001, clearedPolynomial0001]⟩

private def rawVectorsEntry047 : Cleared :=
  ⟨clearedPolynomial0032, #[
    clearedPolynomial0081, clearedPolynomial0001, clearedPolynomial0048, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry000 : Cleared :=
  ⟨clearedPolynomial0024, #[
    clearedPolynomial0001, clearedPolynomial0052, clearedPolynomial0025, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0082, clearedPolynomial0083]⟩

private def normalizedVectorsEntry001 : Cleared :=
  ⟨clearedPolynomial0084, #[
    clearedPolynomial0084, clearedPolynomial0021, clearedPolynomial0085, clearedPolynomial0086, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry002 : Cleared :=
  ⟨clearedPolynomial0087, #[
    clearedPolynomial0001, clearedPolynomial0088, clearedPolynomial0089, clearedPolynomial0001, clearedPolynomial0090, clearedPolynomial0001, clearedPolynomial0091, clearedPolynomial0092]⟩

private def normalizedVectorsEntry003 : Cleared :=
  ⟨clearedPolynomial0093, #[
    clearedPolynomial0094, clearedPolynomial0095, clearedPolynomial0096, clearedPolynomial0003, clearedPolynomial0097, clearedPolynomial0001, clearedPolynomial0098, clearedPolynomial0099]⟩

private def normalizedVectorsEntry004 : Cleared :=
  ⟨clearedPolynomial0100, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0101, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0102, clearedPolynomial0103, clearedPolynomial0001]⟩

private def normalizedVectorsEntry005 : Cleared :=
  ⟨clearedPolynomial0049, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0104, clearedPolynomial0105, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0106, clearedPolynomial0001]⟩

private def normalizedVectorsEntry006 : Cleared :=
  ⟨clearedPolynomial0009, #[
    clearedPolynomial0107, clearedPolynomial0107, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0009, clearedPolynomial0108]⟩

private def normalizedVectorsEntry007 : Cleared :=
  ⟨clearedPolynomial0032, #[
    clearedPolynomial0032, clearedPolynomial0001, clearedPolynomial0085, clearedPolynomial0086, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry008 : Cleared :=
  ⟨clearedPolynomial0021, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0109, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0110, clearedPolynomial0111, clearedPolynomial0112]⟩

private def normalizedVectorsEntry009 : Cleared :=
  ⟨clearedPolynomial0113, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0113, clearedPolynomial0003, clearedPolynomial0097, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0097]⟩

private def normalizedVectorsEntry010 : Cleared :=
  ⟨clearedPolynomial0114, #[
    clearedPolynomial0115, clearedPolynomial0115, clearedPolynomial0001, clearedPolynomial0116, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0026, clearedPolynomial0116]⟩

private def normalizedVectorsEntry011 : Cleared :=
  ⟨clearedPolynomial0117, #[
    clearedPolynomial0118, clearedPolynomial0001, clearedPolynomial0119, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0120, clearedPolynomial0001]⟩

private def normalizedVectorsEntry012 : Cleared :=
  ⟨clearedPolynomial0005, #[
    clearedPolynomial0121, clearedPolynomial0001, clearedPolynomial0026, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry013 : Cleared :=
  ⟨clearedPolynomial0032, #[
    clearedPolynomial0122, clearedPolynomial0001, clearedPolynomial0123, clearedPolynomial0124, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0021]⟩

private def normalizedVectorsEntry014 : Cleared :=
  ⟨clearedPolynomial0125, #[
    clearedPolynomial0126, clearedPolynomial0127, clearedPolynomial0128, clearedPolynomial0001, clearedPolynomial0129, clearedPolynomial0130, clearedPolynomial0131, clearedPolynomial0001]⟩

private def normalizedVectorsEntry015 : Cleared :=
  ⟨clearedPolynomial0132, #[
    clearedPolynomial0133, clearedPolynomial0133, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0134, clearedPolynomial0135]⟩

private def normalizedVectorsEntry016 : Cleared :=
  ⟨clearedPolynomial0048, #[
    clearedPolynomial0048, clearedPolynomial0001, clearedPolynomial0094, clearedPolynomial0048, clearedPolynomial0001, clearedPolynomial0136, clearedPolynomial0137, clearedPolynomial0001]⟩

private def normalizedVectorsEntry017 : Cleared :=
  ⟨clearedPolynomial0138, #[
    clearedPolynomial0001, clearedPolynomial0139, clearedPolynomial0140, clearedPolynomial0001, clearedPolynomial0141, clearedPolynomial0001, clearedPolynomial0142, clearedPolynomial0001]⟩

private def normalizedVectorsEntry018 : Cleared :=
  ⟨clearedPolynomial0093, #[
    clearedPolynomial0085, clearedPolynomial0107, clearedPolynomial0143, clearedPolynomial0001, clearedPolynomial0003, clearedPolynomial0001, clearedPolynomial0009, clearedPolynomial0144]⟩

private def normalizedVectorsEntry019 : Cleared :=
  ⟨clearedPolynomial0145, #[
    clearedPolynomial0146, clearedPolynomial0001, clearedPolynomial0147, clearedPolynomial0017, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry020 : Cleared :=
  ⟨clearedPolynomial0058, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0148, clearedPolynomial0149, clearedPolynomial0115, clearedPolynomial0150, clearedPolynomial0001, clearedPolynomial0151]⟩

private def normalizedVectorsEntry021 : Cleared :=
  ⟨clearedPolynomial0009, #[
    clearedPolynomial0085, clearedPolynomial0107, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0009, clearedPolynomial0152]⟩

private def normalizedVectorsEntry022 : Cleared :=
  ⟨clearedPolynomial0007, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0072, clearedPolynomial0072, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0004, clearedPolynomial0001]⟩

private def normalizedVectorsEntry023 : Cleared :=
  ⟨clearedPolynomial0093, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0153, clearedPolynomial0098, clearedPolynomial0001, clearedPolynomial0098, clearedPolynomial0098, clearedPolynomial0009]⟩

private def normalizedVectorsEntry024 : Cleared :=
  ⟨clearedPolynomial0154, #[
    clearedPolynomial0085, clearedPolynomial0107, clearedPolynomial0155, clearedPolynomial0143, clearedPolynomial0096, clearedPolynomial0143, clearedPolynomial0156, clearedPolynomial0157]⟩

private def normalizedVectorsEntry025 : Cleared :=
  ⟨clearedPolynomial0158, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0137, clearedPolynomial0159, clearedPolynomial0001]⟩

private def normalizedVectorsEntry026 : Cleared :=
  ⟨clearedPolynomial0160, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0161, clearedPolynomial0162, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry027 : Cleared :=
  ⟨clearedPolynomial0163, #[
    clearedPolynomial0164, clearedPolynomial0165, clearedPolynomial0166, clearedPolynomial0001, clearedPolynomial0167, clearedPolynomial0001, clearedPolynomial0168, clearedPolynomial0169]⟩

private def normalizedVectorsEntry028 : Cleared :=
  ⟨clearedPolynomial0049, #[
    clearedPolynomial0049, clearedPolynomial0001, clearedPolynomial0170, clearedPolynomial0049, clearedPolynomial0001, clearedPolynomial0136, clearedPolynomial0171, clearedPolynomial0001]⟩

private def normalizedVectorsEntry029 : Cleared :=
  ⟨clearedPolynomial0172, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0173, clearedPolynomial0001, clearedPolynomial0174, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry030 : Cleared :=
  ⟨clearedPolynomial0175, #[
    clearedPolynomial0001, clearedPolynomial0176, clearedPolynomial0177, clearedPolynomial0001, clearedPolynomial0176, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry031 : Cleared :=
  ⟨clearedPolynomial0084, #[
    clearedPolynomial0178, clearedPolynomial0179, clearedPolynomial0094, clearedPolynomial0048, clearedPolynomial0136, clearedPolynomial0180, clearedPolynomial0181, clearedPolynomial0001]⟩

private def normalizedVectorsEntry032 : Cleared :=
  ⟨clearedPolynomial0182, #[
    clearedPolynomial0001, clearedPolynomial0183, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0184, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0185]⟩

private def normalizedVectorsEntry033 : Cleared :=
  ⟨clearedPolynomial0093, #[
    clearedPolynomial0085, clearedPolynomial0107, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0143, clearedPolynomial0156, clearedPolynomial0152]⟩

private def normalizedVectorsEntry034 : Cleared :=
  ⟨clearedPolynomial0007, #[
    clearedPolynomial0072, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0012, clearedPolynomial0001]⟩

private def normalizedVectorsEntry035 : Cleared :=
  ⟨clearedPolynomial0048, #[
    clearedPolynomial0002, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0032, clearedPolynomial0033, clearedPolynomial0032, clearedPolynomial0001, clearedPolynomial0122]⟩

private def normalizedVectorsEntry036 : Cleared :=
  ⟨clearedPolynomial0186, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0186, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0005, clearedPolynomial0005, clearedPolynomial0001]⟩

private def normalizedVectorsEntry037 : Cleared :=
  ⟨clearedPolynomial0021, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0187, clearedPolynomial0188, clearedPolynomial0189, clearedPolynomial0001]⟩

private def normalizedVectorsEntry038 : Cleared :=
  ⟨clearedPolynomial0005, #[
    clearedPolynomial0026, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0190, clearedPolynomial0001, clearedPolynomial0026]⟩

private def normalizedVectorsEntry039 : Cleared :=
  ⟨clearedPolynomial0175, #[
    clearedPolynomial0176, clearedPolynomial0001, clearedPolynomial0191, clearedPolynomial0001, clearedPolynomial0192, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0193]⟩

private def normalizedVectorsEntry040 : Cleared :=
  ⟨clearedPolynomial0186, #[
    clearedPolynomial0194, clearedPolynomial0001, clearedPolynomial0195, clearedPolynomial0196, clearedPolynomial0197, clearedPolynomial0198, clearedPolynomial0199, clearedPolynomial0100]⟩

private def normalizedVectorsEntry041 : Cleared :=
  ⟨clearedPolynomial0182, #[
    clearedPolynomial0001, clearedPolynomial0200, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0201, clearedPolynomial0061, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry042 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0000, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def normalizedVectorsEntry043 : Cleared :=
  ⟨clearedPolynomial0000, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0000, clearedPolynomial0001]⟩

private def normalizedVectorsEntry044 : Cleared :=
  ⟨clearedPolynomial0202, #[
    clearedPolynomial0203, clearedPolynomial0204, clearedPolynomial0205, clearedPolynomial0206, clearedPolynomial0207, clearedPolynomial0208, clearedPolynomial0209, clearedPolynomial0210]⟩

private def normalizedVectorsEntry045 : Cleared :=
  ⟨clearedPolynomial0211, #[
    clearedPolynomial0212, clearedPolynomial0213, clearedPolynomial0211, clearedPolynomial0214, clearedPolynomial0215, clearedPolynomial0216, clearedPolynomial0217, clearedPolynomial0218]⟩

private def normalizedVectorsEntry046 : Cleared :=
  ⟨clearedPolynomial0021, #[
    clearedPolynomial0188, clearedPolynomial0187, clearedPolynomial0188, clearedPolynomial0188, clearedPolynomial0187, clearedPolynomial0188, clearedPolynomial0189, clearedPolynomial0187]⟩

private def normalizedVectorsEntry047 : Cleared :=
  ⟨clearedPolynomial0175, #[
    clearedPolynomial0219, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def frameMatricesEntry000 : Cleared :=
  ⟨clearedPolynomial0220, #[
    clearedPolynomial0221, clearedPolynomial0222, clearedPolynomial0001, clearedPolynomial0223, clearedPolynomial0001, clearedPolynomial0224, clearedPolynomial0225, clearedPolynomial0226,
    clearedPolynomial0227, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0228, clearedPolynomial0001, clearedPolynomial0229,
    clearedPolynomial0230, clearedPolynomial0231, clearedPolynomial0232, clearedPolynomial0233, clearedPolynomial0234, clearedPolynomial0235, clearedPolynomial0236, clearedPolynomial0237,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0220, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0227, clearedPolynomial0001, clearedPolynomial0228, clearedPolynomial0001,
    clearedPolynomial0220, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0229, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0238,
    clearedPolynomial0239, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0240, clearedPolynomial0227, clearedPolynomial0241, clearedPolynomial0242, clearedPolynomial0243]⟩

private def frameMatricesEntry001 : Cleared :=
  ⟨clearedPolynomial0244, #[
    clearedPolynomial0245, clearedPolynomial0246, clearedPolynomial0247, clearedPolynomial0248, clearedPolynomial0249, clearedPolynomial0001, clearedPolynomial0250, clearedPolynomial0001,
    clearedPolynomial0247, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0251, clearedPolynomial0251, clearedPolynomial0001, clearedPolynomial0252, clearedPolynomial0253, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0246, clearedPolynomial0254, clearedPolynomial0001, clearedPolynomial0255, clearedPolynomial0256, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0257, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0258, clearedPolynomial0259, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0260, clearedPolynomial0260, clearedPolynomial0001, clearedPolynomial0261, clearedPolynomial0262, clearedPolynomial0263,
    clearedPolynomial0001, clearedPolynomial0264, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001]⟩

private def frameMatricesEntry002 : Cleared :=
  ⟨clearedPolynomial0265, #[
    clearedPolynomial0266, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0267, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0268, clearedPolynomial0001, clearedPolynomial0269, clearedPolynomial0270, clearedPolynomial0271, clearedPolynomial0272, clearedPolynomial0273, clearedPolynomial0274,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0275, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0276, clearedPolynomial0277, clearedPolynomial0278, clearedPolynomial0001, clearedPolynomial0279, clearedPolynomial0280, clearedPolynomial0281, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0282, clearedPolynomial0001, clearedPolynomial0283, clearedPolynomial0001, clearedPolynomial0284, clearedPolynomial0285, clearedPolynomial0286,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0287,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0275, clearedPolynomial0001, clearedPolynomial0001]⟩

private def inverseMatricesEntry000 : Cleared :=
  ⟨clearedPolynomial0288, #[
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0288, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0289, clearedPolynomial0290, clearedPolynomial0001, clearedPolynomial0291, clearedPolynomial0292, clearedPolynomial0293, clearedPolynomial0294, clearedPolynomial0295,
    clearedPolynomial0289, clearedPolynomial0296, clearedPolynomial0297, clearedPolynomial0298, clearedPolynomial0299, clearedPolynomial0300, clearedPolynomial0301, clearedPolynomial0302,
    clearedPolynomial0001, clearedPolynomial0303, clearedPolynomial0001, clearedPolynomial0304, clearedPolynomial0297, clearedPolynomial0305, clearedPolynomial0306, clearedPolynomial0307,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0288, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0308, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0309, clearedPolynomial0310, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0311, clearedPolynomial0308, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0312, clearedPolynomial0313, clearedPolynomial0001]⟩

private def inverseMatricesEntry001 : Cleared :=
  ⟨clearedPolynomial0314, #[
    clearedPolynomial0001, clearedPolynomial0315, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0316,
    clearedPolynomial0315, clearedPolynomial0317, clearedPolynomial0318, clearedPolynomial0319, clearedPolynomial0320, clearedPolynomial0321, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0319, clearedPolynomial0322, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0323,
    clearedPolynomial0001, clearedPolynomial0324, clearedPolynomial0325, clearedPolynomial0326, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0327,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0328, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0320, clearedPolynomial0321, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0329, clearedPolynomial0330, clearedPolynomial0001, clearedPolynomial0331, clearedPolynomial0332, clearedPolynomial0333, clearedPolynomial0334, clearedPolynomial0335]⟩

private def inverseMatricesEntry002 : Cleared :=
  ⟨clearedPolynomial0336, #[
    clearedPolynomial0337, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0338, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0339, clearedPolynomial0340, clearedPolynomial0341, clearedPolynomial0342, clearedPolynomial0343, clearedPolynomial0344, clearedPolynomial0345, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0346, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001,
    clearedPolynomial0001, clearedPolynomial0347, clearedPolynomial0348, clearedPolynomial0349, clearedPolynomial0350, clearedPolynomial0351, clearedPolynomial0352, clearedPolynomial0350,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0346,
    clearedPolynomial0001, clearedPolynomial0353, clearedPolynomial0001, clearedPolynomial0354, clearedPolynomial0001, clearedPolynomial0351, clearedPolynomial0348, clearedPolynomial0350,
    clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0001, clearedPolynomial0339, clearedPolynomial0001]⟩

def rawVectors : Array Cleared := #[
  rawVectorsEntry000, rawVectorsEntry001, rawVectorsEntry002, rawVectorsEntry003, rawVectorsEntry004, rawVectorsEntry005, rawVectorsEntry006, rawVectorsEntry007,
  rawVectorsEntry008, rawVectorsEntry009, rawVectorsEntry010, rawVectorsEntry011, rawVectorsEntry012, rawVectorsEntry013, rawVectorsEntry014, rawVectorsEntry015,
  rawVectorsEntry016, rawVectorsEntry017, rawVectorsEntry018, rawVectorsEntry019, rawVectorsEntry020, rawVectorsEntry021, rawVectorsEntry022, rawVectorsEntry023,
  rawVectorsEntry024, rawVectorsEntry025, rawVectorsEntry026, rawVectorsEntry027, rawVectorsEntry028, rawVectorsEntry029, rawVectorsEntry030, rawVectorsEntry031,
  rawVectorsEntry032, rawVectorsEntry033, rawVectorsEntry034, rawVectorsEntry035, rawVectorsEntry036, rawVectorsEntry037, rawVectorsEntry038, rawVectorsEntry039,
  rawVectorsEntry040, rawVectorsEntry041, rawVectorsEntry042, rawVectorsEntry043, rawVectorsEntry044, rawVectorsEntry045, rawVectorsEntry046, rawVectorsEntry047
]

def normalizedVectors : Array Cleared := #[
  normalizedVectorsEntry000, normalizedVectorsEntry001, normalizedVectorsEntry002, normalizedVectorsEntry003, normalizedVectorsEntry004, normalizedVectorsEntry005, normalizedVectorsEntry006, normalizedVectorsEntry007,
  normalizedVectorsEntry008, normalizedVectorsEntry009, normalizedVectorsEntry010, normalizedVectorsEntry011, normalizedVectorsEntry012, normalizedVectorsEntry013, normalizedVectorsEntry014, normalizedVectorsEntry015,
  normalizedVectorsEntry016, normalizedVectorsEntry017, normalizedVectorsEntry018, normalizedVectorsEntry019, normalizedVectorsEntry020, normalizedVectorsEntry021, normalizedVectorsEntry022, normalizedVectorsEntry023,
  normalizedVectorsEntry024, normalizedVectorsEntry025, normalizedVectorsEntry026, normalizedVectorsEntry027, normalizedVectorsEntry028, normalizedVectorsEntry029, normalizedVectorsEntry030, normalizedVectorsEntry031,
  normalizedVectorsEntry032, normalizedVectorsEntry033, normalizedVectorsEntry034, normalizedVectorsEntry035, normalizedVectorsEntry036, normalizedVectorsEntry037, normalizedVectorsEntry038, normalizedVectorsEntry039,
  normalizedVectorsEntry040, normalizedVectorsEntry041, normalizedVectorsEntry042, normalizedVectorsEntry043, normalizedVectorsEntry044, normalizedVectorsEntry045, normalizedVectorsEntry046, normalizedVectorsEntry047
]

def frameMatrices : Array Cleared := #[
  frameMatricesEntry000, frameMatricesEntry001, frameMatricesEntry002
]

def inverseMatrices : Array Cleared := #[
  inverseMatricesEntry000, inverseMatricesEntry001, inverseMatricesEntry002
]

def fallback : Cleared := ⟨one.den,#[]⟩
def rawVector (s : Fin 16) (m : Fin 3) : Cleared :=
  rawVectors.getD (3*s.val+m.val) fallback
def normVector (s : Fin 16) (m : Fin 3) : Cleared :=
  normalizedVectors.getD (3*s.val+m.val) fallback
def frameMatrix (m : Fin 3) : Cleared := frameMatrices.getD m.val fallback
def inverseMatrix (m : Fin 3) : Cleared := inverseMatrices.getD m.val fallback
def vecNum (a : Cleared) (i : Fin 8) : Poly := a.num.getD i.val []
def matNum (a : Cleared) (i j : Fin 8) : Poly := a.num.getD (8*i.val+j.val) []

end Brent.Paper2.Geometry.MovingCoreFrameData
