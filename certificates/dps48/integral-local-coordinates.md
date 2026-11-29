# Integral local coordinates at DPS48

The characteristic-zero dimension theorem implies an integral transfer
at every odd prime at which a maximal Jacobian minor is a unit.
At three the stored scale-16 ordered representative has an original
2153-square Jacobian minor with determinant 2 modulo 3. The verifier
reconstructs all 4096 constant tensor coefficients and the full Jacobian,
and independently checks the selected determinant with reversed row order.

Run from the repository root:

    python3 certificates/dps48/verify_integral_chart.py
    python3 certificates/dps48/verify_integral_chart.py inputs.npz chart.json

The second command records the 2153 equation indices, 2153 dependent
coordinate indices and 151 free coordinate indices. The script uses the
pinned inputs.npz Git blob b00224274744026baf7c77c0269a24f91e623108.

The formal implicit theorem over Z_(3) and the dimension-151 theorem over
Q force all omitted equations to vanish coefficientwise over Z_(3).
This identifies the integral completion with Z_3[[x_1,...,x_151]]
and the special-fiber completion with F_3[[x_1,...,x_151]].
The integral dimension is 152, the relative dimension is 151, and the
special fiber is smooth. The original 2153 selected equations generate
the local ideal. See the integral corollary in the manuscript.
This is a deduction from the characteristic-zero theorem, not a new
independent proof of it.

The separate DPS48_integral_local_coordinates.zip archive has SHA-256

    a04869ba8b5af02e87a0932463c59b9371ac4d18f5da086c51525aeb8c520e98

All six archive manifest entries passed in a fresh extraction, and the
verifier reproduced the stated minor. The checkout version of the script
was also tested with the same inputs and reproduced the chart JSON
byte for byte. No external peer review or proof-assistant verification
is claimed. Prime two is excluded; no assertion is made that every
odd prime is good without further rank tests.
