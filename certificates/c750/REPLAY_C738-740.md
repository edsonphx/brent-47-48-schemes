# Incremental C738–740 certificate replay

Unzip this archive and run from its root. Requires Python 3, NumPy, SymPy, a C++17 compiler with signed 128-bit integer support, and GMP development headers and libraries. Do not use `-DNDEBUG`: assertions are part of the verifier. All commands below must succeed.

```
export OPENBLAS_NUM_THREADS=1
unzip -q C734-C737-replay.zip
cd C734-C737
g++ -O2 exact_alternate.cpp -lgmpxx -lgmp -o exact_alternate
python audit9.py
python symbolic_targets.py
cd ..
g++ -O3 -std=c++17 sparse.cpp -o sparse
g++ -O3 packed2.cpp -lgmpxx -lgmp -o packed2
g++ -O3 packed4.cpp -lgmpxx -lgmp -o packed4
python bind_source.py
python verify_shrunk.py
python cyclic_gate.py
python ee_gate.py
for case in 22 23 33; do
  python schur_fast.py "$case"
  python project.py "$case"
  python pack2.py "$case"
  ./packed2 "pack2_$case.txt"
done
python verify_frame.py
python verify_normal.py
```

Optional independent reconstruction of the stored normal vector (not necessary for verifying that it is an actual transverse tangent):
```
g++ -O3 dixon.cpp -lgmpxx -lgmp -o dixon
python tangent_replay.py
```

The original C734–737 replay is included unchanged; new checks overwrite its local generated receipts. All new checks were executed in the research working directory; the compressed package itself has not been replayed end to end in a fresh environment. Exact division, sparse projection and integer packing regenerate the intermediate data, which is not duplicated in this delta. The polynomial stages can require significant time and memory. The four-prime anchor determinants are nonvanishing checks, not the method used for polynomial vanishing.

See PROOF_C738-740.md for the mathematical argument and precise inherited premises. The historical archives are supplied for reference, not as a claim that the historical proof has been independently reverified. This package is import-ready, not a modification of a remote GOLEM workspace.
