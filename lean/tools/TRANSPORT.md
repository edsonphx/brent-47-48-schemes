# Original archive transport port

This generator consumes the **original** cycle120 transport_inputs directory (core-358-Q.json and core-transport-pade.json). It generates concrete Lean polynomial data and proof scripts, not imported proof assertions.

From the repository root:
```sh
python lean/tools/generate_transport_lean.py /path/to/cycle120/transport_inputs .
```

The generated entry point is `Brent.Paper2.Archive.Transport.Certified`. It checks 512 tensor fraction identities, 198 coefficient fraction identities, and all 512 cleared sixth-line transport identities, and establishes the stated identities by the soundness lemmas in `Archive/TransportCheck.lean`. The original input SHA256 values are embedded in the generated module.

Status: original Python exact replay succeeded; Lean compilation has intentionally not been attempted. The generated identities are not yet connected to the local-ring dimension theorem. This is not a completed formal proof of dimension 151.
