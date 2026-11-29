# DPS48 C750 certificate

The proof concerns the original ordered rational DPS48 point. It uses the
archived compatibility identities and corrected C200/C201 integrated-family
binding. The final step is a strict prime containment certified by a receiver
rank-five minor. The Jacobian has rank 2153 in 2304 coordinates.

- [C750 proof and historical hypotheses](PROOF_C750.md)
- [C750 replay](REPLAY_C750.md)
- [C741 anchor audit](PROOF_C741.md)
- [C738–C740 generic determinant and residual proof](PROOF_C738-740.md)
- [C738–C740 replay](REPLAY_C738-740.md)
- [Artifact and historical dependency map](PAPER_AGENT_HANDOFF.md)

The original reconstructed full archive is `Brent_47_48_full.zip`.
Its SHA-256 is
`984fe7d01617bd9cda7b289ca211f603d3b3e2c443b8a8aedfb0d77a3578a871`.
It includes its own manifest and nested archives. The compact archive has the
final delta certificates. For replay use Python 3.12, NumPy, SymPy, a C++17
compiler and GMP. The C377 verifier reads its point file on standard input.

Independent replays reproduced the public v1.2.0 outputs, the three generic
donor zeros, all nine anchor groups, the four rank-84 minors, the C741
anchor and normal checks, the C750 coordinate bridges, C195-I, C195-F/G/H
and the C200/C201 integrated-family checks. The exact canonical descent
was replayed using the identical graph and source inputs in C203 and C398.
Some original upstream replay paths and executables remain beyond this
independent replay, including the original C191 full-pairing verifier.
