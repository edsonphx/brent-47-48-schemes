# Historical recipes preserved for branch retirement

These nine files preserve exact Git blobs from auxiliary branch history: the natural-witness border and field workflows, their fail-closed runners and pinned manifests, two earlier field-manifest revisions, and the original odd-jet witness helper. The branch-retirement review found these historical paths outside the previous net-delta ledger. Their source commits and content hashes are recorded in [index.json](index.json).

These copies are historical records. They have not been run, registered as production build inputs, or accepted as verification receipts for the consolidated source. Workflow copies are outside `.github/workflows`; original paths are retained under the blob-prefix directories only for provenance. The original toolchain pins, input hashes, acceptance checks, and arithmetic helper code remain byte-for-byte unchanged.

The current development coverage remains in the production and development registrations already present in the repository. The old `oddjet_witness.py` specialization is superseded by the generalized `lean/ci/odd_witness.py`; both the original helper and its history are preserved. A future release must use its own reviewed source inventory and fresh kernel and axiom receipts. No trust gate was changed to accommodate these archives.
