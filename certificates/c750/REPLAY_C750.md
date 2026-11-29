# C750 incremental audit replay

The new compact checks can be run with Python 3 and SymPy alone from the extraction root:

```
python verify_marked_base.py replay-inputs
python verify_marked_graph.py replay-inputs
python verify_component.py
python verify_vertex_bridge.py
```

These commands were executed successfully, including the two full-field source/marked replays using the bundled inputs. `verify_c750_binding.py` and `verify_regular_bridge.py` additionally use the original extracted C741/C742 working trees and need NumPy. They were run successfully in the research workspace. Their invocation there was:

```
python verify_c750_binding.py /mnt/data
python verify_regular_bridge.py /mnt/data/c741 /mnt/data/c741/agent_7_cycle_151_regular_receiving_recovery
```

They are included for provenance, not claimed to run using only the compact bundled `replay-inputs`. Consult the earlier C738-C740, C741, C195-I, C162 and C200 packages for the full numerical/exact dependency chain. The logs preserve earlier runs, including an initial failed EE invocation (missing compiled packed4) followed by the successful `c740_ee.log`. That execution failure is not a mathematical obstruction. The C195-I jet logs concern the exact characteristic-zero first-derivative identities in its proof, not a new high-order expansion. The C201compact log retains the superseded preliminary normal evaluations; C200/C201's actual integrated-family correction is used in the final proof, not those preliminary normals.

The archive verifies the new bridge and provides a proof assembled from the named earlier lemmas. It is not a self-contained clean-room replay of all 750 cycles or a formal proof assistant certificate. `SHA256SUMS` covers its contents except itself.
