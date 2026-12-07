import Brent.Paper2.Archive.ChunkedByteBuffer

/-! Exact byte-accumulator and chunked-buffer interfaces. The global
Brent axiom audit additionally checks every imported declaration,
including private lemmas and generated helpers. -/

#print axioms Brent.Paper2.Archive.ByteAccumulator.mapStep
#print axioms Brent.Paper2.Archive.ByteAccumulator.forIn_state_map
#print axioms Brent.Paper2.Archive.ByteAccumulator.saturatedGetD
#print axioms Brent.Paper2.Archive.ByteAccumulator.saturatedGetD_eq
#print axioms Brent.Paper2.Archive.ByteAccumulator.reverseLookup
#print axioms Brent.Paper2.Archive.ByteAccumulator.reverseLookup_eq
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.flatten_length
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.read_eq
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.pushBlocks_flatten
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.pushBlocks_total
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.push_toList
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.toList_length
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.backward_eq
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.prependSized
#print axioms Brent.Paper2.Archive.ChunkedByteBuffer.prefixBlock
