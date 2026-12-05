import SourceProvenanceFinalAudit
import Brent.Paper2.Archive.Transport.PublishedSource

/-! Publication-facing provenance audit. Source only until the
coordinator runs the frozen-head kernel checks. -/
#print axioms Brent.Paper2.Archive.ActualTransport.SourceData.actual_eq_source
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_eq_actual
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_scale_mark
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_common_den_mark
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_tensor_den_mark
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_coefficient_den_mark
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_tensor_binding
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_transport
#print axioms Brent.Paper2.Archive.ActualTransport.PublishedSource.recovered_marked_transport
