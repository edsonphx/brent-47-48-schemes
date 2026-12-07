import Brent.Paper2.Nonlinear.FirstJetResolvent
import Brent.Paper2.Nonlinear.FirstJetTrace
import Brent.Paper2.Nonlinear.FirstJetTraceNormalization
import Brent.Paper2.Nonlinear.FirstJetTraceEta
import Brent.Paper2.Nonlinear.FirstJetEtaWeight
import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.WeightedSourcePublication

/-! Focused source audit of the resolvent, trace, and selected-correction
identities. External coefficient regeneration is documented separately in
verification/*_regeneration_receipt.json. These commands inspect existing
theorems; they do not import an external certificate as an axiom or constitute
an executed kernel receipt. -/

#print axioms Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero.publication_weighted_source
#print axioms Brent.Paper2.Nonlinear.Receiving.SourceTangentAtZero.actual_weighted_graph_denominator
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent.archive_D
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent.Wdirection_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent.weighted_Wstar
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent.weighted_fullStar
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetResolvent.fullStar_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTrace.trace_selector
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTrace.determinant_tangent
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTrace.even_transformed_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTraceNormalization.coefficient_quotient
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta.ellNum_factor
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta.Ltotal_factor
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetTraceEta.traceN_factor
#print axioms Brent.Paper2.Nonlinear.Receiving.FirstJetPhysical.Ytotal_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.ActualDonorDivision.actual_division
#print axioms Brent.Paper2.Nonlinear.Receiving.ActualDonorDivision.normalized_division
