import Brent.Paper2.Nonlinear.RegularValueTransport
import Brent.Paper2.Nonlinear.RegularMatrixTransport
import Brent.Paper2.Archive.Ambient.SeriesJets

/-! Focused transitive trust audit for the regular-value transport.
This audit does not assert that the physical graph tangent obligations
or the final DPS48 dimension theorem have been discharged. -/

#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_of_lift
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_congr
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_zero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_one
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_nat
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_int
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_add
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_neg
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_sub
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_mul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_pow
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_sum
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_mul_eq
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_unit
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.regular_nonzero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transport_inv_eq
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_of_lift
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_congr
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_zero
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_one
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_add
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_sub
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_smul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_mul
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_transpose
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_det
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_det_unit
#print axioms Brent.Paper2.Nonlinear.ModularRegularAt.transportMatrix_inverse_eq

#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_mul
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_C
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_X
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_C
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_fst
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_snd
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.first_eq_of_fraction
#print axioms Brent.Paper2.Archive.AmbientChart.SeriesJets.jet_eval_constant
