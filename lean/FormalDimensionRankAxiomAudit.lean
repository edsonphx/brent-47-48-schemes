import Brent.Formal.PowerSeriesAdic
import Brent.Formal.PowerSeriesNoetherian
import Brent.Formal.SeriesJet
import Brent.Deformations
import Brent.Differential
import Brent.LocalDimension
import Brent.RankReplay
import Brent.Census.Minors
import Brent.Paper2.PackedTrace

/-! Public declaration receipts for formal power series, tensor deformations,
local dimension bounds and exact rank certificates.
The default Brent audit separately checks every transitive dependency.
-/

-- Brent.Formal.PowerSeriesAdic
#check @Brent.Formal.mX
#print axioms Brent.Formal.mX
#check @Brent.Formal.lowIdeal
#print axioms Brent.Formal.lowIdeal
#check @Brent.Formal.mem_lowIdeal
#print axioms Brent.Formal.mem_lowIdeal
#check @Brent.Formal.lowZero_of_mem_pow
#print axioms Brent.Formal.lowZero_of_mem_pow
#check @Brent.Formal.mem_pow_of_lowZero
#print axioms Brent.Formal.mem_pow_of_lowZero
#check @Brent.Formal.mem_pow_iff_lowZero
#print axioms Brent.Formal.mem_pow_iff_lowZero
#check @Brent.Formal.exists_limit
#print axioms Brent.Formal.exists_limit
#check @Brent.Formal.box
#print axioms Brent.Formal.box
#check @Brent.Formal.le_box
#print axioms Brent.Formal.le_box
#check @Brent.Formal.sub_trunc_mem
#print axioms Brent.Formal.sub_trunc_mem
#check @Brent.Formal.mem_pow_idealOfVars_of_coe
#print axioms Brent.Formal.mem_pow_idealOfVars_of_coe

-- Brent.Formal.PowerSeriesNoetherian
#check @Brent.Formal.splitFun
#print axioms Brent.Formal.splitFun
#check @Brent.Formal.coeff_splitFun
#print axioms Brent.Formal.coeff_splitFun
#check @Brent.Formal.optionElim_add
#print axioms Brent.Formal.optionElim_add
#check @Brent.Formal.optionElim_inj
#print axioms Brent.Formal.optionElim_inj
#check @Brent.Formal.splitFun_mul
#print axioms Brent.Formal.splitFun_mul
#check @Brent.Formal.splitEquiv
#print axioms Brent.Formal.splitEquiv
#check @Brent.Formal.isNoetherianRing_empty
#print axioms Brent.Formal.isNoetherianRing_empty
#check @Brent.Formal.isNoetherianRing_mvPowerSeries
#print axioms Brent.Formal.isNoetherianRing_mvPowerSeries
#check @Brent.Formal.instIsNoetherianRing
#print axioms Brent.Formal.instIsNoetherianRing

-- Brent.Formal.SeriesJet
#check @Brent.Formal.coeff_single_mul
#print axioms Brent.Formal.coeff_single_mul
#check @Brent.Formal.jetAt
#print axioms Brent.Formal.jetAt
#check @Brent.Formal.jetAt_fst
#print axioms Brent.Formal.jetAt_fst
#check @Brent.Formal.jetAt_snd
#print axioms Brent.Formal.jetAt_snd
#check @Brent.Formal.jetAt_C
#print axioms Brent.Formal.jetAt_C
#check @Brent.Formal.jetAt_X
#print axioms Brent.Formal.jetAt_X

-- Brent.Deformations
#check @Brent.Decomposition.changeBasis
#print axioms Brent.Decomposition.changeBasis
#check @Brent.Decomposition.changeBasis_identity
#print axioms Brent.Decomposition.changeBasis_identity
#check @Brent.Decomposition.map_changeBasis
#print axioms Brent.Decomposition.map_changeBasis
#check @Brent.Decomposition.solves_changeBasis
#print axioms Brent.Decomposition.solves_changeBasis
#check @Brent.Decomposition.rescale
#print axioms Brent.Decomposition.rescale
#check @Brent.Decomposition.map_rescale
#print axioms Brent.Decomposition.map_rescale
#check @Brent.Decomposition.solves_rescale
#print axioms Brent.Decomposition.solves_rescale
#check @Brent.Decomposition.map_recursiveLeft
#print axioms Brent.Decomposition.map_recursiveLeft
#check @Brent.Decomposition.map_recursiveRight
#print axioms Brent.Decomposition.map_recursiveRight

-- Brent.Differential
#check @Brent.Decomposition.jacobianEntry
#print axioms Brent.Decomposition.jacobianEntry
#check @Brent.Decomposition.quadraticEntry
#print axioms Brent.Decomposition.quadraticEntry
#check @Brent.Decomposition.line
#print axioms Brent.Decomposition.line
#check @Brent.Decomposition.entry_line
#print axioms Brent.Decomposition.entry_line
#check @Brent.Decomposition.coordinateDirection
#print axioms Brent.Decomposition.coordinateDirection
#check @Brent.Decomposition.jacobianColumn
#print axioms Brent.Decomposition.jacobianColumn
#check @Brent.Decomposition.jacobianColumn_eq
#print axioms Brent.Decomposition.jacobianColumn_eq

-- Brent.LocalDimension
#check @Brent.quotient_dimension_of_le_nilradical
#print axioms Brent.quotient_dimension_of_le_nilradical
#check @Brent.localDimension_le_of_power_le_span_sup_pow
#print axioms Brent.localDimension_le_of_power_le_span_sup_pow

-- Brent.RankReplay
#check @Brent.SparseRow.decode
#print axioms Brent.SparseRow.decode
#check @Brent.SparseRow.decode_reduce
#print axioms Brent.SparseRow.decode_reduce
#check @Brent.SparseRow.checkStep
#print axioms Brent.SparseRow.checkStep
#check @Brent.SparseRow.coeff_zero_below
#print axioms Brent.SparseRow.coeff_zero_below
#check @Brent.SparseRow.checkPivot
#print axioms Brent.SparseRow.checkPivot
#check @Brent.SparseRow.checkCover
#print axioms Brent.SparseRow.checkCover
#check @Brent.SparseRow.rank_of_elimination_certificate
#print axioms Brent.SparseRow.rank_of_elimination_certificate
#check @Brent.SparseRow.rank_of_checked_trace
#print axioms Brent.SparseRow.rank_of_checked_trace

-- Brent.Census.Minors
#check @Brent.Census.Minors.exists_independent_subfamily
#print axioms Brent.Census.Minors.exists_independent_subfamily
#check @Brent.Census.Minors.exists_minor_ne_zero
#print axioms Brent.Census.Minors.exists_minor_ne_zero
#check @Brent.Census.Minors.det_submatrix_eq_zero
#print axioms Brent.Census.Minors.det_submatrix_eq_zero
#check @Brent.Census.Minors.rank_le_iff_minors
#print axioms Brent.Census.Minors.rank_le_iff_minors

-- Checked packed elimination and its pivot-order certificate.
#check @Brent.PackedRank.replay_valid
#print axioms Brent.PackedRank.replay_valid
#check @Brent.PackedRank.replay_value
#print axioms Brent.PackedRank.replay_value
#check @Brent.PackedRank.rank_of_checks
#print axioms Brent.PackedRank.rank_of_checks
#check @Brent.PackedRank.order_of_checks
#print axioms Brent.PackedRank.order_of_checks
