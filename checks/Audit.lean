module
import all PolynomialDegreeGaps.Comparison
import all PolynomialDegreeGaps.Cost
import all PolynomialDegreeGaps.Divisors
import all PolynomialDegreeGaps.Elimination
import all PolynomialDegreeGaps.Envelope
import all PolynomialDegreeGaps.Fixed
import all PolynomialDegreeGaps.Gap
import all PolynomialDegreeGaps.Grid
import all PolynomialDegreeGaps.Interpolation
import all PolynomialDegreeGaps.Lift
import all PolynomialDegreeGaps.LinearRange
import all PolynomialDegreeGaps.Parameters.Dichotomy
import all PolynomialDegreeGaps.Parameters.Estimates
import all PolynomialDegreeGaps.Parameters.Primes
import all PolynomialDegreeGaps.Parameters.Selection
import all PolynomialDegreeGaps.Periodicity
import all PolynomialDegreeGaps.Progressions
import all PolynomialDegreeGaps.Recurrence
import all PolynomialDegreeGaps.Transfer
import all PolynomialDegreeGaps.Window
import all PolynomialDegreeGaps.Witnesses

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 5000000

#check PolynomialDegreeGaps.center_interval
#print axioms PolynomialDegreeGaps.center_interval
#print PolynomialDegreeGaps.center_interval

#check PolynomialDegreeGaps.range_growth
#print axioms PolynomialDegreeGaps.range_growth
#print PolynomialDegreeGaps.range_growth

#check PolynomialDegreeGaps.Cost
#print axioms PolynomialDegreeGaps.Cost
#print PolynomialDegreeGaps.Cost

#check PolynomialDegreeGaps.Cost.neg
#print axioms PolynomialDegreeGaps.Cost.neg
#print PolynomialDegreeGaps.Cost.neg

#check PolynomialDegreeGaps.Cost.mul
#print axioms PolynomialDegreeGaps.Cost.mul
#print PolynomialDegreeGaps.Cost.mul

#check PolynomialDegreeGaps.Cost.prod
#print axioms PolynomialDegreeGaps.Cost.prod
#print PolynomialDegreeGaps.Cost.prod

#check PolynomialDegreeGaps.Cost.sum
#print axioms PolynomialDegreeGaps.Cost.sum
#print PolynomialDegreeGaps.Cost.sum

#check PolynomialDegreeGaps.Cost.mono
#print axioms PolynomialDegreeGaps.Cost.mono
#print PolynomialDegreeGaps.Cost.mono

#check PolynomialDegreeGaps.Cost.det
#print axioms PolynomialDegreeGaps.Cost.det
#print PolynomialDegreeGaps.Cost.det

#check PolynomialDegreeGaps.Cost.adj
#print axioms PolynomialDegreeGaps.Cost.adj
#print PolynomialDegreeGaps.Cost.adj

#check PolynomialDegreeGaps.size
#print axioms PolynomialDegreeGaps.size
#print PolynomialDegreeGaps.size

#check PolynomialDegreeGaps.delay
#print axioms PolynomialDegreeGaps.delay
#print PolynomialDegreeGaps.delay

#check PolynomialDegreeGaps.amp
#print axioms PolynomialDegreeGaps.amp
#print PolynomialDegreeGaps.amp

#check PolynomialDegreeGaps.grid_card
#print axioms PolynomialDegreeGaps.grid_card
#print PolynomialDegreeGaps.grid_card

#check PolynomialDegreeGaps.entry_cost
#print axioms PolynomialDegreeGaps.entry_cost
#print PolynomialDegreeGaps.entry_cost

#check PolynomialDegreeGaps.det_cost
#print axioms PolynomialDegreeGaps.det_cost
#print PolynomialDegreeGaps.det_cost

#check PolynomialDegreeGaps.adj_cost
#print axioms PolynomialDegreeGaps.adj_cost
#print PolynomialDegreeGaps.adj_cost

#check PolynomialDegreeGaps.Kills
#print axioms PolynomialDegreeGaps.Kills
#print PolynomialDegreeGaps.Kills

#check PolynomialDegreeGaps.eval_shift
#print axioms PolynomialDegreeGaps.eval_shift
#print PolynomialDegreeGaps.eval_shift

#check PolynomialDegreeGaps.Kills.vanish
#print axioms PolynomialDegreeGaps.Kills.vanish
#print PolynomialDegreeGaps.Kills.vanish

#check PolynomialDegreeGaps.Rows.stretch
#print axioms PolynomialDegreeGaps.Rows.stretch
#print PolynomialDegreeGaps.Rows.stretch

#check PolynomialDegreeGaps.Rows.system
#print axioms PolynomialDegreeGaps.Rows.system
#print PolynomialDegreeGaps.Rows.system

#check PolynomialDegreeGaps.Rows.eliminate
#print axioms PolynomialDegreeGaps.Rows.eliminate
#print PolynomialDegreeGaps.Rows.eliminate

#check PolynomialDegreeGaps.Grid
#print axioms PolynomialDegreeGaps.Grid
#print PolynomialDegreeGaps.Grid

#check PolynomialDegreeGaps.design
#print axioms PolynomialDegreeGaps.design
#print PolynomialDegreeGaps.design

#check PolynomialDegreeGaps.moments
#print axioms PolynomialDegreeGaps.moments
#print PolynomialDegreeGaps.moments

#check PolynomialDegreeGaps.ordered_faces
#print axioms PolynomialDegreeGaps.ordered_faces
#print PolynomialDegreeGaps.ordered_faces

#check PolynomialDegreeGaps.envelope_count
#print axioms PolynomialDegreeGaps.envelope_count
#print PolynomialDegreeGaps.envelope_count

#check PolynomialDegreeGaps.design_det
#print axioms PolynomialDegreeGaps.design_det
#print PolynomialDegreeGaps.design_det

#check PolynomialDegreeGaps.power_window
#print axioms PolynomialDegreeGaps.power_window
#print PolynomialDegreeGaps.power_window

#check PolynomialDegreeGaps.fixed_of_bounds
#print axioms PolynomialDegreeGaps.fixed_of_bounds
#print PolynomialDegreeGaps.fixed_of_bounds

#check PolynomialDegreeGaps.fixed_power
#print axioms PolynomialDegreeGaps.fixed_power
#print PolynomialDegreeGaps.fixed_power

#check PolynomialDegreeGaps.sharp_at_power
#print axioms PolynomialDegreeGaps.sharp_at_power
#print PolynomialDegreeGaps.sharp_at_power

#check PolynomialDegreeGaps.weights
#print axioms PolynomialDegreeGaps.weights
#print PolynomialDegreeGaps.weights

#check PolynomialDegreeGaps.weights_ne
#print axioms PolynomialDegreeGaps.weights_ne
#print PolynomialDegreeGaps.weights_ne

#check PolynomialDegreeGaps.combine_weights
#print axioms PolynomialDegreeGaps.combine_weights
#print PolynomialDegreeGaps.combine_weights

#check PolynomialDegreeGaps.finite_gap
#print axioms PolynomialDegreeGaps.finite_gap
#print PolynomialDegreeGaps.finite_gap

#check PolynomialDegreeGaps.Seq
#print axioms PolynomialDegreeGaps.Seq
#print PolynomialDegreeGaps.Seq

#check PolynomialDegreeGaps.act_add_seq
#print axioms PolynomialDegreeGaps.act_add_seq
#print PolynomialDegreeGaps.act_add_seq

#check PolynomialDegreeGaps.act_scale
#print axioms PolynomialDegreeGaps.act_scale
#print PolynomialDegreeGaps.act_scale

#check PolynomialDegreeGaps.act_over_sum
#print axioms PolynomialDegreeGaps.act_over_sum
#print PolynomialDegreeGaps.act_over_sum

#check PolynomialDegreeGaps.applyMat
#print axioms PolynomialDegreeGaps.applyMat
#print PolynomialDegreeGaps.applyMat

#check PolynomialDegreeGaps.applyMat_mul
#print axioms PolynomialDegreeGaps.applyMat_mul
#print PolynomialDegreeGaps.applyMat_mul

#check PolynomialDegreeGaps.applyMat_linearity
#print axioms PolynomialDegreeGaps.applyMat_linearity
#print PolynomialDegreeGaps.applyMat_linearity

#check PolynomialDegreeGaps.applyMat_scalars
#print axioms PolynomialDegreeGaps.applyMat_scalars
#print PolynomialDegreeGaps.applyMat_scalars

#check PolynomialDegreeGaps.applyMat_local
#print axioms PolynomialDegreeGaps.applyMat_local
#print PolynomialDegreeGaps.applyMat_local

#check PolynomialDegreeGaps.applyMat_diag
#print axioms PolynomialDegreeGaps.applyMat_diag
#print PolynomialDegreeGaps.applyMat_diag

#check PolynomialDegreeGaps.adj_left
#print axioms PolynomialDegreeGaps.adj_left
#print PolynomialDegreeGaps.adj_left

#check PolynomialDegreeGaps.adj_right
#print axioms PolynomialDegreeGaps.adj_right
#print PolynomialDegreeGaps.adj_right

#check PolynomialDegreeGaps.adj_delay
#print axioms PolynomialDegreeGaps.adj_delay
#print PolynomialDegreeGaps.adj_delay

#check PolynomialDegreeGaps.grid_delay
#print axioms PolynomialDegreeGaps.grid_delay
#print PolynomialDegreeGaps.grid_delay

#check PolynomialDegreeGaps.layer
#print axioms PolynomialDegreeGaps.layer
#print PolynomialDegreeGaps.layer

#check PolynomialDegreeGaps.design_action
#print axioms PolynomialDegreeGaps.design_action
#print PolynomialDegreeGaps.design_action

#check PolynomialDegreeGaps.design_layer
#print axioms PolynomialDegreeGaps.design_layer
#print PolynomialDegreeGaps.design_layer

#check PolynomialDegreeGaps.raise
#print axioms PolynomialDegreeGaps.raise
#print PolynomialDegreeGaps.raise

#check PolynomialDegreeGaps.design_raise
#print axioms PolynomialDegreeGaps.design_raise
#print PolynomialDegreeGaps.design_raise

#check PolynomialDegreeGaps.binomial
#print axioms PolynomialDegreeGaps.binomial
#print PolynomialDegreeGaps.binomial

#check PolynomialDegreeGaps.binomial_degree
#print axioms PolynomialDegreeGaps.binomial_degree
#print PolynomialDegreeGaps.binomial_degree

#check PolynomialDegreeGaps.binomial_samples
#print axioms PolynomialDegreeGaps.binomial_samples
#print PolynomialDegreeGaps.binomial_samples

#check PolynomialDegreeGaps.binomial_ne
#print axioms PolynomialDegreeGaps.binomial_ne
#print PolynomialDegreeGaps.binomial_ne

#check PolynomialDegreeGaps.binomial_bound
#print axioms PolynomialDegreeGaps.binomial_bound
#print PolynomialDegreeGaps.binomial_bound

#check PolynomialDegreeGaps.newton
#print axioms PolynomialDegreeGaps.newton
#print PolynomialDegreeGaps.newton

#check PolynomialDegreeGaps.newton_samples
#print axioms PolynomialDegreeGaps.newton_samples
#print PolynomialDegreeGaps.newton_samples

#check PolynomialDegreeGaps.Vanishes
#print axioms PolynomialDegreeGaps.Vanishes
#print PolynomialDegreeGaps.Vanishes

#check PolynomialDegreeGaps.Vanishes.higher
#print axioms PolynomialDegreeGaps.Vanishes.higher
#print PolynomialDegreeGaps.Vanishes.higher

#check PolynomialDegreeGaps.newton_degree
#print axioms PolynomialDegreeGaps.newton_degree
#print PolynomialDegreeGaps.newton_degree

#check PolynomialDegreeGaps.Samples.vanish
#print axioms PolynomialDegreeGaps.Samples.vanish
#print PolynomialDegreeGaps.Samples.vanish

#check PolynomialDegreeGaps.Rows
#print axioms PolynomialDegreeGaps.Rows
#print PolynomialDegreeGaps.Rows

#check PolynomialDegreeGaps.twist
#print axioms PolynomialDegreeGaps.twist
#print PolynomialDegreeGaps.twist

#check PolynomialDegreeGaps.twist_val
#print axioms PolynomialDegreeGaps.twist_val
#print PolynomialDegreeGaps.twist_val

#check PolynomialDegreeGaps.Rows.step
#print axioms PolynomialDegreeGaps.Rows.step
#print PolynomialDegreeGaps.Rows.step

#check PolynomialDegreeGaps.Rows.iter
#print axioms PolynomialDegreeGaps.Rows.iter
#print PolynomialDegreeGaps.Rows.iter

#check PolynomialDegreeGaps.threshold
#print axioms PolynomialDegreeGaps.threshold
#print PolynomialDegreeGaps.threshold

#check PolynomialDegreeGaps.lift_estimate
#print axioms PolynomialDegreeGaps.lift_estimate
#print PolynomialDegreeGaps.lift_estimate

#check PolynomialDegreeGaps.Rows.top_zero
#print axioms PolynomialDegreeGaps.Rows.top_zero
#print PolynomialDegreeGaps.Rows.top_zero

#check PolynomialDegreeGaps.real_obstruction
#print axioms PolynomialDegreeGaps.real_obstruction
#print PolynomialDegreeGaps.real_obstruction

#check PolynomialDegreeGaps.compare_losses
#print axioms PolynomialDegreeGaps.compare_losses
#print PolynomialDegreeGaps.compare_losses

#check PolynomialDegreeGaps.affine_gap
#print axioms PolynomialDegreeGaps.affine_gap
#print PolynomialDegreeGaps.affine_gap

#check PolynomialDegreeGaps.shifted_newton
#print axioms PolynomialDegreeGaps.shifted_newton
#print PolynomialDegreeGaps.shifted_newton

#check PolynomialDegreeGaps.affine_on_slice
#print axioms PolynomialDegreeGaps.affine_on_slice
#print PolynomialDegreeGaps.affine_on_slice

#check PolynomialDegreeGaps.period_via_affine
#print axioms PolynomialDegreeGaps.period_via_affine
#print PolynomialDegreeGaps.period_via_affine

#check PolynomialDegreeGaps.degree_dichotomy_of_log
#print axioms PolynomialDegreeGaps.degree_dichotomy_of_log
#print PolynomialDegreeGaps.degree_dichotomy_of_log

#check PolynomialDegreeGaps.degree_dichotomy
#print axioms PolynomialDegreeGaps.degree_dichotomy
#print PolynomialDegreeGaps.degree_dichotomy

#check PolynomialDegreeGaps.Params.log_bounds
#print axioms PolynomialDegreeGaps.Params.log_bounds
#print PolynomialDegreeGaps.Params.log_bounds

#check PolynomialDegreeGaps.Params.log_scale
#print axioms PolynomialDegreeGaps.Params.log_scale
#print PolynomialDegreeGaps.Params.log_scale

#check PolynomialDegreeGaps.Params.threshold_lt
#print axioms PolynomialDegreeGaps.Params.threshold_lt
#print PolynomialDegreeGaps.Params.threshold_lt

#check PolynomialDegreeGaps.Params.small_degree
#print axioms PolynomialDegreeGaps.Params.small_degree
#print PolynomialDegreeGaps.Params.small_degree

#check PolynomialDegreeGaps.Params.theta_increment
#print axioms PolynomialDegreeGaps.Params.theta_increment
#print PolynomialDegreeGaps.Params.theta_increment

#check PolynomialDegreeGaps.Params.prime_window
#print axioms PolynomialDegreeGaps.Params.prime_window
#print PolynomialDegreeGaps.Params.prime_window

#check PolynomialDegreeGaps.Params.grid_bound
#print axioms PolynomialDegreeGaps.Params.grid_bound
#print PolynomialDegreeGaps.Params.grid_bound

#check PolynomialDegreeGaps.Params.delay_bound
#print axioms PolynomialDegreeGaps.Params.delay_bound
#print PolynomialDegreeGaps.Params.delay_bound

#check PolynomialDegreeGaps.Params.parameters
#print axioms PolynomialDegreeGaps.Params.parameters
#print PolynomialDegreeGaps.Params.parameters

#check PolynomialDegreeGaps.last_progression
#print axioms PolynomialDegreeGaps.last_progression
#print PolynomialDegreeGaps.last_progression

#check PolynomialDegreeGaps.period_obstruction
#print axioms PolynomialDegreeGaps.period_obstruction
#print PolynomialDegreeGaps.period_obstruction

#check PolynomialDegreeGaps.forced_period_iff
#print axioms PolynomialDegreeGaps.forced_period_iff
#print PolynomialDegreeGaps.forced_period_iff

#check PolynomialDegreeGaps.small_sample_failure
#print axioms PolynomialDegreeGaps.small_sample_failure
#print PolynomialDegreeGaps.small_sample_failure

#check PolynomialDegreeGaps.low_of_margin
#print axioms PolynomialDegreeGaps.low_of_margin
#print PolynomialDegreeGaps.low_of_margin

#check PolynomialDegreeGaps.slice
#print axioms PolynomialDegreeGaps.slice
#print PolynomialDegreeGaps.slice

#check PolynomialDegreeGaps.slice_diff
#print axioms PolynomialDegreeGaps.slice_diff
#print PolynomialDegreeGaps.slice_diff

#check PolynomialDegreeGaps.Vanishes.slice
#print axioms PolynomialDegreeGaps.Vanishes.slice
#print PolynomialDegreeGaps.Vanishes.slice

#check PolynomialDegreeGaps.Bounded.slice
#print axioms PolynomialDegreeGaps.Bounded.slice
#print PolynomialDegreeGaps.Bounded.slice

#check PolynomialDegreeGaps.residue_size
#print axioms PolynomialDegreeGaps.residue_size
#print PolynomialDegreeGaps.residue_size

#check PolynomialDegreeGaps.Vanishes.of_slices
#print axioms PolynomialDegreeGaps.Vanishes.of_slices
#print PolynomialDegreeGaps.Vanishes.of_slices

#check PolynomialDegreeGaps.stride_rigidity
#print axioms PolynomialDegreeGaps.stride_rigidity
#print PolynomialDegreeGaps.stride_rigidity

#check PolynomialDegreeGaps.period_of_count
#print axioms PolynomialDegreeGaps.period_of_count
#print PolynomialDegreeGaps.period_of_count

#check PolynomialDegreeGaps.small_period
#print axioms PolynomialDegreeGaps.small_period
#print PolynomialDegreeGaps.small_period

#check PolynomialDegreeGaps.linear_boundary
#print axioms PolynomialDegreeGaps.linear_boundary
#print PolynomialDegreeGaps.linear_boundary

#check PolynomialDegreeGaps.combine
#print axioms PolynomialDegreeGaps.combine
#print PolynomialDegreeGaps.combine

#check PolynomialDegreeGaps.pack
#print axioms PolynomialDegreeGaps.pack
#print PolynomialDegreeGaps.pack

#check PolynomialDegreeGaps.action_pack
#print axioms PolynomialDegreeGaps.action_pack
#print PolynomialDegreeGaps.action_pack

#check PolynomialDegreeGaps.rows_pack
#print axioms PolynomialDegreeGaps.rows_pack
#print PolynomialDegreeGaps.rows_pack

#check PolynomialDegreeGaps.cover
#print axioms PolynomialDegreeGaps.cover
#print PolynomialDegreeGaps.cover

#check PolynomialDegreeGaps.short_recurrence
#print axioms PolynomialDegreeGaps.short_recurrence
#print PolynomialDegreeGaps.short_recurrence

#check PolynomialDegreeGaps.offsets
#print axioms PolynomialDegreeGaps.offsets
#print PolynomialDegreeGaps.offsets

#check PolynomialDegreeGaps.act
#print axioms PolynomialDegreeGaps.act
#print PolynomialDegreeGaps.act

#check PolynomialDegreeGaps.act_zero
#print axioms PolynomialDegreeGaps.act_zero
#print PolynomialDegreeGaps.act_zero

#check PolynomialDegreeGaps.act_one
#print axioms PolynomialDegreeGaps.act_one
#print PolynomialDegreeGaps.act_one

#check PolynomialDegreeGaps.act_C
#print axioms PolynomialDegreeGaps.act_C
#print PolynomialDegreeGaps.act_C

#check PolynomialDegreeGaps.act_X_pow
#print axioms PolynomialDegreeGaps.act_X_pow
#print PolynomialDegreeGaps.act_X_pow

#check PolynomialDegreeGaps.act_mul
#print axioms PolynomialDegreeGaps.act_mul
#print PolynomialDegreeGaps.act_mul

#check PolynomialDegreeGaps.act_add
#print axioms PolynomialDegreeGaps.act_add
#print PolynomialDegreeGaps.act_add

#check PolynomialDegreeGaps.act_sum
#print axioms PolynomialDegreeGaps.act_sum
#print PolynomialDegreeGaps.act_sum

#check PolynomialDegreeGaps.act_expand
#print axioms PolynomialDegreeGaps.act_expand
#print PolynomialDegreeGaps.act_expand

#check PolynomialDegreeGaps.act_local
#print axioms PolynomialDegreeGaps.act_local
#print PolynomialDegreeGaps.act_local

#check PolynomialDegreeGaps.act_local_zero
#print axioms PolynomialDegreeGaps.act_local_zero
#print PolynomialDegreeGaps.act_local_zero

#check PolynomialDegreeGaps.act_diff
#print axioms PolynomialDegreeGaps.act_diff
#print PolynomialDegreeGaps.act_diff

#check PolynomialDegreeGaps.act_const
#print axioms PolynomialDegreeGaps.act_const
#print PolynomialDegreeGaps.act_const

#check PolynomialDegreeGaps.unit_root
#print axioms PolynomialDegreeGaps.unit_root
#print PolynomialDegreeGaps.unit_root

#check PolynomialDegreeGaps.recurrence_degree
#print axioms PolynomialDegreeGaps.recurrence_degree
#print PolynomialDegreeGaps.recurrence_degree

#check PolynomialDegreeGaps.transfer
#print axioms PolynomialDegreeGaps.transfer
#print PolynomialDegreeGaps.transfer

#check PolynomialDegreeGaps.locality
#print axioms PolynomialDegreeGaps.locality
#print PolynomialDegreeGaps.locality

#check PolynomialDegreeGaps.shift
#print axioms PolynomialDegreeGaps.shift
#print PolynomialDegreeGaps.shift

#check PolynomialDegreeGaps.shift_pow
#print axioms PolynomialDegreeGaps.shift_pow
#print PolynomialDegreeGaps.shift_pow

#check PolynomialDegreeGaps.eval_diff
#print axioms PolynomialDegreeGaps.eval_diff
#print PolynomialDegreeGaps.eval_diff

#check PolynomialDegreeGaps.cast_diff
#print axioms PolynomialDegreeGaps.cast_diff
#print PolynomialDegreeGaps.cast_diff

#check PolynomialDegreeGaps.frobenius_symbol
#print axioms PolynomialDegreeGaps.frobenius_symbol
#print PolynomialDegreeGaps.frobenius_symbol

#check PolynomialDegreeGaps.window_congruence
#print axioms PolynomialDegreeGaps.window_congruence
#print PolynomialDegreeGaps.window_congruence

#check PolynomialDegreeGaps.Samples
#print axioms PolynomialDegreeGaps.Samples
#print PolynomialDegreeGaps.Samples

#check PolynomialDegreeGaps.Samples.eval_step
#print axioms PolynomialDegreeGaps.Samples.eval_step
#print PolynomialDegreeGaps.Samples.eval_step

#check PolynomialDegreeGaps.Samples.stride_dvd
#print axioms PolynomialDegreeGaps.Samples.stride_dvd
#print PolynomialDegreeGaps.Samples.stride_dvd

#check PolynomialDegreeGaps.boundary
#print axioms PolynomialDegreeGaps.boundary
#print PolynomialDegreeGaps.boundary

#check PolynomialDegreeGaps.Bounded
#print axioms PolynomialDegreeGaps.Bounded
#print PolynomialDegreeGaps.Bounded

#check PolynomialDegreeGaps.Bounded.diff
#print axioms PolynomialDegreeGaps.Bounded.diff
#print PolynomialDegreeGaps.Bounded.diff

#check PolynomialDegreeGaps.Samples.dilate
#print axioms PolynomialDegreeGaps.Samples.dilate
#print PolynomialDegreeGaps.Samples.dilate

#check PolynomialDegreeGaps.diff_dilate
#print axioms PolynomialDegreeGaps.diff_dilate
#print PolynomialDegreeGaps.diff_dilate

#check PolynomialDegreeGaps.Samples.highest
#print axioms PolynomialDegreeGaps.Samples.highest
#print PolynomialDegreeGaps.Samples.highest

#check PolynomialDegreeGaps.Samples.highest_ne
#print axioms PolynomialDegreeGaps.Samples.highest_ne
#print PolynomialDegreeGaps.Samples.highest_ne

#check PolynomialDegreeGaps.Samples.height_bound
#print axioms PolynomialDegreeGaps.Samples.height_bound
#print PolynomialDegreeGaps.Samples.height_bound

#check PolynomialDegreeGaps.high_binomial
#print axioms PolynomialDegreeGaps.high_binomial
#print PolynomialDegreeGaps.high_binomial

#check PolynomialDegreeGaps.both_branches
#print axioms PolynomialDegreeGaps.both_branches
#print PolynomialDegreeGaps.both_branches

