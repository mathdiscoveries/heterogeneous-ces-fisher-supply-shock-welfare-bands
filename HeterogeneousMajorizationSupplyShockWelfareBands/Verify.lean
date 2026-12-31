/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import HeterogeneousMajorizationSupplyShockWelfareBands

/-! Print the axioms of each declaration explicitly listed below. -/

#print axioms CESFisher.Mixed.size
#print axioms CESFisher.countOn_erase
#print axioms CESFisher.Active.erase
#print axioms CESFisher.Active.pos
#print axioms CESFisher.Active.constant

#print axioms CESFisher.band_of_limits
#print axioms CESFisher.ratio_limit
#print axioms CESFisher.shock_band
#print axioms CESFisher.abs_desc
#print axioms CESFisher.row_norm_and_attainment

#print axioms CESFisher.Flow.balance
#print axioms CESFisher.spend_change
#print axioms CESFisher.finite_balance

#print axioms CESFisher.Gate.buyer
#print axioms CESFisher.Gate.restore
#print axioms CESFisher.Gate.correction
#print axioms CESFisher.Gate.good

#print axioms CESFisher.sum_desc
#print axioms CESFisher.own_independent
#print axioms CESFisher.cascade_diff
#print axioms CESFisher.cascade_unit

#print axioms CESFisher.depth_inj
#print axioms CESFisher.depth_order
#print axioms CESFisher.degree_row
#print axioms CESFisher.degree_col
#print axioms CESFisher.chain_pos
#print axioms CESFisher.dominant_power
#print axioms CESFisher.Limiting.chain_row
#print axioms CESFisher.Limiting.chain_col

#print axioms CESFisher.den_smooth
#print axioms CESFisher.dual_cont
#print axioms CESFisher.dual_deriv
#print axioms CESFisher.box_sign
#print axioms CESFisher.clears_exists

#print axioms CESFisher.residual_pos
#print axioms CESFisher.residual_neg
#print axioms CESFisher.residual_zero
#print axioms CESFisher.balance_bound
#print axioms CESFisher.Dominant.comp
#print axioms CESFisher.Dominant.limit
#print axioms CESFisher.balance_limit

#print axioms CESFisher.cross_sq
#print axioms CESFisher.masked_le
#print axioms CESFisher.act_cross
#print axioms CESFisher.Admissible.mask
#print axioms CESFisher.link_cross
#print axioms CESFisher.schur_scalar
#print axioms CESFisher.Admissible.schur

#print axioms CESFisher.cut_le
#print axioms CESFisher.cut_nonneg
#print axioms CESFisher.Admissible.cut
#print axioms CESFisher.Admissible.drop
#print axioms CESFisher.cut_bill
#print axioms CESFisher.bill_one
#print axioms CESFisher.bill_mul
#print axioms CESFisher.act_cut
#print axioms CESFisher.buyer_identity
#print axioms CESFisher.act_drop
#print axioms CESFisher.act_at
#print axioms CESFisher.good_identity

#print axioms CESFisher.den_pos
#print axioms CESFisher.demand_pos
#print axioms CESFisher.budget_eq
#print axioms CESFisher.rho_neg
#print axioms CESFisher.tangent
#print axioms CESFisher.demand_power
#print axioms CESFisher.demand_power_sum
#print axioms CESFisher.value_pos
#print axioms CESFisher.log_value
#print axioms CESFisher.demand_optimal

#print axioms CESFisher.bill_comm
#print axioms CESFisher.bill_add
#print axioms CESFisher.bill_sub
#print axioms CESFisher.bill_smul
#print axioms CESFisher.act_form
#print axioms CESFisher.act_symm
#print axioms CESFisher.energy_nonneg
#print axioms CESFisher.act_energy
#print axioms CESFisher.Admissible.pos
#print axioms CESFisher.Admissible.inj
#print axioms CESFisher.Admissible.solve
#print axioms CESFisher.bill_sq
#print axioms CESFisher.Admissible.control

#print axioms CESFisher.Cap.nonneg
#print axioms CESFisher.Cap.one
#print axioms CESFisher.Envelope.first
#print axioms CESFisher.Envelope.single
#print axioms CESFisher.Envelope.charge
#print axioms CESFisher.Cap.tail
#print axioms CESFisher.drop_mass
#print axioms CESFisher.Envelope.tail

#print axioms CESFisher.box_linear
#print axioms CESFisher.corner_band
#print axioms CESFisher.shock_family_bands

#print axioms CESFisher.spend_pos
#print axioms CESFisher.spend_mass
#print axioms CESFisher.market_flow

#print axioms CESFisher.welfare_pos
#print axioms CESFisher.log_welfare
#print axioms CESFisher.log_differentiable
#print axioms CESFisher.row_deriv
#print axioms CESFisher.market_foundations

#print axioms CESFisher.geometric_bound
#print axioms CESFisher.interval_valid
#print axioms CESFisher.interval_le
#print axioms CESFisher.constant_top
#print axioms CESFisher.interval_products
#print axioms CESFisher.interval_sums

#print axioms CESFisher.ces_fisher_heterogeneous_complementary_welfare_majorization_band_stability

#print axioms CESFisher.Flow.represent
#print axioms CESFisher.others_nonneg
#print axioms CESFisher.flow_subset
#print axioms CESFisher.row_unit
#print axioms CESFisher.bill_flag
#print axioms CESFisher.row_subset
#print axioms CESFisher.cascade_anti
#print axioms CESFisher.majorization

#print axioms CESFisher.first_succ
#print axioms CESFisher.first_self
#print axioms CESFisher.first_zero
#print axioms CESFisher.strict_weight
#print axioms CESFisher.perm_weight
#print axioms CESFisher.weighted_log
#print axioms CESFisher.strict_shock

#print axioms CESFisher.path_zero
#print axioms CESFisher.path_pos
#print axioms CESFisher.path_deriv
#print axioms CESFisher.path_initial
#print axioms CESFisher.row_linear
#print axioms CESFisher.log_path_deriv
#print axioms CESFisher.shock_pos
#print axioms CESFisher.intermediate

#print axioms CESFisher.price_clears
#print axioms CESFisher.price_unique
#print axioms CESFisher.eventually_pos
#print axioms CESFisher.price_smooth

#print axioms CESFisher.ratio_pos
#print axioms CESFisher.deleted_le
#print axioms CESFisher.last_buyer
#print axioms CESFisher.sum_dominates
#print axioms CESFisher.jump_upper
#print axioms CESFisher.isolate

#print axioms CESFisher.mem_first
#print axioms CESFisher.card_first
#print axioms CESFisher.desc_anti
#print axioms CESFisher.desc_eq
#print axioms CESFisher.card_leaders
#print axioms CESFisher.leader_sum
#print axioms CESFisher.leader_prod
#print axioms CESFisher.separation
#print axioms CESFisher.select_sum
#print axioms CESFisher.top_sum
#print axioms CESFisher.top_prod

#print axioms CESFisher.cap_of_selection
#print axioms CESFisher.top_nonneg
#print axioms CESFisher.level_abs
#print axioms CESFisher.make_envelope
#print axioms CESFisher.Envelope.neg
#print axioms CESFisher.flag_binary
#print axioms CESFisher.flag_count
#print axioms CESFisher.flag_mixed
#print axioms CESFisher.Responds.compl
#print axioms CESFisher.ranked_subset

#print axioms CESFisher.realize
#print axioms CESFisher.coordinate_bound
#print axioms CESFisher.ratio_bound

#print axioms CESFisher.den_deriv
#print axioms CESFisher.demand_deriv
#print axioms CESFisher.response_strict
#print axioms CESFisher.aggregate_deriv
#print axioms CESFisher.changeQty_strict
#print axioms CESFisher.aggregate_smooth
#print axioms CESFisher.line_deriv
#print axioms CESFisher.aggregate_injective
#print axioms CESFisher.derivative_injective

#print axioms CESFisher.Sanity.positive_market_yes
#print axioms CESFisher.Sanity.positive_market_no
#print axioms CESFisher.Sanity.nonuniform_yes
#print axioms CESFisher.Sanity.nonuniform_no
#print axioms CESFisher.Sanity.market_foundations_nonvacuous
#print axioms CESFisher.Sanity.ces_fisher_heterogeneous_complementary_welfare_majorization_band_stability_nonvacuous
#print axioms CESFisher.Sanity.row_norm_and_attainment_nonvacuous
#print axioms CESFisher.Sanity.uniform_scaling_nonvacuous
#print axioms CESFisher.Sanity.joint_sharpness_nonvacuous
#print axioms CESFisher.Sanity.shock_family_bands_nonvacuous
#print axioms CESFisher.Sanity.shock_parameters_nonvacuous
#print axioms CESFisher.Sanity.utility_yes
#print axioms CESFisher.Sanity.utility_no
#print axioms CESFisher.Sanity.demand_yes
#print axioms CESFisher.Sanity.demand_no
#print axioms CESFisher.Sanity.clears_yes
#print axioms CESFisher.Sanity.clears_no
#print axioms CESFisher.Sanity.price_yes
#print axioms CESFisher.Sanity.price_no
#print axioms CESFisher.Sanity.welfare_yes
#print axioms CESFisher.Sanity.welfare_no
#print axioms CESFisher.Sanity.elasticity_yes
#print axioms CESFisher.Sanity.elasticity_no
#print axioms CESFisher.Sanity.shock_ratio_yes
#print axioms CESFisher.Sanity.shock_ratio_no
#print axioms CESFisher.Sanity.descending_yes
#print axioms CESFisher.Sanity.descending_no
#print axioms CESFisher.Sanity.ratio_yes
#print axioms CESFisher.Sanity.ratio_no
#print axioms CESFisher.Sanity.other_ratios_yes
#print axioms CESFisher.Sanity.other_ratios_no
#print axioms CESFisher.Sanity.top_product_yes
#print axioms CESFisher.Sanity.top_product_no
#print axioms CESFisher.Sanity.cascade_sum_yes
#print axioms CESFisher.Sanity.cascade_sum_no
#print axioms CESFisher.Sanity.descending_first
#print axioms CESFisher.Sanity.cascade_yes
#print axioms CESFisher.Sanity.cascade_no
#print axioms CESFisher.Sanity.strict_hlp_yes
#print axioms CESFisher.Sanity.strict_hlp_no
#print axioms CESFisher.Sanity.prefix_product_yes
#print axioms CESFisher.Sanity.prefix_product_no
#print axioms CESFisher.Sanity.ratios_yes
#print axioms CESFisher.Sanity.ratios_no
#print axioms CESFisher.Sanity.band_yes
#print axioms CESFisher.Sanity.band_no
#print axioms CESFisher.Sanity.fixed_shock_yes
#print axioms CESFisher.Sanity.fixed_shock_no
#print axioms CESFisher.Sanity.subset_shock_yes
#print axioms CESFisher.Sanity.subset_shock_no
#print axioms CESFisher.Sanity.box_shock_yes
#print axioms CESFisher.Sanity.box_shock_no
#print axioms CESFisher.Sanity.outcomes_yes
#print axioms CESFisher.Sanity.outcomes_no
#print axioms CESFisher.Sanity.stable_yes
#print axioms CESFisher.Sanity.stable_no

#print axioms CESFisher.den_scale
#print axioms CESFisher.demand_scale
#print axioms CESFisher.price_scale
#print axioms CESFisher.shock_scale
#print axioms CESFisher.uniform_scaling

#print axioms CESFisher.prefix_valid
#print axioms CESFisher.prefix_products
#print axioms CESFisher.prefix_sums
#print axioms CESFisher.finite_products
#print axioms CESFisher.finite_criterion
#print axioms CESFisher.tail_sums

#print axioms CESFisher.chain_derivative
#print axioms CESFisher.chain_shock
#print axioms CESFisher.realize_order
#print axioms CESFisher.joint_sharpness

#print axioms CESFisher.desc_perm
#print axioms CESFisher.tendsto_desc

#print axioms CESFisher.Active.average
#print axioms CESFisher.constant_cap
#print axioms CESFisher.strict_subset

#print axioms CESFisher.product_step
#print axioms CESFisher.product_zero
#print axioms CESFisher.raw_sorted
#print axioms CESFisher.depth_exists
#print axioms CESFisher.Limiting.evaluate

#print axioms CESFisher.two_pos
#print axioms CESFisher.two_bill
#print axioms CESFisher.tail_sum
#print axioms CESFisher.positive_card
#print axioms CESFisher.two_limit
#print axioms CESFisher.subset_value
#print axioms CESFisher.fixed_band

#print axioms CESFisher.endpoint_bounds
#print axioms CESFisher.fixed_necessary
#print axioms CESFisher.fixed_stable
#print axioms CESFisher.sum_stable
#print axioms CESFisher.subset_stable
#print axioms CESFisher.box_stable

#print axioms CESFisher.abs_jump
#print axioms CESFisher.shifted_abs
#print axioms CESFisher.cascade_variation
#print axioms CESFisher.positive_sum
#print axioms CESFisher.positive_max
#print axioms CESFisher.cascade_pos_mass
#print axioms CESFisher.sum_cascade_pos
#print axioms CESFisher.strict_total
#print axioms CESFisher.row_variation
