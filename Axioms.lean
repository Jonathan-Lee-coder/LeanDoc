import DLMST

/-- Audit: every machine-checked paper claim must depend only on the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`. -/
theorem audit : True := trivial

#print axioms DLMST.kruskal_exists
#print axioms DLMST.boruvka_round
#print axioms DLMST.IsForest.trail_eq
#print axioms DLMST.maxima_vectors_card
#print axioms DLMST.filter_preserves_msf
#print axioms DLMST.IsMSFOf.below_span
#print axioms DLMST.IsMSFOf.supported_of
#print axioms DLMST.portal_bound
#print axioms DLMST.declared_card
#print axioms DLMST.incidence
#print axioms DLMST.bad_card_le
#print axioms DLMST.badProject_card_le_one
#print axioms DLMST.Greedy.card_le
#print axioms DLMST.exists_greedy_maximal
#print axioms DLMST.reps_below_of_not_lower
#print axioms DLMST.IsRep.of_lower
#print axioms DLMST.log_one_add_le_two_sqrt
#print axioms DLMST.test_budget
#print axioms DLMST.tests_le_sqrt
#print axioms DLMST.sum_fiber_card
#print axioms DLMST.sum_degree
#print axioms DLMST.batch_supported_or_project
#print axioms DLMST.batch_at_vertex
#print axioms DLMST.supported_of_declared
#print axioms DLMST.exists_rep
#print axioms DLMST.card_Sv
#print axioms DLMST.exists_cnd
#print axioms DLMST.card_Dcl_le
#print axioms DLMST.wOrd_weight
#print axioms DLMST.lemma33_comparisons
#print axioms DLMST.comparisons_main
#print axioms DLMST.halving_sum_le
#print axioms DLMST.halving_zero
#print axioms DLMST.halving_le_div_pow
#print axioms DLMST.sum_card_disjoint_le
#print axioms DLMST.tests_main
#print axioms DLMST.tests_quota1
#print axioms DLMST.tests_total
#print axioms DLMST.natLog_le_realLog
#print axioms DLMST.tests_budget_real
#print axioms DLMST.monoRow_of_connImproves
#print axioms DLMST.connImproves_of_grow
#print axioms DLMST.good_project_succ
#print axioms DLMST.admOut_admissible
#print axioms DLMST.admOut_spokes
#print axioms DLMST.LiftsLe.walk
#print axioms DLMST.conn_portal_eq
#print axioms DLMST.claim_3_6
#print axioms DLMST.claim_3_6_supported
#print axioms DLMST.lemma37_last
#print axioms DLMST.lemma37_project_step
#print axioms DLMST.lemma37_rejected_error
#print axioms DLMST.lemma37
#print axioms DLMST.History.badFor_card_le
#print axioms DLMST.History.monoRow_of_grow
#print axioms DLMST.History.genEdge_le
#print axioms DLMST.History.weighted_sum_le
#print axioms DLMST.exists_le_average
#print axioms DLMST.lemma311
#print axioms DLMST.card_agreeTuples
#print axioms DLMST.card_bad_le
#print axioms DLMST.sample_budget
#print axioms DLMST.claim312
#print axioms DLMST.log_one_add_le_two_sqrt
#print axioms DLMST.one_div_sqrt_le_two_mul_sub
#print axioms DLMST.sum_range_one_div_sqrt_succ_le
#print axioms DLMST.choose_eq_prod_range
#print axioms DLMST.log_choose_le
#print axioms DLMST.sum_degV_le_two_mul
#print axioms DLMST.sum_log_degV_le
#print axioms DLMST.card_spokeOK_le
#print axioms DLMST.card_filter_forall
#print axioms DLMST.card_spokeSeqs_le
#print axioms DLMST.sum_range_choose_le
#print axioms DLMST.card_finsets_le_choose
#print axioms DLMST.card_forestSeqs_le
#print axioms DLMST.pref_vectors_le
#print axioms DLMST.card_histories_le
#print axioms DLMST.log_card_histories_le
#print axioms DLMST.children_vertices_le
#print axioms DLMST.level_edges_le
#print axioms DLMST.sum_inv_cube_le_two
#print axioms DLMST.pow6_ratio
#print axioms DLMST.geom_sum_le
#print axioms DLMST.sum_pow6_div_two_pow_le
#print axioms DLMST.sqrt_four_pow
#print axioms DLMST.claim_3_13
#print axioms DLMST.errors_levels
#print axioms DLMST.lemma12_bound
#print axioms DLMST.unsupp_msf_eq_empty
#print axioms DLMST.card_le_two_mul_of_no_isolated
#print axioms DLMST.lemma12_bound_card
#print axioms DLMST.compCount_insert
#print axioms DLMST.card_add_compCount
#print axioms DLMST.card_le_card_of_isForest
#print axioms DLMST.card_le_card_sub_one_of_isForest
#print axioms DLMST.lemma12_bound_of_forest
#print axioms DLMST.card_partition_eq
#print axioms DLMST.card_partition_le
#print axioms DLMST.certificate_partition_le
#print axioms DLMST.round_budget_sum
#print axioms DLMST.round_budget_sum_paper
#print axioms DLMST.sum_rEdges_card
#print axioms DLMST.disjoint_of_rEdges_subset
#print axioms DLMST.driver_partition
#print axioms DLMST.driver_comparisons
#print axioms DLMST.exists_batchSpec
#print axioms DLMST.exists_spokeSpec
#print axioms DLMST.nonempty_edge_of_no_isolated
#print axioms DLMST.exists_incident_map
#print axioms DLMST.prefFind_iff_trail_weight
#print axioms DLMST.projGraph
#print axioms DLMST.belowLe_projGraph
#print axioms DLMST.conn_projEdge
#print axioms DLMST.conn_of_projGraph
#print axioms DLMST.conn_lift
#print axioms DLMST.certificate_of_display
#print axioms DLMST.linear_of_display
#print axioms DLMST.exists_schedule_lost_le
#print axioms DLMST.exists_schedule_lost_paper
#print axioms DLMST.misestimate_total_le
#print axioms DLMST.compCount_halves
#print axioms DLMST.pow_two_mul_le_of_le
#print axioms DLMST.compCount_pow_halves
#print axioms DLMST.compCount_le_div_pow
#print axioms DLMST.compCount_le_real
#print axioms DLMST.compCount_le_real_of_empty
#print axioms DLMST.log_one_add_le_sqrt
#print axioms DLMST.log_choose_le_two
#print axioms DLMST.exists_wOrd_min
#print axioms DLMST.exists_min_leaving
#print axioms DLMST.leaveSet_congr
#print axioms DLMST.BorPhase.toAt
#print axioms DLMST.BorPhaseAt.not_mem
#print axioms DLMST.mem_boruvkaPhase
#print axioms DLMST.boruvkaPhase_borPhaseAt
#print axioms DLMST.boruvkaPhase_cover
#print axioms DLMST.crossing_phase_edge
#print axioms DLMST.boruvka_forest_at
#print axioms DLMST.compCount_halves_of_forest
#print axioms DLMST.boruvkaPhase_halves
#print axioms DLMST.boruvkaRun_forest
#print axioms DLMST.boruvkaRun_pow_halves
#print axioms DLMST.boruvkaRun_le_real
#print axioms DLMST.exists_trail_crossing
#print axioms DLMST.boruvka_round_at
#print axioms DLMST.boruvkaPhase_round
#print axioms DLMST.boruvkaRun_extendable
#print axioms DLMST.CallOut.U
#print axioms DLMST.CallOut.FU_disjoint
#print axioms DLMST.CallOut.partition_eq
#print axioms DLMST.CallOut.sum_kidE_le
#print axioms DLMST.CallOut.kidV_card
#print axioms DLMST.Level.verts
#print axioms DLMST.Level.edges
#print axioms DLMST.Step.edges_le
#print axioms DLMST.LevelChain.verts
#print axioms DLMST.LevelChain.edges
#print axioms DLMST.errors_gather
#print axioms DLMST.inputs_gather
#print axioms DLMST.hrest_of_levels
#print axioms DLMST.display_of_callout
#print axioms DLMST.display_of_callout_full
#print axioms DLMST.comparisons_of_levels
#print axioms DLMST.comp_ne_univ_of_two_le
#print axioms DLMST.leaveSet_nonempty_of_conn
#print axioms DLMST.hact_of_conn
#print axioms DLMST.boruvkaPhase_halves_of_conn
#print axioms DLMST.boruvkaRun_step
#print axioms DLMST.boruvkaRun_halves_of_conn
#print axioms DLMST.boruvkaRun_le_one_add
#print axioms DLMST.sum_image_le_sum
#print axioms DLMST.Level.root
#print axioms DLMST.Level.ofCallOut
#print axioms DLMST.Step.ofCallOut
#print axioms DLMST.CallOut.ofClass
#print axioms DLMST.CallOut.ofForest
#print axioms DLMST.CallOut.nonempty_of_isForest
#print axioms DLMST.portals_shrink
#print axioms DLMST.sum_union_le
#print axioms DLMST.sum_biUnion_le
#print axioms DLMST.Level.allChildren
#print axioms DLMST.Step.ofCalls
#print axioms DLMST.Strategy.Wf
#print axioms DLMST.Level.next
#print axioms DLMST.Level.chain
#print axioms DLMST.Step.next
#print axioms DLMST.LevelChain.chain_step
#print axioms DLMST.LevelChain.chain_verts
#print axioms DLMST.LevelChain.chain_edges
#print axioms DLMST.display_of_strategy
#print axioms DLMST.Strategy.Strict
#print axioms DLMST.Strategy.Leaf
#print axioms DLMST.LevelChain.chain_edges_le_card
#print axioms DLMST.LevelChain.chain_edges_empty
#print axioms DLMST.LevelChain.chain_insts_succ_empty
#print axioms DLMST.LevelChain.chain_insts_empty_at
#print axioms DLMST.LevelChain.chain_insts_empty_of_le
#print axioms DLMST.CallOut.nonempty_of_subforest
#print axioms DLMST.CallOut.kidE_card_lt
#print axioms DLMST.CallOut.ofClass_kidE_not_mem
#print axioms DLMST.Strategy.Drops
#print axioms DLMST.Strategy.strict_of_drops
#print axioms DLMST.Strategy.leafOut
#print axioms DLMST.Strategy.wf_strict_leaf
#print axioms DLMST.Strategy.ofInterior
#print axioms DLMST.Strategy.ofInterior_wf
#print axioms DLMST.Strategy.ofInterior_leaf
#print axioms DLMST.Strategy.ofInterior_strict
#print axioms DLMST.Strategy.exists_strategy_of_interior
#print axioms DLMST.supported_of_loop
#print axioms DLMST.IsForest.src_ne_dst
#print axioms DLMST.unsupp_empty_of_loopfree
#print axioms DLMST.Strategy.not_strict_of_loop
#print axioms DLMST.Strategy.emptyClassCall
#print axioms DLMST.Strategy.exists_strict_of_loopfree
#print axioms DLMST.Level.errors_le
#print axioms DLMST.Level.inputs_le
#print axioms DLMST.display_of_strategy_of_uniform
#print axioms DLMST.display_of_strategy_of_calls
#print axioms DLMST.LevelChain.chain_edges_succ
#print axioms DLMST.LevelChain.kept_telescope
#print axioms DLMST.LevelChain.kept_telescope_full
#print axioms DLMST.LevelChain.kept_le
#print axioms DLMST.card_partition_eq_of_subset
#print axioms DLMST.isForest_of_forall_not_conn_below
#print axioms DLMST.sum_rEdgesIn_card
#print axioms DLMST.driver_partition_in
#print axioms DLMST.driver_comparisons_in
#print axioms DLMST.CallOut.RoundData.kidE_subset_input
#print axioms DLMST.CallOut.RoundData.sum_kidE_le_sum_input
#print axioms DLMST.CallOut.RoundData.partition
#print axioms DLMST.CallOut.RoundData.U_add_kids
#print axioms DLMST.CallOut.RoundData.isForest_F
#print axioms DLMST.CallOut.reindex
#print axioms DLMST.Strategy.ofRoundData
#print axioms DLMST.Strategy.ofRoundData_wf
#print axioms DLMST.isForest_K
#print axioms DLMST.mem_K_or
#print axioms DLMST.preF_mono
#print axioms DLMST.isForest_preF
#print axioms DLMST.preF_subset_of_scan
#print axioms DLMST.biUnion_preF
#print axioms DLMST.CallOut.RoundData.ofScan
#print axioms DLMST.sum_pow6_div_four_pow_le
#print axioms DLMST.sum_cubic_le
#print axioms DLMST.errors_levels_rest
#print axioms DLMST.lemma12_bound_gen
#print axioms DLMST.Level.inputs_le_err
#print axioms DLMST.hrest_of_levels_rest
#print axioms DLMST.hrest_of_instances_rest
#print axioms DLMST.display_of_callout_rest
#print axioms DLMST.display_of_strategy_of_calls_rest
#print axioms DLMST.pow21_le_two_pow
#print axioms DLMST.sum_pow21_div_four_pow_le
#print axioms DLMST.sum_pow21_mul_le
#print axioms DLMST.errors_levels_poly
#print axioms DLMST.lemma12_bound_extra
#print axioms DLMST.Level.inputs_le_coef
#print axioms DLMST.hrest_of_levels_poly
#print axioms DLMST.hrest_of_instances_poly
#print axioms DLMST.display_of_callout_poly
#print axioms DLMST.display_of_strategy_of_calls_poly
#print axioms DLMST.msf_input_count
#print axioms DLMST.msf_input_le_poly
#print axioms DLMST.hinF_of_rounds
#print axioms DLMST.display_of_strategy_of_calls_paper
#print axioms DLMST.error_count_le
#print axioms DLMST.claim_3_13_coef
#print axioms DLMST.errors_levels_poly_coef
#print axioms DLMST.errors_gather_coef
#print axioms DLMST.Level.errors_le_coef
#print axioms DLMST.hrest_of_levels_poly_coef
#print axioms DLMST.hrest_of_instances_poly_coef
#print axioms DLMST.display_of_callout_poly_coef
#print axioms DLMST.display_of_strategy_of_calls_poly_coef
#print axioms DLMST.display_of_strategy_of_calls_count

#print axioms DLMST.card_le_card_of_isForest_of_ends
#print axioms DLMST.conn_nonempty
#print axioms DLMST.preF_nonempty_of_mem
#print axioms DLMST.CallOut.RoundData.toCall_kidE_card_lt
#print axioms DLMST.Strategy.roundData
#print axioms DLMST.Strategy.roundData_F
#print axioms DLMST.Strategy.ofScan
#print axioms DLMST.Strategy.ofScan_wf
#print axioms DLMST.Strategy.ofScan_strict
#print axioms DLMST.display_of_strategy_of_counts
#print axioms DLMST.card_le_two_mul_card_of_subset_ends
#print axioms DLMST.Strategy.ofScan_hnm
#print axioms DLMST.Strategy.clsOf
#print axioms DLMST.Strategy.ofBatches
#print axioms DLMST.Strategy.ofBatches_wf
#print axioms DLMST.Strategy.ofBatches_strict
#print axioms DLMST.Strategy.ofBatches_hnm
#print axioms DLMST.lemma37_project_error
#print axioms DLMST.CallOut.RoundData.card_U_le_error_slot
#print axioms DLMST.CallOut.RoundData.card_U_le_sum_slot
#print axioms DLMST.History.card_unsupp_le_lost
#print axioms DLMST.CallOut.RoundData.card_U_le_lost
#print axioms DLMST.error_count_le_of_U
#print axioms DLMST.lemma37_error
#print axioms DLMST.CallOut.RoundData.sum_kidE
#print axioms DLMST.CallPart.cover_eq
#print axioms DLMST.CallPart.partition
#print axioms DLMST.CallPart.lhs_le
#print axioms DLMST.CallPart.lhs_eq_of_no_drop
#print axioms DLMST.card_filter_or_le
#print axioms DLMST.CallOut.RoundData.card_U_le_pred
#print axioms DLMST.CallOut.RoundData.card_U_le_errOf
#print axioms DLMST.CallOut.RoundData.card_U_le_bad_add_mis
#print axioms DLMST.CallOut.RoundData.card_filter_bad_le_lost
#print axioms DLMST.CallOut.RoundData.card_U_le_lost_add_mis
#print axioms DLMST.error_count_le_of_U_add
#print axioms DLMST.sum_card_kid_le_inputs
#print axioms DLMST.card_mis_le
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound
#print axioms DLMST.CallOut.RoundData.sum_kidE_le_inputs
#print axioms DLMST.ProcChain.hpref
#print axioms DLMST.ProcChain.haction
#print axioms DLMST.ProcChain.level_error
#print axioms DLMST.ProcChain.errorOr_unsupp
#print axioms DLMST.ProcChain.supp_or_error
#print axioms DLMST.ProcChain.rejected_error
#print axioms DLMST.ProcChain.errOf_of_rejected_root
#print axioms DLMST.ProcChain.lemma37_error_proc
#print axioms DLMST.ProcChain.errOf_or_unsupp_child
#print axioms DLMST.ProcChain.errOf_of_supp_child
#print axioms DLMST.ProcChain.unSupp_errOf
#print axioms DLMST.ProcChain.card_U_le_number_bound_of_chains
#print axioms DLMST.ProcChain.card_U_le_lost_add_mis_add_child_fail
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound_of_all_mis
#print axioms DLMST.claim312_mis
#print axioms DLMST.mis_fiber_hper
#print axioms DLMST.card_mis_le_of_claim312
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound_of_sampling
#print axioms DLMST.ProcChain.card_U_le_number_bound_of_sampling_chains
#print axioms DLMST.ProcChain.conn
#print axioms DLMST.Strategy.clsOf_eq_some
#print axioms DLMST.Strategy.roundData_inp_subset
#print axioms DLMST.Strategy.sum_kidE_le_batches
#print axioms DLMST.CallOut.RoundData.card_filter_errOf_le
#print axioms DLMST.CallOut.RoundData.card_U_le_sum_levels
#print axioms DLMST.CallOut.RoundData.card_U_le_mul_of_sum_levels
#print axioms DLMST.ProcChain.exists_level_error
#print axioms DLMST.Witness.not_prefFind
#print axioms DLMST.Witness.msf
#print axioms DLMST.Witness.nonempty
#print axioms DLMST.CallOut.reindex_F
#print axioms DLMST.CallOut.sum_kidE_reindex
#print axioms DLMST.Strategy.display_of_counts
#print axioms DLMST.Strategy.ofRoundDataT
#print axioms DLMST.Strategy.ofRoundDataT_wf
#print axioms DLMST.Strategy.counts_of_roundDataT
#print axioms DLMST.CallOut.RoundData.card_U_le_display_form
#print axioms DLMST.CallOut.RoundData.sum_kidE_le_display_form
#print axioms DLMST.Strategy.display_of_roundData_sampling
#print axioms DLMST.Strategy.sum_kidE_le_paper_bound
#print axioms DLMST.Strategy.children_shrink
#print axioms DLMST.Strategy.cost_linear
#print axioms DLMST.Strategy.cost_linear_of_display
#print axioms DLMST.LevelChain.edges_halve
#print axioms DLMST.LevelChain.edges_pow_two_le
#print axioms DLMST.LevelChain.instance_card_mul_pow_le
#print axioms DLMST.LevelChain.pow_two_le_of_mem
#print axioms DLMST.LevelChain.level_lt_card
#print axioms DLMST.LevelChain.level_le_log2
#print axioms DLMST.LevelChain.t_level_le
#print axioms DLMST.Strategy.Cpaper
#print axioms DLMST.Strategy.Cpaper_nonneg
#print axioms DLMST.Strategy.display_of_roundData_nodes
#print axioms DLMST.Strategy.cost_linear_of_nodes
#print axioms DLMST.Strategy.cost_linear_of_nodes_exists
#print axioms DLMST.Strategy.htd_all_roots_impossible
#print axioms DLMST.LevelChain.card_le_two_mul_div_pow
#print axioms DLMST.Strategy.hnm_at
#print axioms DLMST.sampleSets_card
#print axioms DLMST.sampleSets_sep
#print axioms DLMST.per_round_mis
#print axioms DLMST.mis_count_of_sample
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound_of_queries
#print axioms DLMST.CallOut.RoundData.card_U_le_display_form_of_queries
#print axioms DLMST.card_le_card_sub_one_of_isForest_of_ends
#print axioms DLMST.card_roundIn_le
#print axioms DLMST.card_blkIn_le
#print axioms DLMST.CallOut.RoundData.sum_kidE_le_display_form_of_forests
#print axioms DLMST.schedToSlot
#print axioms DLMST.scanOfSlot_slot
#print axioms DLMST.scanOfSlot_cover
#print axioms DLMST.Strategy.ofSlot_wf
#print axioms DLMST.Strategy.ofSlot_strict
#print axioms DLMST.Strategy.ofSlot_hnm
#print axioms DLMST.Strategy.ofSlotLeaf_wf
#print axioms DLMST.Strategy.ofSlotLeaf_strict
#print axioms DLMST.Strategy.ofSlotLeaf_leaf
#print axioms DLMST.Strategy.ofSlotLeaf_hnm
#print axioms DLMST.Strategy.exists_ofSlot
#print axioms DLMST.Strategy.exists_ofSlot_noPortal
#print axioms DLMST.Strategy.exists_schedule_strategy
#print axioms DLMST.portalsOf_sub
#print axioms DLMST.portalsOf_budget
#print axioms DLMST.Strategy.exists_ofSlot_ofPortals
#print axioms DLMST.spokeOf
#print axioms DLMST.spokeOf_mem
#print axioms DLMST.spokeOf_incident
#print axioms DLMST.spokeOf_weight_le
#print axioms DLMST.selAt_nonempty
#print axioms DLMST.selAt_nonempty_of_adm
#print axioms DLMST.spokeSpec_selAt
#print axioms DLMST.spokeTable
#print axioms DLMST.spokeTable_mem
#print axioms DLMST.spokeTable_incident
#print axioms DLMST.spokeSpec_table
#print axioms DLMST.batchSpec_selAt
#print axioms DLMST.exists_batchSpec
#print axioms DLMST.keyOf
#print axioms DLMST.keyOf_injective
#print axioms DLMST.maxima_vector_determined_nat
#print axioms DLMST.argmaxFamily
#print axioms DLMST.toSymMap
#print axioms DLMST.argmaxFamily_card_le
#print axioms DLMST.candFamily
#print axioms DLMST.candFamily_card_le
#print axioms DLMST.log_candFamily_le
#print axioms DLMST.rOf
#print axioms DLMST.exists_key_dominator_iff
#print axioms DLMST.mem_candFamily_of_trail_form
#print axioms DLMST.spokePair
#print axioms DLMST.pathSet
#print axioms DLMST.mem_pathSet_of_trail
#print axioms DLMST.geoPref
#print axioms DLMST.prefFind_iff_conn_of_bothSpokes
#print axioms DLMST.actOf_eq_geoPref
#print axioms DLMST.actOf_eq_geoPref_keyOf
#print axioms DLMST.groundSet
#print axioms DLMST.groundSet_card_le
#print axioms DLMST.roundS
#print axioms DLMST.mem_roundS
#print axioms DLMST.roundCand
#print axioms DLMST.truth_mem_roundCand
#print axioms DLMST.roundCand_card_le
#print axioms DLMST.log_roundCand_le
#print axioms DLMST.geomFamily
#print axioms DLMST.truth_of_history
#print axioms DLMST.geomFamily_nonempty
#print axioms DLMST.est_of_choice
#print axioms DLMST.geomFamily_card_le
#print axioms DLMST.log_geomFamily_le
#print axioms DLMST.truth_of_history_slot
#print axioms DLMST.card_U_le_display_form_of_geometry
#print axioms DLMST.IsForest.subset
#print axioms DLMST.roundIdx
#print axioms DLMST.roundIdx_le_of_le
#print axioms DLMST.History.ofData
#print axioms DLMST.History.ofData_consistent
#print axioms DLMST.forestUpTo
#print axioms DLMST.forestUpTo_sub
#print axioms DLMST.isForest_forestUpTo
#print axioms DLMST.forestUpTo_grow
#print axioms DLMST.historyOfRoundData
#print axioms DLMST.historyOfRoundData_consistent
#print axioms DLMST.isForest_historyOfRoundData
#print axioms DLMST.monoRow_historyOfRoundData
#print axioms DLMST.historyOfTable
#print axioms DLMST.historyOfTable_spoke_incident
#print axioms DLMST.prefAct
#print axioms DLMST.badOf
#print axioms DLMST.lostOf
#print axioms DLMST.historyOfRoundData_lost
#print axioms DLMST.historyOfRoundData_errOf
#print axioms DLMST.card_U_le_display_form_of_roundData
#print axioms DLMST.card_U_le_display_form_of_roundData_actOf
#print axioms DLMST.geomFamily_log_ceil_le
#print axioms DLMST.sum_sqrt_card_fibre_le
#print axioms DLMST.sampleSets_geomFamily_card_le
#print axioms DLMST.sampleSets_geomFamily_sum_le
#print axioms DLMST.sampleSets_geomFamily_sum_le_sqrt
#print axioms DLMST.selAt_adm
#print axioms DLMST.selAt_notMem
#print axioms DLMST.spokeTable_notMem
#print axioms DLMST.historyOfTable_spoke
#print axioms DLMST.historyOfTable_forest
#print axioms DLMST.historyOfTable_pref
#print axioms DLMST.hFsp_of_spokes_notMem
#print axioms DLMST.hFsp_historyOfTable
#print axioms DLMST.card_U_le_display_form_of_table
#print axioms DLMST.card_U_le_number_bound_of_table
#print axioms DLMST.DriverCall.sc
#print axioms DLMST.DriverCall.sc_sub
#print axioms DLMST.DriverCall.sc_cover
#print axioms DLMST.DriverCall.cls
#print axioms DLMST.DriverCall.cls_total
#print axioms DLMST.DriverCall.roundData
#print axioms DLMST.DriverCall.roundData_F
#print axioms DLMST.DriverCall.roundData_F_sub
#print axioms DLMST.DriverCall.roundData_U_sub
#print axioms DLMST.DriverCall.sched
#print axioms DLMST.DriverCall.sched_slot
#print axioms DLMST.DriverCall.history
#print axioms DLMST.DriverCall.history_consistent
#print axioms DLMST.DriverCall.history_isForest
#print axioms DLMST.DriverCall.history_hFsp
#print axioms DLMST.DriverCall.eN
#print axioms DLMST.DriverCall.Evidence.card_U_le_number_bound
#print axioms DLMST.DriverCall.Evidence.card_U_le_root
#print axioms DLMST.DriverCall.driverRoundData
#print axioms DLMST.DriverCall.driverHistory
#print axioms DLMST.DriverCall.driverStrategy
#print axioms DLMST.DriverCall.driverStrategy_wf
#print axioms DLMST.DriverCall.driverStrategy_call
#print axioms DLMST.DriverCall.driverStrategy_F
#print axioms DLMST.DriverCall.driverStrategy_U
#print axioms DLMST.DriverCall.driverScheme_herrU
#print axioms DLMST.DriverCall.driverScheme_herrU_root
#print axioms DLMST.DriverCall.driverScheme_counts
#print axioms DLMST.DriverCall.display_of_driver
#print axioms DLMST.DriverCall.F_nonempty
#print axioms DLMST.DriverCall.kidE_card_lt
#print axioms DLMST.DriverCall.kidE_card_lt_of_nonempty
#print axioms DLMST.DriverCall.slotFirst
#print axioms DLMST.DriverCall.ofSlot
#print axioms DLMST.DriverCall.ofSlot_noPortal
#print axioms DLMST.DriverCall.ofSlot_portals
#print axioms DLMST.DriverCall.firstCall
#print axioms DLMST.DriverCall.driverCallFirst
#print axioms DLMST.DriverCall.driverStrategy_strict
#print axioms DLMST.DriverCall.driverStrategyLeaf
#print axioms DLMST.DriverCall.driverStrategyLeaf_wf
#print axioms DLMST.DriverCall.driverStrategyLeaf_strict
#print axioms DLMST.DriverCall.driverStrategyLeaf_leaf
#print axioms DLMST.DriverCall.driverStrategyLeaf_eq
#print axioms DLMST.DriverCall.driverScheme_terminates
#print axioms DLMST.DriverCall.driverScheme_chain_empty
#print axioms DLMST.DriverCall.ofSchedule
#print axioms DLMST.DriverCall.sched_ofSchedule
#print axioms DLMST.History.lostOn
#print axioms DLMST.History.lostOn_le_lost
#print axioms DLMST.History.weighted_sum_le_on
#print axioms DLMST.History.lemma311_on
#print axioms DLMST.card_mis_leOn
#print axioms DLMST.sampleSetsOn
#print axioms DLMST.sampleSetsOn_card
#print axioms DLMST.sampleSetsOn_sep
#print axioms DLMST.per_round_misOn
#print axioms DLMST.mis_count_of_sampleOn
#print axioms DLMST.estOfOn
#print axioms DLMST.estOfOn_of_mem
#print axioms DLMST.geomFamilyOn
#print axioms DLMST.truth_of_historyOn
#print axioms DLMST.est_of_choiceOn
#print axioms DLMST.truth_of_history_slotOn
#print axioms DLMST.CallOut.RoundData.card_U_le_lost_add_misOn
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound_of_all_misOn
#print axioms DLMST.CallOut.RoundData.card_U_le_number_bound_of_queriesOn
#print axioms DLMST.card_U_le_number_bound_of_tableOn
#print axioms DLMST.DriverCall.EvidenceOn
#print axioms DLMST.DriverCall.EvidenceOn.card_U_le_number_bound
#print axioms DLMST.DriverCall.driverScheme_herrU_on

#print axioms DLMST.Strategy.hn_root_of_phases
#print axioms DLMST.Strategy.hn_root_of_phases_le
#print axioms DLMST.Strategy.cost_linear_of_contraction
#print axioms DLMST.Strategy.cost_linear_of_contraction_exists

#print axioms DLMST.compOn
#print axioms DLMST.mem_compOn
#print axioms DLMST.compOn_subset
#print axioms DLMST.compCountOn
#print axioms DLMST.mem_conn_iff
#print axioms DLMST.eq_of_conn_of_notMem
#print axioms DLMST.compOn_eq_comp
#print axioms DLMST.comp_eq_singleton_of_notMem
#print axioms DLMST.compCount_eq_sdiff_add_compCountOn
#print axioms DLMST.card_add_compCountOn
#print axioms DLMST.compCountOn_insert
#print axioms DLMST.compOn_empty_eq
#print axioms DLMST.compOn_empty_of_notMem
#print axioms DLMST.compCountOn_empty
#print axioms DLMST.compCountOn_halves
#print axioms DLMST.compCountOn_pow_halves
#print axioms DLMST.compCountOn_le_div_pow
#print axioms DLMST.compCountOn_le_real
#print axioms DLMST.compCountOn_le_real_of_card_le
#print axioms DLMST.four_le_pow_two_two_mul
#print axioms DLMST.four_mul_compCountOn_le
#print axioms DLMST.card_le_compCountOn_of_pairwise_not_conn
#print axioms DLMST.four_mul_card_le_of_phases
#print axioms DLMST.hcontract_of_phases
#print axioms DLMST.cover_on_of_cover
#print axioms DLMST.compCountOn_halves_of_cover
#print axioms DLMST.BorPhaseIn
#print axioms DLMST.BorPhase.toIn
#print axioms DLMST.BorPhaseIn.erase
#print axioms DLMST.BorPhaseIn.not_mem
#print axioms DLMST.BorPhaseIn.nloop
#print axioms DLMST.boruvka_forest_in
#print axioms DLMST.compCountOn_halves_in
#print axioms DLMST.compCountOn_pow_halves_in
#print axioms DLMST.compCountOn_le_div_pow_in
#print axioms DLMST.compCountOn_le_real_in
#print axioms DLMST.compCountOn_le_real_in_of_card_le
#print axioms DLMST.compCountOn_halves_of
#print axioms DLMST.BorPhaseInAt
#print axioms DLMST.BorPhaseIn.toAt
#print axioms DLMST.BorPhaseInAt.erase
#print axioms DLMST.BorPhaseInAt.not_mem
#print axioms DLMST.BorPhaseInAt.nloop
#print axioms DLMST.boruvka_forest_in_at
#print axioms DLMST.compCountOn_halves_in_at
#print axioms DLMST.compCountOn_pow_halves_in_at
#print axioms DLMST.compCountOn_le_real_in_at
#print axioms DLMST.compOn_congr
#print axioms DLMST.phaseIn
#print axioms DLMST.mem_phaseIn
#print axioms DLMST.phaseIn_subset
#print axioms DLMST.phaseIn_borPhaseInAt
#print axioms DLMST.phaseIn_cover
#print axioms DLMST.compCountOn_halves_phaseIn
#print axioms DLMST.compCountOn_le_real_phaseIn
#print axioms DLMST.compCountOn_le_real_phaseIn_of_card_le
#print axioms DLMST.exists_reps
#print axioms DLMST.hcontract_of_phaseIn
#print axioms DLMST.compOn_eq_of_mem_inter
#print axioms DLMST.disjoint_compOn
#print axioms DLMST.pairwise_disjoint_compOn
#print axioms DLMST.biUnion_compOn
#print axioms DLMST.exists_reps_conn

/-! 第三十八批：收缩骨架（`Contract.lean`） -/
#print axioms DLMST.compOn_nonempty
#print axioms DLMST.repOf
#print axioms DLMST.repOf_of_mem
#print axioms DLMST.repOf_mem
#print axioms DLMST.conn_repOf
#print axioms DLMST.compOn_repOf
#print axioms DLMST.repOf_eq_of_compOn_eq
#print axioms DLMST.repOf_idem
#print axioms DLMST.crossE
#print axioms DLMST.cGraph
#print axioms DLMST.mem_crossE
#print axioms DLMST.crossE_subset
#print axioms DLMST.disjoint_crossE_F
#print axioms DLMST.conn_contract

/-! 第三十九批：收缩的完备性 -/
#print axioms DLMST.conn_cGraph_of_conn
#print axioms DLMST.repOf_ne_of_crossE

/-! 第四十批：收缩保持连通性与代表点集 -/
#print axioms DLMST.repSet
#print axioms DLMST.mem_repSet
#print axioms DLMST.repOf_mem_repSet
#print axioms DLMST.repSet_subset
#print axioms DLMST.image_subtype_crossE
#print axioms DLMST.conn_iff_conn_cGraph

/-! 第四十一批：代表点集的基数 = 实例分量数 -/
#print axioms DLMST.repOf_repSet
#print axioms DLMST.image_compOn_eq_repSet_image
#print axioms DLMST.card_image_compOn_repSet
#print axioms DLMST.repSet_card

/-! 第四十二–四十三批：分量像的收缩对应与分量计数不变性 -/
#print axioms DLMST.compOn_image_repOf
#print axioms DLMST.image_image_repOf
#print axioms DLMST.image_repOf_injOn
#print axioms DLMST.compCountOn_eq_cGraph

/-! 第四十四批：收缩图接口与生成性质上提升 -/
#print axioms DLMST.crossE_nloop
#print axioms DLMST.cGraph_src
#print axioms DLMST.cGraph_dst
#print axioms DLMST.cGraph_weight
#print axioms DLMST.conn_union_span_cGraph
#print axioms DLMST.conn_edge_span_cGraph
#print axioms DLMST.wsum_cGraph

/-! 第四十五批：孩子森林向上提升 -/
#print axioms DLMST.isForest_union_cGraph

/-! 第四十六批：收缩孩子的规模递推 -/
#print axioms DLMST.repSet_card_halves_phaseIn
#print axioms DLMST.repSet_card_le
#print axioms DLMST.repSet_card_le_of_card_le

/-! 第四十七批：收缩边的计数拆分与单孩子的门户预算形状 -/
#print axioms DLMST.disjoint_F_of_subset_crossE
#print axioms DLMST.card_union_of_subset_crossE
#print axioms DLMST.four_mul_repSet_card_le

/-! 第四十八批：孩子森林的规模界 -/
#print axioms DLMST.child_forest_card_le
#print axioms DLMST.four_mul_child_forest_card_le

/-! 第四十九批：收缩边就是 §1.2 的不支持边 -/
#print axioms DLMST.conn_of_supported
#print axioms DLMST.crossE_subset_unsupp
#print axioms DLMST.crossE_card_le
#print axioms DLMST.repSet_card_le_card

/-! 第五十批：一层递归是可靠的 -/
#print axioms DLMST.isForest_span_of_child

/-! 第五十一批：孩子实例的形状保持与权重的可加性 -/
#print axioms DLMST.cGraph_src_mem_repSet
#print axioms DLMST.cGraph_dst_mem_repSet
#print axioms DLMST.cGraph_hP
#print axioms DLMST.wsum_union_of_subset_crossE
#print axioms DLMST.wsum_union_eq_child_wsum

/-! 第五十二批：孩子的优化就是父亲的优化 -/
#print axioms DLMST.wsum_splice_le_iff

/-! 第五十三批：收缩反向保持森林性 -/
#print axioms DLMST.isForest_cGraph_of_union

/-! 第五十四批：生成性双向对应与最小性下移 -/
#print axioms DLMST.span_cGraph_of_span
#print axioms DLMST.span_iff_span_cGraph
#print axioms DLMST.splice_minimal

/-! 第五十五批：§4 收缩递归一步的记录 -/
#print axioms DLMST.ContractStep.forest_span
#print axioms DLMST.ContractStep.child_shape
#print axioms DLMST.ContractStep.wsum_splice
#print axioms DLMST.ContractStep.optimal

/-! 第五十六批：森林 = 保留边 + 收缩边 -/
#print axioms DLMST.mem_crossE_of_mem_of_not_mem
#print axioms DLMST.eq_union_inter_crossE
#print axioms DLMST.wsum_eq_add_inter_crossE

/-! 第五十七批：含 F 的生成森林投影为收缩实例的生成森林 -/
#print axioms DLMST.isSpanningForest_cGraph_of_union

/-! 第五十八批：收缩保持最优性（交换论证） -/
#print axioms DLMST.isMSF_union_cGraph

/-! 第五十九批：交换论证的实例形式（`IsMSFOf G E₀`） -/
#print axioms DLMST.isMSFOf_union_cGraph
#print axioms DLMST.ContractStep.isMSFOf_union

/-! 第六十批：孩子返回 MSF ⟹ 拼接返回 MSF -/
#print axioms DLMST.isMSFOf_union_cGraph_child

/-! 第六十一批：§4 一步「既正确又小」 -/
#print axioms DLMST.contract_step_sound_and_small

/-! 第六十二批：实例层的交换与蓝规则 -/
#print axioms DLMST.IsMSFOf.exchange
#print axioms DLMST.boruvka_blue_rule_of

/-! 第六十三批：实例上的多切蓝规则 -/
#print axioms DLMST.exists_trail_crossing_of
#print axioms DLMST.boruvka_round_of

/-! 第六十四批：相位链在实例内始终安全 -/
#print axioms DLMST.phaseIn_round_of
#print axioms DLMST.phaseChain_safe

/-! 第六十五批：§4 一步无需 MSF 假设 -/
#print axioms DLMST.contract_step_sound_and_small'

/-! 第六十六批：§4 递归下沉两层 -/
#print axioms DLMST.repSet_card_pos
#print axioms DLMST.contract_two_levels

/-! 第六十七批：§4 一步只需相位数据（森林免费） -/
#print axioms DLMST.isForest_phaseChain
#print axioms DLMST.contract_step_sound_and_small''
#print axioms DLMST.contract_two_levels''

/-! 第六十八批：两层的成本账 -/
#print axioms DLMST.subtype_image_subtype
#print axioms DLMST.wsum_union_image_eq_add_child
#print axioms DLMST.wsum_two_levels

/-! 第六十九批：激活假设由连通性推出 -/
#print axioms DLMST.leaves_of_conn_E₀
#print axioms DLMST.hact_of_conn_E₀
#print axioms DLMST.contract_step_sound_and_small_conn

/-! 第七十批：§4 的调用记录 `ContractCall` -/
#print axioms DLMST.ContractCall.kidV
#print axioms DLMST.ContractCall.kidE
#print axioms DLMST.ContractCall.forest
#print axioms DLMST.ContractCall.subset
#print axioms DLMST.ContractCall.spanning
#print axioms DLMST.ContractCall.kidV_pos
#print axioms DLMST.ContractCall.card_le_kidV
#print axioms DLMST.contractCall_of_phases
#print axioms DLMST.contractCall_of_conn
#print axioms DLMST.contractCall_of_two_levels

/-! 第七十一批：§4 任意深度的收缩塔（扁平化） -/
#print axioms DLMST.phaseChain
#print axioms DLMST.cGraphFlat
#print axioms DLMST.lvlData
#print axioms DLMST.lvlGraph
#print axioms DLMST.lvlVerts
#print axioms DLMST.lvlE
#print axioms DLMST.lvlForest
#print axioms DLMST.lvlGraph_succ
#print axioms DLMST.lvlVerts_succ
#print axioms DLMST.lvlE_succ
#print axioms DLMST.lvlGraph_src_succ
#print axioms DLMST.lvlGraph_dst_succ
#print axioms DLMST.lvlForest_eq_chain
#print axioms DLMST.lvlVerts_succ_chain
#print axioms DLMST.lvl_hPE
#print axioms DLMST.lvlVerts_pos
#print axioms DLMST.four_pow_mul_lvlVerts_le
#print axioms DLMST.conn_cGraphFlat_iff
#print axioms DLMST.isForest_image_of_cGraph
#print axioms DLMST.isForest_cGraph_of_image
#print axioms DLMST.wsum_cGraphFlat_image
#print axioms DLMST.isMSFOf_cGraph_of_flat
#print axioms DLMST.answer

/-! 第七十二批：权重与规模望远镜（`Tower.lean`） -/
#print axioms DLMST.lvlGraph_weight
#print axioms DLMST.wsum_lvlGraph
#print axioms DLMST.phaseChain_subset
#print axioms DLMST.lvlForest_succ
#print axioms DLMST.lvlForest_subset_lvlE
#print axioms DLMST.lvlE_succ_subset
#print axioms DLMST.disjoint_lvlForest_lvlE_succ
#print axioms DLMST.disjoint_lvlForest_of_subset
#print axioms DLMST.tower_wsum
#print axioms DLMST.tower_wsum_lvl
#print axioms DLMST.tower_card

/-! 第七十三批：塔的逐层激活（`Tower.lean`） -/
#print axioms DLMST.tower_hact_of_lvl_conn

/-! 第七十四批：§4 的策略记录（`ContractStrategy.lean`） -/
#print axioms DLMST.contractOut
#print axioms DLMST.contractOut_P
#print axioms DLMST.contractOut_E₀
#print axioms DLMST.ContractWf
#print axioms DLMST.contractStrategy
#print axioms DLMST.contractStrategy_wf
#print axioms DLMST.contractStrategy_answer_isMSF
#print axioms DLMST.contractStrategy_smallV
#print axioms DLMST.contractStrategy_smallE

/-! 第七十五批：§4 在平凡底部终止（`Tower.lean`） -/
#print axioms DLMST.lvlE_subset
#print axioms DLMST.isMSFOf_empty_of_card_le_one

/-! 第七十六批：§4 策略的孩子答案改为选取（`ContractStrategy.lean`） -/
#print axioms DLMST.contractStrategyAuto
#print axioms DLMST.contractStrategyAuto_wf
#print axioms DLMST.contractStrategyAuto_answer
#print axioms DLMST.contractStrategyConn
#print axioms DLMST.contractStrategyConn_wf
#print axioms DLMST.contractStrategyConn_answer

/-! 第七十七批：塔的平移——孩子实例就是下一层（`Tower.lean`） -/
#print axioms DLMST.lvlData_shift
#print axioms DLMST.lvlGraph_shift
#print axioms DLMST.lvlVerts_shift
#print axioms DLMST.lvlE_shift
#print axioms DLMST.lvlForest_shift
#print axioms DLMST.hact_shift
#print axioms DLMST.answer_splice

/-! 第七十八批：§4 的自调用——孩子就是递归自己的输出（`ContractStrategy.lean`） -/
#print axioms DLMST.lvlForest_zero
#print axioms DLMST.lvlGraph_one
#print axioms DLMST.lvlVerts_one
#print axioms DLMST.lvlE_one
#print axioms DLMST.childAnswer
#print axioms DLMST.four_mul_lvlVerts_succ_le
#print axioms DLMST.childBd

/-! 第七十九批：§4 的显示——塔的总规模是线性的（`ContractStrategy.lean`） -/
#print axioms DLMST.three_mul_sum_lvlVerts_le
#print axioms DLMST.lvlForest_card_le_lvlVerts
#print axioms DLMST.three_mul_sum_lvlForest_le
#print axioms DLMST.answer_card_le_third

-- 第八十批：节点/孩子的成本（ContractStrategy.lean）
#print axioms DLMST.childAnswer_card_le_third
#print axioms DLMST.contractStrategy_answer_card_le

-- 第八十一批：塔的工作量测度（ContractStrategy.lean）
#print axioms DLMST.lvlE_card_le
#print axioms DLMST.sum_lvlE_le
#print axioms DLMST.levelWork
#print axioms DLMST.tower_work_le
#print axioms DLMST.phase_card_add_cross_le
#print axioms DLMST.contractStrategy_answer_card_le_edges

-- 第八十二批：深度索引的递归树（ContractStrategy.lean）

-- 第八十三批：条件线性（ContractStrategy.lean）
-- 第九十四批已删除（边减半前提被 G8 反驳）

-- 第八十四批：打包主定理（Main.lean）
#print axioms DLMST.TowerInputs

-- 第八十五批：无参数深度（ContractStrategy.lean + Main.lean）
#print axioms DLMST.card_le_pow_log

-- 第八十六批：无参数递归树（ContractStrategy.lean）
#print axioms DLMST.lvlVerts_one_card_le
#print axioms DLMST.lvlVerts_one_card_le_pow

-- 第八十七批：无参数工作量（ContractStrategy.lean）
#print axioms DLMST.tower_work_log
-- 第九十四批已删除：tower_work_log_of_halving（边减半前提被 G8 反驳）

-- 第八十八批：森林界的锐化（ContractStrategy.lean）
#print axioms DLMST.contractStrategy_answer_card_le_sub_one

-- 第八十九批：根连通推出逐层激活（Tower.lean + InstancePhase.lean）
#print axioms DLMST.hact_of_connOn_E₀
#print axioms DLMST.lvlVerts_subset
#print axioms DLMST.lvlVerts_card_le
#print axioms DLMST.conn_union_crossE_of_conn
#print axioms DLMST.conn_cGraphFlat_of_conn
#print axioms DLMST.lvl_conn_succ
#print axioms DLMST.lvl_connOn_of_root_conn
#print axioms DLMST.tower_hact_of_lvl_connOn
#print axioms DLMST.tower_hact_of_root_conn

-- 第九十批：根连通终止与主定理（ContractStrategy.lean + Main.lean）

-- 第九十一批：激活前提的真实边界与停机接口（Tower.lean + ContractStrategy.lean + Main.lean）
#print axioms DLMST.tower_sound_bd
#print axioms DLMST.tower_msf_of_stop
#print axioms DLMST.tower_msf_of_stop_card
#print axioms DLMST.not_activated_of_card_le_one
#print axioms DLMST.activated_false_of_pos
#print axioms DLMST.root_conn_false_of_pos
#print axioms DLMST.towerInputs_false
#print axioms DLMST.mst_main_log_hypotheses_false
#print axioms DLMST.mst_main_root_conn_hypotheses_false
#print axioms DLMST.mst_main_stop

-- 第九十二批：4 顶点实例的非空洞见证（StopWitness.lean）
#print axioms DLMST.phaseIn_one
#print axioms DLMST.conn_pair_iff
#print axioms DLMST.phaseIn_two
#print axioms DLMST.phaseChain_one
#print axioms DLMST.phaseChain_two
#print axioms DLMST.conn_final
#print axioms DLMST.compOn_final
#print axioms DLMST.compCount_final
#print axioms DLMST.stop_hstop
#print axioms DLMST.stop_hact
#print axioms DLMST.stop_witness_answer
#print axioms DLMST.stop_witness_value
#print axioms DLMST.stop_witness

-- 第九十三批：线性口径与边减半反例（LinearTime.lean）
#print axioms DLMST.four_pow_mul_lvlVerts_le_bd
#print axioms DLMST.three_mul_sum_lvlVerts_le_bd
#print axioms DLMST.tower_work_le_bd
#print axioms DLMST.counting_log_stop
#print axioms DLMST.mst_main_stop_log
#print axioms DLMST.wOrd_G8
#print axioms DLMST.leaves_matchE
#print axioms DLMST.src_intra
#print axioms DLMST.pairC_match
#print axioms DLMST.half_match
#print axioms DLMST.half_cross
#print axioms DLMST.conn_pairC
#print axioms DLMST.conn_half
#print axioms DLMST.F1_subset
#print axioms DLMST.phaseChain1_G8
#print axioms DLMST.not_conn_intra
#print axioms DLMST.leaves_of_endpoints
#print axioms DLMST.leaves_intra
#print axioms DLMST.F2_le
#print axioms DLMST.phaseChain_two_le
#print axioms DLMST.phaseChain_two_half
#print axioms DLMST.cross_not_conn
#print axioms DLMST.crossE_card_ge
#print axioms DLMST.lvlE0_G8
#print axioms DLMST.lvlE1_G8
#print axioms DLMST.not_halving_zero
#print axioms DLMST.hshr_refuted
#print axioms DLMST.hshr_refuted_stop

-- 第九十四批：删去边减半条件定理，改用论文路线（LinearTime.lean）
-- 已删除：sum_halving_le_two_mul / tower_work_le_of_halving / tower_work_log_of_halving
--         sum_halving_le_two_mul_bd / tower_work_le_bd_of_halving / counting_linear_stop_of_halving
#print axioms DLMST.counting_linear_of_display

-- 第九十五批：LevelLinear.lean —— §3.6 层模型总工作量线性（不用边减半）
#print axioms DLMST.level_edges_summable
#print axioms DLMST.level_verts_summable
#print axioms DLMST.level_work_linear
#print axioms DLMST.chain_verts_cast_le
#print axioms DLMST.chain_edges_cast_le
#print axioms DLMST.chain_work_linear
#print axioms DLMST.chain_display_of_calls
#print axioms DLMST.chain_work_linear_of_calls

-- 第九十六批：LevelWork.lean —— §3.6 逐调用计数（t_d = γ(d+1)³）⟹ 层链总工作量线性
-- chain_edges_display：一层边总数由各调用自身的计数给出（Level.errors_le_coef +
--   (n_a−1) ≤ n_a 放宽 + (8t³)² = 64t⁶）
-- level_work_poly：算术核心 —— 层级系数 γ²(d+1)⁶、γ⁷(d+1)²¹ 由顶点 4^{-d} 衰减吸收
--   （Section36 的 sum_pow6_div_two_pow_le / sum_pow6_div_four_pow_le / sum_pow21_div_four_pow_le）
-- chain_work_linear_counts：两者合体（同一 γ、无统一 C、无边减半、无 htd）
#print axioms DLMST.chain_edges_display
#print axioms DLMST.level_work_poly
#print axioms DLMST.chain_work_linear_counts

-- 第九十七批：接口对齐 —— 减半 ⟹ 严格递减；逐调用计数只需断言到深度 |E₀|
-- CostLinear.strict_of_shrink：Σ|kidE| ≤ |E₀|/2 ⟹ 每个孩子严格更小（Strategy.Strict 成为结论）
-- CostLinear.cost_linear_of_shrink：cost_linear 去掉 hstr 前提
-- LevelWork.forall_chain_of_le_card：d ≤ |E₀| 上的逐调用断言推广到所有层（深层为空）
-- LevelWork.chain_work_linear_of_counts_bounded：总工作量线性只吃「深度 ≤ |E₀|」形式的两个计数
#print axioms DLMST.Strategy.strict_of_shrink
#print axioms DLMST.Strategy.cost_linear_of_shrink
#print axioms DLMST.forall_chain_of_le_card
#print axioms DLMST.chain_work_linear_of_counts_bounded

-- 第九十八批：§3.6 的两个结论共用同一组前提（一次调用的两个数值输出 + 深度 ≤ |E₀|）
-- strategy_display_and_work：显示式（常数 √2+γ²·800000+√2(2γ²+γ+64γ⁷)·202²¹·2）
--   ∧ 各层总工作量线性，前提完全相同，不再需要逐实例非空
#print axioms DLMST.strategy_display_and_work

-- 第九十九批：p. 24 输入计数的自然数减法形式（退化 (∅,∅) 实例上可满足）
-- input_poly_of_nat：2t²(n−1)⁺ + t((n−1)⁺+r²n) ≤ (2γ²+γ+64γ⁷)(d+1)²¹n（d+1 ≥ 1）
-- display_of_strategy_of_nat_counts：显示式从 ((n−1:ℕ):ℝ) 形式出发，同一常数、无 hpos
#print axioms DLMST.input_poly_of_nat
#print axioms DLMST.display_of_strategy_of_nat_counts

-- 第一百批：§4 收缩递归无法填入 `CallOut`（边界 B1）——冲突本身机检
-- 第三十一批起的文档一直把这个缺口写在注释里；本批把它变成定理：
-- CallOut.supported_of_mem_kidE：hUkid 使每个孩子边都被 F 支持（§4 的跨边恰恰不被支持）
-- CallOut.disjoint_crossE_kidE：crossE ⊆ unsupp ∩ E₀ ⟹ 孩子边集与整个 crossE 不交
-- CallOut.not_subset_kidE_of_crossE：非空的跨边子集不能是任何孩子输入（no-go）
-- CallOut.not_mem_kidE_of_phase：§4 相位里 M ⊇ F 的差集边必是跨边，故确实收不到——非空洞
#print axioms DLMST.CallOut.supported_of_mem_kidE
#print axioms DLMST.CallOut.disjoint_crossE_kidE
#print axioms DLMST.CallOut.not_subset_kidE_of_crossE
#print axioms DLMST.CallOut.not_mem_kidE_of_phase

-- 第一百零一批：§4 塔的**可满足**显示包（B3 的非空洞对应物）
-- tower_stop_display：停机形式（激活只在 d < D、|lvlVerts D| ≤ 1）下同时给出
--   MSF（tower_msf_of_stop）+ 权重望远镜（tower_wsum）
--   + |answer| ≤ |P|−1（tower_msf_of_stop_card，越过 4/3 预算）
--   + 逐层 1/4 顶点收缩 + 计数工作量 3·totalWork ≤ 4|P| + 3D|E₀|（tower_work_le_bd）
#print axioms DLMST.tower_stop_display

/-! ## 第一百零二批：`tower_stop_display` 在 4 顶点实例上的非空洞实例化 -/

#print axioms DLMST.stop_display_witness
#print axioms DLMST.stop_display_witness_values

/-! ## 第一百零三批：§4 塔作为 §3.6 计数层链，显示式在 §4 节点上成立 -/

#print axioms DLMST.towerLevel
#print axioms DLMST.towerLevel_step
#print axioms DLMST.tower_partition
#print axioms DLMST.tower_forest_add_kid_le
#print axioms DLMST.towerKidE_subset_unsupp
#print axioms DLMST.tower_display_rest

/-! ## 第一百零四–一百零六批：有界激活的层链、多项式显示、端到端组装及其非空洞见证 -/

#print axioms DLMST.emptyLevel
#print axioms DLMST.towerLevelChain
#print axioms DLMST.towerLevelChain_step
#print axioms DLMST.tower_display_poly
#print axioms DLMST.tower_e2e
#print axioms DLMST.tower_e2e_witness

/-! ## 第一百零七批：B2 分支递归（§3.6 的逐实例计数 ⟹ 逐实例线性） -/

-- displayC：§3.6 的常数 C_ε（= √2 + γ²·800000 + √2·((2γ²+γ+64γ⁷)·202²¹·2)）
-- kidE_le_of_display：F+U+Σ|孩子| ≤ … ⟹ 仅孩子的显示式（F、U 非负）
-- kidE_display_of_counts：逐节点计数（hU、轮次、n≤2m）⟹ 每个实例的孩子显示 Σ|Eᵢ| ≤ εm + C√(mn)
-- child_shrink_of_counts：再加 ε ≤ 1/8、C·2/2^j ≤ 3/8、n ≤ 2m/2^{2j} ⟹ Σ|Eᵢ| ≤ m/2
-- cost_linear_of_counts：任意计数代价 T 沿策略递归 T ≤ ΣT(kid) + c|E₀| ⟹ 每个实例 T ≤ 2c|E₀|
-- exists_displayC_phase：对任意 γ、任意 C 都存在相位 j 使 C·2/2^j ≤ 3/8（相位数不预设）
#print axioms DLMST.displayC
#print axioms DLMST.displayC_nonneg
#print axioms DLMST.Strategy.kidE_le_of_display
#print axioms DLMST.Strategy.kidE_display_of_counts
#print axioms DLMST.Strategy.child_shrink_of_counts
#print axioms DLMST.Strategy.cost_linear_of_counts
#print axioms DLMST.exists_displayC_phase

/-! ## 第一百零八批：B4 概率层（有限均匀分布、Markov、尾界、Claim 3.12 的成功概率） -/

-- unifProb/unifExpect：有限型上的均匀概率与期望（事件取 Finset，语句里不出现可判定性）
-- unifProb_mono/compl/exists_of_unifProb_pos：单调、互补（=1）、正概率 ⟹ 事件非空
-- markov：f ≥ 0、a > 0 ⟹ P[a ≤ f] ≤ E[f]/a
-- unifExpect_two_pow_lost_le：论文的 E[2^{X_H}] ≤ (1+2/t)^m（由 weighted_sum_le 除以 (t²)^m）
-- lost_tail_prob：Lemma 3.11 的尾概率形式 P[X_H ≥ s] ≤ e^{2m/t}/2^s
-- sample_budget_exp：N²(1−1/t)^{2t(⌈log N⌉+1)} ≤ e^{−2}
-- bad_prob_le：Claim 3.12 的并集界 P[Bad] ≤ |A|²(1−1/t)^k
-- claim312_success_prob：论文的 k 之下好样本概率 ≥ 1 − e^{−2}
-- claim312_exists_via_prob：由正概率重新得到分离样本的存在性
#print axioms DLMST.unifProb
#print axioms DLMST.unifExpect
#print axioms DLMST.unifProb_nonneg
#print axioms DLMST.unifProb_mono
#print axioms DLMST.unifProb_compl
#print axioms DLMST.exists_of_unifProb_pos
#print axioms DLMST.markov
#print axioms DLMST.History.unifExpect_two_pow_lost_le
#print axioms DLMST.History.lost_tail_prob
#print axioms DLMST.sample_budget_exp
#print axioms DLMST.bad_prob_le
#print axioms DLMST.claim312_success_prob
#print axioms DLMST.claim312_exists_via_prob

/-! ## 第一百零九批：B4 矩母函数族与 Chernoff 尾界 -/

-- unifExpect_mono：逐点 f ≤ g ⟹ E[f] ≤ E[g]
-- genEdge_le_real：每个弧度 lam ≥ 1 的生成函数 Σ_r lam^{[r 对 e 坏]} ≤ t² + 2t(lam−1)
-- weighted_sum_le_real：Σ_ρ lam^{X_H(ρ)} = ∏_e Σ_r lam^{[r 对 e 坏]} ≤ (t² + 2t(lam−1))^m
-- unifExpect_mgf_le：除以 (t²)^m ⟹ E[lam^{X_H}] ≤ (1 + 2(lam−1)/t)^m
-- chernoff_tail：Markov ⟹ P[X_H ≥ s] ≤ (1 + 2(lam−1)/t)^m / lam^s
-- unifExpect_lost_le：X ≤ 2^X ⟹ E[X_H] ≤ (1 + 2/t)^m
-- half_schedules_good：至少一半的调度满足 X_H < 2(1+2/t)^m
-- lost_tail_prob_paper：P[X_H ≥ ⌈(log|Hs| + 2m/t)/log 2⌉] ≤ 1/|Hs|
#print axioms DLMST.unifExpect_mono
#print axioms DLMST.History.genEdge_le_real
#print axioms DLMST.History.weighted_sum_le_real
#print axioms DLMST.History.unifExpect_mgf_le
#print axioms DLMST.History.chernoff_tail
#print axioms DLMST.History.unifExpect_lost_le
#print axioms DLMST.History.half_schedules_good
#print axioms DLMST.History.lost_tail_prob_paper

/-! ## 第一百一十批：B4 并集界、Bonferroni、独立性 -/

-- unifProb_union_le / unifProb_biUnion_le：并集界（两个 / 有限族）
-- unifProb_all_good_ge：Bonferroni，P[所有坏事件都不发生] ≥ 1 − Σδᵢ
-- unifProb_indep：乘积空间的概率相乘（独立性的精确形式）
-- unifProb_prod_two_good：两个独立的好事件同时成立的概率 ≥ 1 − (δ+ε)
-- claim312_four_fifths：1 − e^{−2} ≥ 4/5
#print axioms DLMST.unifProb_union_le
#print axioms DLMST.unifProb_biUnion_le
#print axioms DLMST.unifProb_all_good_ge
#print axioms DLMST.unifProb_indep
#print axioms DLMST.unifProb_prod_two_good
#print axioms DLMST.claim312_four_fifths

/-! ## 第一百一十一批：Claim 3.12 经独立性与并集界（概率版） -/

-- unifProb_agreeTuples：P[k 元组在每个坐标上都一致] = (单坐标一致率)^k
-- unifProb_agreeTuples_le：相差超过 q = M/t 个坐标的一对，一致率 ≤ (1 − 1/t)^k
-- bad_prob_le_via_union：坏元组事件 ⊆ 各坏对一致事件之并，用并集界
-- bad_prob_le_union：P[Bad] ≤ |A|²(1 − 1/t)^k（与 Sampling.bad_prob_le 的计数版互为印证）
#print axioms DLMST.unifProb_agreeTuples
#print axioms DLMST.unifProb_agreeTuples_le
#print axioms DLMST.bad_prob_le_via_union
#print axioms DLMST.bad_prob_le_union


/-! ## 第一百一十二批：§4 在自选停止深度（有界激活、停止条件由测度推出） -/

-- four_pow_mul_lvlVerts_le_of_lt：4^d·|verts| ≤ |P| 对 d ≤ D，激活只在 D 以下消费
-- lvlVerts_card_le_one_of_le_pow：|P| ≤ 4^D 强制 |verts at D| ≤ 1（mst_main_stop 的 hstop 不再是假设）
-- mst_stop_depth / _three_fourths：D = log₄|P|+1 处的答案是最小生成森林，|F| ≤ |P|−1，3|F| ≤ 4|P|
-- mst_stop_depth_weight：同一深度的层森林权重望远镜
-- mst_stop_depth_package：正确的 MSF + 边数界 + 4/3 界 + 测度 + 望远镜，一个陈述
#print axioms DLMST.four_pow_mul_lvlVerts_le_of_lt
#print axioms DLMST.lvlVerts_card_le_one_of_le_pow
#print axioms DLMST.mst_stop_depth
#print axioms DLMST.mst_stop_depth_three_fourths
#print axioms DLMST.mst_stop_depth_weight
#print axioms DLMST.mst_stop_depth_package

/-! ## 第一百一十三批：§4 塔无条件正确（无激活假设，停止深度由连通性推出） -/

-- contract_step_sound_nohact：phaseChain_safe + isMSFOf_union_cGraph_child，拼接不需要激活
-- tower_sound_nohact：逐层拼接给出根实例的 MSF（除 hPE 外无假设）
-- tower_msf_at_stop_nohact / _card：|verts D| ≤ 1 处底部调用可省，答案是最小生成森林且 |F| ≤ |P|−1
-- lvlVerts_step_le：层顶点集逐层不增
-- lvlVerts_succ_lt：层顶点数 ≥ 2 时严格减少（第一阶段激活由连通性 + 计数推出）
-- lvlVerts_le_one_or_card_add_le：|V_d| ≤ 1 或 |V_d| + d ≤ |P|（停止二分）
-- lvlVerts_card_le_one_at_card / exists_lvlVerts_card_le_one：深度 |P| 必停
-- mst_main_connected / _three_fourths / _weight / _package：连通实例上 §4 无条件正确，
--   |F| ≤ |P|−1，3|F| ≤ 4|P|，权重望远镜
-- activated_iff_two_le_compCountOn：激活 ⇔ 未塌缩（解释 tower_sound_bd 的双阶段接口为何只在层边界可满足；无界版 tower_sound 已于第 243 批废除）
#print axioms DLMST.contract_step_sound_nohact
#print axioms DLMST.tower_sound_nohact
#print axioms DLMST.tower_msf_at_stop_nohact
#print axioms DLMST.tower_msf_at_stop_nohact_card
#print axioms DLMST.lvlVerts_step_le
#print axioms DLMST.lvlVerts_succ_lt
#print axioms DLMST.lvlVerts_le_one_or_card_add_le
#print axioms DLMST.lvlVerts_card_le_one_at_card
#print axioms DLMST.exists_lvlVerts_card_le_one
#print axioms DLMST.mst_main_connected
#print axioms DLMST.mst_main_connected_three_fourths
#print axioms DLMST.mst_main_connected_weight
#print axioms DLMST.mst_main_connected_package
#print axioms DLMST.activated_iff_two_le_compCountOn

/-! ## 第一百一十四批：逐调用数值界 hU / hrnd 从驱动数据推出（非假设） -/

-- KidBoundCall：p.24 输入数据（roundIn/blkIn 的归派与大小）
-- KidBoundCall.ofForests：用「旧森林 + 新森林」「旧森林 + 门边」推出两个大小（card_roundIn_le/card_blkIn_le）
-- KidBoundCall.hrnd：Σ|kidE| ≤ |U| + 2t²(n−1) + t(n−1+r²n)，r = 8t³
-- hrnd_cast + hrnd_level：实数形与层形 t = γ(d+1)³（逐调用，非空真）
-- level_t_of_nat：γ = 16 时层 t 可取自然数，层形前提可满足
-- EvidenceOn.herrU / herrU_level：§3.5 界 |U| ≤ 10t²√(mn)+4m/t 的逐调用/层形
-- sum_kidE_driverStrategy / U_driverStrategy：合成策略经 Fin(t²) 重标号的搬运
-- hrnd_strategy / herrU_strategy：合成策略在自身 t 上的两个界
-- herrU_chain / hrnd_chain：沿水平链、按 t_d 盖章（前提是逐调用识别 htd）
-- display_of_driver_derived / work_linear_of_driver_derived / driver_display_and_work_derived：
--   §3.6 的显示界与线性工作量，两个逐调用数值不再作为前提
#print axioms DLMST.DriverCall.KidBoundCall.hrnd
#print axioms DLMST.DriverCall.KidBoundCall.ofForests
#print axioms DLMST.DriverCall.KidBoundCall.hrnd_cast
#print axioms DLMST.DriverCall.KidBoundCall.hrnd_level
#print axioms DLMST.DriverCall.level_t_of_nat
#print axioms DLMST.DriverCall.EvidenceOn.herrU
#print axioms DLMST.DriverCall.EvidenceOn.herrU_level
#print axioms DLMST.DriverCall.sum_kidE_driverStrategy
#print axioms DLMST.DriverCall.U_driverStrategy
#print axioms DLMST.DriverCall.hrnd_strategy
#print axioms DLMST.DriverCall.hrnd_strategy_cast
#print axioms DLMST.DriverCall.herrU_strategy
#print axioms DLMST.DriverCall.herrU_chain
#print axioms DLMST.DriverCall.hrnd_chain
#print axioms DLMST.DriverCall.display_of_driver_derived
#print axioms DLMST.DriverCall.work_linear_of_driver_derived
#print axioms DLMST.DriverCall.driver_display_and_work_derived

/-! ## 第一百一十五批：实例局部的 Lemma 3.10/3.11 与真值证据（`InstanceHistory` / `DriverEvidence`） -/

#print axioms DLMST.sum_degOn_le
#print axioms DLMST.sum_log_degOn_le
#print axioms DLMST.card_spokeOKOn_le
#print axioms DLMST.card_spokeSeqsOn_le
#print axioms DLMST.card_subsetsOn_le_choose
#print axioms DLMST.card_forestSeqsOn_le
#print axioms DLMST.card_historiesOn_le
#print axioms DLMST.log_card_historiesOn_le
#print axioms DLMST.exists_schedule_lostOn_paper
#print axioms DLMST.legalOn_canonical
#print axioms DLMST.exists_good_scheduleOn
#print axioms DLMST.DriverCall.history_legalOn
#print axioms DLMST.DriverCall.evidenceOn_of_good_schedule
#print axioms DLMST.DriverCall.agree_truthOn
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_truth
#print axioms DLMST.DriverCall.exists_good_schedule

/-! ## 第一百一十六批：`DriverCall` 的非空性见证（`DriverWitness`） -/

#print axioms DLMST.DriverWitness.incident_all
#print axioms DLMST.DriverWitness.preF_par_card_le
#print axioms DLMST.DriverWitness.callPar
#print axioms DLMST.DriverWitness.callPar_nonempty
#print axioms DLMST.DriverWitness.callPar_legalOn

/-! ## 第一百一十七批：停机接口的 `4/3`（`StopFourThirds`） -/

#print axioms DLMST.answer_three_fourths
#print axioms DLMST.mst_main_stop_three_fourths
#print axioms DLMST.stop_witness_three_fourths

/-! ## 第一百一十八批：小实例上「好调度」前提自动成立（`SmallInstance`） -/

#print axioms DLMST.History.lostOn_le_card
#print axioms DLMST.lostOn_log_le_of_bound
#print axioms DLMST.DriverWitness.preF_par_card_le_t
#print axioms DLMST.DriverWitness.callPar2
#print axioms DLMST.DriverWitness.callPar2_hbig
#print axioms DLMST.DriverWitness.callPar2_good
#print axioms DLMST.DriverWitness.callPar2_evidence
#print axioms DLMST.DriverWitness.callPar2_card_U

/-! ## 第一百一十九批：Lemma 3.7 的 `bad` 形式（`Lemma37Bad`） -/

#print axioms DLMST.DriverCall.errOf_truth_iff
#print axioms DLMST.DriverCall.evidenceOn_of_good_schedule_badFor
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_badFor

/-! ## 第一百二十批：平行边见证的每条边都被支持（`WitnessSupported`） -/

#print axioms DLMST.DriverWitness.scan_zero_eq
#print axioms DLMST.DriverWitness.sort_univ_ne_nil
#print axioms DLMST.DriverWitness.weight_le_of_fin_le
#print axioms DLMST.DriverWitness.eq_of_conn_empty
#print axioms DLMST.DriverWitness.head_kept
#print axioms DLMST.DriverWitness.all_supported
#print axioms DLMST.DriverWitness.badFor_vacuous
#print axioms DLMST.DriverWitness.callPar2_unsupp_empty
#print axioms DLMST.DriverWitness.callPar2_U_eq_empty
#print axioms DLMST.DriverWitness.callPar2_card_U_uncond

/-! ## 第一百二十一批：`badFor` 过程侧的 t=1 自证与层级链合成（`ProcDriver`） -/

#print axioms DLMST.History.badFor_one
#print axioms DLMST.DriverCall.badFor_of_unsupp_one
#print axioms DLMST.DriverCall.evidenceOn_of_good_schedule_one
#print axioms DLMST.DriverCall.history_spoke_incident
#print axioms DLMST.DriverCall.badFor_of_procChains
#print axioms DLMST.DriverCall.evidenceOn_of_procChains
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_procChains
#print axioms DLMST.DriverWitness.callPar_one_hbig
#print axioms DLMST.DriverWitness.callPar_one_good
#print axioms DLMST.DriverWitness.callPar_evidence_uncond

/-! ## 第一百二十二批：链接口收紧（实例边上的链 + 驱动侧派生字段，`ChainDriver`） -/

#print axioms DLMST.ProcChain.unSupp_errOf_on
#print axioms DLMST.DriverCall.history_spoke_frozen
#print axioms DLMST.DriverCall.badFor_of_procChainsOn
#print axioms DLMST.ProcChain.ofDriver
#print axioms DLMST.DriverCall.badFor_of_driverChains

/-! ## 第一百二十三批：链接口形状（无穷链、不会终止；驱动形态接 §3.5，`ChainShape`） -/

#print axioms DLMST.ProcChain.childF_nonempty
#print axioms DLMST.ProcChain.not_chain_of_empty_child
#print axioms DLMST.ProcChain.not_chain_of_eventually_empty
#print axioms DLMST.DriverCall.evidenceOn_of_driverChains
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_driverChains

/-! ## 第一百二十四批：单层步骤接口（去掉无穷链与多余的 `hchild`，`OneStep`） -/

#print axioms DLMST.StepData.step_error
#print axioms DLMST.StepData.badFor
#print axioms DLMST.ProcChain.stepData
#print axioms DLMST.DriverCall.badFor_of_stepsOn
#print axioms DLMST.DriverCall.badFor_of_procChains_noChild
#print axioms DLMST.DriverCall.evidenceOn_of_steps
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_steps

/-! ## 第一百二十五批：投影判据（不支持 + 轻辐条 + 门户相异 ⟹ project，`ProjectRule`） -/

#print axioms DLMST.not_prefFind_of_unsupp
#print axioms DLMST.DriverCall.pref_project_of_unsupp
#print axioms DLMST.DriverCall.StepData.ofDriver
#print axioms DLMST.DriverCall.badFor_of_stepObligations
#print axioms DLMST.DriverCall.evidenceOn_of_stepObligations
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_stepObligations

/-! ## 第一百二十六批：辐条属于本轮批次（`hσS` 推导）与几何化每边义务（`SpokeInst`） -/

#print axioms DLMST.DriverCall.history_spoke_mem_B
#print axioms DLMST.DriverCall.history_spoke_mem_of_batch

/-! ## 第一百二十七批：森林随轮次单调，`hret`／`hsub` 消去（`ForestMono`） -/

#print axioms DLMST.CallOut.forestUpTo_mono
#print axioms DLMST.DriverCall.history_forest_mono
#print axioms DLMST.DriverCall.history_forest_sub_F
#print axioms DLMST.DriverCall.nextForest_sub
#print axioms DLMST.DriverCall.hret_nextForest

/-! ## 第一百二十八批：辐条不重于边（选择集成员，`SpokeLe`） -/

#print axioms DLMST.DriverCall.history_spoke_weight_le_of_mem

/-! ## 第一百二十九批：轻辐条与子实例支持互斥，更正第 126／128 批的空真封装（`LightVacuous`） -/

#print axioms DLMST.DriverCall.supported_of_light_and_child
#print axioms DLMST.DriverCall.unsupp_false_of_light_and_child
#print axioms DLMST.DriverCall.pE_gt_of_unsupp

/-! ## 第一百三十批：纯历史驱动器模型的反例——未支持边在自己的轮次并非 `badFor`（`NoReturn`） -/

#print axioms DLMST.NoReturn.scanNoRet_nodup
#print axioms DLMST.NoReturn.mem_scan_zero
#print axioms DLMST.NoReturn.not_mem_K_of_conn
#print axioms DLMST.NoReturn.four_mem_K_of_ne_nil
#print axioms DLMST.NoReturn.four_mem_preF_one
#print axioms DLMST.NoReturn.mem_preF_imp
#print axioms DLMST.NoReturn.preF_sub4
#print axioms DLMST.NoReturn.weight_four
#print axioms DLMST.NoReturn.belowLe_empty
#print axioms DLMST.NoReturn.callNoRet_F_sub
#print axioms DLMST.NoReturn.callNoRet_forest_sub
#print axioms DLMST.NoReturn.callNoRet_spoke
#print axioms DLMST.NoReturn.callNoRet_pref_project
#print axioms DLMST.NoReturn.callNoRet_sched_one
#print axioms DLMST.NoReturn.not_bad_of_project_next
#print axioms DLMST.NoReturn.callNoRet_not_supported
#print axioms DLMST.NoReturn.callNoRet_unsupported_not_bad

/-! ## 第一百三十一批：补上子返回即修复——同一条未支持边成为 `badFor`（`ReturnFix`） -/

#print axioms DLMST.ReturnFix.prefFind_of_conn
#print axioms DLMST.ReturnFix.augHistory_consistent
#print axioms DLMST.ReturnFix.augForest_one_one
#print axioms DLMST.ReturnFix.augForest_one_zero
#print axioms DLMST.ReturnFix.weight_zero
#print axioms DLMST.ReturnFix.belowLe_aug
#print axioms DLMST.ReturnFix.conn_zero
#print axioms DLMST.ReturnFix.aug_prefFind
#print axioms DLMST.ReturnFix.aug_act_find
#print axioms DLMST.ReturnFix.aug_act_project
#print axioms DLMST.ReturnFix.aug_badFor
#print axioms DLMST.ReturnFix.aug_verdict

/-! ## 第一百三十二批：空真审计——三族封装在其自身前提语言下的空真性，及 §4 显示的两条 companion（`VacAudit`） -/

#print axioms DLMST.DriverCall.supported_of_geomObligations
#print axioms DLMST.DriverCall.geomObligations_unsupp_false
#print axioms DLMST.DriverCall.geomObligations_all_supported
#print axioms DLMST.DriverCall.geomObligations_next_unsupp_false
#print axioms DLMST.DriverCall.geomObligations_next_all_supported
#print axioms DLMST.DriverCall.selObligations_unsupp_false
#print axioms DLMST.DriverCall.selObligations_all_supported
#print axioms DLMST.contractDisplay_hypotheses_false
#print axioms DLMST.contractDisplay_log_hypotheses_false

/-! ## 第一百三十三批：`StepData` 的 `hmsf`／`hlift` 在一般分支可满足（`GeneralBranch`） -/

#print axioms DLMST.StepData.supported_of_pE_le
#print axioms DLMST.StepData.pE_gt_of_unsupp
#print axioms DLMST.conn_iff_mem
#print axioms DLMST.GeneralWitness.not_conn_belowLe_one
#print axioms DLMST.GeneralWitness.not_conn_singleton
#print axioms DLMST.GeneralWitness.belowLe_F1
#print axioms DLMST.GeneralWitness.pEW
#print axioms DLMST.GeneralWitness.general_branch
#print axioms DLMST.GeneralWitness.stepW_not_supported
#print axioms DLMST.GeneralWitness.forest_W
#print axioms DLMST.GeneralWitness.isMSFOf_W
#print axioms DLMST.GeneralWitness.stepW_hmsf
#print axioms DLMST.GeneralWitness.stepW_hlift
#print axioms DLMST.GeneralWitness.HW_badFor
#print axioms DLMST.GeneralWitness.stepW_badFor

-- ===== 第 134 批：DriverGeneral —— StepData 提升到 DriverCall 层，S = F ∪ B 严格大于 F₁ =====
-- GG/slotGG/scanGG：4 顶点 7 边见证（边 1,2 同槽 2）
#print axioms DLMST.DriverGeneral.scanGG_zero
#print axioms DLMST.DriverGeneral.scanGG_two
#print axioms DLMST.DriverGeneral.scanGG_nil
#print axioms DLMST.DriverGeneral.preF_two
#print axioms DLMST.DriverGeneral.preF_three
#print axioms DLMST.DriverGeneral.preF_ge_three
#print axioms DLMST.DriverGeneral.preF_sixteen
-- callGG：真正的 DriverCall（slot/批次 {4,5,6}/配额 2/供给），辐条 (5,6,4,4) 由选择集导出
#print axioms DLMST.DriverGeneral.repsAt_two
#print axioms DLMST.DriverGeneral.repsAt_three
#print axioms DLMST.DriverGeneral.callGG_spoke_eq
#print axioms DLMST.DriverGeneral.pE_two
-- 轮次森林：{0,3} → {0,1,3}，project → find
#print axioms DLMST.DriverGeneral.forest_two
#print axioms DLMST.DriverGeneral.forest_ge
#print axioms DLMST.DriverGeneral.callGG_pref_two
#print axioms DLMST.DriverGeneral.callGG_pref_find
#print axioms DLMST.DriverGeneral.callGG_badProject
#print axioms DLMST.DriverGeneral.callGG_sched_two
#print axioms DLMST.DriverGeneral.callGG_not_supported
-- 子实例 S = F ∪ B = {0,1,3,4,5,6}；F₁ = {0,1,3} 是 G[S] 的 MSF（权 201）
#print axioms DLMST.DriverGeneral.forest_F1
#print axioms DLMST.DriverGeneral.wsum_ge_T'
#print axioms DLMST.DriverGeneral.isMSFOf_F1
-- 结论：StepData 九字段在 DriverCall 导出的历史上成立，badFor 非空真
#print axioms DLMST.DriverGeneral.stepGG
#print axioms DLMST.DriverGeneral.callGG_badFor
#print axioms DLMST.DriverGeneral.S_eq_F_union_B
#print axioms DLMST.DriverGeneral.F1_ssubset_S

-- 第135批（GeneralReturn.lean）
#print axioms DLMST.LiftsLe.append
#print axioms DLMST.LiftsLe.mono
#print axioms DLMST.LiftsLe.of_path
#print axioms DLMST.LiftsLe.exists_of_conn
#print axioms DLMST.LiftsLe.conn
#print axioms DLMST.LiftsLe.eq_nil_of_empty
#print axioms DLMST.exists_isMSFOf
#print axioms DLMST.isSpanningForestOf_univ
#print axioms DLMST.isMSFOf_univ
#print axioms DLMST.msfOf_exists_univ
#print axioms DLMST.GeneralReturn.return_exists_G
#print axioms DLMST.GeneralReturn.msf_exists_G
#print axioms DLMST.GeneralReturn.no_lift_from_empty

-- 第136批（PortalGraph.lean）
#print axioms DLMST.src_portalGraph
#print axioms DLMST.dst_portalGraph
#print axioms DLMST.joins_portal_of_joins
#print axioms DLMST.LiftsLe.conn_portal
#print axioms DLMST.LiftsLe.of_portalPath
#print axioms DLMST.LiftsLe.exists_of_portalConn
#print axioms DLMST.liftsLe_exists_iff_portalConn
#print axioms DLMST.childMSF_exists
#print axioms DLMST.PortalGraphDemo.spokes_le_200
#print axioms DLMST.PortalGraphDemo.demo_portalConn
#print axioms DLMST.PortalGraphDemo.demo_iff_G
#print axioms DLMST.PortalGraphDemo.childMSF_exists_G

/-! ## 第一百三十七批：B6 联合好调度（JointChoice） -/
#print axioms DLMST.DriverCall.roundIdx_schedToSlot
#print axioms DLMST.DriverCall.schedToSlot_sched
#print axioms DLMST.DriverCall.sched_driverOfGood
#print axioms DLMST.DriverCall.slot_driverOfGood
#print axioms DLMST.DriverCall.goodSchedule_of_bound
#print axioms DLMST.DriverCall.evidenceOn_of_supply
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_supply
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_driverOfGood
#print axioms DLMST.JointChoiceDemo.schedToSlot_ρG
#print axioms DLMST.JointChoiceDemo.scan_ρG
#print axioms DLMST.JointChoiceDemo.preF_ρG
#print axioms DLMST.JointChoiceDemo.F_callGG
#print axioms DLMST.JointChoiceDemo.supplyFor_G
#print axioms DLMST.JointChoiceDemo.sched_driverGG
#print axioms DLMST.JointChoiceDemo.slot_driverGG
#print axioms DLMST.JointChoiceDemo.hnum_G
#print axioms DLMST.JointChoiceDemo.supported_of_F_memGG
#print axioms DLMST.JointChoiceDemo.supported_one
#print axioms DLMST.JointChoiceDemo.supported_four
#print axioms DLMST.JointChoiceDemo.supported_five
#print axioms DLMST.JointChoiceDemo.supported_six
#print axioms DLMST.JointChoiceDemo.not_supported_two
#print axioms DLMST.JointChoiceDemo.hedgeGG
#print axioms DLMST.JointChoiceDemo.evidenceGG
#print axioms DLMST.JointChoiceDemo.card_U_G
#print axioms DLMST.JointChoiceDemo.card_U_G'

/-! ### 第138批：PortalMSF（门户图 MSF 口径的迁移与反例） -/

#print axioms DLMST.AgreeOn.symm
#print axioms DLMST.conn_congr
#print axioms DLMST.wsum_congr
#print axioms DLMST.IsForest.of_agree
#print axioms DLMST.isForest_congr
#print axioms DLMST.IsSpanningForestOf.of_agree
#print axioms DLMST.isSpanningForestOf_congr
#print axioms DLMST.IsMSFOf.of_agree
#print axioms DLMST.isMSFOf_congr
#print axioms DLMST.agreeOn_portal_of_fixed
#print axioms DLMST.msfOf_portal_iff_of_fixed
#print axioms DLMST.PortalMSFDemo.w_nonneg
#print axioms DLMST.PortalMSFDemo.p_msf_1
#print axioms DLMST.PortalMSFDemo.not_msf_GT_single
#print axioms DLMST.PortalMSFDemo.portal_msf_not_parent
#print axioms DLMST.PortalMSFDemo.msf_GT_01
#print axioms DLMST.PortalMSFDemo.wsum_ge_three
#print axioms DLMST.PortalMSFDemo.parent_msf_not_portal
#print axioms DLMST.PortalMSFDemo.not_fixed_endpoints

/-! ### 第139批：PortalFixed（不动点条件在无自环图上不可满足） -/

#print axioms DLMST.portal_self_of_eq
#print axioms DLMST.portal_ne_self
#print axioms DLMST.fixed_condition_imp_empty
#print axioms DLMST.not_fixed_of_loopfree
#print axioms DLMST.StepData.not_fixed
#print axioms DLMST.PortalFixedDemo.GT_loopfree
#print axioms DLMST.PortalFixedDemo.GT_portal_ne_self
#print axioms DLMST.PortalFixedDemo.not_fixed_endpoints'
#print axioms DLMST.loop_hfix
#print axioms DLMST.loop_demo_iff

/-! ### 第140批：ContractDisplayStop（§4 显示的停机形式，激活假设可满足） -/

#print axioms DLMST.four_mul_lvlVerts_succ_le_bd
#print axioms DLMST.lvlVerts_card_le_one_of_le_pow_bd
#print axioms DLMST.three_mul_sum_lvlForest_le_bd
#print axioms DLMST.answer_card_le_third_bd
#print axioms DLMST.contractDisplay_stop
#print axioms DLMST.contractDisplay_stop_of_pow
#print axioms DLMST.contractDisplay_stop_wsum_lvl
#print axioms DLMST.contractDisplay_stop_work
#print axioms DLMST.DisplayStopDemo.loop_hact
#print axioms DLMST.DisplayStopDemo.loop_hstop
#print axioms DLMST.DisplayStopDemo.loop_display
#print axioms DLMST.DisplayStopDemo.loop_msf
#print axioms DLMST.DisplayStopDemo.loop_bound

/-! ### 第141批：ActivationBd（停机深度以下由连通性推出激活） -/

#print axioms DLMST.tower_hact_bd_of_lvl_connOn
#print axioms DLMST.lvl_connOn_bd_of_root_conn
#print axioms DLMST.tower_hact_bd_of_root_conn
#print axioms DLMST.contractDisplay_stop_conn
#print axioms DLMST.contractDisplay_stop_conn_of_pow
#print axioms DLMST.tower_msf_of_stop_conn
#print axioms DLMST.ActivationBdDemo.G4_conn_root
#print axioms DLMST.ActivationBdDemo.G4_compOn_pair
#print axioms DLMST.ActivationBdDemo.G4_compCountOn_pair
#print axioms DLMST.ActivationBdDemo.G4_hc
#print axioms DLMST.ActivationBdDemo.G4_display_conn
#print axioms DLMST.ActivationBdDemo.G4_display_conn_msf
#print axioms DLMST.ActivationBdDemo.G4_display_conn_bound
#print axioms DLMST.ActivationBdDemo.G4_work

/-! ### 第142批：MinDepth（非退化前提只取自第一相） -/

#print axioms DLMST.compCountOn_le_of_subset
#print axioms DLMST.hc_of_phase1
#print axioms DLMST.two_le_lvlVerts_card_of_phase1
#print axioms DLMST.contractDisplay_stop_phase1
#print axioms DLMST.contractDisplay_stop_phase1_of_pow
#print axioms DLMST.tower_msf_of_stop_phase1
#print axioms DLMST.MinDepthDemo.G4_hnext
#print axioms DLMST.MinDepthDemo.G4_two_le_card
#print axioms DLMST.MinDepthDemo.G4_display_phase1
#print axioms DLMST.MinDepthDemo.G4_display_phase1_msf

-- 第143批：无边停机（NoEdgeStop）
#print axioms DLMST.isMSFOf_empty_edges
#print axioms DLMST.tower_msf_of_stop_noE
#print axioms DLMST.contractDisplay_stop_noE
#print axioms DLMST.contractDisplay_stop_noE_conn
#print axioms DLMST.NoEdgeStopDemo.G4_lvlE_one_nil
#print axioms DLMST.NoEdgeStopDemo.G4_display_noE
#print axioms DLMST.NoEdgeStopDemo.G4_display_noE_msf

-- 第144批：停机条件析取（StopOr）
#print axioms DLMST.lvlVerts_zero
#print axioms DLMST.lvlE_zero
#print axioms DLMST.tower_msf_of_stop_or
#print axioms DLMST.contractDisplay_stop_or
#print axioms DLMST.contractDisplay_stop_or_conn
#print axioms DLMST.StopOrDemo.flat_hPE
#print axioms DLMST.StopOrDemo.flat_hact
#print axioms DLMST.StopOrDemo.flat_hnoE
#print axioms DLMST.StopOrDemo.flat_not_hstop
#print axioms DLMST.StopOrDemo.flat_display
#print axioms DLMST.StopOrDemo.flat_msf
#print axioms DLMST.StopOrDemo.flat_bound
#print axioms DLMST.StopOrDemo.G4_display_or

-- 第145批：顶层停机接口析取（StopMain）
#print axioms DLMST.msf_card_le_sub_one
#print axioms DLMST.answer_card_le_sub_one_of_stop_or
#print axioms DLMST.mst_main_stop_or
#print axioms DLMST.mst_main_stop_or_three_fourths
#print axioms DLMST.mst_main_stop_noE
#print axioms DLMST.mst_main_stop_noE_three_fourths
#print axioms DLMST.mst_main_stop_or_conn
#print axioms DLMST.mst_main_stop_bottom
#print axioms DLMST.StopMainDemo.main_flat_sub
#print axioms DLMST.StopMainDemo.main_flat_three
#print axioms DLMST.StopMainDemo.main_flat_bottom
#print axioms DLMST.StopMainDemo.main_G4_three
#print axioms DLMST.mst_main_any
#print axioms DLMST.mst_main_any_three_fourths
#print axioms DLMST.StopMainDemo.main_G4_any

-- 第146批：任意底的显示（DisplayBottom）
#print axioms DLMST.answer_card_le_third_bd_add
#print axioms DLMST.contractDisplay_bottom
#print axioms DLMST.contractDisplay_bottom_exists
#print axioms DLMST.contractDisplay_bottom_conn
#print axioms DLMST.contractDisplay_bottom_conn_exists
#print axioms DLMST.mst_main_conn
#print axioms DLMST.mst_main_conn_three_fourths
#print axioms DLMST.DisplayBottomDemo.G4_display_bottom
#print axioms DLMST.DisplayBottomDemo.main_G4_noStop
#print axioms DLMST.DisplayBottomDemo.main_G4_noStop_sub

-- 第147批：跨连的第一相本身就是 MSF（PhaseOneMsf）
#print axioms DLMST.compOn_eq_of_spanning
#print axioms DLMST.compCountOn_eq_one_of_spanning
#print axioms DLMST.card_eq_card_sub_one_of_spanning
#print axioms DLMST.phaseChain_one_msf_of_spanning
#print axioms DLMST.tower_msf_of_phase1_span
#print axioms DLMST.mst_main_phase1_span
#print axioms DLMST.PhaseOneDemo.phaseIn_edge0
#print axioms DLMST.PhaseOneDemo.phaseChain_edge0
#print axioms DLMST.PhaseOneDemo.edge0_span
#print axioms DLMST.PhaseOneDemo.edge0_hPE
#print axioms DLMST.PhaseOneDemo.edge0_msf
#print axioms DLMST.PhaseOneDemo.G4_hspan_one
#print axioms DLMST.PhaseOneDemo.G4_phase1_tower
#print axioms DLMST.PhaseOneDemo.G4_phase1_main

-- 第148批：塔自选停机深度（PhaseStopFind）
#print axioms DLMST.spans_iff_compCountOn_eq_one
#print axioms DLMST.two_le_compCountOn_of_not_spans
#print axioms DLMST.mst_main_phase1_find
#print axioms DLMST.contractDisplay_phase1_find
#print axioms DLMST.PhaseStopFindDemo.G4_spanEx
#print axioms DLMST.PhaseStopFindDemo.G4_find
#print axioms DLMST.PhaseStopFindDemo.G4_display_find

-- 第149批：相位链终止性推出无前提停机塔（Termination）
#print axioms DLMST.spans_of_card_le_one
#print axioms DLMST.spans_phaseChain_exists
#print axioms DLMST.mst_main_terminate
#print axioms DLMST.contractDisplay_terminate
#print axioms DLMST.TerminationDemo.G4_terminate
#print axioms DLMST.TerminationDemo.G4_display_terminate

-- 第150批：有界停机深度的完整 §4 包（TerminateCount）
#print axioms DLMST.spans_phaseChain_exists_le
#print axioms DLMST.stopData
#print axioms DLMST.termination_package
#print axioms DLMST.TerminateCountDemo.G4_stopData

-- 第151批：答案是生成树（SpanningTree）
#print axioms DLMST.conn_of_spanningForest
#print axioms DLMST.card_eq_card_sub_one_of_isMSFOf_conn
#print axioms DLMST.mst_terminate_tree
#print axioms DLMST.mst_terminate_three
#print axioms DLMST.stopData_card
#print axioms DLMST.SpanningTreeDemo.G4_tree
#print axioms DLMST.SpanningTreeDemo.G4_three

-- 第152批：算法的闭式封装（Algorithm）
#print axioms DLMST.stopEx
#print axioms DLMST.stopIndex_le
#print axioms DLMST.stopIndex_spans
#print axioms DLMST.answerMST_isMSFOf
#print axioms DLMST.answerMST_card
#print axioms DLMST.answerMST_three
#print axioms DLMST.AlgorithmDemo.G4_answer_msf
#print axioms DLMST.AlgorithmDemo.G4_answer_card
#print axioms DLMST.AlgorithmDemo.G4_answer_three

-- 第153批：子返回是门户连通（PortalChild）
#print axioms DLMST.belowLe_portalGraph
#print axioms DLMST.conn_of_portalConn
#print axioms DLMST.conn_of_childReturn
#print axioms DLMST.StepDataP.conn
#print axioms DLMST.StepDataP.hpref
#print axioms DLMST.StepDataP.step_error
#print axioms DLMST.StepDataP.badFor
#print axioms DLMST.DriverCall.badFor_of_stepsOnP
#print axioms DLMST.DriverCall.evidenceOn_of_stepsP
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_stepsP
#print axioms DLMST.PortalChildDemo.demo_childReturn
#print axioms DLMST.PortalChildDemo.demo_childReturn_direct

-- 第154批：算法对象的量化规格（AlgorithmWork）
#print axioms DLMST.stopIndex_hnext
#print axioms DLMST.stopIndex_hact
#print axioms DLMST.stopIndex_work
#print axioms DLMST.stopIndex_work_stopDepth
#print axioms DLMST.stopIndex_count
#print axioms DLMST.stopIndex_pow_le
#print axioms DLMST.stopIndex_le_log
#print axioms DLMST.answerMST_spec_work
#print axioms DLMST.AlgorithmWorkDemo.G4_work
#print axioms DLMST.AlgorithmWorkDemo.G4_pow

-- 第155批：§4 的答案作为 §3.6 的一个调用（RootCall）
#print axioms DLMST.IsMSFOf.supported_of_mem
#print axioms DLMST.IsMSFOf.unsupp_inter_eq_empty
#print axioms DLMST.RootCall.ofAnswer
#print axioms DLMST.RootCall.ofAnswer_U
#print axioms DLMST.RootCall.ofAnswer_kidE_sum
#print axioms DLMST.RootCall.ofAnswer_partition
#print axioms DLMST.RootCall.two_mul_cardE_ge_cardP
#print axioms DLMST.RootCall.ofAnswer_display
#print axioms DLMST.RootCall.ofAnswer_display'
#print axioms DLMST.RootCall.Demo.G4_U
#print axioms DLMST.RootCall.Demo.G4_display

-- 第156批：G4 的停机深度恰为 1（DepthOne）
#print axioms DLMST.stopIndex_le_of_spans
#print axioms DLMST.stopIndex_eq_iff
#print axioms DLMST.StopIndexOne.G4_not_span_zero
#print axioms DLMST.StopIndexOne.G4_stopIndex
#print axioms DLMST.StopIndexOne.G4_stopIndex_ne_zero
#print axioms DLMST.StopIndexOne.G4_lvlVerts_one_card
#print axioms DLMST.StopIndexOne.G4_answer_univ
#print axioms DLMST.StopIndexOne.G4_answer_at_one

-- 第157批：Theorem 1.1 的规格层陈述（Theorem11）
#print axioms DLMST.isSpanningForest_univ_iff
#print axioms DLMST.univ_hPE
#print axioms DLMST.univ_hP
#print axioms DLMST.answerMST_wsum_eq
#print axioms DLMST.IsMSFOf.isMSF_of_univ
#print axioms DLMST.exists_kruskal_msf
#print axioms DLMST.mst_theorem_1_1
#print axioms DLMST.Theorem11Demo.G4_answer_isMSF
#print axioms DLMST.Theorem11Demo.G4_wsum_eq_kruskal

-- 第158批：步数据改由子连通性构造（StepsConn）
#print axioms DLMST.StepData.ofPortalConn
#print axioms DLMST.StepData.portalConn
#print axioms DLMST.DriverCall.stepOfPortalConn
#print axioms DLMST.DriverCall.badFor_of_portalObligations
#print axioms DLMST.DriverCall.evidenceOn_of_portalObligations
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_portalObligations

-- 第159批：子几何压缩为单一阈值条件（StepsConnW）
#print axioms DLMST.StepData.ofPortalConnW
#print axioms DLMST.DriverCall.stepOfPortalConnW
#print axioms DLMST.DriverCall.badFor_of_portalConnW
#print axioms DLMST.DriverCall.evidenceOn_of_portalConnW
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_portalConnW

-- 第160批：Theorem 1.1 在 G4 上的求值（Theorem11G4）
#print axioms DLMST.Theorem11Demo.G4_conn
#print axioms DLMST.Theorem11Demo.G4_msf
#print axioms DLMST.Theorem11Demo.G4_card_eq
#print axioms DLMST.Theorem11Demo.G4_card_three
#print axioms DLMST.Theorem11Demo.G4_three
#print axioms DLMST.Theorem11Demo.G4_stopIndex_le
#print axioms DLMST.Theorem11Demo.G4_pow_le
#print axioms DLMST.Theorem11Demo.G4_work_bound
#print axioms DLMST.Theorem11Demo.G4_stopIndex_le_two

-- 第161批：任意两个 MSF 等权（MsfUnique）
#print axioms DLMST.IsMSF.wsum_eq
#print axioms DLMST.IsMSFOf.wsum_antisymm
#print axioms DLMST.IsMSFOf.wsum_eq_msf
#print axioms DLMST.msf_wsum_unique
#print axioms DLMST.IsMSF.le_wsum
#print axioms DLMST.MsfUniqueDemo.G4_two_msfs_eq
#print axioms DLMST.MsfUniqueDemo.G4_answer_wsum_unique

-- 第162批：Theorem 1.1 在 §2 绝对谓词下（Theorem11Abs）
#print axioms DLMST.answerMST_isMSF
#print axioms DLMST.answerMST_isSpanningForest
#print axioms DLMST.answerMST_le_wsum
#print axioms DLMST.answerMST_eq_kruskal
#print axioms DLMST.answerMST_card_abs
#print axioms DLMST.Theorem11Demo.G4_answer_isMSF_abs
#print axioms DLMST.Theorem11Demo.G4_answer_le_every

-- 第163批：§3.2 门户选择在真实批次对象上的实例（PortalProv）
#print axioms DLMST.sv_card_ge
#print axioms DLMST.sv_portal_bound
#print axioms DLMST.exists_cnd_of_portals

-- 第164批：§3.2 辐条与 Lemma 3.2 的批量级组装（SpokeProv）
#print axioms DLMST.cndOf_mem
#print axioms DLMST.cndOf_other_mem
#print axioms DLMST.cndOf_incident
#print axioms DLMST.spokeSpecOfCover
#print axioms DLMST.exists_spokeSpec_of_portals
#print axioms DLMST.lemma_3_2_counts
#print axioms DLMST.exists_spoke_dichotomy

-- 第165批：真实选择上的门户界与 §3.6 层顶点衰减（PortalSel）
#print axioms DLMST.declared_card_selAt
#print axioms DLMST.level_child_bound_selAt
#print axioms DLMST.child_vertices_le
#print axioms DLMST.level_decay_selAt
#print axioms DLMST.demo_G4_level

-- 第166批：Lemma 3.2 的前提可满足与权重优先边序（WeightOrder）
#print axioms DLMST.wkey_injective
#print axioms DLMST.weightOrder_le_iff
#print axioms DLMST.wkey_le_iff
#print axioms DLMST.weightOrder_weight_le
#print axioms DLMST.weightOrder_orderedByWeight
#print axioms DLMST.exists_orderedByWeight
#print axioms DLMST.orderedByWeight_of_order_eq
#print axioms DLMST.weightOrder_wOrd_iff
#print axioms DLMST.G4_orderedByWeight

-- 第167批：Lemma 3.2 在真实选择 selAt 上（Lemma32Sel）
#print axioms DLMST.lemma_3_2_counts_selAt
#print axioms DLMST.exists_spoke_dichotomy_selAt
#print axioms DLMST.lemma_3_2_selAt
#print axioms DLMST.demo_G4_lemma32

-- 第168批：§3.2 辐条更新（新旧取轻）只改善投影界（SpokeUpd）
#print axioms DLMST.spokeUpd_weight_le_cnd
#print axioms DLMST.spokeUpd_incident
#print axioms DLMST.pmax_spokeUpd_le
#print axioms DLMST.exists_spoke_dichotomy_upd
#print axioms DLMST.exists_spoke_dichotomy_upd_selAt
#print axioms DLMST.demo_G4_spokeUpd

-- 第169批：选择序列 sortReps 与截断 selAt 的结构性质（SelProp）
#print axioms DLMST.sortReps_sorted
#print axioms DLMST.sortReps_toFinset
#print axioms DLMST.selAt_mono
#print axioms DLMST.selAt_sub_repsAt
#print axioms DLMST.selAt_sub_Bv
#print axioms DLMST.selAt_eq_repsAt_of_card_le
#print axioms DLMST.card_selAt
#print axioms DLMST.demo_G4_selAt_zero

-- 第170批：Lemma 3.3 搜索的主轴——第 k 轻代表（SelPivot）
#print axioms DLMST.length_sortReps
#print axioms DLMST.mem_selAt_iff_idxOf_lt
#print axioms DLMST.pivot_mem
#print axioms DLMST.selAt_lt_pivot
#print axioms DLMST.pivot_le_of_not_mem
#print axioms DLMST.mem_selAt_iff_lt_pivot
#print axioms DLMST.pivot_not_mem_selAt
#print axioms DLMST.card_lt_pivot

-- 第171批：Claim 3.12 与 Lemma 3.10 合流——抽样集大小的具体界（SamplingCount）
#print axioms DLMST.claim312_of_log_le
#print axioms DLMST.historyLogBound
#print axioms DLMST.historyLogBound_nonneg
#print axioms DLMST.prefVec
#print axioms DLMST.claim312_histories
#print axioms DLMST.claim312_histories_real

-- 第172批：驱动历史在计数域内——LegalOn ⇒ Legal 与抽样界家族（DriverLegal）
#print axioms DLMST.legalOn_legal
#print axioms DLMST.driver_legal
#print axioms DLMST.claim312_driverHistories
#print axioms DLMST.claim312_driverFamily

-- 第173批：辐条沿候选表的折叠——不增性与稳定（SpokeFold）
#print axioms DLMST.foldSpoke_single
#print axioms DLMST.foldSpoke_append
#print axioms DLMST.foldSpoke_incident
#print axioms DLMST.foldSpoke_weight_le
#print axioms DLMST.foldSpoke_weight_le_cand
#print axioms DLMST.foldSpoke_weight_eq_of_all_ge
#print axioms DLMST.demo_G4_foldSpoke

-- 第174批：冻结批次下的折叠幂等（SpokeIdem）
#print axioms DLMST.spokeUpd_idem
#print axioms DLMST.foldSpoke_eq_of_forall_eq
#print axioms DLMST.foldSpoke_replicate
#print axioms DLMST.foldSpoke_ofFn_of_const
#print axioms DLMST.demo_G4_foldSpoke_replicate

-- 第175批：真实驱动的块内折叠——冻结批次只更新一次（DriverFold）
#print axioms DLMST.history_spoke_spokeOf
#print axioms DLMST.history_spoke_eq_table
#print axioms DLMST.history_spoke_eq_of_batch_eq
#print axioms DLMST.foldSpoke_cand_block_of_frozen
#print axioms DLMST.foldSpoke_history_block_of_frozen
#print axioms DLMST.DriverFoldDemo.callPar2_fold_block

-- 第176批：Kruskal 前缀是所扫边集的生成森林（KruskalSpan）
#print axioms DLMST.K_sub_toFinset
#print axioms DLMST.K_conn_of_mem
#print axioms DLMST.isForest_K_empty
#print axioms DLMST.isSpanningForestOf_K
#print axioms DLMST.preF_eq_K_flat
#print axioms DLMST.isSpanningForestOf_preF
#print axioms DLMST.demo_G4_K_spanning
#print axioms DLMST.demo_G4_preF_spanning

-- 第177批：相对 Kruskal——排序扫描的输出是所扫边集的 MSF（KruskalMsfOf）
#print axioms DLMST.kruskal_stepOf
#print axioms DLMST.kruskal_invOf
#print axioms DLMST.isMSFOf_K
#print axioms DLMST.exists_isMSFOf_K
#print axioms DLMST.demo_G4_isMSFOf_K

-- 第178批：逐轮扫描的拼接——权重分带 ⟹ 整段有序 ⟹ 所扫边集的 MSF（KruskalBanded）
#print axioms DLMST.Sorted.nil
#print axioms DLMST.Sorted.head_le
#print axioms DLMST.Sorted.tail
#print axioms DLMST.Sorted.append
#print axioms DLMST.Sorted.flatMap_range
#print axioms DLMST.isMSFOf_preF_sorted
#print axioms DLMST.isMSFOf_preF_single
#print axioms DLMST.sorted_G4_012
#print axioms DLMST.demo_G4_preF_single

-- 第179批：阈值分带——轮间的权重次序由窗口给出（KruskalThreshold）
#print axioms DLMST.hband_of_threshold
#print axioms DLMST.isMSFOf_preF_threshold
#print axioms DLMST.demo_G4_threshold
#print axioms DLMST.scG4T_round
#print axioms DLMST.scG4T_θ_mono
#print axioms DLMST.scG4T_lo
#print axioms DLMST.scG4T_hi

-- 第180批：Algorithm 1 的轮更新 = 跨带续扫（KruskalRound）
#print axioms DLMST.roundUpdate_eq
#print axioms DLMST.roundUpdate_mono
#print axioms DLMST.roundUpdate_forest
#print axioms DLMST.roundUpdate_MSFOf
#print axioms DLMST.roundUpdate_threshold
#print axioms DLMST.demo_G4_round

-- 第181批：Kruskal 输出权重与排序取舍无关（KruskalUnique）
#print axioms DLMST.IsMSFOf.wsum_le
#print axioms DLMST.IsMSFOf.wsum_antisymm
#print axioms DLMST.K_wsum_eq_of_sorted
#print axioms DLMST.sorted_G4_102
#print axioms DLMST.demo_G4_listing_indep

-- 第182批：森林为所扫边集作保（KruskalCertify）
#print axioms DLMST.K_supported_of_mem
#print axioms DLMST.preF_supported_of_scanned
#print axioms DLMST.preF_supported_of_threshold
#print axioms DLMST.batch_supported_of_round
#print axioms DLMST.unsupp_inter_scanned_empty
#print axioms DLMST.unsupp_inter_round_empty
#print axioms DLMST.demo_G4_supported
#print axioms DLMST.demo_G4_unsupp_inter_empty

-- 第183批：未支持边只在未扫处（KruskalUnsupp）
#print axioms DLMST.preF_supported_mono
#print axioms DLMST.preF_supported_of_scanned_le
#print axioms DLMST.unsupp_subset_compl
#print axioms DLMST.card_unsupp_le
#print axioms DLMST.unsupp_eq_empty_of_scanned_univ
#print axioms DLMST.demo_G4_unsupp_empty

-- 第184批：轮更新只动 F ∪ D 的边（KruskalRoundSup）
#print axioms DLMST.step_subset_insert
#print axioms DLMST.K_sub_union
#print axioms DLMST.preF_subset_scanned
#print axioms DLMST.scannedUpTo_mono
#print axioms DLMST.roundUpdate_subset
#print axioms DLMST.batch_subset_scanned_succ
#print axioms DLMST.roundUpdate_spanning
#print axioms DLMST.demo_G4_round_spanning

-- 第185批：Kruskal 森林自带全图证书（KruskalRoot）
#print axioms DLMST.unsupp_eq_empty_iff
#print axioms DLMST.K_unsupp_empty
#print axioms DLMST.kruskal_self_certifying
#print axioms DLMST.exists_msf_unsupp_empty
#print axioms DLMST.demo_G4_root_certificate

-- 第186批：Kruskal 扫描幂等（KruskalIdem）
#print axioms DLMST.K_idem
#print axioms DLMST.K_idem_empty
#print axioms DLMST.preF_rescan
#print axioms DLMST.roundUpdate_idem
#print axioms DLMST.demo_G4_idem

-- 第187批：吸收已支持的边（KruskalAbsorb）
#print axioms DLMST.K_absorb
#print axioms DLMST.K_absorb_of_mem_or_conn
#print axioms DLMST.K_absorb_subset
#print axioms DLMST.preF_absorb_of_subset
#print axioms DLMST.batch_absorb
#print axioms DLMST.demo_G4_absorb

-- 第188批：轻边分量一致——支持的等价（KruskalBelow）
#print axioms DLMST.belowLe_subset_of_subset
#print axioms DLMST.belowLe_conn_mono
#print axioms DLMST.IsMSFOf.below_span_iff
#print axioms DLMST.IsMSFOf.supported_iff
#print axioms DLMST.preF_supported_iff
#print axioms DLMST.K_supported_iff
#print axioms DLMST.demo_G4_supported_iff

-- 第189批：MSF(G[F ∪ D]) 的最优性（KruskalUnion）
#print axioms DLMST.conn_of_conn_of_mem
#print axioms DLMST.IsMSFOf.of_union
#print axioms DLMST.scannedUpTo_succ
#print axioms DLMST.roundUpdate_paper
#print axioms DLMST.demo_G4_round_paper

-- 第190批：扫描过程的端到端装配（KruskalProcess）
#print axioms DLMST.scannedUpTo_zero
#print axioms DLMST.scan_msf_of_scanned_univ
#print axioms DLMST.scan_unsupp_empty_of_scanned_univ
#print axioms DLMST.scan_process
#print axioms DLMST.scannedUpTo_scG4T_one
#print axioms DLMST.demo_G4_process

-- 第191批：MSF(G[F ∪ D]) 与 MSF(G[S ∪ D]) 同权（KruskalWeight）
#print axioms DLMST.roundUpdate_msf_weight_eq
#print axioms DLMST.roundUpdate_msf_weight_le
#print axioms DLMST.msf_weight_eq_of_union
#print axioms DLMST.terminal_msf_weight_eq
#print axioms DLMST.demo_G4_weight_eq
#print axioms DLMST.demo_G4_terminal_weight

-- 第192批：§4 答案与 §3 扫描/Kruskal 同权（AnswerScan）
#print axioms DLMST.answerMST_wsum_eq_rel
#print axioms DLMST.answerMST_wsum_eq_scan
#print axioms DLMST.answerMST_wsum_eq_kruskal
#print axioms DLMST.scan_wsum_eq_kruskal
#print axioms DLMST.demo_G4_answer_scan

-- 第193批：驱动的轮次接上扫描过程（ScanBridge）
#print axioms DLMST.sorted_of_pairwise_le
#print axioms DLMST.scanOfSlot_sorted
#print axioms DLMST.hband_of_slot_mono
#print axioms DLMST.scannedUpTo_scanOfSlot
#print axioms DLMST.scanOfSlot_process
#print axioms DLMST.G4_hord
#print axioms DLMST.demo_G4_slot_process

-- 第194批：调度存在性——按权排名作槽（RankSlot）
#print axioms DLMST.rankSlot
#print axioms DLMST.rankSlot_mono
#print axioms DLMST.exists_slot_mono
#print axioms DLMST.exists_scanOfSlot_process
#print axioms DLMST.demo_G4_exists_schedule

-- 第一百九十五批：环境序前提 hord 的消除（CanonOrder）
#print axioms DLMST.scanCanon
#print axioms DLMST.preFCanon
#print axioms DLMST.answerCanon
#print axioms DLMST.rankSlotCanon
#print axioms DLMST.canon_hord
#print axioms DLMST.canon_scanCanon_sorted
#print axioms DLMST.canon_rank_process
#print axioms DLMST.canon_answer_eq_scan
#print axioms DLMST.exists_answer_eq_scan
#print axioms DLMST.demo_G4_answer_eq_scan

-- 第一百九十六批：论文形状的阈值窗口槽（WindowSlot）
#print axioms DLMST.windowSlot
#print axioms DLMST.windowSlot_lt
#print axioms DLMST.windowSlot_le_of_lt
#print axioms DLMST.windowSlot_mono
#print axioms DLMST.window_process
#print axioms DLMST.weight_lt_sum_abs_add_one
#print axioms DLMST.exists_window_process
#print axioms DLMST.demo_G4_window_process

-- 第一百九十七批：窗口扫描的输出形状（ScanTree）
#print axioms DLMST.window_scan_full
#print axioms DLMST.demo_G4_window_tree

-- 第一百九十八批：扫描每条边恰好一次（ScanOnce）
#print axioms DLMST.list_toFinset_flatMap
#print axioms DLMST.scanOfSlot_toFinset_eq
#print axioms DLMST.scanOfSlot_toFinset_disjoint
#print axioms DLMST.scan_reads_total
#print axioms DLMST.scannedUpTo_card_scanOfSlot
#print axioms DLMST.demo_G4_scan_reads

-- 第一百九十九批：θ·2ᵏ 几何窗口（GeomWindow）
#print axioms DLMST.geomHi_mono
#print axioms DLMST.geomHi_cov
#print axioms DLMST.scan_full_of_window
#print axioms DLMST.geom_window_full
#print axioms DLMST.demo_G4_geom_window

-- 第二百批：hmsf 用点隔离与门户侧重述（PortalClaim）
#print axioms DLMST.IsMSFOf.spansBelow
#print axioms DLMST.conn_of_lift_spans
#print axioms DLMST.claim_3_6_spans
#print axioms DLMST.claim_3_6_of_portalConn
#print axioms DLMST.PortalClaimDemo.demo_portal_premise
#print axioms DLMST.PortalClaimDemo.demo_claim_spans

-- 第二百零一批：SpansBelow 的传递与弱前提版（SpanTransport）
#print axioms DLMST.SpansBelow.refl
#print axioms DLMST.SpansBelow.trans
#print axioms DLMST.spansBelow_iff_of_subset
#print axioms DLMST.supported_of_pE_le_spans
#print axioms DLMST.pE_gt_of_unsupp_spans
#print axioms DLMST.SpanTransportDemo.demo_stepW_spans
#print axioms DLMST.SpanTransportDemo.demo_pE_gt

-- 第二百零二批：返回路径取自子森林（ChildReturn）
#print axioms DLMST.liftsLe_of_childMSF
#print axioms DLMST.conn_of_walk_portals
#print axioms DLMST.claim_3_6_childMSF
#print axioms DLMST.ChildReturnDemo.demo_lift_from_child
#print axioms DLMST.ChildReturnDemo.demo_claim_childMSF

-- 第203批：窗口计数（WindowCount）
#print axioms DLMST.exists_dense_fiber
#print axioms DLMST.exists_dense_window
#print axioms DLMST.WindowCountDemo.demo_G4_dense
#print axioms DLMST.WindowCountDemo.demo_G4_dense_concrete

-- 第204批：稠密窗口的成品形态（WindowMax）
#print axioms DLMST.exists_dense_windowSlot
#print axioms DLMST.card_le_sq_mul_sup
#print axioms DLMST.WindowMaxDemo.hcovG4
#print axioms DLMST.WindowMaxDemo.demo_G4_denseSlot
#print axioms DLMST.WindowMaxDemo.demo_G4_sup

-- 第205批：子证书闭合父边 / 不支持推回子实例（ChildTrigger）
#print axioms DLMST.supported_of_childConn
#print axioms DLMST.not_childConn_of_unsupp
#print axioms DLMST.pE_gt_of_unsupp_of_childConn
#print axioms DLMST.not_childConn_of_unsupp_pE

-- 第206批：递归触发的机检见证（ChildTriggerDemo）
#print axioms DLMST.conn_eq_of_loop_only
#print axioms DLMST.ChildTriggerDemo.demo_portal_ne
#print axioms DLMST.ChildTriggerDemo.demo_hsp
#print axioms DLMST.ChildTriggerDemo.demo_hσS
#print axioms DLMST.ChildTriggerDemo.demo_hσB
#print axioms DLMST.ChildTriggerDemo.demo_unsupp
#print axioms DLMST.ChildTriggerDemo.demo_trigger

-- 第207批：从子证书构造提升链（ChildConnW / ChildConnWDemo）
#print axioms DLMST.liftsLe_of_childConnW
#print axioms DLMST.claim_3_6_childConnW
#print axioms DLMST.supported_of_childConnW
#print axioms DLMST.not_childConn_of_unsuppW
#print axioms DLMST.ChildConnWDemo.hspP
#print axioms DLMST.ChildConnWDemo.hσSP
#print axioms DLMST.ChildConnWDemo.hspokeWP
#print axioms DLMST.ChildConnWDemo.hpP
#print axioms DLMST.ChildConnWDemo.portalP_zero
#print axioms DLMST.ChildConnWDemo.portalP_one
#print axioms DLMST.ChildConnWDemo.portalP_three
#print axioms DLMST.ChildConnWDemo.hconnP
#print axioms DLMST.ChildConnWDemo.demo_supported_W
#print axioms DLMST.ChildConnWDemo.demo_liftW
#print axioms DLMST.ChildConnWDemo.hspokeW_loop
#print axioms DLMST.ChildConnWDemo.hpP_loop
#print axioms DLMST.ChildConnWDemo.demo_triggerW

-- 第208批：StepData 的 es/hlift 由子证书组装（StepChild）
#print axioms DLMST.StepData.ofChildConn
#print axioms DLMST.StepData.ofChildConnNoMSF
#print axioms DLMST.ChildCerts.toStep
#print axioms DLMST.DriverCall.badFor_of_childCerts
#print axioms DLMST.DriverCall.evidenceOn_of_childCerts
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_childCerts

-- 第209批：孩子证书 + 几何三条的端到端义务（ChildObligations）
#print axioms DLMST.DriverCall.StepData.ofChildObligations
#print axioms DLMST.DriverCall.badFor_of_childObligations
#print axioms DLMST.DriverCall.badFor_of_childObligations_geom
#print axioms DLMST.DriverCall.evidenceOn_of_childObligations_geom
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_childObligations_geom

-- 第210批：审计 _geom 前提组（ChildAudit）
#print axioms DLMST.supported_of_childCert
#print axioms DLMST.DriverCall.childObligations_geom_supported
#print axioms DLMST.DriverCall.childObligations_geom_all_supported
#print axioms DLMST.DriverCall.childObligations_geom_U_eq_empty

-- 第211批：非空路线的端到端封装（ChildRoute）
#print axioms DLMST.DriverCall.badFor_of_childObligations_next
#print axioms DLMST.DriverCall.evidenceOn_of_childObligations_next
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_childObligations_next

-- 第212批：逐 T 孩子证书（ChildConnT）+ 一般分支见证（ChildConnTDemo）
#print axioms DLMST.LiftsLe.of_portalPathOn
#print axioms DLMST.liftsLe_of_childConnT
#print axioms DLMST.StepData.ofChildConnT
#print axioms DLMST.hT_W
#print axioms DLMST.hconn_W
#print axioms DLMST.hspT_W
#print axioms DLMST.hspokeW_fails_W
#print axioms DLMST.stepWT_hlift
#print axioms DLMST.stepWT_es_sub
#print axioms DLMST.stepWT_badFor

-- 第213批：驱动级逐 T 孩子证书（ChildRouteT）
#print axioms DLMST.hspT_of_hspokeW
#print axioms DLMST.DriverCall.StepData.ofChildObligationsT
#print axioms DLMST.DriverCall.badFor_of_childObligationsT
#print axioms DLMST.DriverCall.badFor_of_childObligationsT_next
#print axioms DLMST.DriverCall.evidenceOn_of_childObligationsT_next
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_childObligationsT_next

-- 第214批：逐 T 孩子证书在真实驱动上的非空实例化（DriverGeneralT）
#print axioms DLMST.DriverGeneral.pgGG_zero
#print axioms DLMST.DriverGeneral.forest_T0
#print axioms DLMST.DriverGeneral.span_T0
#print axioms DLMST.DriverGeneral.min_T0
#print axioms DLMST.DriverGeneral.hT0GG
#print axioms DLMST.DriverGeneral.hconnGG
#print axioms DLMST.DriverGeneral.hspT0GG
#print axioms DLMST.DriverGeneral.hσS0
#print axioms DLMST.DriverGeneral.hspokeS_fails_GG
#print axioms DLMST.DriverGeneral.hT0S
#print axioms DLMST.DriverGeneral.hconnS
#print axioms DLMST.DriverGeneral.hspTS
#print axioms DLMST.DriverGeneral.hσSS
#print axioms DLMST.DriverGeneral.stepGGT
#print axioms DLMST.DriverGeneral.stepGGT_es_sub
#print axioms DLMST.DriverGeneral.stepGGT_badFor

-- 第215批：callGG 上返回链的形状（DriverReturn）
#print axioms DLMST.DriverGeneral.portalGG_src2
#print axioms DLMST.DriverGeneral.portalGG_dst2
#print axioms DLMST.DriverGeneral.liftsLe_eq_of_nil
#print axioms DLMST.DriverGeneral.stepGGT_es_ne_nil
#print axioms DLMST.DriverGeneral.stepGGT_es_shape
#print axioms DLMST.DriverGeneral.liftsLeGG_explicit

-- 第216批：返回证书的语义落地（DriverConn）
#print axioms DLMST.DriverGeneral.S_filter_GG
#print axioms DLMST.DriverGeneral.liftsLeGG_conn
#print axioms DLMST.DriverGeneral.stepGGT_lift_conn
#print axioms DLMST.DriverGeneral.liftsLeGG_conn'

-- 第217批：门户侧接口在真实驱动上的求值与不真（DriverPortal）
#print axioms DLMST.DriverGeneral.pE_spoke_two
#print axioms DLMST.DriverGeneral.maxW_GG
#print axioms DLMST.DriverGeneral.hinc_GG
#print axioms DLMST.DriverGeneral.portalGG_zero_src
#print axioms DLMST.DriverGeneral.portalGG_zero_dst
#print axioms DLMST.DriverGeneral.connReturnGG
#print axioms DLMST.DriverGeneral.connReturnGG_200
#print axioms DLMST.DriverGeneral.no_StepDataP_GG
#print axioms DLMST.DriverGeneral.stepGGT_parent_exists

-- 第218批：`StepDataP` 的首个居留者（DriverSatisfy）
#print axioms DLMST.PortalChildDemo.belowLe_GC_empty
#print axioms DLMST.PortalChildDemo.not_prefFindC
#print axioms DLMST.PortalChildDemo.not_prefFindC_all
#print axioms DLMST.PortalChildDemo.HC_consistent
#print axioms DLMST.PortalChildDemo.demoP_conn
#print axioms DLMST.PortalChildDemo.demoP_supported

-- 第219批：`StepDataP` 在 `callGG` 上处处为空（DriverPortalAll）
#print axioms DLMST.DriverGeneral.σGG_not_mem_F
#print axioms DLMST.DriverGeneral.no_StepDataP_all

-- 第220批：`StepDataP` 的空真边界（StepPVacuous）
#print axioms DLMST.StepDataP.supported
#print axioms DLMST.DriverCall.supported_of_stepsP
#print axioms DLMST.PortalChildDemo.pE_GC_two
#print axioms DLMST.PortalChildDemo.demoP_supported_by_interface

-- 第221批：门户接口的尖锐临界（StepPSharp）
#print axioms DLMST.StepDataP.pE_lt_weight
#print axioms DLMST.DriverCall.pE_lt_of_stepsP
#print axioms DLMST.PortalChildDemo.demoP_pE_lt

-- 第222批：非空真见证——`pE > w(e)` 一侧（StepPWitness）
#print axioms DLMST.belowLe_empty_gen
#print axioms DLMST.conn_of_endpoints_mem
#print axioms DLMST.StepPDemo.portalQ_0
#print axioms DLMST.StepPDemo.portalQ_3
#print axioms DLMST.StepPDemo.maxW_Q
#print axioms DLMST.StepPDemo.QH_consistent
#print axioms DLMST.StepPDemo.not_prefFindQ
#print axioms DLMST.StepPDemo.QH_pref_slot
#print axioms DLMST.StepPDemo.demoQ_hconn'
#print axioms DLMST.StepPDemo.demoQ_conn
#print axioms DLMST.StepPDemo.belowLe_Q
#print axioms DLMST.StepPDemo.demoQ_unsupp
#print axioms DLMST.StepPDemo.demoQ_badFor
#print axioms DLMST.StepPDemo.demoQ_threshold

-- 第223批：门户接口的合成法则（StepPCompose）
#print axioms DLMST.StepDataP.pE_gt_of_unsupp
#print axioms DLMST.StepDataP.unsupp_false_of_hFs
#print axioms DLMST.DriverCall.pE_gt_of_stepsP
#print axioms DLMST.DriverCall.unsupp_false_of_stepsP_hFs
#print axioms DLMST.StepPDemo.demoQ_pE_gt_by_interface
#print axioms DLMST.StepPDemo.demoQ_not_hFs

-- 第224批：门户接口的最终合成（StepPSynthesis）
#print axioms DLMST.StepDataP.supported_of_hFs
#print axioms DLMST.DriverCall.supported_of_stepsP_hFs
#print axioms DLMST.StepPBoundary.exists_supported
#print axioms DLMST.StepPBoundary.exists_unsupp
#print axioms DLMST.StepPBoundary.exists_badFor
#print axioms DLMST.StepPBoundary.boundary_sharp

-- 第225批：hFs 必要性的否定（StepPNecessity）
#print axioms DLMST.PortalChildDemo.HC_not_hFs
#print axioms DLMST.PortalChildDemo.demoP_supported_no_hFs
#print axioms DLMST.StepPBoundary.exists_supported_no_hFs
#print axioms DLMST.StepPBoundary.hFs_independent

-- 第226批：`belowLe` 阈值连通工具（ConnThreshold）
#print axioms DLMST.conn_belowLe_subset
#print axioms DLMST.belowLe_insert
#print axioms DLMST.conn_belowLe_insert
#print axioms DLMST.conn_belowLe_insert_ends
#print axioms DLMST.supported_of_conn_belowLe
#print axioms DLMST.conn_belowLe_empty_iff

-- 第227批：满足 hFs 的 StepDataP 见证（StepPHFs）
#print axioms DLMST.conn_iff_mem_of_step_closed
#print axioms DLMST.StepPHFs.portalZ_0
#print axioms DLMST.StepPHFs.pE_Z
#print axioms DLMST.StepPHFs.belowLe_Z
#print axioms DLMST.StepPHFs.belowLe_Z5
#print axioms DLMST.StepPHFs.not_prefFindZ
#print axioms DLMST.StepPHFs.HZ_pref_slot
#print axioms DLMST.StepPHFs.Z_hconn
#print axioms DLMST.StepPHFs.demoZ_supported
#print axioms DLMST.StepPHFs.exists_hFs

-- 第228批：支持性的割刻画（CutCharacterization）
#print axioms DLMST.not_conn_of_step_closed
#print axioms DLMST.not_supported_of_cut
#print axioms DLMST.exists_cut_of_not_supported
#print axioms DLMST.supported_iff_no_cut
#print axioms DLMST.CutDemo.demoZ_no_cut
#print axioms DLMST.CutDemo.demoQ_cut
#print axioms DLMST.CutDemo.demoQ_cut_explicit
#print axioms DLMST.CutDemo.demoQ_unsupp_by_cut
#print axioms DLMST.CutDemo.cut_sharp

-- 第229批：支持性演算与 StepDataP 层割形式（SupportCalc）
#print axioms DLMST.supported_mono_forest
#print axioms DLMST.supported_of_parallel
#print axioms DLMST.supported_empty_iff
#print axioms DLMST.not_supported_iff_exists_cut
#print axioms DLMST.StepDataP.hconn_mono
#print axioms DLMST.StepDataP.no_cut_of_hFs
#print axioms DLMST.SupportCalcDemo.demoZ_hconn_weakened
#print axioms DLMST.SupportCalcDemo.demoZ_no_cut_by_interface

-- 第230批：hFs 把返回集 C 钉死（StepPCSharp）
#print axioms DLMST.StepPCSharp.mem_C_forced
#print axioms DLMST.StepPCSharp.demoZ_C_forced
#print axioms DLMST.StepPCSharp.demoZ_C_eq
#print axioms DLMST.StepPCSharp.no_alt_C

-- 第231批：C 可换边的见证（StepPFlex）
#print axioms DLMST.StepPFlex.pE_Y
#print axioms DLMST.StepPFlex.belowLeY
#print axioms DLMST.StepPFlex.not_prefFindY
#print axioms DLMST.StepPFlex.Y_hconn1
#print axioms DLMST.StepPFlex.Y_hconn2
#print axioms DLMST.StepPFlex.demoY1_supported
#print axioms DLMST.StepPFlex.demoY2_supported
#print axioms DLMST.StepPFlex.three_C
#print axioms DLMST.StepPFlex.exists_hFs_C_ne_self
#print axioms DLMST.StepPFlex.weight_tuning_opens_C

-- 第232批：GY 上返回集的完全刻画（StepPAnyC）
#print axioms DLMST.StepPAnyC.Y_hCσ_any
#print axioms DLMST.StepPAnyC.Y_hconn_any
#print axioms DLMST.StepPAnyC.demoYC_supported
#print axioms DLMST.StepPAnyC.exists_any_C
#print axioms DLMST.StepPAnyC.Y_C_ne_empty
#print axioms DLMST.StepPAnyC.Y_C_characterization
#print axioms DLMST.StepPAnyC.fifteen_C
#print axioms DLMST.StepPAnyC.demoYC_singletons

-- 第233批：返回集的两条一般规则（StepPReturn）
#print axioms DLMST.StepDataP.mono_C
#print axioms DLMST.StepDataP.C_subset_F
#print axioms DLMST.StepDataP.mono_C_nonempty
#print axioms DLMST.IsMSFOf.self_of_forest
#print axioms DLMST.StepDataP.ofMSF
#print axioms DLMST.StepPReturnDemo.msf_pair_single
#print axioms DLMST.StepPReturnDemo.span_single_of_pair
#print axioms DLMST.StepPReturnDemo.demoY1_MSF_C
#print axioms DLMST.StepPReturnDemo.exists_strict_child
#print axioms DLMST.StepPReturnDemo.demoYC_mono_12

-- 第234批：可实现返回集的清单（StepPCatalog）
#print axioms DLMST.Feasible
#print axioms DLMST.feasible_of_step
#print axioms DLMST.feasible_mono
#print axioms DLMST.CatalogDemo.feasible_GY
#print axioms DLMST.CatalogDemo.feasible_GZ
#print axioms DLMST.CatalogDemo.feasible_GY_card
#print axioms DLMST.CatalogDemo.feasible_GZ_card
#print axioms DLMST.CatalogDemo.feasible_GY_mono
#print axioms DLMST.CatalogDemo.catalog_summary

-- 第235批：返回集钉死的一般判据（StepPPin）
#print axioms DLMST.StepSpokeOK
#print axioms DLMST.StepDataP.stepSpokeOK_of_mem_C
#print axioms DLMST.StepDataP.portals_eq_of_C_eq_empty
#print axioms DLMST.StepDataP.C_nonempty_of_portals_ne
#print axioms DLMST.StepDataP.C_eq_singleton_of_unique
#print axioms DLMST.PinDemo.GZ_spoke_unique
#print axioms DLMST.PinDemo.demoZ_C_eq_of_spoke_unique
#print axioms DLMST.PinDemo.GY_spoke_not_unique
#print axioms DLMST.PinDemo.Y_C_ne_empty_via_pin
#print axioms DLMST.PinDemo.pin_sharp

-- 第236批：MSF 路线严格弱于原接口（StepPMSFSharp）
#print axioms DLMST.StepDataP.msf_route_forest
#print axioms DLMST.MSFSharpDemo.pair_not_forest
#print axioms DLMST.MSFSharpDemo.no_msf_of_pair
#print axioms DLMST.MSFSharpDemo.pair_feasible
#print axioms DLMST.MSFSharpDemo.msf_route_sharp

-- 第237批：GZ 钉死来自 hret 而非门户图（StepPZFree）
#print axioms DLMST.StepPZFree.portalZ_2
#print axioms DLMST.StepPZFree.portalZ_3
#print axioms DLMST.StepPZFree.Z_spoke_weight
#print axioms DLMST.StepPZFree.Z_hCσ_any
#print axioms DLMST.StepPZFree.Z_hconn_any
#print axioms DLMST.StepPZFree.HZ_pref_last
#print axioms DLMST.StepPZFree.demoZC
#print axioms DLMST.StepPZFree.exists_any_CZ
#print axioms DLMST.StepPZFree.Z_C_ne_empty
#print axioms DLMST.StepPZFree.Z_C_characterization
#print axioms DLMST.StepPZFree.Z_card_15
#print axioms DLMST.StepPZFree.Z_hFs_at_first_slot
#print axioms DLMST.StepPZFree.Z_pinned_at_first_slot
#print axioms DLMST.StepPZFree.Z_contrast

-- 第238批：槽位机制的一般形式（StepPLastSlot）
#print axioms DLMST.StepPLastSlot.StepDataP.ofLastSlot
#print axioms DLMST.StepPLastSlot.StepDataP.subset_next_of_first
#print axioms DLMST.StepPLastSlot.LastSlotDemo.demoZC_via_last
#print axioms DLMST.StepPLastSlot.LastSlotDemo.Z_hFs_via_general
#print axioms DLMST.StepPLastSlot.LastSlotDemo.HZ_pref_last_last

-- 第239批：见证图上的判决不变性（StepPVerdict）
#print axioms DLMST.StepPVerdict.Y_supported_of_step
#print axioms DLMST.StepPVerdict.Z_supported_of_step
#print axioms DLMST.StepPVerdict.Y_no_unsupp
#print axioms DLMST.StepPVerdict.Z_no_unsupp
#print axioms DLMST.StepPVerdict.Y_anyC_still_supported
#print axioms DLMST.StepPVerdict.Z_lastslot_still_supported
#print axioms DLMST.StepPVerdict.witness_verdict_invariant

-- 第240批：偏好动作单调性的常备工具（PrefMono）
#print axioms DLMST.PrefMono.prefFind_mono
#print axioms DLMST.PrefMono.prefFind_mono_of_le
#print axioms DLMST.PrefMono.actOf_find_of_le
#print axioms DLMST.PrefMono.monoRow_pref
#print axioms DLMST.PrefMono.PrefMonoDemo.HZ_row_all_project
#print axioms DLMST.PrefMono.PrefMonoDemo.HZ_monoRow

-- 第241批：Fact 2.2／2.3 的逐字形式——割性质与环性质（CutCycleProperty）
#print axioms DLMST.mem_of_cut_least
#print axioms DLMST.exists_msf_mem_of_cut_least
#print axioms DLMST.not_mem_of_cycle_heaviest

-- 第242批：Fact 2.4 的下行半边——MSF 投影到收缩图（ContractionMsfDown）
#print axioms DLMST.isMSFOf_cGraph_of_union

/-! 第 244 批：森林子实例下的返回对（`StepReturnOfForest.lean`） -/
#print axioms DLMST.StepData.ofForestReturn

/-! 第 245 批：门户阈值连通与任意子实例下的返回对（`StepReturnPortal.lean`） -/
#print axioms DLMST.liftsLe_iff_conn_portal
#print axioms DLMST.StepData.portal_conn
#print axioms DLMST.StepData.ofPortalReturn

/-! 第 246 批：驱动层返回打包的前提为空（`DriverReturnAudit.lean`） -/
#print axioms DLMST.DriverCall.history_spoke_adm
#print axioms DLMST.DriverCall.no_returnSet
#print axioms DLMST.DriverCall.forestReturn_shape_false
#print axioms DLMST.DriverCall.spoke_mem_B_not_mem_F

/-! 第 247 批：修正后的返回接口，只把返回的 MSF 放进 `F`（`StepReturnMSF.lean`） -/
#print axioms DLMST.StepData.ofPortalMSF
#print axioms DLMST.DriverCall.PortalStep
#print axioms DLMST.DriverCall.spoke_not_mem_of_sub
#print axioms DLMST.DriverCall.PortalStep.toStepData
#print axioms DLMST.DriverCall.badFor_of_portalSteps
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_portalSteps

/-! 第 248 批：增广史，子返回进入后续轮次森林（`AugHistory.lean`） -/
#print axioms DLMST.History.aug
#print axioms DLMST.History.aug_consistent
#print axioms DLMST.History.aug_forest_le
#print axioms DLMST.History.aug_hret
#print axioms DLMST.History.aug_pref_own
#print axioms DLMST.StepData.ofPortalMSFAug
#print axioms DLMST.DriverCall.PortalStep.toStepDataAug
#print axioms DLMST.DriverCall.badFor_aug

/-! 第 249 批：增广史的几何卫生——`hFsp` 与森林不越界（`AugHygiene.lean`） -/
#print axioms DLMST.History.aug_forest_sub
#print axioms DLMST.History.aug_hFsp
#print axioms DLMST.History.aug_forest_eq_of_sub
#print axioms DLMST.History.aug_forest_isForest
#print axioms DLMST.DriverCall.history_avoids_F
#print axioms DLMST.DriverCall.aug_forest_sub_F
#print axioms DLMST.DriverCall.aug_hFsp
#print axioms DLMST.DriverCall.PortalStep.aug_hFsp
#print axioms DLMST.DriverCall.PortalStep.aug_forest_sub_F

/-! 第 250 批：统一增广史，每轮一份子返回，`hret` 按构造成立（`AugUniform.lean`） -/
#print axioms DLMST.History.augAll
#print axioms DLMST.History.augAll_consistent
#print axioms DLMST.History.augAll_ret_mem
#print axioms DLMST.History.augAll_hret
#print axioms DLMST.History.augAll_forest_sub
#print axioms DLMST.History.augAll_hFsp
#print axioms DLMST.StepData.ofPortalMSFAll

/-! 第 251 批：驱动层的统一增广史，每边端局落在同一历史（`AugDriver.lean`） -/
#print axioms DLMST.DriverCall.augHist
#print axioms DLMST.DriverCall.augHist_consistent
#print axioms DLMST.DriverCall.augHist_hFsp
#print axioms DLMST.DriverCall.augHist_forest_sub_F
#print axioms DLMST.DriverCall.PortalStep.toStepDataAll
#print axioms DLMST.DriverCall.PortalStep.badFor_all
#print axioms DLMST.DriverCall.badFor_of_augSteps

/-! 第 252 批：统一增广史上的 §3.5 计数（`AugCount.lean`） -/
#print axioms DLMST.DriverCall.aug_truth_misOn
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_augSteps

/-! 第 253 批：跨块统一增广史（`AugCross.lean`） -/
#print axioms DLMST.roundIdx_lt_of_val_lt
#print axioms DLMST.History.augCross
#print axioms DLMST.History.augCross_consistent
#print axioms DLMST.History.augCross_ret_mem
#print axioms DLMST.History.augCross_forest_sub
#print axioms DLMST.History.augCross_hFsp
#print axioms DLMST.StepData.ofPortalMSFCross

/-! 第 254 批：驱动层跨块增广史及其 §3.5 计数（`AugCrossDriver.lean`） -/
#print axioms DLMST.DriverCall.augCrossHist
#print axioms DLMST.DriverCall.augCrossHist_consistent
#print axioms DLMST.DriverCall.augCrossHist_hFsp
#print axioms DLMST.DriverCall.augCrossHist_forest_sub_F
#print axioms DLMST.DriverCall.PortalStep.toStepDataCross
#print axioms DLMST.DriverCall.PortalStep.badFor_cross
#print axioms DLMST.DriverCall.badFor_of_crossSteps
#print axioms DLMST.DriverCall.cross_truth_misOn
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_crossSteps

/-! 第 255 批：增广的保守性（`AugConservative.lean`） -/
#print axioms DLMST.History.augAll_empty_forest
#print axioms DLMST.History.augAll_empty_pref
#print axioms DLMST.History.augAll_empty_pref_consistent
#print axioms DLMST.History.augCross_empty_forest
#print axioms DLMST.History.augCross_empty_pref
#print axioms DLMST.History.augCross_empty_pref_consistent
#print axioms DLMST.History.augAll_forest_eq_of_sub
#print axioms DLMST.History.augCross_forest_eq_of_sub

-- Batch 256: AugPreserve
#print axioms DLMST.History.augAll_badFor_empty
#print axioms DLMST.History.augCross_badFor_empty
#print axioms DLMST.History.augAll_lostOn_empty
#print axioms DLMST.History.augCross_lostOn_empty
#print axioms DLMST.DriverCall.augHist_empty_lostOn
#print axioms DLMST.DriverCall.augCrossHist_empty_lostOn

-- Batch 257: AugMono
#print axioms DLMST.History.augAll_forest_mono
#print axioms DLMST.History.augCross_forest_mono
#print axioms DLMST.History.augAll_forest_empty_le
#print axioms DLMST.History.augCross_forest_empty_le
#print axioms DLMST.DriverCall.augHist_forest_mono
#print axioms DLMST.DriverCall.augCrossHist_forest_mono

-- Batch 258: AugMaxRet
#print axioms DLMST.DriverCall.retOf_mem
#print axioms DLMST.DriverCall.retOf_sub_F
#print axioms DLMST.DriverCall.augCrossHist_hFsp_retOf
#print axioms DLMST.DriverCall.augCrossHist_forest_sub_F_retOf
#print axioms DLMST.DriverCall.toStepDataMax
#print axioms DLMST.DriverCall.badFor_of_maxSteps
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps

-- Batch 259: AugMinRet
#print axioms DLMST.DriverCall.retOf_le
#print axioms DLMST.DriverCall.augCrossHist_forest_retOf_le
#print axioms DLMST.DriverCall.retOf_mono

-- Batch 260: AugCausal
#print axioms DLMST.History.augCross_forest_of_empty_before
#print axioms DLMST.History.augCross_pref_of_empty_before
#print axioms DLMST.History.augAll_forest_of_empty_before
#print axioms DLMST.History.augAll_pref_of_empty_before
#print axioms DLMST.DriverCall.augCrossHist_pref_of_empty_before
#print axioms DLMST.DriverCall.pref_project_of_empty_before
#print axioms DLMST.DriverCall.augHist_pref_of_empty_before
#print axioms DLMST.DriverCall.pref_project_augHist

-- Batch 261: AugNotForest
#print axioms DLMST.not_isForest_insert_of_conn
#print axioms DLMST.isForest_single
#print axioms DLMST.not_isForest_pair
#print axioms DLMST.aug_forest_Hpar2
#print axioms DLMST.aug_not_isForest

-- Batch 262: AugHlost
#print axioms DLMST.hB_one
#print axioms DLMST.DriverCall.augCrossHist_hlost_of_card
#print axioms DLMST.DriverCall.augCrossHist_hlost_one
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_one
#print axioms DLMST.hB_of_le_four
#print axioms DLMST.hB_of_card_small
#print axioms DLMST.DriverCall.augCrossHist_hlost_of_small
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_small
#print axioms DLMST.hB_of_lostOn_scaled
#print axioms DLMST.log_two_le_scale_sqrt
#print axioms DLMST.hB_of_lostOn_le_sq
#print axioms DLMST.DriverCall.augCrossHist_hlost_of_lostOn_le
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_few
#print axioms DLMST.DriverCall.augCrossHist_hlost_small_or_few
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_small_or_few
#print axioms DLMST.fiber_disjoint
#print axioms DLMST.sum_fiber_card_eq
#print axioms DLMST.sum_fiber_card_le_discarded
#print axioms DLMST.quota1_inputs_le
#print axioms DLMST.hB_fails_of_large
#print axioms DLMST.hlost_not_from_trivial_card_real
#print axioms DLMST.hlost_not_from_trivial_card

/- 第 267 批（ProbThird）：Claim 3.12 定量收尾 -/
#print axioms DLMST.one_sub_pow_le_exp_neg
#print axioms DLMST.bad_prob_le_exp
#print axioms DLMST.bad_prob_le_third
#print axioms DLMST.bad_prob_le_third_of_sample

/- 第 268 批（ProbSample）：好样本存在性 -/
#print axioms DLMST.bad_prob_le_third_of_ceil
#print axioms DLMST.good_prob_ge_two_thirds
#print axioms DLMST.good_prob_ge_two_thirds_of_sample
#print axioms DLMST.exists_good_sample

/- 第 269 批（ProbCard）：候选族规模与论文样本量 -/
#print axioms DLMST.card_le_pow_card
#print axioms DLMST.log_card_le
#print axioms DLMST.log_three_mul_sq_le
#print axioms DLMST.real_log_three_le_two
#print axioms DLMST.bad_prob_le_third_of_card_bound
#print axioms DLMST.bad_prob_le_third_of_two_log
#print axioms DLMST.exists_good_sample_of_two_log

/- 第 270 批（AugHproj）：hproj 弱条件转移 -/
#print axioms DLMST.History.augCross_pref_of_ret_sub_forest
#print axioms DLMST.History.augAll_pref_of_ret_sub_forest
#print axioms DLMST.DriverCall.pref_project_of_ret_sub_forest
#print axioms DLMST.DriverCall.pref_project_augHist_ret_sub

/- 第 271 批（ProbPaperK）：论文样本量 k = 2t(⌈log|A|⌉+1) 的对应 -/
#print axioms DLMST.log_three_mul_sq_le_two_log
#print axioms DLMST.sample_le_paperK
#print axioms DLMST.bad_prob_le_third_of_paperK
#print axioms DLMST.good_prob_ge_two_thirds_of_paperK
#print axioms DLMST.exists_good_sample_of_paperK
#print axioms DLMST.claim312_correspondence

/- 第 272 批（SampleSep）：好元组的像集是分离集 -/
#print axioms DLMST.sample_separates
#print axioms DLMST.image_separates
#print axioms DLMST.claim312_via_probability
#print axioms DLMST.claim312_good_tuple_separates

/- 第 273 批（ProbHistory）：Lemma 3.10 的对数界进入概率层 -/
#print axioms DLMST.log_three_mul_sq_le_two_log_of_log_le
#print axioms DLMST.sample_le_paperKOfLog
#print axioms DLMST.paperK_le_paperKOfLog
#print axioms DLMST.paperKOfLog_le_real
#print axioms DLMST.bad_prob_le_third_of_log_bound
#print axioms DLMST.exists_good_sample_of_paperKOfLog
#print axioms DLMST.claim312_of_paperKOfLog
#print axioms DLMST.log_card_image_le_historyLogBound
#print axioms DLMST.claim312_histories_prob
#print axioms DLMST.claim312_histories_prob_real

/- 第 274 批（ProbRound）：3.10 第三因子逐轮版进入概率层（O(t√(mn))） -/
#print axioms DLMST.roundLogBound
#print axioms DLMST.log_card_geomFamily_le
#print axioms DLMST.exists_good_sample_of_round
#print axioms DLMST.claim312_round
#print axioms DLMST.roundK_le_real

/- 第 275 批（EstRound）：§3.5 语义步——分离集 + 真值一致 ⟹ 误估 ≤ m/t -/
#print axioms DLMST.sum_roundEdges_card
#print axioms DLMST.truth_mem_geomFamily
#print axioms DLMST.wrongCount_le_of_separating
#print axioms DLMST.exists_separating_query

/- 第 276 批（EstWrong）：全局估计拼装 + 误估集分轮分解 -/
#print axioms DLMST.estOf
#print axioms DLMST.estOf_subtype
#print axioms DLMST.misSet
#print axioms DLMST.misCount
#print axioms DLMST.misSet_card_eq_misCount

/- 第 277 批（EstPerRound）：误估总数逐轮求和 + 查询族存在性 -/
#print axioms DLMST.misCount_le_of_sep
#print axioms DLMST.exists_query_family

/- 第 278 批（EstTotal）：总误估 ≤ m/t（逐轮 m_r/t 求和） -/
#print axioms DLMST.sum_roundCards_eq
#print axioms DLMST.misCount_le_total
#print axioms DLMST.misSet_card_le_total
#print axioms DLMST.exists_query_family_total

/- 第 279 批（EstKRound）：逐轮查询预算乘积形 -/
#print axioms DLMST.roundK_le_sqrt_mul

/- 第 280 批（EstKSum）：查询预算求和 ≤ 16√2 t² √n √m + 8t³ -/
#print axioms DLMST.sum_roundK_le

/- 第 281 批（EstPlan）：§3.5 语义侧闭合主定理 -/
#print axioms DLMST.section35_plan
#print axioms DLMST.section35_est

/- 第 282 批（EstErr2）：查询计划接 §3.6 错误计数 -/
#print axioms DLMST.error_count_le_of_plan

/- 第 283 批（EstWitness）：非空性见证——真值估计 -/
#print axioms DLMST.misCount_truth
#print axioms DLMST.misSet_truth
#print axioms DLMST.section35_witness
#print axioms DLMST.error_count_le_of_plan_truth

/- 第 284 批（EstEdges）：查询集搬到边层 -/
#print axioms DLMST.queryEdges
#print axioms DLMST.queryEdges_card_le
#print axioms DLMST.queryEdges_subset
#print axioms DLMST.mem_queryEdges
#print axioms DLMST.section35_edges
-- 第 285 批（EstHproj）：hproj 降为结构前提
#print axioms DLMST.DriverCall.pref_project_augCross_of_unsupp
#print axioms DLMST.DriverCall.augCross_hproj_of_unsupp
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_unsupp_small
#print axioms DLMST.DriverCall.augCross_hproj_of_steps
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_steps_small
-- 第 286 批（AugHlostFiber）：调度负载 ⟹ hlost
#print axioms DLMST.History.lostOn_eq_sum_fiber
#print axioms DLMST.History.lostOn_le_fiber_sum
#print axioms DLMST.History.lostOn_le_rounds_mul_fiber
#print axioms DLMST.History.lostOn_le_rounds_mul_fiber_real
#print axioms DLMST.DriverCall.augCrossHist_hlost_of_fiber
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_fiber
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_maxSteps_fiber_one
-- 第 287 批（EstPremises）：结构前提 + 调度负载的计数
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_unsupp_fiber
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_steps_fiber
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_unsupp_fiber_one
-- 第 288 批（SelSplit）：理想下半区
#print axioms DLMST.card_fin_filter_lt
#print axioms DLMST.card_lowerHalf
#print axioms DLMST.lowerHalf_subset
#print axioms DLMST.lowerHalf_lt
#print axioms DLMST.card_sdiff_lowerHalf
#print axioms DLMST.lowerHalf_rep_of_lower
#print axioms DLMST.reps_below_lowerHalf
-- 第 289 批（SelRecur）：逐层递归的层次序列与 4c·m 比较界
#print axioms DLMST.card_lvl
#print axioms DLMST.halving_lvl
#print axioms DLMST.lvl_eq_empty
#print axioms DLMST.lvl_comparisons
#print axioms DLMST.lvl_tests
#print axioms DLMST.search_inputs_le
#print axioms DLMST.comparisons_le_four
#print axioms DLMST.sel_cost
-- 第 290 批（SelStep）：选择过程一步正确性
#print axioms DLMST.mem_repsOf
#print axioms DLMST.rank_lt
#print axioms DLMST.mem_answer
#print axioms DLMST.answer_subset_lowerHalf
#print axioms DLMST.answer_card_le
#print axioms DLMST.answer_eq_repsOf_of_card_le
-- 第 291 批（SelInv）：递归不变量与配额账目实例
#print axioms DLMST.IsRep.exists_of_mem
#print axioms DLMST.mem_repsOf_lowerHalf
#print axioms DLMST.repsOf_lowerHalf_eq_of_subset
#print axioms DLMST.card_repsOf_lowerHalf_of_subset
#print axioms DLMST.selAnswer_lowerHalf_eq_of_subset
#print axioms DLMST.quota1_searches_tests
#print axioms DLMST.quota1_searches_comparisons
-- 第 292 批（SelCost）：Lemma 3.3 代价装配
#print axioms DLMST.sel_comparisons_total
#print axioms DLMST.sel_tests_total
#print axioms DLMST.sel_tests_budget
#print axioms DLMST.lemma33_counted
-- 第 293 批（SelBranch）：中位分割过程本身——枢轴 + 双分支递归
#print axioms DLMST.lowerHalf_eq_filter_lt
#print axioms DLMST.exists_pivot
#print axioms DLMST.selAnswer_eq_of_pass
#print axioms DLMST.mem_passedGroups
#print axioms DLMST.mem_residual
#print axioms DLMST.mem_repsOf_residual
#print axioms DLMST.card_residual_le
#print axioms DLMST.rank_eq_pass_add
#print axioms DLMST.selAnswer_of_lt
#print axioms DLMST.split_dichotomy
#print axioms DLMST.split_process

-- 第 294 批：3.3 最后一环（批处理预算）
#print axioms DLMST.sum_log_add_one_le
#print axioms DLMST.lemma33_batch_budget
#print axioms DLMST.lemma33_batch_sqrt
#print axioms DLMST.batch_tests_le

-- 第 295 批：批内比较总数
#print axioms DLMST.sum_degIn
#print axioms DLMST.batch_comparisons_le

-- 第 296 批：逐顶点 Lemma 3.3 账目
#print axioms DLMST.batchAt_subset
#print axioms DLMST.card_batchAt_le
#print axioms DLMST.vertex_tests_budget
#print axioms DLMST.vertex_comparisons_budget

-- 第 297 批：top-k 语义
#print axioms DLMST.rank_orderEmbOfFin
#print axioms DLMST.rank_inj
#print axioms DLMST.answer_subset_reps
#print axioms DLMST.answer_card_eq_min
#print axioms DLMST.answer_lt_notin

-- 第 298 批：配额 1 = 最轻代表
#print axioms DLMST.exists_rank_zero
#print axioms DLMST.mem_answer_one_iff
#print axioms DLMST.selAnswer_one_eq
#print axioms DLMST.lightest_rep_le

-- 第 299 批：分支规模递降
#print axioms DLMST.card_repsOf_le
#print axioms DLMST.card_repsOf_eq_pass_add
#print axioms DLMST.card_lowerHalf_lt
#print axioms DLMST.half_pos_of_guard
#print axioms DLMST.residual_card_lt_of_half
#print axioms DLMST.branchB_card_lt

-- 第 300 批：单批总账
#print axioms DLMST.batch_counted

-- 第 301 批：抽象选择过程的总函数
#print axioms DLMST.repsOf_empty
#print axioms DLMST.selRec_eq_selAnswer
#print axioms DLMST.selRec_card

-- 第 302 批：分支答案的集合结构
#print axioms DLMST.disjoint_repsOf_lowerHalf_residual
#print axioms DLMST.answer_residual_subset_sdiff
#print axioms DLMST.answer_mem_of_lt
#print axioms DLMST.answer_inter_lowerHalf_of_lt
#print axioms DLMST.answer_card_of_lt
#print axioms DLMST.answer_mem_iff_of_pass
#print axioms DLMST.answer_card_eq_of_pass

-- 第 303 批：层序结构
#print axioms DLMST.lvl_subset_U
#print axioms DLMST.lvl_mono
#print axioms DLMST.lvl_card_le
#print axioms DLMST.lvl_card_succ_le
#print axioms DLMST.lvl_eq_empty_of_pow
#print axioms DLMST.lvl_nonempty_iff

-- 第 304 批：配额补偿
#print axioms DLMST.selAnswer_zero
#print axioms DLMST.selAnswer_mono
#print axioms DLMST.min_quota_split
#print axioms DLMST.answer_card_branchB
#print axioms DLMST.min_consistent
#print axioms DLMST.min_consistent_pass

-- 第 305 批：T1 选择对象合一
#print axioms DLMST.repsAt_eq_repsOf
#print axioms DLMST.selAt_eq_selAnswer
#print axioms DLMST.mem_selAt_iff
#print axioms DLMST.selAt_eq_selRec
#print axioms DLMST.card_Bv_le_degIn
#print axioms DLMST.sum_card_Bv_le

-- 第 306 批：T2 驱动器数据由调度与选择过程产出
#print axioms DLMST.cbatch_sub
#print axioms DLMST.scanOfSlot_eq_sort_cbatch
#print axioms DLMST.cbatch_cover
#print axioms DLMST.Bcanon_sub
#print axioms DLMST.Bcanon_cover
#print axioms DLMST.batchAt_eq_Bv
#print axioms DLMST.supply_of_card_gt
#print axioms DLMST.DriverCall.ofCbatch_hB
#print axioms DLMST.DriverCall.ofCbatch_sc

-- 第 307 批：T3 调用树（良基 / 深度界 / 代价合成 / 逐节点坏轮）
#print axioms DLMST.CallTree.WF.height_le
#print axioms DLMST.CallTree.map_totalCost_sum_le
#print axioms DLMST.CallTree.Half.total_le
#print axioms DLMST.CallTree.node_badFor
#print axioms DLMST.CallTree.allBadFor

-- 第 308 批：T4 逐调用账目接线（真实批次 ⟹ KidBoundCall）
#print axioms DLMST.DriverCall.inp_sub_cbatch
#print axioms DLMST.DriverCall.kidBoundOfInp
#print axioms DLMST.DriverCall.kidBoundOfBatches
#print axioms DLMST.DriverCall.display_of_driver_batches
#print axioms DLMST.DriverCall.work_linear_of_driver_batches

-- 第 309 批：T5 §4→§3.6 显示接口（R2：形状与常数）
#print axioms DLMST.contract_answer_display
#print axioms DLMST.contract_display_shape
#print axioms DLMST.contract_display_r2_constants
#print axioms DLMST.contract_display_r2

-- 第 310 批：覆盖式调用记录（LooseCall，论文的允许重计记账）
#print axioms DLMST.LooseCall.cover_eq
#print axioms DLMST.LooseCall.biUnion_kidE_card
#print axioms DLMST.LooseCall.partition_double
#print axioms DLMST.LooseCall.partition_of_overlap_eq_empty
#print axioms DLMST.LooseCall.lhs_le_add_overlap
#print axioms DLMST.LooseCall.sum_kidE_le_U
#print axioms DLMST.LooseCall.lhs_le_two_U
#print axioms DLMST.LooseCall.crossE_subset_U
#print axioms DLMST.CallOut.toLoose_overlap_eq_empty
#print axioms DLMST.CallOut.toLoose_partition

-- 第 311 批：驱动 → LooseCall
#print axioms DLMST.CallOut.RoundData.toLoose
#print axioms DLMST.CallOut.RoundData.toLoose_U
#print axioms DLMST.CallOut.RoundData.toLoose_F
#print axioms DLMST.CallOut.RoundData.kidOf_subset_inp
#print axioms DLMST.CallOut.RoundData.kidOf_sdiff
#print axioms DLMST.CallOut.RoundData.sum_kidE_le_sum_inp
#print axioms DLMST.CallOut.RoundData.toLoose_lhs_le_inp
#print axioms DLMST.DriverCall.toLoose
#print axioms DLMST.DriverCall.toLoose_U
#print axioms DLMST.DriverCall.toLoose_kidE_sub_cbatch

-- 第 312 批：§4 → LooseCall
#print axioms DLMST.ContractOut.fTwo_subset
#print axioms DLMST.ContractOut.isForest_fTwo
#print axioms DLMST.ContractOut.card_fTwo_le
#print axioms DLMST.ContractOut.toLoose
#print axioms DLMST.ContractOut.toLoose_F
#print axioms DLMST.ContractOut.toLoose_U
#print axioms DLMST.ContractOut.kid_subset_U
#print axioms DLMST.ContractOut.lhs_le_two_U
#print axioms DLMST.ContractOut.card_F_add_cross_le
#print axioms DLMST.ContractOut.answer_card_le_lhs

-- 第 313 批：LooseCall 的 §3.6 显示与 §4 数值接线
#print axioms DLMST.LooseCall.lhs_le_display
#print axioms DLMST.LooseCall.lhs_le_display_of_eps
#print axioms DLMST.ContractOut.lhs_le_display
#print axioms DLMST.ContractOut.answer_le_display

-- 第 314 批：B1(ii) 缺口（RoundData 不界 inp）
#print axioms DLMST.Gpar5_forest_single
#print axioms DLMST.Gpar5_supported
#print axioms DLMST.RD5
#print axioms DLMST.roundData_inp_unbounded
#print axioms DLMST.RD5_F
#print axioms DLMST.RD5_U_empty
#print axioms DLMST.RD5_kidE_card
#print axioms DLMST.RD5_lhs_not_two_U

-- 第 315 批：B1(i) 子调用对象（KidAnswer）
#print axioms DLMST.ChildCerts.ofKidAnswers
#print axioms DLMST.DriverCall.childCertsOfAnswers
#print axioms DLMST.DriverCall.badFor_of_kidAnswers
#print axioms DLMST.CallTree.nodeOfAnswers
#print axioms DLMST.CallTree.nodeOfAnswers_allBadFor
#print axioms DLMST.Gpath3_forest_single
#print axioms DLMST.return_not_determined_by_instance
-- 第 316 批：B1(i) 消费侧（KidAnswer → §3.5 计数 → §3.6 显示）
#print axioms DLMST.DriverCall.card_U_le_lostOn_of_kidAnswers
#print axioms DLMST.DriverCall.evidenceOn_of_kidAnswers
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_kidAnswers
#print axioms DLMST.DriverCall.herrU_strategy_of_kidAnswers
#print axioms DLMST.DriverCall.herrU_chain_of_kidAnswers
#print axioms DLMST.DriverCall.display_of_driver_of_kidAnswers
#print axioms DLMST.DriverCall.work_linear_of_driver_of_kidAnswers
-- 第 317 批：B2 第一块（连通判定可计算、Kruskal 核心可执行）
#print axioms DLMST.reachC_fixpoint
#print axioms DLMST.reachC_iff
#print axioms DLMST.stepK_eq
#print axioms DLMST.stepK_eq_or_conn
#print axioms DLMST.KK_eq_K
#print axioms DLMST.isMSFOf_KK
#print axioms DLMST.exists_isMSFOf_KK
-- 第 318 批：B2 第二块（单位代价模型与带计数的可执行 Kruskal）
#print axioms DLMST.cost_replicate_test
#print axioms DLMST.reachCW_fst
#print axioms DLMST.reachCW_work
#print axioms DLMST.stepKW_work
#print axioms DLMST.KKW_fst
#print axioms DLMST.KKW_bound
#print axioms DLMST.KKW_bound_univ
#print axioms DLMST.KKW_isMSFOf
#print axioms DLMST.cost_trace_KKW

-- 第 319 批：B1(i) 合同的非空性（叶子构造 + 具体见证）
#print axioms DLMST.KidAnswer.ofForest
#print axioms DLMST.GparW
#print axioms DLMST.portal_W_0
#print axioms DLMST.portal_W_1
#print axioms DLMST.GparW_forest_single
#print axioms DLMST.conn_demo_W
#print axioms DLMST.kidAnswer_demo
#print axioms DLMST.kidAnswer_demo_S
#print axioms DLMST.kidAnswer_demo_msf
#print axioms DLMST.demo_portal_ne_W

-- 第 320 批：B2 第三块——并查集核心（查找的终止与正确性）
#print axioms DLMST.UF.anc_rank_lt
#print axioms DLMST.UF.anc_succ'
#print axioms DLMST.UF.findNat_of_root
#print axioms DLMST.UF.findNat_fix
#print axioms DLMST.UF.exists_fix_anc
#print axioms DLMST.UF.find_fix
#print axioms DLMST.UF.find_of_root
#print axioms DLMST.UF.find_idem
#print axioms DLMST.U3
#print axioms DLMST.U3_find_zero
#print axioms DLMST.U3_find_two
#print axioms DLMST.U3_idem

-- 第 321 批：B2 第四块——无环不变量与 |V| 步查找
#print axioms DLMST.UF.anc_add
#print axioms DLMST.UF.Acyclic
#print axioms DLMST.UF.anc_ne_of_no_fix
#print axioms DLMST.UF.exists_fix_anc_card
#print axioms DLMST.UF.findC
#print axioms DLMST.UF.findC_fix
#print axioms DLMST.UF.findC_of_root
#print axioms DLMST.UF.findC_idem
#print axioms DLMST.U3_anc_of_zero
#print axioms DLMST.U3_acyclic
#print axioms DLMST.U3_findC_zero
#print axioms DLMST.U3_findC_idem

-- 第 322 批：B2 第五块——查找的计数版
#print axioms DLMST.UF.findNatW_fst
#print axioms DLMST.UF.findNatW_work
#print axioms DLMST.UF.findCW_fst
#print axioms DLMST.UF.findCW_work
#print axioms DLMST.UF.findCW_fix
#print axioms DLMST.U3_findCW_zero
#print axioms DLMST.U3_findCW_work

-- 第 323 批：B2 第六块——并操作保持无环
#print axioms DLMST.orbit_add
#print axioms DLMST.UF.anc_eq_orbit
#print axioms DLMST.UF.acyclic_iff
#print axioms DLMST.UF.link_of_ne
#print axioms DLMST.UF.orbit_link_of_avoid
#print axioms DLMST.UF.orbit_link_a
#print axioms DLMST.UF.orbit_link_b
#print axioms DLMST.UF.link_orbitAcyclic
#print axioms DLMST.UF.link_acyclic
#print axioms DLMST.Uz
#print axioms DLMST.Uz_link_orbitAcyclic
#print axioms DLMST.Uz_link_orbit_one
#print axioms DLMST.Uz_link_orbit_zero

-- 第 324 批：B2 第七块——可执行的并查集折叠
#print axioms DLMST.linkp_orbitAcyclic
#print axioms DLMST.findOf
#print axioms DLMST.orbit_exists_fix
#print axioms DLMST.findOf_fix
#print axioms DLMST.kpar
#print axioms DLMST.kpar_orbitAcyclic
#print axioms DLMST.Gp2
#print axioms DLMST.kpar_Gp2_one
#print axioms DLMST.kpar_Gp2_two
#print axioms DLMST.kpar_Gp2_acyclic

-- 第 325 批：B2 第八块——并查集折叠与 Conn 的语义对接
#print axioms DLMST.orbit_stab
#print axioms DLMST.findOf_of_fix
#print axioms DLMST.orbitAcyclic_id
#print axioms DLMST.findOf_id
#print axioms DLMST.findOf_par
#print axioms DLMST.findOf_eq_of_reach_fix
#print axioms DLMST.findOf_orbit
#print axioms DLMST.findOf_eq_iff_meet
#print axioms DLMST.findOf_linkp
#print axioms DLMST.kfold
#print axioms DLMST.kfold_step_inv
#print axioms DLMST.kfold_conn
#print axioms DLMST.kfold_forest
#print axioms DLMST.kfold_accept_iff
#print axioms DLMST.kruskal
#print axioms DLMST.kruskal_conn
#print axioms DLMST.kruskal_forest
#print axioms DLMST.kruskal_Gp2_conn
#print axioms DLMST.kruskal_Gp2_parallel

-- 第 326 批：B2 第九块——路径压缩
#print axioms DLMST.compress
#print axioms DLMST.compress_of_ne
#print axioms DLMST.compress_x
#print axioms DLMST.compress_eq_linkp
#print axioms DLMST.compress_eq_self
#print axioms DLMST.compress_orbitAcyclic
#print axioms DLMST.compress_findOf
#print axioms DLMST.compress_one_step
#print axioms DLMST.P3
#print axioms DLMST.P3_acyclic
#print axioms DLMST.P3_find2
#print axioms DLMST.P3_step_before
#print axioms DLMST.P3_step_after
#print axioms DLMST.P3_compress_find
#print axioms DLMST.P3_compress_acyclic

-- 第 327 批：B2 第十块——可执行折叠的生成性
#print axioms DLMST.kfold_subset
#print axioms DLMST.kfold_spanning
#print axioms DLMST.kruskal_spanning
#print axioms DLMST.IsSpanningForestOn
#print axioms DLMST.kruskal_spanning_forest
#print axioms DLMST.kruskal_Gp2_card
#print axioms DLMST.kruskal_Gp2_span1
#print axioms DLMST.kfold_eq_K
#print axioms DLMST.kruskal_eq_K
#print axioms DLMST.kruskal_isMSF
#print axioms DLMST.kruskal_Gp2_eq_K
#print axioms DLMST.kruskal_Gp2_isMSF
#print axioms DLMST.StepData.ofKidAnswer
#print axioms DLMST.KidAnswer.ofStepData
#print axioms DLMST.KidAnswer.ofStepData_ofKidAnswer_S
#print axioms DLMST.KidAnswer.ofStepData_ofKidAnswer_msf
#print axioms DLMST.conn_subgraph
#print axioms DLMST.isForest_image
#print axioms DLMST.isForest_of_image
#print axioms DLMST.wsum_image
#print axioms DLMST.isSpanningForestOf_image_iff
#print axioms DLMST.isMSFOf_image_iff
#print axioms DLMST.isMSFOf_kruskal_image
#print axioms DLMST.exists_isMSFOf_exec
#print axioms DLMST.kruskal_demo_Gp2
#print axioms DLMST.image_K_subgraph
#print axioms DLMST.kruskal_image_eq_K
#print axioms DLMST.Sorted.map_image_val
#print axioms DLMST.isMSFOf_kruskal_image'
#print axioms DLMST.isMSFOf_kruskal_cover
#print axioms DLMST.KidAnswer.ofKruskal
#print axioms DLMST.KidAnswer.ofKruskal_F₁
#print axioms DLMST.History.pref_project_iff
#print axioms DLMST.History.prefFind_def'
#print axioms DLMST.History.pref_project_of_unsupp_le
#print axioms DLMST.DriverCall.pref_project_of_unsupp_le
#print axioms DLMST.DriverCall.kidKruskal
#print axioms DLMST.DriverCall.kidKruskal_F₁
#print axioms DLMST.DriverCall.childCertsOfKruskal
#print axioms DLMST.History.prefFind_of_portal_eq
#print axioms DLMST.History.pref_find_of_portal_eq
#print axioms DLMST.History.portal_ne_of_project
#print axioms DLMST.History.project_iff_portal_ne
#print axioms DLMST.History.not_badProject_of_portal_eq
#print axioms DLMST.DriverCall.pref_find_of_portal_eq
#print axioms DLMST.DriverCall.portal_ne_of_hproj
#print axioms DLMST.DriverCall.project_iff_sep
#print axioms DLMST.DriverCall.badFor_imp_badFind_of_portal_eq
#print axioms DLMST.DriverCall.childCertsOfKruskal_of_hproj
#print axioms DLMST.Bcanon_one
#print axioms DLMST.exists_driverCall_one
#print axioms DLMST.Gpar4
#print axioms DLMST.Bv_Gpar4
#print axioms DLMST.RC
#print axioms DLMST.RC_B
#print axioms DLMST.RC_supply
#print axioms DLMST.RC_history_consistent
#print axioms DLMST.RC_roundData_F_sub
#print axioms DLMST.History.pref_project_iff_conn
#print axioms DLMST.History.pref_find_of_conn
#print axioms DLMST.History.not_badProject_of_conn
#print axioms DLMST.DriverCall.pref_project_iff_conn
#print axioms DLMST.DriverCall.pref_find_of_conn
#print axioms DLMST.DriverCall.not_badProject_of_conn
#print axioms DLMST.DriverCall.badFor_imp_badFind_of_conn
#print axioms DLMST.listingOf
#print axioms DLMST.listingOf_sorted
#print axioms DLMST.listingOf_mem
#print axioms DLMST.kidForest
#print axioms DLMST.kidForest_eq_K
#print axioms DLMST.DriverCall.kidKruskalOf
#print axioms DLMST.DriverCall.kidKruskalOf_F₁
#print axioms DLMST.DriverCall.childCertsOfKruskalOf
#print axioms DLMST.Finset.filter_inst_congr
#print axioms DLMST.BvD_eq_Bv
#print axioms DLMST.instDecidableIsRep
#print axioms DLMST.repsAtD_eq_repsAt
#print axioms DLMST.sortRepsD_eq_sortReps
#print axioms DLMST.selAtD_eq_selAt
#print axioms DLMST.DriverCall.selAtD_B
#print axioms DLMST.repsAtD_Gpar4_mem0
#print axioms DLMST.repsAtD_Gpar4_not_mem1
#print axioms DLMST.kidForest_isMSFOf
#print axioms DLMST.KidAnswer.exists_liftsLe
#print axioms DLMST.KidAnswer.ofLifts
#print axioms DLMST.KidAnswer.conn_mono
#print axioms DLMST.DriverCall.kidKruskalOf_exists_liftsLe
#print axioms DLMST.DriverCall.kidKruskalOfLifts
#print axioms DLMST.DriverCall.kidKruskalOfLifts_F₁
#print axioms DLMST.DriverCall.childCertsOfKruskalOfLifts
#print axioms DLMST.DriverCall.badFor_of_kruskalOfLifts
#print axioms DLMST.DriverCall.evidenceOn_of_kruskalOfLifts
#print axioms DLMST.DriverCall.card_U_le_number_bound_of_kruskalOfLifts
#print axioms DLMST.spokeOfD
#print axioms DLMST.spokeOfD_eq_spokeOf
#print axioms DLMST.spokeOfD_mem
#print axioms DLMST.spokeOfD_le
#print axioms DLMST.spokeOfD_incident
#print axioms DLMST.spokeOfD_weight_le
#print axioms DLMST.spokeTableD
#print axioms DLMST.spokeTableD_eq_spokeTable
#print axioms DLMST.spokeTableD_mem
#print axioms DLMST.DriverCall.history_spoke_eq_spokeOfD
#print axioms DLMST.DriverCall.history_spokeTable_eq_spokeTableD
#print axioms DLMST.exists_liftsLe_of_portal_eq
#print axioms DLMST.KidAnswer.ofPortalEq
#print axioms DLMST.DriverCall.kidKruskalOfPortalEq
#print axioms DLMST.DriverCall.not_project_of_portal_eq
#print axioms DLMST.DriverCall.conn_of_door_mem
#print axioms DLMST.DriverCall.kidKruskalOf_doorMem
#print axioms DLMST.Path.exists_incident_head
#print axioms DLMST.mem_preF_of_unique_incident
#print axioms DLMST.DriverCall.false_of_unique_incident
#print axioms DLMST.Gtree2
#print axioms DLMST.no_driverCall_Gtree2
#print axioms DLMST.spokeTable_notMem_of_nonempty
#print axioms DLMST.DriverCall.history_hFsp_of_spokeNotMem
#print axioms DLMST.DriverCall.history_hFsp_of_selNonempty
#print axioms DLMST.DriverLite.roundData_F
#print axioms DLMST.DriverLite.history_consistent
#print axioms DLMST.DriverLite.history_hFsp_of_spokeNotMem
#print axioms DLMST.DriverLite.history_hFsp_of_selNonempty
#print axioms DLMST.DriverLite.hadm_of_selNonempty
#print axioms DLMST.DriverLite.Evidence.card_U_le_number_bound
#print axioms DLMST.DriverLite.Evidence.card_U_le_number_bound_of_selNonempty
#print axioms DLMST.DriverCall.toLite_roundData
#print axioms DLMST.DriverCall.toLite_history
#print axioms DLMST.K_eq_of_loop
#print axioms DLMST.preF_eq_empty_of_loop
#print axioms DLMST.exLite_F_empty
#print axioms DLMST.exLite_hFsp
#print axioms DLMST.prefFindOpt
#print axioms DLMST.prefFind_iff_opt
#print axioms DLMST.actOfOpt
#print axioms DLMST.actOf_iff_opt
#print axioms DLMST.actOf_dummy_indep
#print axioms DLMST.prefFind_some_iff
#print axioms DLMST.actOf_some_iff
#print axioms DLMST.DriverLite.history_forest_mono
#print axioms DLMST.DriverLite.history_forest_sub_F
#print axioms DLMST.DriverLite.nextForest_sub
#print axioms DLMST.DriverLite.hret_nextForest
#print axioms DLMST.DriverLite.history_spoke_frozen
#print axioms DLMST.DriverLite.monoRow_of_frozen_row
#print axioms DLMST.DriverLite.monoRow_of_frozen
#print axioms DLMST.DriverLite.good_project_succ_frozen
#print axioms DLMST.DriverLite.withBatches_B
#print axioms DLMST.DriverLite.withBatches_slot
#print axioms DLMST.DriverLite.withBatches_monoRow
#print axioms DLMST.DriverLite.EvidenceOn.card_U_le_number_bound
#print axioms DLMST.DriverLite.EvidenceOn.card_U_le_number_bound_of_selNonempty
#print axioms DLMST.DriverLite.KidBound.hrnd
#print axioms DLMST.DriverLite.KidBound.hrnd_cast
#print axioms DLMST.DriverLite.KidBound.hrnd_level
#print axioms DLMST.DriverLite.driverStrategyL_wf
#print axioms DLMST.DriverLite.driverStrategyL_F
#print axioms DLMST.DriverLite.driverStrategyL_U
#print axioms DLMST.DriverLite.sum_kidE_driverStrategyL
#print axioms DLMST.DriverLite.hrnd_strategyL
#print axioms DLMST.DriverLite.hrnd_strategyL_cast
#print axioms DLMST.DriverLite.herrU_strategyL
#print axioms DLMST.DriverLite.herrU_chainL
#print axioms DLMST.DriverLite.hrnd_chainL
#print axioms DLMST.DriverLite.display_of_driver_lite
#print axioms DLMST.DriverLite.work_linear_of_driver_lite
#print axioms DLMST.DriverLite.driver_display_and_work_lite
#print axioms DLMST.IsRep.of_adm'
#print axioms DLMST.repsAt_nonempty_of_adm
#print axioms DLMST.minRep_mem_selAt
#print axioms DLMST.spokeOf_eq_min'
#print axioms DLMST.spokeOf_rep
#print axioms DLMST.spokeOf_le_of_rep
#print axioms DLMST.spokeOf_le_of_adm_edge
#print axioms DLMST.spokeOf_le_of_adm
#print axioms DLMST.spokeOf_weight_le_of_subset
#print axioms DLMST.spokeOf_eq_of_adm_mem
#print axioms DLMST.spokeTable_weight_le_of_subset
#print axioms DLMST.spokeTable_eq_of_adm_mem
#print axioms DLMST.spokeOf_weight_le_preF
#print axioms DLMST.spokeOf_preF_eq_of_mem
#print axioms DLMST.DriverLite.history_spoke_eq_table
#print axioms DLMST.DriverLite.spokeAtStart
#print axioms DLMST.DriverLite.spokeAtStart_weight_le_table
#print axioms DLMST.DriverLite.spokeAtStart_eq_table_of_notMem
#print axioms DLMST.DriverLite.spokeAtStart_weight_le_of_batch_eq
#print axioms DLMST.DriverLite.spokeAtStart_eq_of_batch_eq
#print axioms DLMST.DriverLite.prefStart
#print axioms DLMST.DriverLite.pref_eq_actOf_start
#print axioms DLMST.DriverLite.pref_eq_prefStart
#print axioms DLMST.DriverLite.badFor_iff_prefStart
#print axioms DLMST.DriverLite.goodFor_iff_prefStart
#print axioms DLMST.DriverLite.history_spoke_eq_of_batch_eq
#print axioms DLMST.DriverLite.exists_frozen_spoke
#print axioms DLMST.DriverLite.monoRow_history
#print axioms DLMST.IsSpokeOpt
#print axioms DLMST.HistoryOpt.Consistent
#print axioms DLMST.HistoryOpt.hFsp
#print axioms DLMST.HistoryOpt.encode
#print axioms DLMST.HistoryOpt.encode_consistent
#print axioms DLMST.HistoryOpt.encode_hFsp
#print axioms DLMST.HistoryOpt.ofHistory
#print axioms DLMST.HistoryOpt.ofHistory_encode
#print axioms DLMST.HistoryOpt.ofHistory_consistent
#print axioms DLMST.HistoryOpt.isSpokeOpt_some_iff
#print axioms DLMST.HistoryOpt.ofHistory_hFsp
#print axioms DLMST.HistoryOpt.exOpt_consistent_and_hFsp
#print axioms DLMST.minAcc
#print axioms DLMST.minAcc_snd
#print axioms DLMST.minAcc_fst_of_le_all
#print axioms DLMST.minAcc_ex
#print axioms DLMST.minFset
#print axioms DLMST.minFset_snd
#print axioms DLMST.minFset_fst
#print axioms DLMST.spokeOf_eq_minFset
#print axioms DLMST.roundSelCost
#print axioms DLMST.roundSelCost_eq
#print axioms DLMST.card_repsAt_le_Bv
#print axioms DLMST.roundSelCost_le
#print axioms DLMST.leBW_true
#print axioms DLMST.leBW_false
#print axioms DLMST.SortedL
#print axioms DLMST.insW
#print axioms DLMST.insW_pos
#print axioms DLMST.insW_neg
#print axioms DLMST.insW_snd_le
#print axioms DLMST.insW_fst_perm
#print axioms DLMST.insW_fst_sorted
#print axioms DLMST.isortW
#print axioms DLMST.isortW_sorted
#print axioms DLMST.isortW_perm
#print axioms DLMST.isortW_snd_two_mul_le
#print axioms DLMST.sorted_of_sortedL
#print axioms DLMST.sorted_of_isortW

#print axioms DLMST.listLen_val
#print axioms DLMST.scanWFin
#print axioms DLMST.scanWCostFin
#print axioms DLMST.scanWN
#print axioms DLMST.scanWFin_mem_iff
#print axioms DLMST.scanWFin_toFinset
#print axioms DLMST.scanWFin_sub
#print axioms DLMST.scanWFin_cover
#print axioms DLMST.scanWFin_length
#print axioms DLMST.scanWFin_sorted
#print axioms DLMST.scanWCostFin_two_mul_le
#print axioms DLMST.sum_round_card
#print axioms DLMST.scanWTot
#print axioms DLMST.scanWTot_two_mul_le
#print axioms DLMST.scanWTot_demo

#print axioms DLMST.mergeW
#print axioms DLMST.mergeW_pos
#print axioms DLMST.mergeW_neg
#print axioms DLMST.mergeW_perm
#print axioms DLMST.mergeW_snd_le
#print axioms DLMST.mergeW_sorted
#print axioms DLMST.msortW
#print axioms DLMST.sortedL_of_length_le_one
#print axioms DLMST.take_drop_append
#print axioms DLMST.length_take_half
#print axioms DLMST.length_drop_half
#print axioms DLMST.msortW_sorted
#print axioms DLMST.msortW_perm
#print axioms DLMST.msortW_snd_le_pow

#print axioms DLMST.msortW_length
#print axioms DLMST.scanMFin
#print axioms DLMST.scanMCostFin
#print axioms DLMST.scanMFin_mem_iff
#print axioms DLMST.scanMFin_toFinset
#print axioms DLMST.scanMFin_sub
#print axioms DLMST.scanMFin_cover
#print axioms DLMST.scanMFin_sorted
#print axioms DLMST.scanMCostFin_le
#print axioms DLMST.scanMTot
#print axioms DLMST.scanMTot_le
#print axioms DLMST.scanMTot_demo

#print axioms DLMST.le_two_pow_log2_succ
#print axioms DLMST.msortW_snd_log2
#print axioms DLMST.scanMTot_le_log2
#print axioms DLMST.scanMTot_le_log2_real
#print axioms DLMST.scanMTot_log2_demo
#print axioms DLMST.sortedL_of_sorted
#print axioms DLMST.eq_of_sortedL_perm
#print axioms DLMST.sorted_iff_sortedL
#print axioms DLMST.eq_of_sortedL_perm_singleton
#print axioms DLMST.filter_slot_fin_eq
#print axioms DLMST.scanOfSlot_perm_fiber
#print axioms DLMST.scanMFin_perm_fiber
#print axioms DLMST.scanMFin_sortedL
#print axioms DLMST.scanMFin_eq_scanOfSlot
#print axioms DLMST.scanMFinN_eq_scanOfSlot
#print axioms DLMST.scannedUpTo_congr
#print axioms DLMST.preF_congr
#print axioms DLMST.scannedUpTo_scanMFinN
#print axioms DLMST.preF_scanMFinN
#print axioms DLMST.scanMFinN_process
#print axioms DLMST.DriverLite.scM_eq_sc
#print axioms DLMST.DriverLite.scM_sub
#print axioms DLMST.DriverLite.scM_cover
#print axioms DLMST.DriverLite.scM_sorted
#print axioms DLMST.DriverLite.preF_scM_eq
#print axioms DLMST.DriverLite.scannedUpTo_scM_eq
#print axioms DLMST.DriverLite.clsM_total
#print axioms DLMST.UBS.T.sz_pos
#print axioms DLMST.UBS.T.log2_mono
#print axioms DLMST.UBS.T.dep_le_log2
#print axioms DLMST.UBS.T.sz_merge
#print axioms DLMST.UBS.T.bal_merge
#print axioms DLMST.UBS.T.demo_bal
#print axioms DLMST.UBS.T.demo_dep
#print axioms DLMST.UBS.T.demo_dep_le
#print axioms DLMST.exists_driverCall_of_hbig
#print axioms DLMST.Gpar8_fiber
#print axioms DLMST.Gpar8_cbatch
#print axioms DLMST.Gpar8_Bv
#print axioms DLMST.hbig_Gpar8
#print axioms DLMST.exists_driverCall_two_Gpar8
#print axioms DLMST.wsort_pairwise
#print axioms DLMST.wsort_perm
#print axioms DLMST.msortW_eq_wsort
#print axioms DLMST.scanMFin_eq_wsort
#print axioms DLMST.scanOfSlot_eq_wsort
#print axioms DLMST.UBS.T.rootT_mem
#print axioms DLMST.UBS.T.path_spec
#print axioms DLMST.UBS.T.findT_eq_rootT
#print axioms DLMST.UBS.T.findT_eq_none
#print axioms DLMST.UBS.T.findT_steps
#print axioms DLMST.UBS.T.findT_steps_le_log2
#print axioms DLMST.UBS.T.demo_rootT
#print axioms DLMST.UBS.T.demo_path
#print axioms DLMST.UBS.T.demo_find
#print axioms DLMST.UBS.T.demo_steps
#print axioms DLMST.UBS.T.demo_find_le

#print axioms DLMST.UF.anc_of_fix
#print axioms DLMST.UF.fix_unique
#print axioms DLMST.UF.findNat_eq_anc_first
#print axioms DLMST.UF.findNat_eq_of_anc_fix
#print axioms DLMST.UF.anc_ne_of_no_fix_rank
#print axioms DLMST.UF.compress_par_self
#print axioms DLMST.UF.compress_par_of_ne
#print axioms DLMST.UF.findC_ne_self
#print axioms DLMST.UF.compress_findC_eq
#print axioms DLMST.UF.compress_acyclic
#print axioms DLMST.UF.compress_find_work
#print axioms DLMST.U3_compress_par0
#print axioms DLMST.U3_compress_find0
#print axioms DLMST.U3_compress_find1
#print axioms DLMST.U3_compress_work
#print axioms DLMST.U3_compress_acyclic

#print axioms DLMST.UF.compress_of_root
#print axioms DLMST.UF.compress_par_eq_findC
#print axioms DLMST.UF.foldC_findC
#print axioms DLMST.UF.foldC_acyclic
#print axioms DLMST.UF.foldC_par_fixed
#print axioms DLMST.UF.foldC_par_mem
#print axioms DLMST.UF.findC_anc
#print axioms DLMST.UF.compressPath_findC
#print axioms DLMST.UF.compressPath_acyclic
#print axioms DLMST.UF.compressPath_par
#print axioms DLMST.UF.compressPath_root
#print axioms DLMST.UF.findNatW_two
#print axioms DLMST.UF.compressPath_find_work
#print axioms DLMST.U3_path_par0
#print axioms DLMST.U3_path_par1
#print axioms DLMST.U3_path_find0
#print axioms DLMST.U3_path_work0
#print axioms DLMST.U3_path_work1
#print axioms DLMST.U3_path_work2
#print axioms DLMST.U3_path_work_le
#print axioms DLMST.U3_path_acyclic

#print axioms DLMST.UF.min_add_one
#print axioms DLMST.UF.one_add_min_succ
#print axioms DLMST.UF.findNatW_eq
#print axioms DLMST.UF.findNatW_exact
#print axioms DLMST.UF.findCW_work_eq
#print axioms DLMST.UF.findCW_work_eq_card
#print axioms DLMST.UF.findCW_work_le_two
#print axioms DLMST.UF.compressPath_par_stable
#print axioms DLMST.UF.compressPath_root_stable
#print axioms DLMST.UF.compressPath_stable_work
#print axioms DLMST.U3_no_fix_below_two
#print axioms DLMST.U3_fix_two
#print axioms DLMST.U3_findCW_work_eq
#print axioms DLMST.U3_findCW_value
#print axioms DLMST.U3_stable_work
#print axioms DLMST.UBS.T.memT_node
#print axioms DLMST.UBS.T.parOf_node_pos
#print axioms DLMST.UBS.T.parOf_node_neg
#print axioms DLMST.UBS.T.dep_node_pos
#print axioms DLMST.UBS.T.dep_node_neg
#print axioms DLMST.UBS.T.memT_false_left
#print axioms DLMST.UBS.T.memT_false_right
#print axioms DLMST.UBS.T.memT_right
#print axioms DLMST.UBS.T.not_mem_right
#print axioms DLMST.UBS.T.parOf_memT
#print axioms DLMST.UBS.T.parOf_notmem
#print axioms DLMST.UBS.T.parOf_rootT_nodup
#print axioms DLMST.UBS.T.dep_rootT
#print axioms DLMST.UBS.T.dep_eq_zero
#print axioms DLMST.UBS.T.dep_parOf
#print axioms DLMST.UFofTree
#print axioms DLMST.UBS.T.anc_dep
#print axioms DLMST.UBS.T.anc_root
#print axioms DLMST.UBS.T.UFofTree_acyclic
#print axioms DLMST.UBS.T.anc_memT
#print axioms DLMST.UBS.T.no_fix_below
#print axioms DLMST.UBS.T.fix_at_dep
#print axioms DLMST.UBS.T.dep_lt_card_nodup
#print axioms DLMST.UBS.T.findCW_work_eq_dep
#print axioms DLMST.UBS.T.findCW_fst_root
#print axioms DLMST.UBS.T.findNat_root
#print axioms DLMST.UBS.T.findCW_work_le_log2
#print axioms DLMST.UBS.T.demo_disj
#print axioms DLMST.UBS.T.demo_uf_work
#print axioms DLMST.UBS.T.demo_uf_find
#print axioms DLMST.UBS.T.demo_uf_log
#print axioms DLMST.UBS.T.demo_uf_acyclic
#print axioms DLMST.UBS.T.demo_uf_findNat
#print axioms DLMST.UF.foldFindCost
#print axioms DLMST.UF.foldFindCost_nil
#print axioms DLMST.UF.foldFindCost_cons
#print axioms DLMST.UF.foldFindCost_const
#print axioms DLMST.UF.foldFindCost_card
#print axioms DLMST.UF.foldFindCost_chain
#print axioms DLMST.UBS.T.UFTree_seq_le
#print axioms DLMST.UBS.T.demo_seq
#print axioms DLMST.UBS.T.demo_seq_four
#print axioms DLMST.U3_seq_cost
#print axioms DLMST.U3_seq_cost_compressed
#print axioms DLMST.U3_seq_cost_le
#print axioms DLMST.U3_seq_chain_two
#print axioms DLMST.U3_seq_card
#print axioms DLMST.UF.min_le_min_same_left
#print axioms DLMST.UF.findCW_work_of_root
#print axioms DLMST.UF.compress_work_le
#print axioms DLMST.UF.totalWork
#print axioms DLMST.UF.findCW_work_add_totalWork_compress
#print axioms DLMST.UF.costFold
#print axioms DLMST.UF.costFold_le
#print axioms DLMST.UBS.T.totalWork_UFofTree_le
#print axioms DLMST.UBS.T.costFold_UFofTree_le
#print axioms DLMST.U3_totalWork
#print axioms DLMST.U3_costFold
#print axioms DLMST.U3_costFold_le
#print axioms DLMST.demo_totalWork
#print axioms DLMST.demo_costFold
#print axioms DLMST.demo_costFold_le
#print axioms DLMST.UF.fixIndex
#print axioms DLMST.UF.fixIndex_spec
#print axioms DLMST.UF.fixIndex_le_card
#print axioms DLMST.UF.fixIndex_min
#print axioms DLMST.UF.fixIndex_work_eq
#print axioms DLMST.UF.fixIndex_work_eq_succ
#print axioms DLMST.UF.fixIndex_anc_findC
#print axioms DLMST.UF.fixIndex_of_root
#print axioms DLMST.U3_fixIndex
#print axioms DLMST.U3_fixIndex_work
#print axioms DLMST.U3_fixIndex_findC
#print axioms DLMST.UBS.T.fixIndex_UFofTree_eq_dep
#print axioms DLMST.UBS.T.demo_fixIndex
#print axioms DLMST.UBS.T.demo_fixIndex_work
#print axioms DLMST.UF.compress_totalWork_le
#print axioms DLMST.UF.foldC_totalWork_le
#print axioms DLMST.UF.foldC_work_le
#print axioms DLMST.UF.compressPath_work_le
#print axioms DLMST.UF.compressPath_totalWork_le
#print axioms DLMST.UF.findCW_work_add_totalWork_compressPath
#print axioms DLMST.UF.costFoldPath
#print axioms DLMST.UF.costFoldPath_le
#print axioms DLMST.UBS.T.costFoldPath_UFofTree_le
#print axioms DLMST.UF.U3_costFoldPath
#print axioms DLMST.UF.U3_costFoldPath_le
#print axioms DLMST.UBS.T.demo_costFoldPath
#print axioms DLMST.UBS.T.demo_costFoldPath_le
#print axioms DLMST.UF.fixIndex_lt_card
#print axioms DLMST.UF.fixIndex_work_eq_exact
#print axioms DLMST.UF.fixIndex_eq_zero_iff
#print axioms DLMST.UF.compress_fixIndex_le_one
#print axioms DLMST.UF.compressPath_fixIndex_le_one
#print axioms DLMST.UF.U3_fixIndex_lt
#print axioms DLMST.UF.U3_work_exact
#print axioms DLMST.UF.U3_root_fixIndex
#print axioms DLMST.UF.U3_compressed_fix_zero
#print axioms DLMST.UF.U3_compressed_fix_two
#print axioms DLMST.UF.findRam
#print axioms DLMST.UF.findRam_fst
#print axioms DLMST.UF.findRam_snd_eq
#print axioms DLMST.UF.findCWOps
#print axioms DLMST.UF.findCWOps_eq
#print axioms DLMST.UF.costFoldRam
#print axioms DLMST.UF.costFoldRam_eq
#print axioms DLMST.UF.costFoldRam_le
#print axioms DLMST.UBS.T.costFoldRam_UFofTree_le
#print axioms DLMST.UF.U3_ram
#print axioms DLMST.UF.U3_ram_fst
#print axioms DLMST.UF.U3_costFoldRam
#print axioms DLMST.UF.U3_costFoldRam_le
#print axioms DLMST.UBS.T.demo_costFoldRam
#print axioms DLMST.UBS.T.demo_costFoldRam_le
#print axioms DLMST.lgStarAux
#print axioms DLMST.lgStarAux_zero
#print axioms DLMST.lgStarAux_fuel
#print axioms DLMST.lgStar
#print axioms DLMST.lgStar_eq
#print axioms DLMST.lgStarAux_le_fuel
#print axioms DLMST.lgStar_le_self
#print axioms DLMST.lgStar_zero
#print axioms DLMST.lgStar_one
#print axioms DLMST.lgStar_two
#print axioms DLMST.lgStar_three
#print axioms DLMST.lgStar_four
#print axioms DLMST.lgStar_sixteen
#print axioms DLMST.lgStar_65536
#print axioms DLMST.lgStarAux_mono
#print axioms DLMST.lgStar_mono
#print axioms DLMST.lgStar_two_pow
#print axioms DLMST.lgStar_le_succ_of_le_pow
#print axioms DLMST.lgStar_2_pow_65536
#print axioms DLMST.lgStar_2_pow_2_pow_65536
#print axioms DLMST.UBS.T.findCW_work_le_of_sz_le_pow
#print axioms DLMST.UBS.T.demo_work_le_three
#print axioms DLMST.tpow
#print axioms DLMST.tpow_pos
#print axioms DLMST.lgStar_tpow
#print axioms DLMST.lgStar_le_of_le_tpow
#print axioms DLMST.tpow_le_of_lgStar_le
#print axioms DLMST.le_lgStar_of_tpow_le
#print axioms DLMST.lgStar_ge_iff
#print axioms DLMST.tpow_zero
#print axioms DLMST.tpow_one
#print axioms DLMST.tpow_two
#print axioms DLMST.tpow_three
#print axioms DLMST.tpow_four
#print axioms DLMST.tpow_five
#print axioms DLMST.lgStar_65536_again
#print axioms DLMST.lgStar_2_pow_65536_again
#print axioms DLMST.tpow_le_65536
#print axioms DLMST.UPlan
#print axioms DLMST.UPlan.tree
#print axioms DLMST.UPlan.leaves
#print axioms DLMST.UPlan.size
#print axioms DLMST.UPlan.tree_bal
#print axioms DLMST.UPlan.sz_tree
#print axioms DLMST.UPlan.size_eq_length
#print axioms DLMST.UPlan.size_pos
#print axioms DLMST.UPlan.tree_dep_le_log2
#print axioms DLMST.UPlan.tree_find_steps_le_log2
#print axioms DLMST.UPlan.p4
#print axioms DLMST.UPlan.p4_leaves
#print axioms DLMST.UPlan.p4_size
#print axioms DLMST.UPlan.p4_dep_le
#print axioms DLMST.UPlan.p4_find_steps
#print axioms DLMST.UPlan.p4_path
#print axioms DLMST.UPlan.memT_or
#print axioms DLMST.UPlan.disj_tree_of_nodup
#print axioms DLMST.UPlan.tree_findCW_le_log2
#print axioms DLMST.UPlan.p4_nodup
#print axioms DLMST.UPlan.p4_disj
#print axioms DLMST.UPlan.p4_findCW_le
#print axioms DLMST.UBS.T.two_pow_dep_le
#print axioms DLMST.UBS.T.dep_le_log2_again
#print axioms DLMST.UPlan.two_pow_dep_le_size
#print axioms DLMST.UPlan.p4_two_pow
#print axioms DLMST.UPlan.foldFindCost_le
#print axioms DLMST.UPlan.p4_seq_le
#print axioms DLMST.UPlan.p4_seq_four
#print axioms DLMST.Session.orbit_of_fix
#print axioms DLMST.Session.orbit_ne_of_no_fix
#print axioms DLMST.Session.exists_fix_orbit
#print axioms DLMST.Session.dep_le
#print axioms DLMST.Session.dep_fix
#print axioms DLMST.Session.dep_min
#print axioms DLMST.Session.rootO_fix
#print axioms DLMST.Session.orbit_eq_rootO
#print axioms DLMST.Session.fix_unique_orbit
#print axioms DLMST.Session.dep_eq_zero_of_fix
#print axioms DLMST.Session.rootO_of_fix
#print axioms DLMST.Session.dep_lt_card
#print axioms DLMST.Session.lt_dep_of_nonfix
#print axioms DLMST.Session.linkP_of_ne
#print axioms DLMST.Session.linkP_b
#print axioms DLMST.Session.orbit_link_shadow
#print axioms DLMST.Session.orbit_link_a
#print axioms DLMST.Session.orbit_link_b
#print axioms DLMST.Session.linkAcyclic
#print axioms DLMST.Session.compressP_eq_of_root
#print axioms DLMST.Session.compressP_acyclic
#print axioms DLMST.Session.rootO_compressP_eq
#print axioms DLMST.Session.dep_compressP_le
#print axioms DLMST.Session.dep_compressP_self_le_one
#print axioms DLMST.Session.two_pow_le_orbit
#print axioms DLMST.Session.two_pow_dep_le
#print axioms DLMST.Session.dep_le_log2
#print axioms DLMST.Session.sizeLink_linkP_sizeInv
#print axioms DLMST.SessionDemo.wP1_acyclic
#print axioms DLMST.SessionDemo.wS1_inv
#print axioms DLMST.SessionDemo.wP2_acyclic
#print axioms DLMST.SessionDemo.wS2_inv
#print axioms DLMST.SessionDemo.w2_dep_le_log2
#print axioms DLMST.SessionDemo.w2_two_pow
#print axioms DLMST.SessionDemo.wS1_zero
#print axioms DLMST.SessionDemo.wS2_zero
#print axioms DLMST.Session.dep_le_of_root
#print axioms DLMST.Session.PS.find_pot
#print axioms DLMST.Session.runFinds_cost
#print axioms DLMST.Session.dep_linkP_le
#print axioms DLMST.Session.pot_linkP_le
#print axioms DLMST.Session.PS.link_phi_le
#print axioms DLMST.Session.runPhase_cost
#print axioms DLMST.Session.tpow_mono
#print axioms DLMST.Session.lt_tpow
#print axioms DLMST.Session.lev_spec
#print axioms DLMST.Session.lev_lt
#print axioms DLMST.Session.lev_eq_of
#print axioms DLMST.Session.lev_mono
#print axioms DLMST.Session.lev_le_lgStar
#print axioms DLMST.lev_one
#print axioms DLMST.lev_two
#print axioms DLMST.lev_three
#print axioms DLMST.lev_four
#print axioms DLMST.lev_sixteen
#print axioms DLMST.lev_65536
#print axioms DLMST.lev_card_bound
#print axioms DLMST.sum_map_succ
#print axioms DLMST.UBS.T.leavesT
#print axioms DLMST.UBS.T.sz_eq_length_leavesT
#print axioms DLMST.UBS.T.memT_leavesT_iff
#print axioms DLMST.UBS.T.jsum
#print axioms DLMST.UBS.T.jsum_merge
#print axioms DLMST.UBS.T.leavesT_merge
#print axioms DLMST.UBS.T.jsum_le
#print axioms DLMST.UBS.T.sum_dep_eq_jsum
#print axioms DLMST.UPlan.jsum
#print axioms DLMST.UPlan.jsum_le
#print axioms DLMST.UPlan.jsum_join
#print axioms DLMST.UPlan.leavesT_tree
#print axioms DLMST.UPlan.jsum_eq_sum_dep
#print axioms DLMST.UPlan.p4_jsum
#print axioms DLMST.UPlan.p4_jsum_le
#print axioms DLMST.Session.dep_linkP_eq_of_root
#print axioms DLMST.Session.pot_linkP_eq_of_root
#print axioms DLMST.Session.PS.link_phi_eq_of_root
#print axioms DLMST.SessionMergeDemo.idAcyclic
#print axioms DLMST.SessionMergeDemo.idLinkedAcyclic
#print axioms DLMST.SessionMergeDemo.demo_inc
#print axioms DLMST.SessionMergeDemo.demo_pot
#print axioms DLMST.Session.dep_ne_zero_of_nonfix
#print axioms DLMST.Session.sz_orbit_step
#print axioms DLMST.Session.sz_orbit_le_root
#print axioms DLMST.Session.two_mul_sz_le_rootO
#print axioms DLMST.Session.sz_le_card
#print axioms DLMST.Session.lev_le_lgStar_card
#print axioms DLMST.Session.lev_mono_parent
#print axioms DLMST.Session.SizeInv_compressP
#print axioms DLMST.Session.PSS
#print axioms DLMST.Session.PSS.find
#print axioms DLMST.Session.PSS.dep_le_log2
#print axioms DLMST.Session.PSS.lev_le
#print axioms DLMST.Session.PSS.find_cost_le
#print axioms DLMST.Session.PSS.link
#print axioms DLMST.Session.PSS.link_lev_le
#print axioms DLMST.SizeLevDemo.flatP
#print axioms DLMST.SizeLevDemo.flatS
#print axioms DLMST.SizeLevDemo.flatAcyclic
#print axioms DLMST.SizeLevDemo.flatInv
#print axioms DLMST.SizeLevDemo.flatPSS
#print axioms DLMST.SizeLevDemo.flat_lev_le
#print axioms DLMST.SizeLevDemo.flat_find_cost
#print axioms DLMST.ack
#print axioms DLMST.ack_zero
#print axioms DLMST.ack_succ
#print axioms DLMST.ack_self_le
#print axioms DLMST.ack_succ_ge
#print axioms DLMST.ack_mono_row
#print axioms DLMST.ack_mono_arg
#print axioms DLMST.ack_ge_succ
#print axioms DLMST.ack_one_succ_le
#print axioms DLMST.exists_ack_ge
#print axioms DLMST.double_iterate
#print axioms DLMST.ack_one_eq
#print axioms DLMST.ack_one_ge_pow
#print axioms DLMST.ack_two_one
#print axioms DLMST.ack_three_one_ge
#print axioms DLMST.alphaN
#print axioms DLMST.alphaN_spec
#print axioms DLMST.alphaN_min
#print axioms DLMST.alphaN_lt_iff
#print axioms DLMST.log2_le_log2
#print axioms DLMST.alphaN_mono
#print axioms DLMST.tpow_le_ack
#print axioms DLMST.alphaN_le_lgStar
#print axioms DLMST.alphaN_zero
#print axioms DLMST.alphaN_four
#print axioms DLMST.alphaN_32
#print axioms DLMST.alphaN_two_pow_65536

#print axioms DLMST.UBS.T.memT_merge
#print axioms DLMST.UBS.T.rootT_node
#print axioms DLMST.UBS.T.leavesT_rootT
#print axioms DLMST.UBS.T.memT_true_of_mem
#print axioms DLMST.UBS.T.memT_false_of_not_mem
#print axioms DLMST.UBS.T.not_true_of_false
#print axioms DLMST.UBS.T.parOf_of_memT_false
#print axioms DLMST.UBS.T.parOf_mem
#print axioms DLMST.UBS.T.parOf_rootT_nodup
#print axioms DLMST.UBS.T.parOf_fix_iff
#print axioms DLMST.UBS.T.parOf_node_of_mem_left
#print axioms DLMST.UBS.T.parOf_node_of_not_mem_left
#print axioms DLMST.UBS.T.dep_eq_zero_iff
#print axioms DLMST.UBS.T.orbit_mem
#print axioms DLMST.UBS.T.orbit_dep_eq_and_ne
#print axioms DLMST.UBS.T.orbit_mul_of_period
#print axioms DLMST.UBS.T.parOf_acyclic
#print axioms DLMST.UBS.T.dep_lt_sz
#print axioms DLMST.UBS.T.dep_lt_card_nodup
#print axioms DLMST.UBS.T.dep_parOf_eq
#print axioms DLMST.UBS.T.pot_parOf_eq
#print axioms DLMST.UBS.T.pot_parOf_le
#print axioms DLMST.UPlan.leavesT_tree_perm
#print axioms DLMST.UPlan.leavesT_tree_nodup
#print axioms DLMST.UPlan.pot_tree_le
#print axioms DLMST.UPlan.p4_pot_eq
#print axioms DLMST.UPlan.runPlan
#print axioms DLMST.UPlan.runPlan_agree
#print axioms DLMST.UPlan.runPlan_id_eq
#print axioms DLMST.Session.idx
#print axioms DLMST.Session.idx_root
#print axioms DLMST.Session.idx_nonroot
#print axioms DLMST.Session.idx_le_lev
#print axioms DLMST.Session.idx_spec
#print axioms DLMST.Session.not_ack_succ_of_idx_lt_lev
#print axioms DLMST.Session.idx_congr
#print axioms DLMST.Session.idx_eq_zero_of_parent_root
#print axioms DLMST.Session.idx_mono_of_parent_le
#print axioms DLMST.Session.PSS.idx
#print axioms DLMST.Session.PSS.idxPot
#print axioms DLMST.Session.PSS.idx_le_lev
#print axioms DLMST.Session.PSS.idx_le_lgStar
#print axioms DLMST.Session.PSS.idx_spec
#print axioms DLMST.Session.PSS.idx_lt_lev_bound
#print axioms DLMST.Session.PSS.idxPot_le
#print axioms DLMST.Session.PSS.idx_find_self
#print axioms DLMST.Session.PSS.idx_find_other
#print axioms DLMST.Session.PSS.idxPot_find_ge
#print axioms DLMST.SizeLevDemo.flat_idx_zero
#print axioms DLMST.SizeLevDemo.flat_idxPot
#print axioms DLMST.SizeLevDemo.flat_idxPot_le
#print axioms DLMST.Session.chainSet
#print axioms DLMST.Session.mem_chainSet
#print axioms DLMST.Session.rootO_not_mem_chainSet
#print axioms DLMST.Session.self_mem_chainSet_iff
#print axioms DLMST.Session.orbit_mem_chainSet
#print axioms DLMST.Session.rootO_orbit
#print axioms DLMST.Session.compressChain
#print axioms DLMST.Session.compressChain_of_mem
#print axioms DLMST.Session.compressChain_of_not_mem
#print axioms DLMST.Session.compressChain_root
#print axioms DLMST.Session.orbit_compressChain_below
#print axioms DLMST.Session.orbit_compressChain_mem
#print axioms DLMST.Session.compressChain_acyclic
#print axioms DLMST.Session.SizeInv_compressChain
#print axioms DLMST.Session.PSS.compress
#print axioms DLMST.Session.PSS.compress_p_mem
#print axioms DLMST.Session.PSS.compress_p_not_mem
#print axioms DLMST.Session.PSS.idx_compress_mem
#print axioms DLMST.Session.PSS.idx_compress_not_mem
#print axioms DLMST.Session.PSS.idxPot_compress_ge
#print axioms DLMST.SizeLevDemo.flat_chainSet_empty
#print axioms DLMST.SizeLevDemo.flat_compress_p
#print axioms DLMST.log2_lt_self
#print axioms DLMST.log2_pos_of_two_le
#print axioms DLMST.lgStar_log2
#print axioms DLMST.log2_pow_window
#print axioms DLMST.window_mul_le
#print axioms DLMST.master
#print axioms DLMST.demo_hrec
#print axioms DLMST.demo_master
#print axioms DLMST.Session.mem_desc
#print axioms DLMST.Session.orbit_add_reach
#print axioms DLMST.Session.desc_common_reachable
#print axioms DLMST.Session.sz_orbit_step_le
#print axioms DLMST.Session.sz_orbit_mono
#print axioms DLMST.Session.two_pow_mul_le_orbit
#print axioms DLMST.Session.two_mul_sz_of_reach
#print axioms DLMST.Session.log2_sz_lt_of_reach
#print axioms DLMST.Session.desc_disjoint_of_log2_eq
#print axioms DLMST.Session.class_sum_le
#print axioms DLMST.Session.class_card_mul_le
#print axioms DLMST.Session.class_card_le
#print axioms DLMST.Session.orbit_const
#print axioms DLMST.Session.OrbitAcyclic_const
#print axioms DLMST.Session.orbit_demoP
#print axioms DLMST.Session.demo_mass
#print axioms DLMST.Session.demo_size
#print axioms DLMST.Session.demo_class_zero
#print axioms DLMST.Session.rootO_mem_roots
#print axioms DLMST.Session.desc_rootO_self
#print axioms DLMST.Session.desc_disjoint_roots
#print axioms DLMST.Session.roots_biUnion_univ
#print axioms DLMST.Session.roots_sum_eq
#print axioms DLMST.Session.mass_sz_le_card
#print axioms DLMST.Session.not_two_full_roots
#print axioms DLMST.Session.class_card_eq_zero_of_lt
#print axioms DLMST.Session.demo_roots_sum
#print axioms DLMST.Session.desc_linkP_of_ne
#print axioms DLMST.Session.desc_linkP_a
#print axioms DLMST.Session.MassInv_linkP
#print axioms DLMST.Session.chainP_zero
#print axioms DLMST.Session.chainP_one
#print axioms DLMST.Session.chainP_two
#print axioms DLMST.Session.chain_orbit0
#print axioms DLMST.Session.chain_orbit1
#print axioms DLMST.Session.chain_orbit2
#print axioms DLMST.Session.fin3_three
#print axioms DLMST.Session.chain_acyclic
#print axioms DLMST.Session.chain_orbit_one_zero
#print axioms DLMST.Session.chain_orbit_two_zero
#print axioms DLMST.Session.chain_roots
#print axioms DLMST.Session.chain_rootO
#print axioms DLMST.Session.chain_dep_ge_two
#print axioms DLMST.Session.chain_mem0
#print axioms DLMST.Session.chain_mem1
#print axioms DLMST.Session.chain_compress
#print axioms DLMST.Session.desc_one
#print axioms DLMST.Session.chain_mass
#print axioms DLMST.Session.desc_new_one
#print axioms DLMST.Session.mass_compress_fails
#print axioms DLMST.Session.Shortcut.of_eq
#print axioms DLMST.Session.orbit_shortcut
#print axioms DLMST.Session.Shortcut.trans
#print axioms DLMST.Session.Shortcut.acyclic
#print axioms DLMST.Session.sz_orbit_mono_from
#print axioms DLMST.Session.Shortcut.sz_mono
#print axioms DLMST.Session.Shortcut.rootO_eq
#print axioms DLMST.Session.sizeInv_of_shortcut
#print axioms DLMST.Session.Shortcut.lev_le
#print axioms DLMST.Session.compressChain_shortcut
#print axioms DLMST.Session.chain_shortcut
#print axioms DLMST.Session.chain_shortcut_not_mass
#print axioms DLMST.Session.log2_parent_lt_root
#print axioms DLMST.Session.orbit_inj_below
#print axioms DLMST.Session.rankUsed
#print axioms DLMST.Session.rankUsed_le_card
#print axioms DLMST.Session.rankUsed_step
#print axioms DLMST.Session.mem_gradSet
#print axioms DLMST.Session.gradSet_card
#print axioms DLMST.Session.rankUsed_grad_step
#print axioms DLMST.Session.compress_pot_add
#print axioms DLMST.Session.compress_find_budget
#print axioms DLMST.Session.rankBudget
#print axioms DLMST.Session.find_budget_decr
#print axioms DLMST.Session.run_budget
#print axioms DLMST.Session.run_cost_le
#print axioms DLMST.Session.t_acyclic
#print axioms DLMST.Session.t_size
#print axioms DLMST.Session.t_rankUsed
#print axioms DLMST.Session.t_rankUsed'
#print axioms DLMST.Session.t_gradSet_card
#print axioms DLMST.Session.t_graduation
#print axioms DLMST.Session.t_run_cost
#print axioms DLMST.Session.rankUsed_linkP_ge
#print axioms DLMST.Session.link_rankBudget_decr
#print axioms DLMST.Session.run_link_step
#print axioms DLMST.Session.runPhaseRank_budget
#print axioms DLMST.Session.runPhaseRank_cost
#print axioms DLMST.LinkDemo.flat_base_rankUsed
#print axioms DLMST.LinkDemo.flat_link_rankUsed
#print axioms DLMST.LinkDemo.flat_link_graduation
#print axioms DLMST.LinkDemo.flat_link_budget
#print axioms DLMST.LinkDemo.flat_phase_demo
#print axioms DLMST.Session.exists_orbit_rootO_of_ne
#print axioms DLMST.Session.fix_of_rootO_self
#print axioms DLMST.Session.Shortcut.linkP
#print axioms DLMST.Session.Shortcut.p_fix_of_f_root
#print axioms DLMST.Session.shortcut_compressChain
#print axioms DLMST.TwoLayerDemo.flat_sc
#print axioms DLMST.TwoLayerDemo.flat_link_sc
#print axioms DLMST.TwoLayerDemo.flat_p_fix
#print axioms DLMST.TwoLayerDemo.flat_compress_sc
#print axioms DLMST.Session.LSS.acp
#print axioms DLMST.Session.LSS.find_p
#print axioms DLMST.Session.LSS.find_f
#print axioms DLMST.Session.LSS.find_sz
#print axioms DLMST.Session.LSS.link_p
#print axioms DLMST.Session.LSS.link_f
#print axioms DLMST.Session.LSS.link_sz
#print axioms DLMST.Session.LSS.toPSS_p
#print axioms DLMST.Session.LSS.toPSS_sz
#print axioms DLMST.Session.LSS.runFind_f
#print axioms DLMST.Session.LSS.runFind_sz
#print axioms DLMST.LSSDemo.flat_mass
#print axioms DLMST.LSSDemo.flatLSS_find_sz
#print axioms DLMST.LSSDemo.flatLSS_link_sz
#print axioms DLMST.LSSDemo.flatLSS_link_mass
#print axioms DLMST.LSSDemo.flatLSS_link_sc
#print axioms DLMST.Session.dep_congr
#print axioms DLMST.Session.rootO_congr
#print axioms DLMST.Session.chainSet_congr
#print axioms DLMST.Session.compressChain_congr
#print axioms DLMST.Session.dep_congr_p
#print axioms DLMST.Session.compress_congr_aux
#print axioms DLMST.Session.runCompress_p_sz_congr
#print axioms DLMST.Session.costFind_congr_p
#print axioms DLMST.Session.costRun_congr_p
#print axioms DLMST.Session.LSS.runFind_p_sz
#print axioms DLMST.Session.LSS.costRun_eq
#print axioms DLMST.Session.LSS.runFind_cost
#print axioms DLMST.TwoLayerSimDemo.flatLSS_cost_nil
#print axioms DLMST.TwoLayerSimDemo.flatLSS_ledger
#print axioms DLMST.Session.LSS.p_fix_of_f_root
#print axioms DLMST.Session.LSS.link_toPSS_p
#print axioms DLMST.Session.LSS.link_toPSS_sz
#print axioms DLMST.Session.LSS.runPhase_budget
#print axioms DLMST.Session.LSS.runPhase_cost
#print axioms DLMST.PhaseLSSDemo.flatLSS_phase
#print axioms DLMST.Session.LSS.runFind_budget
#print axioms DLMST.Session.LSS.link_budget
#print axioms DLMST.Session.LTrace.cost_budget
#print axioms DLMST.Session.LTrace.cost_le
#print axioms DLMST.LSSRunDemo.flat_root0
#print axioms DLMST.LSSRunDemo.flat_root1
#print axioms DLMST.LSSRunDemo.flat_ne
#print axioms DLMST.LSSRunDemo.flat_le
#print axioms DLMST.LSSRunDemo.flat_card
#print axioms DLMST.LSSRunDemo.flatLinked_p0
#print axioms DLMST.LSSRunDemo.flatLinked_cost0
#print axioms DLMST.LSSRunDemo.demo_cost
#print axioms DLMST.LSSRunDemo.demo_len
#print axioms DLMST.LSSRunDemo.demo_ledger
#print axioms DLMST.Session.iter_logStar
#print axioms DLMST.Session.iter_premise_demo
#print axioms DLMST.Session.iter_demo
#print axioms DLMST.Session.lev_p_ge
#print axioms DLMST.Session.lev_orbit_mono
#print axioms DLMST.Session.lev_rootO_ge
#print axioms DLMST.Session.lev_chain_le_lgStar
#print axioms DLMST.Session.lev_compressChain_ge
#print axioms DLMST.LevelPathDemo.flat_lev_p
#print axioms DLMST.LevelPathDemo.flat_lev_root
#print axioms DLMST.LevelPathDemo.flat_lev_compress
#print axioms DLMST.Session.riseCount_const
#print axioms DLMST.Session.riseCount_mono
#print axioms DLMST.Session.riseCount_le
#print axioms DLMST.Session.lev_riseCount_le
#print axioms DLMST.Session.lev_riseCount_le_of_le
#print axioms DLMST.LevelCountDemo.flat_lev_zero
#print axioms DLMST.LevelCountDemo.flat_riseCount
#print axioms DLMST.LevelCountDemo.flat_rise_ledger
#print axioms DLMST.LevelCountDemo.steepAcyclic
#print axioms DLMST.LevelCountDemo.steep_lev0
#print axioms DLMST.LevelCountDemo.steep_lev1
#print axioms DLMST.LevelCountDemo.steep_rise
#print axioms DLMST.LevelCountDemo.steep_ledger
#print axioms DLMST.Session.two_pow_mul_le_of_double
#print axioms DLMST.Session.window_lt_of_double
#print axioms DLMST.Session.orbit_double_step
#print axioms DLMST.Session.orbit_window_growth
#print axioms DLMST.Session.orbit_same_window_lt
#print axioms DLMST.Session.lev_run_lt_tpow
#print axioms DLMST.LevelWindowDemo.flat_dep
#print axioms DLMST.LevelWindowDemo.flat_window
#print axioms DLMST.LevelWindowDemo.steep_growth
#print axioms DLMST.LevelWindowDemo.flat_run
#print axioms DLMST.LevelWindowDemo.winAcyclic
#print axioms DLMST.LevelWindowDemo.winInv
#print axioms DLMST.LevelWindowDemo.win_dep_ne
#print axioms DLMST.LevelWindowDemo.win_lev0
#print axioms DLMST.LevelWindowDemo.win_lev3
#print axioms DLMST.LevelWindowDemo.win_run
#print axioms DLMST.Session.sizeLink_self_le
#print axioms DLMST.Session.sizeLink_pos
#print axioms DLMST.Session.lev_mono_table
#print axioms DLMST.Session.lev_sizeLink_ge
#print axioms DLMST.Session.LTrace.sz_mono
#print axioms DLMST.Session.LTrace.lev_mono
#print axioms DLMST.Session.LTrace.lev_between
#print axioms DLMST.TraceLevelDemo.flat_trace_lev
#print axioms DLMST.TraceLevelDemo.demo_lev_strict
#print axioms DLMST.TraceLevelDemo.demo_trace_mono
#print axioms DLMST.Session.PSS.rootO_compress
#print axioms DLMST.Session.LSS.find_rootO
#print axioms DLMST.Session.LSS.runFind_rootO
#print axioms DLMST.RootStableDemo.flat_find_root
#print axioms DLMST.RootStableDemo.flat_run_root
#print axioms DLMST.Session.rootO_linkP
#print axioms DLMST.Session.rootO_linkP_a
#print axioms DLMST.Session.rootO_linkP_b
#print axioms DLMST.Session.LSS.link_rootO
#print axioms DLMST.Session.LSS.link_find_rootO
#print axioms DLMST.MergeRootDemo.flat_rootO_all
#print axioms DLMST.MergeRootDemo.flat_link_root
#print axioms DLMST.MergeRootDemo.flat_link_find_root
#print axioms DLMST.MergeRootDemo.demoP3_acyclic
#print axioms DLMST.MergeRootDemo.demo_rootO_two
#print axioms DLMST.MergeRootDemo.demo_link_root_two
#print axioms DLMST.MergeRootDemo.demo_link_root_zero
#print axioms DLMST.Session.idx_eq_zero_of_lev_zero
#print axioms DLMST.IdxFailDemo.pA_zero
#print axioms DLMST.IdxFailDemo.pAInv
#print axioms DLMST.IdxFailDemo.auxA
#print axioms DLMST.IdxFailDemo.pAAcyclic
#print axioms DLMST.IdxFailDemo.levA_two
#print axioms DLMST.IdxFailDemo.idxA_two
#print axioms DLMST.IdxFailDemo.findA_idx_two
#print axioms DLMST.IdxFailDemo.idx_strict_fails
#print axioms DLMST.IdxFailDemo.pB_zero
#print axioms DLMST.IdxFailDemo.pBInv
#print axioms DLMST.IdxFailDemo.auxB
#print axioms DLMST.IdxFailDemo.pBAcyclic
#print axioms DLMST.IdxFailDemo.levB_one
#print axioms DLMST.IdxFailDemo.levB_zero
#print axioms DLMST.IdxFailDemo.rootB_two
#print axioms DLMST.IdxFailDemo.lev_parent_not_strict
#print axioms DLMST.Session.LTrace.root_double
#print axioms DLMST.Session.LTrace.changes_le
#print axioms DLMST.RootCountDemo.flat_link_changes
#print axioms DLMST.RootCountDemo.flat_link_changes_root
#print axioms DLMST.RootCountDemo.flat_changes_le
#print axioms DLMST.Session.PSS.prk_compress_lt_of_eff
#print axioms DLMST.Session.PSS.prk_compress_ge
#print axioms DLMST.Session.PSS.effCount_add_le
#print axioms DLMST.Session.PSS.prk_le_card
#print axioms DLMST.Session.PSS.effCount_le
#print axioms DLMST.GradCountDemo.chain_root_three
#print axioms DLMST.GradCountDemo.demo_eff_three
#print axioms DLMST.GradCountDemo.demo_eff_two
#print axioms DLMST.GradCountDemo.demo_eff_root
#print axioms DLMST.GradCountDemo.chain_compress_two
#print axioms DLMST.GradCountDemo.chain_eff_two_after
#print axioms DLMST.GradCountDemo.demo_effCount
#print axioms DLMST.GradCountDemo.demo_effCount_two
#print axioms DLMST.GradCountDemo.demo_effCount_le
#print axioms DLMST.Session.prk_linkP_ge
#print axioms DLMST.Session.PSS.prk_link_ge
#print axioms DLMST.LinkRankDemo.orbit_pC_two
#print axioms DLMST.LinkRankDemo.orbit_pC_step
#print axioms DLMST.LinkRankDemo.pC_acyclic
#print axioms DLMST.LinkRankDemo.pC_inv
#print axioms DLMST.LinkRankDemo.demo_prk_link_strict
#print axioms DLMST.LinkRankDemo.demo_prk_link_three
#print axioms DLMST.Session.LSS.find_toPSS_p
#print axioms DLMST.Session.LSS.find_toPSS_sz
#print axioms DLMST.Session.LTrace.effTotal_add_le
#print axioms DLMST.Session.LTrace.effTotal_le
#print axioms DLMST.EffTraceDemo.flat_eff_zero
#print axioms DLMST.EffTraceDemo.demo_flat_eff
#print axioms DLMST.EffTraceDemo.demo_flat_eff_le
#print axioms DLMST.ChainTraceDemo.pD_ne_two
#print axioms DLMST.ChainTraceDemo.orbit_pD_off
#print axioms DLMST.ChainTraceDemo.orbit_pD_two
#print axioms DLMST.ChainTraceDemo.pD_acyclic
#print axioms DLMST.ChainTraceDemo.desc_pD_zero
#print axioms DLMST.ChainTraceDemo.desc_pD_one
#print axioms DLMST.ChainTraceDemo.desc_pD_two
#print axioms DLMST.ChainTraceDemo.desc_pD_other
#print axioms DLMST.ChainTraceDemo.pD_mass
#print axioms DLMST.ChainTraceDemo.pD_size
#print axioms DLMST.ChainTraceDemo.pD_root_two
#print axioms DLMST.ChainTraceDemo.mem_chain_two
#print axioms DLMST.ChainTraceDemo.eff_cond_two
#print axioms DLMST.ChainTraceDemo.demo_effTotal_two
#print axioms DLMST.ChainTraceDemo.demo_find_p_two
#print axioms DLMST.ChainTraceDemo.demo_effTotal_le
#print axioms DLMST.ChainTraceDemo.demo_effTotal_root
#print axioms DLMST.Session.LTrace.bill
#print axioms DLMST.Session.LTrace.bill_le
#print axioms DLMST.Session.LTrace.totalBill
#print axioms DLMST.Session.LTrace.totalBill_le
#print axioms DLMST.JointBillDemo.demo_flat_bill
#print axioms DLMST.JointBillDemo.demo_flat_bill_root
#print axioms DLMST.JointBillDemo.demo_tD_bill_two
#print axioms DLMST.JointBillDemo.demo_tD_bill_root
#print axioms DLMST.JointBillDemo.demo_tD_bill_le
#print axioms DLMST.JointBillDemo.demo_tD_totalBill_le
#print axioms DLMST.JointBillDemo.demo_flat_totalBill_le
#print axioms DLMST.Session.lev_congr
#print axioms DLMST.Session.idx_mono_of_parent_le'
#print axioms DLMST.Session.PSS.idx_link_ge
#print axioms DLMST.Session.PSS.idx_compress_ge_all
#print axioms DLMST.Session.PSS.idx_runCompress_ge
#print axioms DLMST.Session.LSS.idx_find_ge
#print axioms DLMST.Session.LSS.idx_runFind_ge
#print axioms DLMST.Session.LTrace.idx_nondec
#print axioms DLMST.Session.LTrace.idx_le_lgStar
#print axioms DLMST.Session.idx_grow
#print axioms DLMST.Session.PSS.idx_compress_grow
#print axioms DLMST.IdxTraceDemo.demo_ld_idx_nondec
#print axioms DLMST.IdxTraceDemo.demo_ld_idx_le_lgStar
#print axioms DLMST.IdxTraceDemo.demo_flat_idx_nondec
#print axioms DLMST.IdxTraceDemo.pE_two
#print axioms DLMST.IdxTraceDemo.pE_one
#print axioms DLMST.IdxTraceDemo.orbit_pE_one
#print axioms DLMST.IdxTraceDemo.orbit_pE_two
#print axioms DLMST.IdxTraceDemo.orbit_pE_off
#print axioms DLMST.IdxTraceDemo.pE_acyclic
#print axioms DLMST.IdxTraceDemo.szE_inv
#print axioms DLMST.IdxTraceDemo.rootE_two
#print axioms DLMST.IdxTraceDemo.mem_chain_twoE
#print axioms DLMST.IdxTraceDemo.levE_two
#print axioms DLMST.IdxTraceDemo.idxE_two_before
#print axioms DLMST.IdxTraceDemo.idxE_two_after
#print axioms DLMST.IdxTraceDemo.demo_idx_grow
#print axioms DLMST.IdxTraceDemo.demo_idx_grow_value
#print axioms DLMST.Session.lev_mono_of_le
#print axioms DLMST.Session.PSS.szp_le_card
#print axioms DLMST.Session.PSS.level_compress_ge
#print axioms DLMST.Session.PSS.level_link_ge
#print axioms DLMST.Session.PSS.level_runCompress_ge
#print axioms DLMST.Session.LSS.level_find_ge
#print axioms DLMST.Session.LSS.level_runFind_ge
#print axioms DLMST.Session.LTrace.level_nondec
#print axioms DLMST.Session.LTrace.level_le_lgStar
#print axioms DLMST.Session.roots_level_card_mul_le
#print axioms DLMST.Session.roots_level_card_le_div
#print axioms DLMST.LevelTraceDemo.demo_ld_level_before
#print axioms DLMST.LevelTraceDemo.demo_ld_level_after
#print axioms DLMST.LevelTraceDemo.demo_level_strict
#print axioms DLMST.LevelTraceDemo.demo_level_nondec
#print axioms DLMST.LevelTraceDemo.demo_level_le_lgStar
#print axioms DLMST.LevelTraceDemo.demo_roots_level
#print axioms DLMST.LevelTraceDemo.demo_roots_level_le
#print axioms DLMST.LevelTraceDemo.demo_roots_level_div
#print axioms DLMST.Session.idx_eq_zero_of_same_level
#print axioms DLMST.Session.lev_parent_lt_of_idx_eq_lev
#print axioms DLMST.Session.idx_zero_or_lev_lt_parent
#print axioms DLMST.Session.dep_le_of_fix
#print axioms DLMST.Session.countP_le_riseCount
#print axioms DLMST.Session.posIdxCount_le
#print axioms DLMST.Session.LSS.posIdxCount_le
#print axioms DLMST.SameLevelDemo.pB_one
#print axioms DLMST.SameLevelDemo.same_level_demo
#print axioms DLMST.SameLevelDemo.pB_two_level
#print axioms DLMST.SameLevelDemo.demo_rise
#print axioms DLMST.SameLevelDemo.demo_or
#print axioms DLMST.SameLevelDemo.depE_two
#print axioms DLMST.SameLevelDemo.not_mem_zeroE
#print axioms DLMST.SameLevelDemo.compress_p_two
#print axioms DLMST.SameLevelDemo.compress_p_zero
#print axioms DLMST.SameLevelDemo.dep_compress_two
#print axioms DLMST.SameLevelDemo.demo_pos_count
#print axioms DLMST.SameLevelDemo.demo_pos_count_le
#print axioms DLMST.SameLevelDemo.flat_pos_count
#print axioms DLMST.Session.LSS.sameLev_add_rise
#print axioms DLMST.Session.idx_pos_imp_lev_lt_parent
#print axioms DLMST.Session.countP_le_of_imp
#print axioms DLMST.Session.countP_add_of_excl
#print axioms DLMST.Session.countP_one_of
#print axioms DLMST.Session.countP_one_of_not
#print axioms DLMST.Session.zeroIdxCount_add_posIdxCount
#print axioms DLMST.Session.dep_le_zeroIdx_add_lgStar
#print axioms DLMST.Session.sameLev_add_rise
#print axioms DLMST.Session.sameLevCount_le_zeroIdxCount
#print axioms DLMST.Session.posIdxCount_le_riseStepCount
#print axioms DLMST.Session.riseStepCount_le_lgStar
#print axioms DLMST.Session.dep_le_sameLev_add_lgStar
#print axioms DLMST.Session.lev_eq_of_sameLev_steps
#print axioms DLMST.Session.LSS.zeroIdx_add_posIdx
#print axioms DLMST.IdxSplitDemo.S8_p_one
#print axioms DLMST.IdxSplitDemo.S8_p_zero
#print axioms DLMST.IdxSplitDemo.S8_lev_one
#print axioms DLMST.IdxSplitDemo.S8_lev_zero
#print axioms DLMST.IdxSplitDemo.S8_idx_one
#print axioms DLMST.IdxSplitDemo.depS8_one
#print axioms DLMST.IdxSplitDemo.s8_sameLev
#print axioms DLMST.IdxSplitDemo.s8_rise
#print axioms DLMST.IdxSplitDemo.s8_zeroIdx
#print axioms DLMST.IdxSplitDemo.s8_posIdx
#print axioms DLMST.IdxSplitDemo.s8_split
#print axioms DLMST.IdxSplitDemo.s8_zeroSplit
#print axioms DLMST.IdxSplitDemo.s8_dep_bound
#print axioms DLMST.IdxSplitDemo.sev_rise
#print axioms DLMST.IdxSplitDemo.sev_riseStep
#print axioms DLMST.IdxSplitDemo.sev_sameLev
#print axioms DLMST.IdxSplitDemo.sev_split
#print axioms DLMST.IdxSplitDemo.win_const
#print axioms DLMST.IdxSplitDemo.flat_sameLev
#print axioms DLMST.IdxSplitDemo.flat_zeroSplit
#print axioms DLMST.Session.countP_eq_zero
#print axioms DLMST.Session.countP_le_of_imp_lt
#print axioms DLMST.Session.countP_eq_sum_range
#print axioms DLMST.Session.lev_window_from
#print axioms DLMST.Session.countP_window
#print axioms DLMST.Session.window_sub_le
#print axioms DLMST.Session.sameLevAt_le_tpow
#print axioms DLMST.Session.sameLevCount_eq_sum
#print axioms DLMST.Session.sameLevCount_le_sum_tpow
#print axioms DLMST.Session.dep_le_sum_tpow_add_lgStar
#print axioms DLMST.Session.LSS.sameLevAt_le_tpow
#print axioms DLMST.Session.LSS.sameLevCount_le_sum_tpow
#print axioms DLMST.LevelSplitDemo.S8_p_one
#print axioms DLMST.LevelSplitDemo.S8_lev_one
#print axioms DLMST.LevelSplitDemo.S8_lev_zero
#print axioms DLMST.LevelSplitDemo.depS8_one
#print axioms DLMST.LevelSplitDemo.s8_level_two
#print axioms DLMST.LevelSplitDemo.s8_level_three
#print axioms DLMST.LevelSplitDemo.s8_lt_tpow_two
#print axioms DLMST.LevelSplitDemo.s8_sum_eq
#print axioms DLMST.LevelSplitDemo.s8_sum_bound
#print axioms DLMST.LevelSplitDemo.s8_dep_bound
#print axioms DLMST.LevelSplitDemo.flat_sameLevAt
#print axioms DLMST.LevelSplitDemo.flat_sum_bound
#print axioms DLMST.LevelSplitDemo.sev_level_bound
#print axioms DLMST.LevelSplitDemo.sev_sum_bound
#print axioms DLMST.Session.sum_range_add'
#print axioms DLMST.Session.div_pow_shift
#print axioms DLMST.Session.geom_div_aux
#print axioms DLMST.Session.geom_div_le
#print axioms DLMST.Session.log2_lt_tpow_of_lev
#print axioms DLMST.Session.tpow_le_log2_of_lev
#print axioms DLMST.Session.mem_levelClass
#print axioms DLMST.Session.mem_levelFiber
#print axioms DLMST.Session.levelClass_card_mul_le
#print axioms DLMST.Session.levelClass_card_le
#print axioms DLMST.Session.LSS.levelClass_card_mul_le
#print axioms DLMST.LevelCardDemo.demo_level_zero
#print axioms DLMST.LevelCardDemo.demo_level_two
#print axioms DLMST.LevelCardDemo.demo_two_lev
#print axioms DLMST.LevelCardDemo.demo_zero_lev
#print axioms DLMST.LevelCardDemo.demo_level_two_div
#print axioms DLMST.Session.countP_eq_card_filter
#print axioms DLMST.Session.orbit_inj_le_dep
#print axioms DLMST.Session.sameLevAt_le_levelClass
#print axioms DLMST.Session.sameLevAt_le_card_bound
#print axioms DLMST.Session.sameLevAt_le_min
#print axioms DLMST.Session.sameLevCount_le_sum_min
#print axioms DLMST.Session.dep_le_sum_min_add_lgStar
#print axioms DLMST.Session.LSS.sameLevAt_le_levelClass
#print axioms DLMST.ChargeInjDemo.s8_charge
#print axioms DLMST.ChargeInjDemo.demo_levelClass
#print axioms DLMST.ChargeInjDemo.demo_min
#print axioms DLMST.ChargeInjDemo.demo_sum_min
#print axioms DLMST.ChargeInjDemo.demo_dep_min
#print axioms DLMST.Session.two_mul_le_pow
#print axioms DLMST.Session.two_mul_tpow_le
#print axioms DLMST.Session.geom_tpow_le_pred
#print axioms DLMST.Session.minSum_le_two_card
#print axioms DLMST.Session.one_le_minBound
#print axioms DLMST.Session.dep_le_minSum_of_levelClass
#print axioms DLMST.Session.costRun_le_of_levelClass
#print axioms DLMST.Session.LSS.costRun_le
#print axioms DLMST.Session.LSS.costRun_le_two_card
#print axioms DLMST.Session.LTrace.cost_le_persplit
#print axioms DLMST.Session.LTrace.cost_le_persplit_two_card
#print axioms DLMST.Session.LTrace.cost_le_min
#print axioms DLMST.ChargeSumDemo.minSum_two
#print axioms DLMST.ChargeSumDemo.minSum_four
#print axioms DLMST.ChargeSumDemo.minBound_two
#print axioms DLMST.ChargeSumDemo.minSum_two_card
#print axioms DLMST.ChargeSumDemo.flat_run_bound
#print axioms DLMST.ChargeSumDemo.demo_trace_bound
#print axioms DLMST.ChargeSumDemo.demo_trace_min
#print axioms DLMST.Session.doubling_chain_window
#print axioms DLMST.Session.mem_sameLevNodes
#print axioms DLMST.Session.sameLevNodes_le_levelClass
#print axioms DLMST.Session.sameLevNodes_mul_le
#print axioms DLMST.Session.sum_sameLevNodes_mul_le
#print axioms DLMST.Session.LSS.sameLevNodes_mul_le
#print axioms DLMST.Session.LSS.sum_sameLevNodes_mul_le
#print axioms DLMST.WindowChainDemo.chain_demo
#print axioms DLMST.WindowChainDemo.s4_sameLevNodes_mul_le
#print axioms DLMST.WindowChainDemo.s4_sum_le
#print axioms DLMST.WindowChainDemo.flat_sum_le
#print axioms DLMST.Session.winSlack_le
#print axioms DLMST.Session.winSlack_mono
#print axioms DLMST.Session.winSlack_decr
#print axioms DLMST.Session.LSS.sz_p_find_ge
#print axioms DLMST.Session.LSS.sz_p_link_ge
#print axioms DLMST.Session.charge_rootO
#print axioms DLMST.Session.charge_win
#print axioms DLMST.Session.find_slack
#print axioms DLMST.Session.chgList_slack
#print axioms DLMST.Session.LTrace.chg_slack
#print axioms DLMST.Session.LTrace.chg_le_tpow
#print axioms DLMST.Session.sum_tpow_lev_eq
#print axioms DLMST.Session.sum_levelClass_mul_le
#print axioms DLMST.Session.LTrace.chgAll_le
#print axioms DLMST.ChargeTraceDemo.winSlack_zero
#print axioms DLMST.ChargeTraceDemo.winSlack_demo
#print axioms DLMST.ChargeTraceDemo.flat_chgAll_le
#print axioms DLMST.Session.chargedAt_eq_sum
#print axioms DLMST.Session.chargedCnt_eq_sum
#print axioms DLMST.Session.chargedCnt_eq_sum_chargedAt
#print axioms DLMST.Session.sameLevAt_le_chargedAt_add
#print axioms DLMST.Session.sameLevCount_le_chargedCnt
#print axioms DLMST.Session.dep_le_chargedCnt_add
#print axioms DLMST.Session.LTrace.chg_eq_zero_of_lt
#print axioms DLMST.Session.chgList_eq_zero_of_ne
#print axioms DLMST.Session.LTrace.chg_eq_zero_of_gt
#print axioms DLMST.Session.two_mul_le_two_pow
#print axioms DLMST.Session.sum_tpow_range_le_two_mul
#print axioms DLMST.Session.LTrace.sum_chg_u_le
#print axioms DLMST.Session.LTrace.chgTot_le
#print axioms DLMST.Session.LSS.costRun_eq_depSum
#print axioms DLMST.Session.sum_chgList_eq
#print axioms DLMST.Session.depSumList_le_chg
#print axioms DLMST.Session.LTrace.depSum_le_chgTot_add
#print axioms DLMST.Session.LTrace.cost_le_depSum_add
#print axioms DLMST.Session.LTrace.cost_le_logStar
#print axioms DLMST.Session.LTrace.cost_le_min_logStar
#print axioms DLMST.FinalChargeDemo.flat_chgTot_le
#print axioms DLMST.FinalChargeDemo.demo_cost_logStar
#print axioms DLMST.FinalChargeDemo.two_mul_demo
#print axioms DLMST.FinalChargeDemo.sum_tpow_demo
#print axioms DLMST.FinalChargeDemo.demoTrace_chgTot
#print axioms DLMST.FinalChargeDemo.demoTrace_cost
#print axioms DLMST.FinalChargeDemo.demoTrace_min
#print axioms DLMST.Session.initLSS_rootO
#print axioms DLMST.Session.conn_empty
#print axioms DLMST.Session.rootO_linkP_eq_iff
#print axioms DLMST.Session.scanL1_spec
#print axioms DLMST.Session.scanHa
#print axioms DLMST.Session.scanHb
#print axioms DLMST.Session.mass_add_le_card
#print axioms DLMST.Session.spec_of_link
#print axioms DLMST.Session.scanStepT_fst
#print axioms DLMST.Session.scanStep_spec
#print axioms DLMST.Session.scanRun_spec
#print axioms DLMST.Session.init_spec
#print axioms DLMST.Session.LTrace.trans_cost
#print axioms DLMST.Session.LTrace.trans_len
#print axioms DLMST.Session.scanStepT_budget
#print axioms DLMST.Session.scanStepT_len
#print axioms DLMST.Session.scanTrace_fst
#print axioms DLMST.Session.scanTrace_budget
#print axioms DLMST.Session.scanTrace_cost_le
#print axioms DLMST.Session.scanTrace_len_le
#print axioms DLMST.Session.scanTrace_cost_le_logStar
#print axioms DLMST.DriverLite.scanOfSlot_nodup
#print axioms DLMST.DriverLite.flat_nodup
#print axioms DLMST.DriverLite.flat_toFinset
#print axioms DLMST.DriverLite.flat_length
#print axioms DLMST.DriverLite.scan_spec
#print axioms DLMST.DriverLite.scanTrace_spec
#print axioms DLMST.DriverLite.scan_cost_le
#print axioms DLMST.DriverLite.scan_cost_le_logStar
#print axioms DLMST.ScanUFDemo.demo_root
#print axioms DLMST.ScanUFDemo.demo_cost_le
#print axioms DLMST.AlgoBill.scanBill_le
#print axioms DLMST.AlgoBill.scanBill_le_logStar
#print axioms DLMST.AlgoBill.callBill_le
#print axioms DLMST.AlgoBill.callBill_le_logStar
#print axioms DLMST.AlgoBill.callBill_eq_zero_of_empty
#print axioms DLMST.AlgoBill.callBill_le_verts
#print axioms DLMST.AlgoBill.callBill_le_verts_logStar
#print axioms DLMST.AlgoBill.level_bill_le
#print axioms DLMST.AlgoBill.level_bill_le_logStar
#print axioms DLMST.AlgoBill.family_bill_le
#print axioms DLMST.AlgoBill.family_bill_le_logStar
#print axioms DLMST.AlgoBill.family_bill_real_le
#print axioms DLMST.AlgoBill.family_bill_real_le_logStar
#print axioms DLMST.AlgoBill.whole_algo_bill_log2
#print axioms DLMST.AlgoBill.whole_algo_bill_logStar
#print axioms DLMST.DrvRamDemo.demo_scanBill
#print axioms DLMST.DrvRamDemo.demo_scanBill_logStar
#print axioms DLMST.DrvRamDemo.demo_level_bill
#print axioms DLMST.Session.PInv
#print axioms DLMST.Session.PInv.univ
#print axioms DLMST.Session.PInv.init
#print axioms DLMST.Session.orbit_mem_of_closed
#print axioms DLMST.Session.rootO_mem_of_closed
#print axioms DLMST.Session.PInv.find
#print axioms DLMST.Session.PInv.link
#print axioms DLMST.Session.PInv.runFind
#print axioms DLMST.Session.PInv.scanStep
#print axioms DLMST.Session.PInv.scanRun
#print axioms DLMST.Session.rankUsed_init
#print axioms DLMST.Session.rankUsed_le_cardFinset
#print axioms DLMST.Session.scanTrace_cost_le_S
#print axioms DLMST.DriverLite.flat_ends
#print axioms DLMST.DriverLite.scan_cost_le_P
#print axioms DLMST.AlgoBill.callBill_le_P
#print axioms DLMST.AlgoBill.level_bill_le_P
#print axioms DLMST.AlgoBill.family_bill_le_P
#print axioms DLMST.AlgoBill.family_bill_real_le_P
#print axioms DLMST.AlgoBill.whole_algo_bill_linear
#print axioms DLMST.BudgetPDemo.demo_pinv_init
#print axioms DLMST.BudgetPDemo.demo_pinv_step
#print axioms DLMST.BudgetPDemo.demo_rankUsed_le
#print axioms DLMST.BudgetPDemo.demo_scan_P
#print axioms DLMST.BudgetPDemo.demo_scanBill_P_val
#print axioms DLMST.Strategy.ofRoundDataTLeaf_wf
#print axioms DLMST.Strategy.ofRoundDataTLeaf_leaf
#print axioms DLMST.display_of_roundDataLeaf_nat
#print axioms DLMST.theorem_4_1_of_display
#print axioms DLMST.theorem_4_1
#print axioms DLMST.theorem_4_1_of_counts
#print axioms DLMST.costFN_stab
#print axioms DLMST.costFN_eq_of_card_le
#print axioms DLMST.treeCost_eq
#print axioms DLMST.treeCost_empty
#print axioms DLMST.treeCost_ge
#print axioms DLMST.treeCost_zero
#print axioms DLMST.treeCost_rec
#print axioms DLMST.theorem_4_1_cost
#print axioms DLMST.treeCost_ofSlotLeaf_ge
#print axioms DLMST.Strategy.mem_kidsVerts
#print axioms DLMST.Strategy.kidsVerts_subset_P
#print axioms DLMST.Strategy.kidsVerts_card_le_P
#print axioms DLMST.Strategy.kidsVerts_card_le_sum
#print axioms DLMST.Strategy.kidsVerts_quarter
#print axioms DLMST.Strategy.display_imp_display_P
#print axioms DLMST.Strategy.children_shrink_kids
#print axioms DLMST.Strategy.cost_linear_of_counts_kids
#print axioms DLMST.treeCost_le_two_mul_kids
#print axioms DLMST.Strategy.kidsVerts_halve_of_phases
#print axioms DLMST.linear_time
#print axioms DLMST.linear_time_of_phases
#print axioms DLMST.CallOut.mem_callVerts
#print axioms DLMST.Strategy.kidsVerts_eq_callVerts
#print axioms DLMST.Strategy.levelKids_zero
#print axioms DLMST.Level.errors_le_verts
#print axioms DLMST.Level.inputs_le_verts
#print axioms DLMST.display_of_counts_kids
#print axioms DLMST.Strategy.display_of_strategy_of_calls_kids
#print axioms DLMST.Strategy.display_of_strategy_kids_of_counts
#print axioms DLMST.card_U_le_number_bound_of_tableOn_n
#print axioms DLMST.DriverCall.EvidenceOn.card_U_le_number_bound_at
#print axioms DLMST.DriverCall.EvidenceOn.card_U_le_number_bound_kids
#print axioms DLMST.DriverLite.EvidenceOn.card_U_le_number_bound_at
#print axioms DLMST.DriverLite.EvidenceOn.card_U_le_number_bound_kids

-- 第四百四十二批：§3.5 几何的 Option 直译
#print axioms DLMST.truth_mem_roundCandOpt
#print axioms DLMST.roundCandOpt_card_le
#print axioms DLMST.actOfOpt_eq_geoPrefOpt
-- 第四百四十三批：⊥ 忠实的计数层
#print axioms DLMST.HistoryOpt.lemma311_onOpt
#print axioms DLMST.spokeOfOpt_notMem
#print axioms DLMST.historyOptOfTable_hFsp
#print axioms DLMST.card_U_le_number_bound_of_tableOpt
#print axioms DLMST.DriverLite.EvidenceOpt.card_U_le_number_bound
-- 第四百四十四批：§3.6 主线（无 hne）
#print axioms DLMST.DriverLite.hrnd_chainOpt
#print axioms DLMST.DriverLite.herrU_strategyOpt
#print axioms DLMST.DriverLite.display_of_driver_opt
#print axioms DLMST.DriverLite.work_linear_of_driver_opt
#print axioms DLMST.DriverLite.driver_display_and_work_opt

-- 第四百四十五批：§4 收尾链落到 ⊥ 忠实的叶化驱动上（端到端 treeCost ≤ 2k·m）
#print axioms DLMST.CallOut.callVerts_reindex
#print axioms DLMST.Strategy.kidsVerts_ofRoundDataT
#print axioms DLMST.card_U_le_number_bound_of_tableOpt_n
#print axioms DLMST.DriverLite.KidBoundKids.hrnd
#print axioms DLMST.DriverLite.KidBoundKids.hrnd_cast
#print axioms DLMST.DriverLite.EvidenceOpt.card_U_le_number_bound_kids
#print axioms DLMST.DriverLite.LeafDriver.arity_zero_sum
#print axioms DLMST.DriverLite.LeafDriver.arity_zero_kidsVerts
#print axioms DLMST.DriverLite.LeafDriver.driverLeaf_wf
#print axioms DLMST.DriverLite.LeafDriver.driverLeaf_leaf
#print axioms DLMST.DriverLite.LeafDriver.driverLeaf_eq_of_ne
#print axioms DLMST.DriverLite.LeafDriver.kidsVerts_driverLeaf_of_ne
#print axioms DLMST.DriverLite.LeafDriver.kidsVerts_driverStrategyL
#print axioms DLMST.DriverLite.LeafDriver.herrU_driverLeaf_kids
#print axioms DLMST.DriverLite.LeafDriver.hrounds_driverLeaf_kids
#print axioms DLMST.DriverLite.LeafDriver.display_driverLeaf_kids
#print axioms DLMST.DriverLite.LeafDriver.strict_driverLeaf
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_opt

-- 第四百四十六批：§4 收尾链按论文原样（display 在调用自身顶点数 |P|；不需要 hlostKids/hFkids/hnK）
#print axioms DLMST.DriverLite.LeafDriver.display_driverLeaf_ownP
#print axioms DLMST.DriverLite.LeafDriver.shrink_driverLeaf_ownP
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP

-- 第四百四十七批：证据用真值候选构造（⊥ 主线；hc 与 agree 从 §4 表面消失）
#print axioms DLMST.DriverLite.truthCandOpt_hc
#print axioms DLMST.DriverLite.agree_truthOpt
#print axioms DLMST.DriverLite.card_U_le_number_bound_of_truthOpt
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_truth

-- 第四百四十八批：证据用 badFor 形（Lemma 3.7 的原命题；估计项不在表面）
#print axioms DLMST.DriverLite.card_U_le_number_bound_of_badFor
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_badFor

-- 第四百四十九批：⊥ 世界的投影规则（hproj 由状态推出）与 t=1 坍塌
#print axioms DLMST.not_prefFindOpt_of_unsupp
#print axioms DLMST.DriverLite.pref_project_of_unsuppOpt
#print axioms DLMST.HistoryOpt.badFor_one

-- 第四百五十批：⊥ 世界的 Claim 3.6 与 Lemma 3.7（Option 辐条，portalOpt）
#print axioms DLMST.claim_3_6Opt
#print axioms DLMST.lemma37_project_stepOpt
#print axioms DLMST.lemma37_project_errorOpt

-- 第四百五十一批：⊥ 世界的 StepDataOpt 与 §4 收尾（hbad 降为逐边单层数据）
#print axioms DLMST.StepDataOpt.hpref
#print axioms DLMST.StepDataOpt.step_error
#print axioms DLMST.StepDataOpt.badFor
#print axioms DLMST.DriverLite.badFor_of_stepsOnOpt
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_steps

-- 第四百五十二批：槽位数据（hproj 与辐条权重从表面消去）
#print axioms DLMST.spokeOfOpt_weight_le_of_mem
#print axioms DLMST.DriverLite.historyOpt_spoke_weight_le_of_mem
#print axioms DLMST.StepDataOpt.ofSlotData
#print axioms DLMST.DriverLite.badFor_of_slotData
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_slot
-- 第四百五十三批：批次数据（selAt 成员条件降为批次成员）
#print axioms DLMST.spokeOfOpt_eq_min'
#print axioms DLMST.repsAt_nonempty_of_spokeOfOpt_some
#print axioms DLMST.spokeOfOpt_le_of_adm_edge
#print axioms DLMST.DriverLite.historyOpt_spoke_weight_le_of_batch
#print axioms DLMST.StepDataOpt.ofBatchData
#print axioms DLMST.DriverLite.badFor_of_batchData
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_batch
-- 第四百五十四批：块内冻结驱动（hfroz 从表面消去）
#print axioms DLMST.DriverLite.frozen_roundData
#print axioms DLMST.DriverLite.frozen_spoke_eq
#print axioms DLMST.DriverLite.frozen_badFor_of_batchData
#print axioms DLMST.DriverLite.LeafDriver.treeCost_driverLeaf_frozen
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_batchFrozen
-- 第四百五十五批：块批次驱动（hfroz 与 hbB 由构造给出）
#print axioms DLMST.DriverLite.blockBatch
#print axioms DLMST.DriverLite.blockBatch_frozen
#print axioms DLMST.DriverLite.blockBatch_mem_B
#print axioms DLMST.DriverLite.blockBatch_badFor
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_block
-- 第四百五十六批：辐条落在批次里（hσS 降为批次包含 B ⊆ S）
#print axioms DLMST.DriverLite.historyOpt_spoke_mem_B
#print axioms DLMST.StepDataOpt.ofBatchDataSB
#print axioms DLMST.DriverLite.badFor_of_batchSB
#print axioms DLMST.DriverLite.blockBatch_badFor_SB
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSB

-- 第四百五十七批：批次规模界 `|cbatch| ≤ 2(n−1)` 的机检反驳
#print axioms DLMST.sum_card_cbatch
#print axioms DLMST.card_le_of_batch_card_bound
#print axioms DLMST.cbatch_gt_two_mul_pred
#print axioms DLMST.ceG_hends
#print axioms DLMST.hcard_not_derivable

-- 第四百五十八批：Lemma 3.7 两支分派（spk／hw／hproj 从表面消去）
#print axioms DLMST.DriverLite.badFor_of_proj
#print axioms DLMST.DriverLite.badFor_of_projOrFind
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_split
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplit

-- 第四百五十九批：返回包含降为「下一轮」（hret／hsub → hnext）
#print axioms DLMST.DriverLite.nextForestL
#print axioms DLMST.DriverLite.hret_of_next
#print axioms DLMST.DriverLite.hsub_of_next
#print axioms DLMST.DriverLite.badFor_of_projOrFind_next
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_next
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockNext

-- 第四百六十批：Lemma 3.7 的 find 支（hfind → hWle + hcert）
#print axioms DLMST.exists_later_find_of_not_badFind
#print axioms DLMST.conn_portalOpt_self
#print axioms DLMST.conn_of_cert
#print axioms DLMST.conn_of_find_cert
#print axioms DLMST.badFor_of_find
#print axioms DLMST.DriverLite.badFor_of_find_driver
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_find
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFind

-- 第四百六十一批：find 支证书内部结构消去（hcert 的二分与关联性导出）
#print axioms DLMST.prefFindOpt_of_actOpt_find
#print axioms DLMST.dichotomy_of_find
#print axioms DLMST.DriverLite.spoke_incident
#print axioms DLMST.DriverLite.dichotomy_driver
#print axioms DLMST.DriverLite.badFor_of_find_driver2
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_find2
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFind2

-- 第四百六十二批：消去 hforest（前缀森林 ⊆ 调用森林由 forestUpTo_sub 免费给出）
#print axioms DLMST.DriverLite.forest_sub_roundData
#print axioms DLMST.DriverLite.badFor_of_find_driver3
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_find3
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFind3

-- 第四百六十三批：find 支证书的建模更正（辐条「边隶属」强读法被机检反驳，改为「门户连通」式）
#print axioms DLMST.DriverLite.spoke_notMem_F
#print axioms DLMST.DriverLite.spoke_in_F_conflict
#print axioms DLMST.conn_of_cert_conn
#print axioms DLMST.conn_of_find_cert_conn
#print axioms DLMST.badFor_of_find_conn
#print axioms DLMST.DriverLite.badFor_of_find_driver_conn
#print axioms DLMST.DriverLite.badFor_of_find_driver4
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_findConn
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFindConn

-- 第四百六十四批：hWle 由批次权重界与「指派轮辐条存在」导出（Lemma 3.2 第二支）
#print axioms DLMST.supported_of_mem_self
#print axioms DLMST.DriverLite.blockBatch_hWle_not
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_findWle
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFindWle

-- 第四百六十五批：hspokeConn 由扫描支持导出（[Nonempty E]；hmono 为 §3.4 调度相容条件）
#print axioms DLMST.conn_portal_of_conn
#print axioms DLMST.DriverLite.blockBatch_spoke_mem_E₀
#print axioms DLMST.DriverLite.blockBatch_supported_of_spoke
#print axioms DLMST.DriverLite.blockBatch_hspokeConn_of_ord
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_findConnDerived
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFindConnDerived

-- 第四百六十六批：§3.2 辐条更新动态的块累积模型（HistoryCum；定义在 OptCount §3b，四百六十七批接入主线）
#print axioms DLMST.mem_cumSet
#print axioms DLMST.cumSet_mono
#print axioms DLMST.cumSpoke_none_iff
#print axioms DLMST.cumSpoke_mem
#print axioms DLMST.cumSpoke_some_of_nonempty
#print axioms DLMST.cumSpoke_exists_of_le
#print axioms DLMST.cumSpoke_weight_le
#print axioms DLMST.cumSpoke_incident
#print axioms DLMST.cumSpoke_notMem
#print axioms DLMST.cumSpoke_weight_le_of_selAt
#print axioms DLMST.cumSpoke_weight_le_of_batch

-- 第四百六十七批：驱动史辐条换成块累积辐条；hsome／hspokeW 由 §3.2 动态导出
#print axioms DLMST.DriverLite.historyOpt_spoke
#print axioms DLMST.DriverLite.historyOpt_spoke_frozen
#print axioms DLMST.card_U_le_number_bound_of_historyOpt
#print axioms DLMST.card_U_le_number_bound_of_historyOpt_n
#print axioms DLMST.DriverLite.blockBatch_hsome_of_cum
#print axioms DLMST.DriverLite.blockBatch_hspokeW_of_cum
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockFindCum

-- 第四百六十八批：两支合流——spk 从表面消去（[Nonempty E]）
#print axioms DLMST.DriverLite.blockBatch_cumSpoke_some_of_unsupp
#print axioms DLMST.DriverLite.blockBatch_spoke_some_of_unsupp
#print axioms DLMST.DriverLite.blockBatch_hsome_cond
#print axioms DLMST.DriverLite.blockBatch_hspokeW_cond
#print axioms DLMST.DriverLite.blockBatch_hspokeConn_cond
#print axioms DLMST.DriverLite.blockBatch_hWle_cond
#print axioms DLMST.DriverLite.blockBatch_badFor_find_split
#print axioms DLMST.DriverLite.blockBatch_badFor_SB_splitCum
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum

-- 第四百六十九批：S 限制的静态秩／层计数（log₂→log* 收紧 I）
#print axioms DLMST.Session.rootsIn_sum_eq
#print axioms DLMST.Session.rankClassIn_card_le
#print axioms DLMST.Session.LSS.rankClassIn_card_le
#print axioms DLMST.Session.levelClassIn_card_mul_le
#print axioms DLMST.Session.LSS.levelClassIn_card_mul_le
#print axioms DLMST.Session.lev_le_lgStar_finset
#print axioms DLMST.Session.LSS.lev_le_lgStar_of_PInv
#print axioms DLMST.Session.demo_univ_rootsSum
#print axioms DLMST.Session.demo_proper_level

-- 第四百七十批：S 限制的每查找充电（log₂→log* 收紧 II）
#print axioms DLMST.Session.chargedIn_mem_of_PInv
#print axioms DLMST.Session.LSS.sameLevAt_le_chargedAtIn_add
#print axioms DLMST.Session.LSS.chargedCntIn_eq_sum_chargedAtIn
#print axioms DLMST.Session.LSS.sameLevCount_eq_sum_S
#print axioms DLMST.Session.LSS.sameLevCount_le_chargedCntIn
#print axioms DLMST.Session.LSS.dep_le_chargedCntIn_add
#print axioms DLMST.Session.demo_flat_dep

-- 第四百七十一批：S 上轨迹层充电账（log₂→log* 收紧 III）
#print axioms DLMST.Session.LTrace.good_init
#print axioms DLMST.Session.LTrace.good_final
#print axioms DLMST.Session.chgList_eq_zero_off_S
#print axioms DLMST.Session.chargedCnt_eq_chargedCntIn
#print axioms DLMST.Session.sum_event_eq_chargedCntIn
#print axioms DLMST.Session.sum_chgList_eq_S
#print axioms DLMST.Session.depSumList_le_chgIn
#print axioms DLMST.Session.LTrace.chg_eq_zero_off_S
#print axioms DLMST.Session.LTrace.sum_chg_u_le_S
#print axioms DLMST.Session.sum_tpow_lev_S_eq
#print axioms DLMST.Session.LSS.sum_levelClassIn_mul_le
#print axioms DLMST.Session.LTrace.chgTotInS_le
#print axioms DLMST.Session.LTrace.chgTotInS_eq_chgSumIn
#print axioms DLMST.Session.LTrace.depSum_le_chgSumIn_add
#print axioms DLMST.Session.LTrace.cost_le_logStar_S
#print axioms DLMST.Session.demo_find_cost_le

-- 第四百七十二批：扫描轨迹 S-一致性与 S 口径代价界（收紧完成）
#print axioms DLMST.Session.LTrace.trans_good
#print axioms DLMST.Session.scanStepT_good
#print axioms DLMST.Session.scanTrace_good
#print axioms DLMST.Session.scanTrace_cost_le_logStar_S
#print axioms DLMST.Session.DriverLite.scan_cost_le_P_logStar
#print axioms DLMST.Session.demo_scanTrace_cost

-- 第四百七十三批：hline
#print axioms DLMST.card_historiesOpt_le
#print axioms DLMST.log_card_historiesOpt_le
#print axioms DLMST.lemma311_onOpt
#print axioms DLMST.exists_good_scheduleOpt
-- 第四百七十四批：hline 成定理
#print axioms DLMST.DriverLite.historyOpt_legalOpt
#print axioms DLMST.DriverLite.goodSchedOf_spec
#print axioms DLMST.DriverLite.withSched_schedOpt
#print axioms DLMST.DriverLite.hlost_blockBatch_sched
#print axioms DLMST.DriverLite.hlost_blockBatch_withSched
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_sched
#print axioms DLMST.DriverLite.demo_hlost
#print axioms DLMST.DriverLite.hlost_of_sched
#print axioms DLMST.DriverLite.evidenceOpt_of_sched
#print axioms DLMST.DriverLite.card_U_le_number_bound_of_sched
#print axioms DLMST.DriverLite.LeafDriver.display_driverLeaf_ownP_sched
#print axioms DLMST.DriverLite.LeafDriver.shrink_driverLeaf_ownP_sched
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_sched
#print axioms DLMST.sqrt2_le_two
#print axioms DLMST.displayC_128_le
#print axioms DLMST.displayC_128_hj
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_sched_128
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_sched_128
#print axioms DLMST.Strategy.costFN_le_potential
#print axioms DLMST.Strategy.treeCost_le_potential
#print axioms DLMST.Strategy.treeCost_linear
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_badFor_linear
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_sched_linear
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_sched_linear_128
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_sched_linear
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_sched_linear_128
#print axioms DLMST.adm_pair_singleton
#print axioms DLMST.adm_card_le_two_mul
#print axioms DLMST.not_uniform_nm
#print axioms DLMST.not_uniform_nP
#print axioms DLMST.Strategy.costFN_le_potential_adm
#print axioms DLMST.Strategy.treeCost_le_potential_adm
#print axioms DLMST.Strategy.treeCost_linear_adm
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_badFor_linearAdm
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_sched_linearAdm
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_sched_linearAdm
#print axioms DLMST.DriverLite.KidBound.ofForests
#print axioms DLMST.DriverLite.KidBound.hrnd_ofForests
#print axioms DLMST.rejectAll_wf
#print axioms DLMST.rejectAll_disp
#print axioms DLMST.rejectAll_pres
#print axioms DLMST.treeCost_rejectAll
#print axioms DLMST.rejectAll_linear
#print axioms DLMST.adm_G2
#print axioms DLMST.rejectAll_linear_demo
#print axioms DLMST.not_uniform_pos_card
#print axioms DLMST.not_uniform_pos_card_pair
#print axioms DLMST.not_uniform_one_card
#print axioms DLMST.not_uniform_one_card_pair
#print axioms DLMST.uniformPosCard_isEmpty
#print axioms DLMST.uniformOneCard_isEmpty
#print axioms DLMST.real_rounds_unsat_empty
#print axioms DLMST.DriverLite.global_htd_false
#print axioms DLMST.DriverLite.blockSplitCum_htd_false
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_disp
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_disp
#print axioms DLMST.DriverLite.no_lite_of_src_not_mem
#print axioms DLMST.DriverLite.no_lite_empty_P
#print axioms DLMST.DriverLite.no_total_family
#print axioms DLMST.DriverLite.no_total_family_exists
#print axioms DLMST.Strategy.sum_kidE_le_E₀
#print axioms DLMST.DriverLite.LeafDriver.rejectCall_kidE
#print axioms DLMST.DriverLite.LeafDriver.rejectCall_kidV
#print axioms DLMST.DriverLite.LeafDriver.rejectCall_sum
#print axioms DLMST.DriverLite.LeafDriver.driverLeafCompat_wf
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_disp_compat
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_ownP_blockSplitCum_disp_compat
#print axioms DLMST.DriverLite.roundData_kidV
#print axioms DLMST.CallOut.reindex_kidV
#print axioms DLMST.DriverLite.LeafDriver.exDL_disp
#print axioms DLMST.DriverLite.LeafDriver.exDL_pres
#print axioms DLMST.DriverLite.LeafDriver.adm_gloop
#print axioms DLMST.DriverLite.LeafDriver.demo_disp_gloop
#print axioms DLMST.DriverLite.LeafDriver.demo_disp_gloop_value
#print axioms DLMST.DriverLite.LeafDriver.exDL_inp_sub
#print axioms DLMST.DriverLite.LeafDriver.exDL_hsub
#print axioms DLMST.DriverLite.LeafDriver.exDL_kidBound
#print axioms DLMST.DriverLite.LeafDriver.endsIn_gloop_singleton
#print axioms DLMST.DriverLite.LeafDriver.demo_kb_gloop
#print axioms DLMST.sorted_gloop_singleton
#print axioms DLMST.KK_gloop_singleton
#print axioms DLMST.isMSFOf_gloop_empty
#print axioms DLMST.portalOpt_gloop_eq_zero
#print axioms DLMST.DriverLite.exists_childData_demoLite
#print axioms DLMST.repsAt_eq_empty
#print axioms DLMST.selAt_eq_empty_of_repsAt
#print axioms DLMST.spokeOfOpt_eq_none_of_selAt
#print axioms DLMST.spokeOfOpt_eq_none_of_batch
#print axioms DLMST.cumSpoke_eq_none
#print axioms DLMST.sorted_g2e
#print axioms DLMST.KK_g2e
#print axioms DLMST.isMSFOf_g2e_singleton
#print axioms DLMST.sched_probeLite
#print axioms DLMST.sc_probeLite_zero
#print axioms DLMST.sc_probeLite_one
#print axioms DLMST.sc_probeLite_two
#print axioms DLMST.sc_probeLite_three
#print axioms DLMST.F_probeLite
#print axioms DLMST.probeLite_spoke_none
#print axioms DLMST.DriverLite.exists_childData_g2e

/-! ## 第四百九十四批：层级计数下的 hdisp，端点不再假 `htd`／`hdisp`／`hnm` -/
#print axioms DLMST.DriverLite.LeafDriver.hdisp_of_levelCounts
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_levelCounts
#print axioms DLMST.DriverLite.LeafDriver.theorem_4_1_driver_blockSplitCum_levelCounts
#print axioms DLMST.DriverLite.LeafDriver.Gloop_supported
#print axioms DLMST.DriverLite.LeafDriver.Gloop_unsupp
#print axioms DLMST.DriverLite.LeafDriver.CallOut.U_eq_empty_of_Gloop
#print axioms DLMST.DriverLite.LeafDriver.exDL_kidV_empty
#print axioms DLMST.DriverLite.LeafDriver.compat_kidE_empty
#print axioms DLMST.DriverLite.LeafDriver.exDL_levelCounts
#print axioms DLMST.DriverLite.LeafDriver.exDL_levelRounds
#print axioms DLMST.DriverLite.LeafDriver.demo_levelCounts_gloop
#print axioms DLMST.DriverLite.LeafDriver.demo_levelCounts_gloop_value

#print axioms DLMST.conn_iff_mem_of_closed
#print axioms DLMST.selAt_of_repsAt_singleton
#print axioms DLMST.spokeOfOpt_of_selAt_singleton
#print axioms DLMST.cumSpoke_eq_some_of_const
#print axioms DLMST.sc_spkLite_lt
#print axioms DLMST.sc_spkLite_ge
#print axioms DLMST.not_conn_G5_zero_one
#print axioms DLMST.not_conn_G5_two_three
#print axioms DLMST.F_spkLite
#print axioms DLMST.Bv_G5_zero
#print axioms DLMST.Bv_G5_one
#print axioms DLMST.Bv_G5_two
#print axioms DLMST.Bv_G5_three
#print axioms DLMST.repsAt_G5_zero
#print axioms DLMST.repsAt_G5_one
#print axioms DLMST.repsAt_G5_two
#print axioms DLMST.repsAt_G5_three
#print axioms DLMST.spokeOfOpt_G5
#print axioms DLMST.spkLite_spoke
#print axioms DLMST.spk_of_spkLite
#print axioms DLMST.Adm_G8_univ
#print axioms DLMST.not_Adm_G8_empty
#print axioms DLMST.Adm_G8_pair
#print axioms DLMST.forest_G8_pair
#print axioms DLMST.supported_G8_seven
#print axioms DLMST.supported_G8_eight
#print axioms DLMST.hAdmPres_not_derivable
#print axioms DLMST.kidE_clsW
#print axioms DLMST.hAdmPres_satisfiable
#print axioms DLMST.Level.subchainL_zero
#print axioms DLMST.Step.subchainL_step
#print axioms DLMST.LevelChain.subchainL_verts
#print axioms DLMST.LevelChain.subchainL_edges
#print axioms DLMST.LevelChain.subchainL_edges_succ
#print axioms DLMST.LevelChain.subchainL_edges_le_card
#print axioms DLMST.Td_cast
#print axioms DLMST.Td_pos
#print axioms DLMST.Td_two_le
#print axioms DLMST.SLI_wf
#print axioms DLMST.SLI_eq_lite
#print axioms DLMST.subchainL_endsIn
#print axioms DLMST.sum_kidE_reindex
#print axioms DLMST.compatCallL_kidE_sum
#print axioms DLMST.compatCallL_U
#print axioms DLMST.U_le_level
#print axioms DLMST.kid_level_of
#print axioms DLMST.err_level
#print axioms DLMST.in_level
#print axioms DLMST.display_levelIndexed_root
#print axioms DLMST.subchainL_edges_succ_zero
#print axioms DLMST.subchainL_edges_step
#print axioms DLMST.theorem_4_1_levelIndexed
#print axioms DLMST.not_supported_of_sep
#print axioms DLMST.unsupp_G8_two
#print axioms DLMST.unsupp_G8_three
#print axioms DLMST.unsupp_G8_four
#print axioms DLMST.unsupp_G8_five
#print axioms DLMST.unsupp_G8_six
#print axioms DLMST.biUnion_G8
#print axioms DLMST.RD8_F
#print axioms DLMST.hendsPres_not_derivable
#print axioms DLMST.RD8b_F
#print axioms DLMST.RD8b_kidE_sub
#print axioms DLMST.hendsPres_satisfiable
#print axioms DLMST.sc_spkLiteG_lt
#print axioms DLMST.sc_spkLiteG_ge
#print axioms DLMST.not_conn_G6_zero_one
#print axioms DLMST.not_conn_G6_two_three
#print axioms DLMST.F_spkLiteG
#print axioms DLMST.Bv_G6_zero
#print axioms DLMST.Bv_G6_one
#print axioms DLMST.Bv_G6_two
#print axioms DLMST.Bv_G6_three
#print axioms DLMST.repsAt_G6_zero
#print axioms DLMST.repsAt_G6_one
#print axioms DLMST.repsAt_G6_two
#print axioms DLMST.repsAt_G6_three
#print axioms DLMST.selAt_eq_of_card_le
#print axioms DLMST.selAt_G6_zero_two
#print axioms DLMST.selAt_G6_one_two
#print axioms DLMST.selAt_G6_two_two
#print axioms DLMST.selAt_G6_three_two
#print axioms DLMST.selAt_G6_zero_card
#print axioms DLMST.min'_G6_pair
#print axioms DLMST.min'_G6_pair45
#print axioms DLMST.spokeOfOpt_G6
#print axioms DLMST.spkLiteG_spoke
#print axioms DLMST.spk_of_spkLiteG
#print axioms DLMST.errors_levels_poly_coef_two
#print axioms DLMST.hrest_of_levels_poly_coef_two
#print axioms DLMST.display_of_callout_poly_coef_two
#print axioms DLMST.Td_mono
#print axioms DLMST.Td_shift_le
#print axioms DLMST.Td_le_shift
#print axioms DLMST.subchainL_endsIn_shift
#print axioms DLMST.U_le_level_shift
#print axioms DLMST.kid_level_of_shift
#print axioms DLMST.err_level_shift
#print axioms DLMST.in_level_shift
#print axioms DLMST.displayCd_zero
#print axioms DLMST.display_level_d0
#print axioms DLMST.displayCd_mono
#print axioms DLMST.self_le_four_pow
#print axioms DLMST.depth_le_card
#print axioms DLMST.display_level_uniform
#print axioms DLMST.truthChoice_mem
#print axioms DLMST.truthChoice_edge_ok
#print axioms DLMST.truthChoice_agree
#print axioms DLMST.supported_probeLite
#print axioms DLMST.unsupp_probeLite_eq_empty
#print axioms DLMST.toCall_F_probeLite
#print axioms DLMST.U_probeLite_eq_empty
#print axioms DLMST.lostOn_probeLite_le
#print axioms DLMST.hlost_probeLite
#print axioms DLMST.evidence_probeLite
#print axioms DLMST.evidence_probeLite_card_U
#print axioms DLMST.card_U_probeLite_zero
