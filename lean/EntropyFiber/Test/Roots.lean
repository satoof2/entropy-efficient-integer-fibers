import EntropyFiber.Roots
open EntropyFiber.Roots
example : (Interval.mk (-1/8) (3/8)).outward = Interval.mk (-1/4) (1/2) := by
  norm_num [Interval.outward]
#print axioms outward_bounds
#print axioms outward_contains
#print axioms outward_width
#print axioms outward_cover

#check cover_spec
#check linear_spec
#print axioms split_count
#print axioms split_hits
#print axioms split_width
#print axioms real_coeff
#print axioms radius
#print axioms cover_spec
#print axioms linear_spec

-- Constant, repeated root at the midpoint, two roots in one cell.
#eval (cover [1] 0).length
#eval (cover [0,0,1] 0).map (fun I => (I.lo,I.hi))
#eval (cover [0,-1,4] 2).map (fun I => (I.lo,I.hi))

#check unit_spec
#check unit_grid
#print axioms tau_fits
#print axioms grid
#print axioms unit_grid
#print axioms unit_spec
#print axioms newton_bounds
#print axioms newton_length
#print axioms newtonFloor

#guard newtonQ ⟨-7,3,by decide⟩ == -3
#guard (unitCover [1]).isEmpty
#guard (unitCover [0,-1,4]).map (fun I => (I.lo,I.hi)) == [(0,1)]
#guard (unitCover [-1,0,1]).map (fun I => (I.lo,I.hi)) == [(-1,0),(1,2)]
#guard (unitCover [1,2,1]).map (fun I => (I.lo,I.hi)) == [(-1,0)]
#check output_size
#print axioms recover
#print axioms output_size

#check tests_count
#check tests_size
#check unit_forks
#print axioms traced_eq
#print axioms trace_bound
#print axioms tests_count
#print axioms trace_grid
#print axioms tests_size
#print axioms forks_eq
#print axioms unit_forks

#guard (tests [1]).length == 1
#guard (tests [0,0,1]).length == 7
#guard (tests [0,-1,4]).length == 11
#guard forks [-1,0,1] (-4) 4 3 == 1
#guard forks [0,-1,4] (-16) 16 5 == 0

#check tests_lower
#print axioms trace_nonempty
#print axioms trace_lower
#print axioms tests_lower

#check hybrid_spec
#check fastSqrt_eq
#print axioms quotient_cell
#print axioms sqrt_start
#print axioms sqrt_step
#print axioms sqrt_range
#print axioms sqrt_contract
#print axioms sqrt_error
#print axioms fastSqrt_eq
#print axioms sqrt_window
#print axioms quadratic_hits
#print axioms quadratic_count
#print axioms hybrid_spec

#guard fastSqrt 0 == 0
#guard fastSqrt (2^512-1) == 2^256-1
#guard fastSqrt (2^512) == 2^256
#guard quadraticIndices 1 0 1 == []
#guard quadraticIndices 4 4 1 == [-1]
#guard quadraticIndices (-1) 0 2 == [-2,1]
#guard quadraticIndices 4 (-1) 0 == [-1,0]
#guard (hybrid [-2,0,1]).map (fun I => (I.lo,I.hi)) == [(-2,-1),(1,2)]
#guard (hybrid [0,0,0,1]).length == 1

#check sqrt_div_cost
#print axioms sqrt_positive
#print axioms sqrt_quotient
#print axioms sqrt_arg_size
#print axioms sqrt_div_cost

#check hybrid_output_size
#check quadratic_sqrt_cost
#print axioms signed_list_size
#print axioms coeff_bounds
#print axioms disc_bound
#print axioms disc_size
#print axioms radical_bound
#print axioms quadratic_size
#print axioms hybrid_recover
#print axioms hybrid_output_size
#print axioms square_size
#print axioms sqrt_square_cost
#print axioms halve_runs
#print axioms quadratic_sqrt_cost

#guard hybridIndices [1,2,1] == [-1]
#guard hybridIndices [-1,0,1] == [-2,1]
#guard hybridIndices [0,-1,4] == [-1,0]
#guard hybridIndices [1,0,1] == []
#guard hybridIndices [0,0,0,1] == [0]
#guard hybridIndices [2^200,-(2^101),1] == [2^100]

#check reduced_spec
#check reduced_degree_drop
#check prepared_spec
#print axioms simplePart_eq
#print axioms integralize_pos
#print axioms scale_real
#print axioms real_cons
#print axioms integralize_eq
#print axioms simple_factor
#print axioms simple_real
#print axioms reduced_spec
#print axioms reduced_degree_drop
#print axioms dispatch_spec
#print axioms prepared_spec

#guard integralize [1/2,-2/3] == (6,[3,-4])
#guard preparedIndices [7] == []
#guard preparedIndices [-1,-2] == [-1]
#guard preparedIndices [1,6,12,8] == [-1]
#guard preparedIndices [2,-3,0,1] == [-3,1]
#guard preparedIndices [1,0,2,0,1] == []
#guard preparedIndices [0,0,0,0,1,0] == [0]
#check bounded_spec
#print axioms containing_size
#print axioms bounded_spec
#guard boundedIndices [2,-3,0,1] == [-3,1]

#check Height.compact_size
#check compact_spec
#print axioms Height.Small.mono
#print axioms Height.FitsQ.mono
#print axioms Height.zero
#print axioms Height.fraction
#print axioms Height.times
#print axioms Height.divide
#print axioms Height.plus
#print axioms Height.trim
#print axioms Height.FitsQ.trimmed
#print axioms Height.FitsQ.last
#print axioms Height.sum
#print axioms Height.neg
#print axioms Height.pad
#print axioms Height.add_length
#print axioms Height.long
#print axioms Height.division
#print axioms Height.euclid
#print axioms Height.gcd_size
#print axioms Height.deriv_size
#print axioms Height.cleared
#print axioms Height.tau_le
#print axioms Height.last_nonzero
#print axioms Height.simple_length
#print axioms Height.input
#print axioms Height.simple_size
#print axioms Height.reduced_size
#print axioms Height.compact_sublist
#print axioms Height.compact_eq
#print axioms Height.compact_length
#print axioms Height.tau_sublist
#print axioms Height.compact_size
#print axioms compact_spec
#guard Height.compact [1,0,2,0,0] == [1,0,2]
#guard Height.compact [0,0] == []
#guard compactIndices [2,-3,0,1,0,0] == [-3,1]
#guard compactIndices [1,6,12,8,0] == [-1]
#guard compactIndices [1,0,2,0,1,0] == []

#check Cluster.solve_spec
#check Cluster.close_path
#print axioms Cluster.degree_eq
#print axioms Cluster.center_eq
#print axioms Cluster.sum_bounds
#print axioms Cluster.near
#print axioms Cluster.accepts_iff
#print axioms Cluster.local_grid
#print axioms Cluster.local_recover
#print axioms Cluster.solve_spec
#print axioms Cluster.trace_cap
#print axioms Cluster.close_path

#guard Cluster.accepts [0,2,-12,16]
#guard Cluster.solve [0,2,-12,16] == [0]
#guard Cluster.solve [-64480800,1929608,-19248,64] == [100]
#guard Cluster.solve [1,3,3,1] == [-1]
#guard Cluster.solve [1,0,1] == []
#guard !Cluster.accepts [-100,0,1]
#guard Cluster.solve [-100,0,1] == [-11,10]
#guard Cluster.solve [3] == []

#check Bridge.arithmetic
#print axioms Bridge.pack_bits
#print axioms Bridge.pack_value
#print axioms Bridge.unpack_value
#print axioms Bridge.unpack_store
#print axioms Bridge.pack_store
#print axioms Bridge.floor
#print axioms Bridge.binary
#print axioms Bridge.arithmetic

#check TwoGroups.solve_spec
#print axioms TwoGroups.check_iff
#print axioms TwoGroups.pair_count
#print axioms TwoGroups.window_grid
#print axioms TwoGroups.pair_hits
#print axioms TwoGroups.solve_spec
#print axioms TwoGroups.test_cap

#guard TwoGroups.guess [102010000,0,-20201,0,1] == (-101,99)
#guard TwoGroups.check [102010000,0,-20201,0,1] (-101) 99
#guard TwoGroups.solve [102010000,0,-20201,0,1] == [-101,-100,100,101]
#guard TwoGroups.solve [10000,0,-200,0,1] == [-10,10]
#guard !TwoGroups.check [0,-100,0,1] (-11) 9
#guard !TwoGroups.check [-1,0,1] (-2) 0
#guard TwoGroups.solve [0,-100,0,1] == [-10,0,10]
#guard TwoGroups.solve [1,0,1] == []
#check Bridge.sqrt_components
#print axioms Bridge.sqrt_components

#check TwoGroups.two_sites
#check TwoGroups.adaptive_spec
#check TwoGroups.accepted_path
#print axioms TwoGroups.with_spec
#print axioms TwoGroups.squares_eq
#print axioms TwoGroups.spread_eq
#print axioms TwoGroups.align_hits
#print axioms TwoGroups.options_length
#print axioms TwoGroups.gap_bounds
#print axioms TwoGroups.window_estimate
#print axioms TwoGroups.weighted_hits
#print axioms TwoGroups.two_sites
#print axioms TwoGroups.adaptive_spec
#print axioms TwoGroups.accepted_path

#guard (TwoGroups.search [0,0,0,-100,1]).isSome
#guard TwoGroups.adaptive [0,0,0,-100,1] == [0,100]
#guard TwoGroups.adaptive [0,-1000000,30000,-300,1] == [0,100]
#guard (TwoGroups.search [0,1,-2,1]).isSome
#guard TwoGroups.adaptive [0,1,-2,1] == [0,1]
#guard TwoGroups.adaptive [-2,0,1] == [-2,1]
#guard TwoGroups.adaptive [0,-100,0,1] == [-10,0,10]
#guard TwoGroups.adaptive [1,0,1] == []

#check TwoGroups.two_clusters
#check TwoGroups.cluster_path
#check TwoGroups.coverClusters_spec
#print axioms TwoGroups.deviation
#print axioms TwoGroups.mean_eq
#print axioms TwoGroups.tight_mean
#print axioms TwoGroups.within
#print axioms TwoGroups.spread_range
#print axioms TwoGroups.estimate_bounds
#print axioms TwoGroups.positions
#print axioms TwoGroups.windows
#print axioms TwoGroups.trials_length
#print axioms TwoGroups.trial_mem
#print axioms TwoGroups.ordered_clusters
#print axioms TwoGroups.two_clusters
#print axioms TwoGroups.coverClusters_spec
#print axioms TwoGroups.cluster_path

#guard (TwoGroups.trials [0,-10100,10301,-202,1]).length == 15
#guard (TwoGroups.locate [0,-10100,10301,-202,1]).isSome
#guard TwoGroups.coverClusters [0,-10100,10301,-202,1] == [0,1,100,101]
#guard (TwoGroups.locate [0,0,-10100,10301,-202,1]).isSome
#guard TwoGroups.coverClusters [0,0,-10100,10301,-202,1] == [0,1,100,101]
#guard TwoGroups.coverClusters [0,2,-3,1] == [0,1,2]
#guard TwoGroups.coverClusters [0,-100,0,1] == [-10,0,10]
#guard TwoGroups.coverClusters [1,0,1] == []

#check SturmCost.inspect_eq
#check SturmCost.inspect_bound
#check SturmCost.endpoint_cost
#check SturmCost.tree_cost
#print axioms SturmCost.deriv_length
#print axioms SturmCost.chain_go
#print axioms SturmCost.chain_size
#print axioms SturmCost.horner_size
#print axioms SturmCost.side_eq
#print axioms SturmCost.side_bound
#print axioms SturmCost.batch_bound
#print axioms SturmCost.inspect_eq
#print axioms SturmCost.inspect_bound
#print axioms SturmCost.inspect_values
#print axioms SturmCost.encode_value
#print axioms SturmCost.encode_size
#print axioms SturmCost.eval_correct
#print axioms SturmCost.eval_size
#print axioms SturmCost.schedule_size
#print axioms SturmCost.isolated
#print axioms SturmCost.endpoint_cost
#print axioms SturmCost.small_integer
#print axioms SturmCost.tree_cost

#guard (SturmCost.inspectIco [0,0,1] 0 1).1 == false
#guard (SturmCost.inspectIco [0,0,1] (-1) 0).1
#guard (SturmCost.inspectIco [0,0,1] 0 0).2.isEmpty
#guard (SturmCost.inspectIco [0,0] (-1) 1).2.isEmpty
#guard (SturmCost.inspectIco [1] (-1) 1).2.length == 3
#guard (SturmCost.requests true 0 [0,0,1]).2.length == 3
#guard (SturmCost.requests false (1/2) [0,0,1]).2.length == 1

#check SturmCost.Horner.runs
#check SturmCost.Horner.soft_runs
#print axioms SturmCost.Horner.lift_inj
#print axioms SturmCost.Horner.lift_frame
#print axioms SturmCost.Horner.shift_frame
#print axioms SturmCost.Horner.under
#print axioms SturmCost.Horner.input_eq
#print axioms SturmCost.Horner.duplicate_runs
#print axioms SturmCost.Horner.init_runs
#print axioms SturmCost.Horner.runs
#print axioms SturmCost.Horner.time_eq
#print axioms SturmCost.Horner.soft_runs

open EntropyFiber EntropyFiber.Roots.SturmCost EntropyFiber.Roots.SturmCost.Horner in
example (M : Division.FastMultiply) :
    ∃ (z : Fraction) (T : ℕ), z.value = -5/4 ∧
      Cmd.Runs (program (Bridge.arithmetic M) 3) (SturmCost.Horner.load (1/2) [1,-5,1]) T
        (front (encode (1/2)) z.store) := by
  obtain ⟨T,_,ht,_⟩ := isolated (Bridge.arithmetic M).mul
  obtain ⟨U,_,hu,_⟩ := isolated (Bridge.arithmetic M).add
  refine ⟨_,_,?_,runs _ T U ht hu (1/2) [1,-5,1]⟩
  rw [(eval_correct _ _ _).1]
  norm_num [Polynomial.polyEval_cons]

#check SturmCost.Horner.batch_runs
#print axioms SturmCost.Horner.pad_eval
#print axioms SturmCost.Horner.batch_runs
#guard SturmCost.Horner.padded 4 [1,-5,1] == [1,-5,1,0]
#guard SturmCost.Horner.padded 3 [] == [0,0,0]

#print axioms SturmCost.Horner.classify_runs
#print axioms SturmCost.Horner.signed_batch_runs
#guard SturmCost.Horner.mark (SignType.sign (0 : ℚ)) == []
#guard SturmCost.Horner.mark (SignType.sign (2 : ℚ)) == [false]
#guard SturmCost.Horner.mark (SignType.sign (-5/4 : ℚ)) == [true]

#print axioms SturmCost.Horner.ready_append
#print axioms SturmCost.Horner.rat_sign_eq
#print axioms SturmCost.Horner.readSide_runs
#print axioms SturmCost.Horner.readBatch_runs
#print axioms SturmCost.Horner.decideSigns_runs
#print axioms SturmCost.Horner.shape_bound
#print axioms SturmCost.Horner.inspectCmd_runs
#guard (SturmCost.side true 0 4 [0,0,0,1]).1 == -1
#guard (SturmCost.side false 0 4 [0,0,0,1]).1 == 1
#guard (SturmCost.side true 0 3 [0,0,1]).1 == 1
#guard (SturmCost.side true 0 3 [0,0,0]).1 == 0

/-! ## Fixed Sturm dispatch and fast integer root candidates -/

#print axioms SturmCost.Horner.menus_mem
#print axioms SturmCost.Horner.lookup_runs
#print axioms SturmCost.Horner.fixedInspect_runs
#print axioms SturmCost.Horner.concrete_signed
#guard [2,1,0] ∈ SturmCost.Horner.menus 2 3
#guard [1,2,3] ∉ SturmCost.Horner.menus 2 3

#check Fast.spec
#print axioms Fast.Clear.shrink
#print axioms Fast.Clear.free
#print axioms Fast.inside
#print axioms Fast.mean
#print axioms Fast.same_sign
#print axioms Fast.variation
#print axioms Fast.small_slope
#print axioms Fast.slope
#print axioms Fast.newton_error
#print axioms Fast.div_error
#print axioms Fast.clip_bound
#print axioms Fast.clip_nearer
#print axioms Fast.dense_coeff
#print axioms Fast.diff_dense
#print axioms Fast.value_eval
#print axioms Fast.box_pos
#print axioms Fast.box_coeff
#print axioms Fast.root_bound
#print axioms Fast.root_box
#print axioms Fast.step_bound
#print axioms Fast.step_error
#print axioms Fast.iterate_bound
#print axioms Fast.improve
#print axioms Fast.iterate_error
#print axioms Fast.clock_bound
#print axioms Fast.refine_hits
#print axioms Fast.translate_dense
#print axioms Fast.translate_root
#print axioms Fast.translate_ne
#print axioms Fast.comparable
#print axioms Fast.balance
#print axioms Fast.scale_bounds
#print axioms Fast.ratio
#print axioms Fast.unpower
#print axioms Fast.locate_scale
#print axioms Fast.multipliers
#print axioms Fast.sampleDepth
#print axioms Fast.multipliers_length
#print axioms Fast.multipliers_hit
#print axioms Fast.sample_hit
#print axioms Fast.samples_hit
#print axioms Fast.threshold
#print axioms Fast.first_bounds
#print axioms Fast.first_hit
#print axioms Fast.halve_bound
#print axioms Fast.bisect_bound
#print axioms Fast.start_near
#print axioms Fast.centers_length
#print axioms Fast.centers_keep
#print axioms Fast.centers_zero
#print axioms Fast.close_center
#print axioms Fast.far_center
#print axioms Fast.nonconstant
#print axioms Fast.centers_spec
#print axioms Fast.height_spec
#print axioms Fast.cells_hit
#print axioms Fast.output_length
#print axioms Fast.output_hits
#print axioms Fast.dense_real
#print axioms Fast.bits
#print axioms Fast.spec
#guard Fast.scale 2 255 == 16
#guard Fast.scale 3 0 == 1
#guard Fast.multipliers 1 == [5,6,7,8,10,12,14,16]
#guard (Fast.multipliers (Fast.sampleDepth 4)).length == 32
#guard (Fast.samples 4 (Fast.coeffs [0,-1,0,1]) 0).length == 192
#guard Fast.translate 3 (Fast.coeffs [1,-2,1]) 1 0 == 0
#guard Fast.translate 3 (Fast.coeffs [1,-2,1]) 1 2 == 1
#guard Fast.refineRoot 1 (Fast.coeffs [-2^512,1]) 0 == 2^512
#guard Fast.refineRoot 2 (Fast.coeffs [-2^512,0,1]) (2^256+2^244) == 2^256+1
#guard Fast.refineRoot 2 (Fast.coeffs [1,0,1]) 0 ≤ 4
#guard (Fast.indices 0 [3]).length == 4
#guard (-10000001 : ℤ) ∈ Fast.indices 1 [10000001,1]
#guard (Fast.indices 2 [1,-2,1]).contains 1
#guard (Fast.indices 2 [0,-1,4]).contains 0
#guard (Fast.indices 2 [-(2^256),0,1]).contains (2^128)

#check Fast.Machine.full_spec
#check Fast.Machine.program_runs
#check Fast.Machine.program_affordable
#print axioms Fast.Machine.Linear
#print axioms Fast.Machine.Linear.const
#print axioms Fast.Machine.Linear.mono
#print axioms Fast.Machine.Linear.add
#print axioms Fast.Machine.Linear.scale
#print axioms Fast.Machine.Linear.soft
#print axioms Fast.Machine.Linear.time
#print axioms Fast.Machine.Free
#print axioms Fast.Machine.Free.mono
#print axioms Fast.Machine.Free.put
#print axioms Fast.Machine.Context.put
#print axioms Fast.Machine.width
#print axioms Fast.Machine.pushWord
#print axioms Fast.Machine.pushWord_runs
#print axioms Fast.Machine.Expr.const
#print axioms Fast.Machine.Expr.read
#print axioms Fast.Machine.Expr.args
#print axioms Fast.Machine.Expr.shift_run
#print axioms Fast.Machine.Expr.binary
#print axioms Fast.Machine.Expr.arith
#print axioms Fast.Machine.Expr.add
#print axioms Fast.Machine.Expr.sub
#print axioms Fast.Machine.Expr.mul
#print axioms Fast.Machine.Expr.divPos
#print axioms Fast.Machine.Expr.negCase
#print axioms Fast.Machine.Expr.congr
#print axioms Fast.Machine.Expr.ifNonpos
#print axioms Fast.Machine.Expr.neg
#print axioms Fast.Machine.Expr.abs
#print axioms Fast.Machine.Expr.min
#print axioms Fast.Machine.Expr.max
#print axioms Fast.Machine.Expr.div
#print axioms Fast.Machine.Expr.clamp
#print axioms Fast.Machine.Expr.pow
#print axioms Fast.Machine.Expr.sum
#print axioms Fast.Machine.block
#print axioms Fast.Machine.two
#print axioms Fast.Machine.block_runs
#print axioms Fast.Machine.blocks_runs
#print axioms Fast.Machine.scaleCmd
#print axioms Fast.Machine.scale_width
#print axioms Fast.Machine.scale_runs
#print axioms Fast.Machine.Expr.scaleBy
#print axioms Fast.Machine.Context.extend
#print axioms Fast.Machine.Expr.lift
#print axioms Fast.Machine.Expr.current
#print axioms Fast.Machine.countCmd
#print axioms Fast.Machine.count_runs
#print axioms Fast.Machine.tick
#print axioms Fast.Machine.state
#print axioms Fast.Machine.tick_runs
#print axioms Fast.Machine.loop_runs
#print axioms Fast.Machine.loop_time
#print axioms Fast.Machine.Expr.repeat
#print axioms Fast.Machine.Context.bind
#print axioms Fast.Machine.Expr.weaken
#print axioms Fast.Machine.Expr.bound
#print axioms Fast.Machine.restore
#print axioms Fast.Machine.restore_runs
#print axioms Fast.Machine.Expr.bind
#print axioms Fast.Machine.Expr.least
#print axioms Fast.Machine.Vector.weaken
#print axioms Fast.Machine.Vector.lift
#print axioms Fast.Machine.Vector.derivative
#print axioms Fast.Machine.Vector.evaluate
#print axioms Fast.Machine.Vector.limit
#print axioms Fast.Machine.Vector.heightExpr
#print axioms Fast.Machine.Vector.shiftCoeff
#print axioms Fast.Machine.Vector.weightExpr
#print axioms Fast.Machine.Vector.probeExpr
#print axioms Fast.Machine.Vector.crossExpr
#print axioms Fast.Machine.Vector.updateExpr
#print axioms Fast.Machine.Vector.iter_width
#print axioms Fast.Machine.Vector.refineExpr
#print axioms Fast.Machine.Batch.nil
#print axioms Fast.Machine.Batch.cons
#print axioms Fast.Machine.Batch.flat
#print axioms Fast.Machine.Batch.map
#print axioms Fast.Machine.Batch.tabulate
#print axioms Fast.Machine.Batch.concat
#print axioms Fast.Machine.Vector.sampleExpr
#print axioms Fast.Machine.Vector.upperExpr
#print axioms Fast.Machine.Vector.minimum
#print axioms Fast.Machine.Vector.firstExpr
#print axioms Fast.Machine.Vector.bisect_eq
#print axioms Fast.Machine.Vector.descend
#print axioms Fast.Machine.Vector.startExpr
#print axioms Fast.Machine.Vector.expandExpr
#print axioms Fast.Machine.Vector.centerExpr
#print axioms Fast.Machine.Vector.cellsExpr
#print axioms Fast.Machine.Vector.outputExpr
#print axioms Fast.Machine.wrapBit
#print axioms Fast.Machine.wrapLoop
#print axioms Fast.Machine.wrap_runs
#print axioms Fast.Machine.emit
#print axioms Fast.Machine.emit_runs
#print axioms Fast.Machine.write
#print axioms Fast.Machine.write_runs
#print axioms Fast.Machine.coeff_width
#print axioms Fast.Machine.positive_tau
#print axioms Fast.Machine.context
#print axioms Fast.Machine.input
#print axioms Fast.Machine.inputs
#print axioms Fast.Machine.program
#print axioms Fast.Machine.program_runs
#print axioms Fast.Machine.input_width
#print axioms Fast.Machine.program_affordable
#print axioms Fast.Machine.full_spec

-- Three widely separated real roots. Check all three in a single traversal.
#guard (let k : ℤ := 2^80; let js := Fast.indices 3 [0,-(k*k),0,1]
        js.contains (-k) && js.contains 0 && js.contains k)

#check Fast.Thin.spec
#check Fast.Thin.program_runs
#check Fast.Thin.full_spec
#print axioms Fast.Thin.signAt
#print axioms Fast.Thin.dir
#print axioms Fast.Thin.inc
#print axioms Fast.Thin.rank
#print axioms Fast.Thin.dir_zero
#print axioms Fast.Thin.dir_nonzero
#print axioms Fast.Thin.dir_agrees
#print axioms Fast.Thin.rank_bound
#print axioms Fast.Thin.sign_flip
#print axioms Fast.Thin.const_eval
#print axioms Fast.Thin.parity
#print axioms Fast.Thin.dir_of_rank
#print axioms Fast.Thin.rank_order
#print axioms Fast.Thin.rank_antitone
#print axioms Fast.Thin.signZ
#print axioms Fast.Thin.rankZ
#print axioms Fast.Thin.signZ_eq
#print axioms Fast.Thin.rankZ_eq
#print axioms Fast.Thin.changeAt
#print axioms Fast.Thin.changeAt_iff
#print axioms Fast.Thin.filterCells
#print axioms Fast.Thin.filter_mem
#print axioms Fast.Thin.filter_length
#print axioms Fast.Thin.grid
#print axioms Fast.Thin.trimmed
#print axioms Fast.Thin.indices
#print axioms Fast.Thin.hits
#print axioms Fast.Thin.bits
#print axioms Fast.Thin.spec
#print axioms Fast.Thin.cover_spec
#print axioms Fast.Machine.fill
#print axioms Fast.Machine.fill_low
#print axioms Fast.Machine.fill_slot
#print axioms Fast.Machine.fill_free
#print axioms Fast.Machine.fill_zero
#print axioms Fast.Machine.assign
#print axioms Fast.Machine.discard
#print axioms Fast.Machine.cache_runs
#print axioms Fast.Machine.cached
#print axioms Fast.Machine.Expr.cachedLift
#print axioms Fast.Machine.fromCache
#print axioms Fast.Machine.maybe
#print axioms Fast.Machine.tagged
#print axioms Fast.Machine.maybe_runs
#print axioms Fast.Machine.Reduce.fresh
#print axioms Fast.Machine.Reduce.fresh_neg
#print axioms Fast.Machine.Reduce.freshExpr
#print axioms Fast.Machine.Reduce.filter_step
#print axioms Fast.Machine.Reduce.signExpr
#print axioms Fast.Machine.Reduce.rankExpr
#print axioms Fast.Machine.Reduce.changeExpr
#print axioms Fast.Machine.Reduce.selectWrite
#print axioms Fast.Machine.Reduce.selectWrite_runs
#print axioms Fast.Machine.Reduce.onCache
#print axioms Fast.Machine.Reduce.process
#print axioms Fast.Machine.Reduce.process_runs
#print axioms Fast.Machine.Reduce.gridExpr
#print axioms Fast.Thin.program
#print axioms Fast.Thin.program_runs
#print axioms Fast.Thin.program_affordable
#print axioms Fast.Thin.full_spec

-- Left endpoints at grid boundaries, a nearly coincident pair on either
-- side of 1, repeated roots and an input with zero leading padding.
#guard Fast.Thin.indices 0 [-9] == []
#guard Fast.Thin.indices 1 [-12,3] == [3]
#guard Fast.Thin.indices 1 [3,2] == [-2]
#guard Fast.Thin.indices 2 [-12,3,0] == [3]
#guard Fast.Thin.indices 2 [1,-2,1] == [0]
#guard Fast.Thin.indices 2 [0,-1,4] == [-1,0]
#guard (let k : ℤ := 2^160; let js := Fast.Thin.indices 2 [k*k-1,-2*k*k,k*k]
        js.length == 2 && js.contains 0 && js.contains 1)
#guard (let k : ℤ := 2^128; let js := Fast.Thin.indices 2 [-(k*k),0,1]
        js.length == 2 && js.contains (-k-1) && js.contains (k-1))
#guard Fast.Thin.filterCells 3 (Fast.coeffs [1,-2,1]) [-1,0,0,1,2,0] == [0]
#guard Fast.Thin.signZ 4 (Fast.coeffs [-1,3,-3,1]) 1 == 1
#guard Fast.Thin.changeAt 4 (Fast.coeffs [-1,3,-3,1]) 0 == -3
#guard Fast.Thin.changeAt 4 (Fast.coeffs [-1,3,-3,1]) 1 == 0
#guard Fast.Machine.Reduce.fresh 2 (-1) [1,2,3] == 0
#guard Fast.Machine.Reduce.fresh 2 (-1) [1,3] == -1
#guard Fast.Machine.input 3 [-2,1] 4 == EntropyFiber.intBits 0
#guard Fast.Machine.input 3 [-2,1] 5 == []

#print axioms Fast.Machine.Expr.quotient_eq
#print axioms Fast.Thin.programWith
#print axioms Fast.Thin.programWith_runs
#check Fast.Thin.programWith_runs
#check Fast.Port.compose
#check Fast.Port.roots_spec
#print axioms Fast.Port.coefficients
#print axioms Fast.Port.coeff_at
#print axioms Fast.Port.coefficients_real
#print axioms Fast.Port.coefficients_spec
#print axioms Fast.Port.coefficients_tau
#print axioms Fast.Port.packed
#print axioms Fast.Port.graft_input
#print axioms Fast.Port.fill_update
#print axioms Fast.Port.caller
#print axioms Fast.Port.pulls
#print axioms Fast.Port.call
#print axioms Fast.Port.call_runs
#print axioms Fast.Port.roots
#print axioms Fast.Port.roots_spec
#print axioms Fast.Port.rescale
#print axioms Fast.Port.call_soft
#print axioms Fast.Port.compose

-- A sparse caller with coefficient words at 7, 5 and 3.
open EntropyFiber in
example (Q : Polynomial ℤ) (hq : Q ≠ 0) (hd : Q.natDegree ≤ 2) (σ : Cmd.Store)
    (hs : ∀ i : Fin 3, σ (7 - 2 * i.val) = intBits (Q.coeff i.val))
    (hf : Fast.Machine.Free 8 σ) :
    ∃ T, Cmd.Runs (Fast.Port.call 2 8 (fun i => 7-2*i.val) (by intro i; omega)) σ T
      (Function.update σ 8 ((Code.list signedCode).enc (Fast.Port.roots 2 Q))) := by
  obtain ⟨_,h⟩ := Fast.Port.call_runs 2 8 (fun i => 7-2*i.val) (by intro i; omega)
  obtain ⟨t,_,ht⟩ := h _ (Fast.Port.coefficients_spec _ _ hq hd).1 σ
    (fun i => by rw [Fast.Port.coeff_at _ _ _ i.isLt]; exact hs i) hf
  exact ⟨t,ht⟩

-- A genuinely nonreal pair and a real root, and a repeated root on a boundary.
#guard (Fast.Thin.indices 3 [-23,1,-23,1]).contains 22
#guard Fast.Thin.indices 3 [-1,3,-3,1] == [0]
