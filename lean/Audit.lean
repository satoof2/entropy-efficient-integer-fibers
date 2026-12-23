module
import EntropyFiber.Audit
import EntropyFiber.Test.Core
import EntropyFiber.Test.Contracts
import EntropyFiber.Test.Triangulation
import EntropyFiber.Test.Fan
import EntropyFiber.Test.Machine
import EntropyFiber.Test.Ray
import EntropyFiber.Test.Envelope
import EntropyFiber.Test.Faces
import EntropyFiber.Test.Eliminate
import EntropyFiber.Test.Streams
import EntropyFiber.Test.Fit
import EntropyFiber.Test.Proximity
import EntropyFiber.Test.Oscillation

#check EntropyFiber.Model.sum_eq
#print axioms EntropyFiber.Model.sum_eq
#check EntropyFiber.Model.cell_le
#print axioms EntropyFiber.Model.cell_le
#check EntropyFiber.Model.mem_fiber
#print axioms EntropyFiber.Model.mem_fiber
#check EntropyFiber.Model.finite_fiber
#print axioms EntropyFiber.Model.finite_fiber
#check EntropyFiber.Model.fiber_empty_of_neg
#print axioms EntropyFiber.Model.fiber_empty_of_neg
#check EntropyFiber.RatWeights.toReal
#print axioms EntropyFiber.RatWeights.toReal
#check EntropyFiber.q_pos
#print axioms EntropyFiber.q_pos
#check EntropyFiber.Model.mass_pos
#print axioms EntropyFiber.Model.mass_pos
#check EntropyFiber.Model.prob_pos
#print axioms EntropyFiber.Model.prob_pos
#check EntropyFiber.Model.sum_prob
#print axioms EntropyFiber.Model.sum_prob
#check EntropyFiber.Model.entropy_bits
#print axioms EntropyFiber.Model.entropy_bits
#check EntropyFiber.Test.support
#print axioms EntropyFiber.Test.support
#check EntropyFiber.Test.inhabitedTable
#print axioms EntropyFiber.Test.inhabitedTable
#check EntropyFiber.Test.distribution
#print axioms EntropyFiber.Test.distribution
#check EntropyFiber.Test.singleton
#print axioms EntropyFiber.Test.singleton

#check EntropyFiber.Model
#print axioms EntropyFiber.Model
#check EntropyFiber.Face
#print axioms EntropyFiber.Face
#check EntropyFiber.Face.dim
#print axioms EntropyFiber.Face.dim
#check EntropyFiber.Fit
#print axioms EntropyFiber.Fit
#check EntropyFiber.IsMode
#print axioms EntropyFiber.IsMode
#check EntropyFiber.Circuit
#print axioms EntropyFiber.Circuit
#check EntropyFiber.CircuitMax
#print axioms EntropyFiber.CircuitMax
#check EntropyFiber.Fan
#print axioms EntropyFiber.Fan
#check EntropyFiber.Widths
#print axioms EntropyFiber.Widths
#check EntropyFiber.Corner
#print axioms EntropyFiber.Corner
#check EntropyFiber.CornerSpec
#print axioms EntropyFiber.CornerSpec
#check EntropyFiber.Run
#print axioms EntropyFiber.Run
#check EntropyFiber.Run.mean
#print axioms EntropyFiber.Run.mean
#check EntropyFiber.Machine
#print axioms EntropyFiber.Machine
#check EntropyFiber.TheoremA
#print axioms EntropyFiber.TheoremA
#check EntropyFiber.TheoremB
#print axioms EntropyFiber.TheoremB
#check EntropyFiber.TheoremAB
#print axioms EntropyFiber.TheoremAB
#check EntropyFiber.TheoremC
#print axioms EntropyFiber.TheoremC
#check EntropyFiber.TheoremD
#print axioms EntropyFiber.TheoremD
#check EntropyFiber.AllModes
#print axioms EntropyFiber.AllModes
#check EntropyFiber.Test.refined_implies_joint
#print axioms EntropyFiber.Test.refined_implies_joint
#check EntropyFiber.Test.empty_modes
#print axioms EntropyFiber.Test.empty_modes

#check EntropyFiber.Triangulation.rank_real
#print axioms EntropyFiber.Triangulation.rank_real
#check EntropyFiber.Triangulation.lattice_exists
#print axioms EntropyFiber.Triangulation.lattice_exists
#check EntropyFiber.Triangulation.Atlas.child_unique
#print axioms EntropyFiber.Triangulation.Atlas.child_unique
#check EntropyFiber.Triangulation.Atlas.child_cover
#print axioms EntropyFiber.Triangulation.Atlas.child_cover
#check EntropyFiber.Triangulation.Atlas.child_pure
#print axioms EntropyFiber.Triangulation.Atlas.child_pure
#check EntropyFiber.Triangulation.Atlas.splitRay
#print axioms EntropyFiber.Triangulation.Atlas.splitRay
#check EntropyFiber.Triangulation.Atlas.preserve
#print axioms EntropyFiber.Triangulation.Atlas.preserve
#check EntropyFiber.Triangulation.Atlas.decrease
#print axioms EntropyFiber.Triangulation.Atlas.decrease
#check EntropyFiber.Triangulation.Atlas.refine_one
#print axioms EntropyFiber.Triangulation.Atlas.refine_one
#check EntropyFiber.Triangulation.Atlas.compatible_exists
#print axioms EntropyFiber.Triangulation.Atlas.compatible_exists
#check EntropyFiber.Triangulation.Atlas.complete
#print axioms EntropyFiber.Triangulation.Atlas.complete
#check EntropyFiber.Triangulation.Atlas.common_face
#print axioms EntropyFiber.Triangulation.Atlas.common_face
#check EntropyFiber.Triangulation.Atlas.sub_simplex
#print axioms EntropyFiber.Triangulation.Atlas.sub_simplex
#check EntropyFiber.Triangulation.Atlas.independent
#print axioms EntropyFiber.Triangulation.Atlas.independent
#check EntropyFiber.Triangulation.Atlas.compatible
#print axioms EntropyFiber.Triangulation.Atlas.compatible
#check EntropyFiber.Triangulation.triangulate
#print axioms EntropyFiber.Triangulation.triangulate
#check EntropyFiber.Triangulation.triangulate_face
#print axioms EntropyFiber.Triangulation.triangulate_face
#check EntropyFiber.Triangulation.Triangulated.real_cover
#print axioms EntropyFiber.Triangulation.Triangulated.real_cover
#check EntropyFiber.Test.real_plane_basis
#print axioms EntropyFiber.Test.real_plane_basis
#check EntropyFiber.Test.missing_lattice_point
#print axioms EntropyFiber.Test.missing_lattice_point

#check EntropyFiber.Triangulation.Atlas.face_of_sum
#print axioms EntropyFiber.Triangulation.Atlas.face_of_sum

#check EntropyFiber.Triangulation.hole
#print axioms EntropyFiber.Triangulation.hole
#check EntropyFiber.Triangulation.primitive_part
#print axioms EntropyFiber.Triangulation.primitive_part
#check EntropyFiber.Triangulation.Atlas.det_ne_zero
#print axioms EntropyFiber.Triangulation.Atlas.det_ne_zero
#check EntropyFiber.Triangulation.Atlas.cut_exists
#print axioms EntropyFiber.Triangulation.Atlas.cut_exists
#check EntropyFiber.Triangulation.Atlas.Cut.good
#print axioms EntropyFiber.Triangulation.Atlas.Cut.good
#check EntropyFiber.Triangulation.Atlas.Cut.smaller
#print axioms EntropyFiber.Triangulation.Atlas.Cut.smaller
#check EntropyFiber.Triangulation.Atlas.Cut.parent
#print axioms EntropyFiber.Triangulation.Atlas.Cut.parent
#check EntropyFiber.Triangulation.Atlas.normalize
#print axioms EntropyFiber.Triangulation.Atlas.normalize
#check EntropyFiber.Triangulation.Atlas.reduce_top
#print axioms EntropyFiber.Triangulation.Atlas.reduce_top
#check EntropyFiber.Triangulation.Atlas.resolve
#print axioms EntropyFiber.Triangulation.Atlas.resolve
#check EntropyFiber.Triangulation.Atlas.smooth
#print axioms EntropyFiber.Triangulation.Atlas.smooth
#check EntropyFiber.Triangulation.Atlas.unimodular
#print axioms EntropyFiber.Triangulation.Atlas.unimodular
#check EntropyFiber.Triangulation.Atlas.integer_coords
#print axioms EntropyFiber.Triangulation.Atlas.integer_coords
#check EntropyFiber.Triangulation.Atlas.nonnegative_coords
#print axioms EntropyFiber.Triangulation.Atlas.nonnegative_coords
#check EntropyFiber.Triangulation.Atlas.integer_cover
#print axioms EntropyFiber.Triangulation.Atlas.integer_cover
#check EntropyFiber.Triangulation.Atlas.membership
#print axioms EntropyFiber.Triangulation.Atlas.membership
#check EntropyFiber.Triangulation.Atlas.multiplicity_pattern
#print axioms EntropyFiber.Triangulation.Atlas.multiplicity_pattern
#check EntropyFiber.Triangulation.Atlas.multiplicity_origin
#print axioms EntropyFiber.Triangulation.Atlas.multiplicity_origin
#check EntropyFiber.Triangulation.resolved_exists
#print axioms EntropyFiber.Triangulation.resolved_exists
#check EntropyFiber.Triangulation.Resolved.move_inj
#print axioms EntropyFiber.Triangulation.Resolved.move_inj
#check EntropyFiber.Triangulation.Resolved.move_surj
#print axioms EntropyFiber.Triangulation.Resolved.move_surj
#check EntropyFiber.Triangulation.Resolved.conformal
#print axioms EntropyFiber.Triangulation.Resolved.conformal
#check EntropyFiber.Triangulation.Resolved.fan
#print axioms EntropyFiber.Triangulation.Resolved.fan
#check EntropyFiber.Triangulation.Resolved.contains_iff
#print axioms EntropyFiber.Triangulation.Resolved.contains_iff
#check EntropyFiber.Triangulation.Resolved.pattern
#print axioms EntropyFiber.Triangulation.Resolved.pattern
#check EntropyFiber.Fan.origin
#print axioms EntropyFiber.Fan.origin
#check EntropyFiber.Fan.multiplicity_pos
#print axioms EntropyFiber.Fan.multiplicity_pos
#check EntropyFiber.Fan.multiplicity_pattern
#print axioms EntropyFiber.Fan.multiplicity_pattern
#check EntropyFiber.fan_exists
#print axioms EntropyFiber.fan_exists
#check EntropyFiber.Test.split_index_two
#print axioms EntropyFiber.Test.split_index_two

#check EntropyFiber.Cmd
#print axioms EntropyFiber.Cmd
#check EntropyFiber.Cmd.Exec
#print axioms EntropyFiber.Cmd.Exec
#check EntropyFiber.Cmd.Exec.unique
#print axioms EntropyFiber.Cmd.Exec.unique
#check EntropyFiber.Cmd.Exec.bits_le
#print axioms EntropyFiber.Cmd.Exec.bits_le
#check EntropyFiber.Cmd.Exec.proposals_le
#print axioms EntropyFiber.Cmd.Exec.proposals_le
#check EntropyFiber.Cmd.Exec.length_le
#print axioms EntropyFiber.Cmd.Exec.length_le
#check EntropyFiber.Cmd.Exec.seq_iff
#print axioms EntropyFiber.Cmd.Exec.seq_iff
#check EntropyFiber.Cmd.Exec.branch_iff
#print axioms EntropyFiber.Cmd.Exec.branch_iff
#check EntropyFiber.Cmd.Exec.after_prep
#print axioms EntropyFiber.Cmd.Exec.after_prep
#check EntropyFiber.Cmd.Exec.loop_iff
#print axioms EntropyFiber.Cmd.Exec.loop_iff
#check EntropyFiber.Cmd.Exec.frame
#print axioms EntropyFiber.Cmd.Exec.frame
#check EntropyFiber.Cmd.Exec.rename_iff
#print axioms EntropyFiber.Cmd.Exec.rename_iff
#check EntropyFiber.Cmd.Runs
#print axioms EntropyFiber.Cmd.Runs
#check EntropyFiber.Cmd.Runs.seq
#print axioms EntropyFiber.Cmd.Runs.seq
#check EntropyFiber.Cmd.Runs.branch
#print axioms EntropyFiber.Cmd.Runs.branch
#check EntropyFiber.Cmd.Runs.loop
#print axioms EntropyFiber.Cmd.Runs.loop
#check EntropyFiber.Cmd.Runs.loop_uniform
#print axioms EntropyFiber.Cmd.Runs.loop_uniform
#check EntropyFiber.Cmd.Runs.rename
#print axioms EntropyFiber.Cmd.Runs.rename
#check EntropyFiber.intBits_injective
#print axioms EntropyFiber.intBits_injective
#check EntropyFiber.length_intBits
#print axioms EntropyFiber.length_intBits
#check EntropyFiber.Code.point
#print axioms EntropyFiber.Code.point
#check EntropyFiber.Code.option
#print axioms EntropyFiber.Code.option
#check EntropyFiber.Code.list
#print axioms EntropyFiber.Code.list
#check EntropyFiber.Code.length_point
#print axioms EntropyFiber.Code.length_point
#check EntropyFiber.Code.length_list
#print axioms EntropyFiber.Code.length_list
#check EntropyFiber.load
#print axioms EntropyFiber.load
#check EntropyFiber.load_injective
#print axioms EntropyFiber.load_injective
#check EntropyFiber.length_load
#print axioms EntropyFiber.length_load
#check EntropyFiber.Model.two_le_inputLength
#print axioms EntropyFiber.Model.two_le_inputLength
#check EntropyFiber.Model.length_output
#print axioms EntropyFiber.Model.length_output
#check EntropyFiber.Cmd.toRun
#print axioms EntropyFiber.Cmd.toRun
#check EntropyFiber.Cmd.leaf_iff
#print axioms EntropyFiber.Cmd.leaf_iff
#check EntropyFiber.Cmd.Runs.leaf
#print axioms EntropyFiber.Cmd.Runs.leaf
#check EntropyFiber.Cmd.leaf_after_prep
#print axioms EntropyFiber.Cmd.leaf_after_prep
#check EntropyFiber.Cmd.leaf_costs
#print axioms EntropyFiber.Cmd.leaf_costs
#check EntropyFiber.Run.mean_of_nil
#print axioms EntropyFiber.Run.mean_of_nil
#check EntropyFiber.Cmd.mean_after_prep
#print axioms EntropyFiber.Cmd.mean_after_prep
#check EntropyFiber.bitMachine
#print axioms EntropyFiber.bitMachine
#check EntropyFiber.Cmd.clear_runs
#print axioms EntropyFiber.Cmd.clear_runs
#check EntropyFiber.Cmd.drain_runs
#print axioms EntropyFiber.Cmd.drain_runs
#check EntropyFiber.Cmd.copy_runs
#print axioms EntropyFiber.Cmd.copy_runs
#check EntropyFiber.Budget.soft_mono
#print axioms EntropyFiber.Budget.soft_mono
#check EntropyFiber.Budget.soft_add_le
#print axioms EntropyFiber.Budget.soft_add_le
#check EntropyFiber.Budget.soft_split
#print axioms EntropyFiber.Budget.soft_split
#check EntropyFiber.PolySoft
#print axioms EntropyFiber.PolySoft
#check EntropyFiber.PolySoft.add
#print axioms EntropyFiber.PolySoft.add
#check EntropyFiber.PolySoft.sum
#print axioms EntropyFiber.PolySoft.sum
#check EntropyFiber.PolySoft.soft_comp
#print axioms EntropyFiber.PolySoft.soft_comp
#check EntropyFiber.PolySoft.mul_poly
#print axioms EntropyFiber.PolySoft.mul_poly
#check EntropyFiber.PolySoft.resize
#print axioms EntropyFiber.PolySoft.resize
#check EntropyFiber.PolySoft.to_soft
#print axioms EntropyFiber.PolySoft.to_soft
#check EntropyFiber.Cmd.Affordable
#print axioms EntropyFiber.Cmd.Affordable
#check EntropyFiber.Cmd.Affordable.seq
#print axioms EntropyFiber.Cmd.Affordable.seq
#check EntropyFiber.Cmd.Affordable.cases
#print axioms EntropyFiber.Cmd.Affordable.cases
#check EntropyFiber.Cmd.Affordable.branch
#print axioms EntropyFiber.Cmd.Affordable.branch
#check EntropyFiber.Cmd.Affordable.loop_sum
#print axioms EntropyFiber.Cmd.Affordable.loop_sum
#check EntropyFiber.Cmd.Affordable.loop
#print axioms EntropyFiber.Cmd.Affordable.loop
#check EntropyFiber.Cmd.Affordable.resize
#print axioms EntropyFiber.Cmd.Affordable.resize
#check EntropyFiber.Cmd.Affordable.length
#print axioms EntropyFiber.Cmd.Affordable.length
#check EntropyFiber.Cmd.Affordable.rename
#print axioms EntropyFiber.Cmd.Affordable.rename
#check EntropyFiber.Test.retry_leaf
#print axioms EntropyFiber.Test.retry_leaf
#check EntropyFiber.Test.retry_diverges
#print axioms EntropyFiber.Test.retry_diverges
#check EntropyFiber.Test.retry_halts
#print axioms EntropyFiber.Test.retry_halts
#check EntropyFiber.Test.retry_proposals
#print axioms EntropyFiber.Test.retry_proposals
#check EntropyFiber.Test.retry_steps
#print axioms EntropyFiber.Test.retry_steps
#check EntropyFiber.Test.signed_input
#print axioms EntropyFiber.Test.signed_input
#check EntropyFiber.Test.empty_list
#print axioms EntropyFiber.Test.empty_list
#check EntropyFiber.Test.missing_output
#print axioms EntropyFiber.Test.missing_output
#check EntropyFiber.Test.repeatCopy_affordable
#print axioms EntropyFiber.Test.repeatCopy_affordable
#check EntropyFiber.Test.quadratic_excluded
#print axioms EntropyFiber.Test.quadratic_excluded

#check EntropyFiber.Ray.decay
#print axioms EntropyFiber.Ray.decay
#check EntropyFiber.Ray.start
#print axioms EntropyFiber.Ray.start
#check EntropyFiber.Ray.initial_width
#print axioms EntropyFiber.Ray.initial_width
#check EntropyFiber.Ray.width_le
#print axioms EntropyFiber.Ray.width_le
#check EntropyFiber.Ray.axis
#print axioms EntropyFiber.Ray.axis
#check EntropyFiber.Ray.blocked
#print axioms EntropyFiber.Ray.blocked
#check EntropyFiber.Ray.tied
#print axioms EntropyFiber.Ray.tied
#check EntropyFiber.Ray.short
#print axioms EntropyFiber.Ray.short
#check EntropyFiber.Test.diagonal_width
#print axioms EntropyFiber.Test.diagonal_width
#check EntropyFiber.Test.horizontal_width
#print axioms EntropyFiber.Test.horizontal_width
#check EntropyFiber.Test.tie_width
#print axioms EntropyFiber.Test.tie_width
#check EntropyFiber.Test.blocked_width
#print axioms EntropyFiber.Test.blocked_width
#check EntropyFiber.factorial_spread
#print axioms EntropyFiber.factorial_spread
#check EntropyFiber.weight_spread
#print axioms EntropyFiber.weight_spread
#check EntropyFiber.ratio_add_le
#print axioms EntropyFiber.ratio_add_le
#check EntropyFiber.Fan.displacement_injective
#print axioms EntropyFiber.Fan.displacement_injective
#check EntropyFiber.Fan.displacement_conformal
#print axioms EntropyFiber.Fan.displacement_conformal
#check EntropyFiber.Fan.rel_add_le
#print axioms EntropyFiber.Fan.rel_add_le
#check EntropyFiber.Fan.rel_le_prod
#print axioms EntropyFiber.Fan.rel_le_prod
#check EntropyFiber.Fan.rel_le_one
#print axioms EntropyFiber.Fan.rel_le_one
#check EntropyFiber.Fan.rel_antitone
#print axioms EntropyFiber.Fan.rel_antitone
#check EntropyFiber.shift_mem
#print axioms EntropyFiber.shift_mem
#check EntropyFiber.difference_kernel
#print axioms EntropyFiber.difference_kernel
#check EntropyFiber.relMass
#print axioms EntropyFiber.relMass
#check EntropyFiber.relMass_eq
#print axioms EntropyFiber.relMass_eq
#check EntropyFiber.one_le_relMass
#print axioms EntropyFiber.one_le_relMass
#check EntropyFiber.Widths.volume
#print axioms EntropyFiber.Widths.volume
#check EntropyFiber.Widths.total
#print axioms EntropyFiber.Widths.total
#check EntropyFiber.Widths.block
#print axioms EntropyFiber.Widths.block
#check EntropyFiber.hasSum_block
#print axioms EntropyFiber.hasSum_block
#check EntropyFiber.hasSum_pi
#print axioms EntropyFiber.hasSum_pi
#check EntropyFiber.Widths.hasSum_envelope
#print axioms EntropyFiber.Widths.hasSum_envelope
#check EntropyFiber.cell_tangent
#print axioms EntropyFiber.cell_tangent
#check EntropyFiber.half_le_ratio_iff
#print axioms EntropyFiber.half_le_ratio_iff
#check EntropyFiber.Fan.simplex
#print axioms EntropyFiber.Fan.simplex
#check EntropyFiber.Fan.box
#print axioms EntropyFiber.Fan.box
#check EntropyFiber.coneLoss
#print axioms EntropyFiber.coneLoss
#check EntropyFiber.widths_dominate
#print axioms EntropyFiber.widths_dominate
#check EntropyFiber.Widths.Dominates.scaled
#print axioms EntropyFiber.Widths.Dominates.scaled
#check EntropyFiber.Widths.Dominates.relMass_le
#print axioms EntropyFiber.Widths.Dominates.relMass_le
#check EntropyFiber.box_card_le
#print axioms EntropyFiber.box_card_le
#check EntropyFiber.volume_le
#print axioms EntropyFiber.volume_le
#check EntropyFiber.logb_relMass_le_entropy
#print axioms EntropyFiber.logb_relMass_le_entropy
#check EntropyFiber.logb_le_entropy
#print axioms EntropyFiber.logb_le_entropy
#check EntropyFiber.envelope
#print axioms EntropyFiber.envelope
#check EntropyFiber.Fan.transport
#print axioms EntropyFiber.Fan.transport
#check EntropyFiber.Fan.transport_spec
#print axioms EntropyFiber.Fan.transport_spec
#check EntropyFiber.FanFamily
#print axioms EntropyFiber.FanFamily
#check EntropyFiber.fanFamily_exists
#print axioms EntropyFiber.fanFamily_exists
#check EntropyFiber.FanFamily.envelope
#print axioms EntropyFiber.FanFamily.envelope
#check EntropyFiber.Test.cancellation
#print axioms EntropyFiber.Test.cancellation
#check EntropyFiber.Test.strip_total
#print axioms EntropyFiber.Test.strip_total
#check EntropyFiber.Test.pairFan
#print axioms EntropyFiber.Test.pairFan
#check EntropyFiber.Test.pair_total
#print axioms EntropyFiber.Test.pair_total
#check EntropyFiber.Test.pair_two
#print axioms EntropyFiber.Test.pair_two
#check EntropyFiber.Test.pair_blocked
#print axioms EntropyFiber.Test.pair_blocked
#check EntropyFiber.Test.pair_envelope
#print axioms EntropyFiber.Test.pair_envelope

#check EntropyFiber.Model.polytope
#print axioms EntropyFiber.Model.polytope
#check EntropyFiber.Model.real_sum
#print axioms EntropyFiber.Model.real_sum
#check EntropyFiber.Model.real_le
#print axioms EntropyFiber.Model.real_le
#check EntropyFiber.Model.polytope_convex
#print axioms EntropyFiber.Model.polytope_convex
#check EntropyFiber.Model.polytope_compact
#print axioms EntropyFiber.Model.polytope_compact
#check EntropyFiber.Model.move
#print axioms EntropyFiber.Model.move
#check EntropyFiber.Model.gram
#print axioms EntropyFiber.Model.gram
#check EntropyFiber.Model.num
#print axioms EntropyFiber.Model.num
#check EntropyFiber.Model.Accept
#print axioms EntropyFiber.Model.Accept
#check EntropyFiber.Model.vertex
#print axioms EntropyFiber.Model.vertex
#check EntropyFiber.Model.vertices
#print axioms EntropyFiber.Model.vertices
#check EntropyFiber.Model.active
#print axioms EntropyFiber.Model.active
#check EntropyFiber.Model.num_eq
#print axioms EntropyFiber.Model.num_eq
#check EntropyFiber.Model.gram_pos
#print axioms EntropyFiber.Model.gram_pos
#check EntropyFiber.Model.vertex_feasible
#print axioms EntropyFiber.Model.vertex_feasible
#check EntropyFiber.Model.vertex_unique
#print axioms EntropyFiber.Model.vertex_unique
#check EntropyFiber.Model.accept_of_extreme
#print axioms EntropyFiber.Model.accept_of_extreme
#check EntropyFiber.Model.extreme_iff
#print axioms EntropyFiber.Model.extreme_iff
#check EntropyFiber.Model.polytope_hull
#print axioms EntropyFiber.Model.polytope_hull
#check EntropyFiber.Model.feasible_iff
#print axioms EntropyFiber.Model.feasible_iff
#check EntropyFiber.Model.active_iff
#print axioms EntropyFiber.Model.active_iff
#check EntropyFiber.Model.face
#print axioms EntropyFiber.Model.face
#check EntropyFiber.Model.face_unique
#print axioms EntropyFiber.Model.face_unique
#check EntropyFiber.Model.center
#print axioms EntropyFiber.Model.center
#check EntropyFiber.Model.center_spec
#print axioms EntropyFiber.Model.center_spec
#check EntropyFiber.Face.zero_off
#print axioms EntropyFiber.Face.zero_off
#check EntropyFiber.Face.interior
#print axioms EntropyFiber.Face.interior
#check EntropyFiber.Face.move
#print axioms EntropyFiber.Face.move
#check EntropyFiber.Face.unique_of_dim_zero
#print axioms EntropyFiber.Face.unique_of_dim_zero
#check EntropyFiber.Model.infeasible_of_neg
#print axioms EntropyFiber.Model.infeasible_of_neg
#check EntropyFiber.Model.total_zero
#print axioms EntropyFiber.Model.total_zero
#check EntropyFiber.Model.active_empty_iff
#print axioms EntropyFiber.Model.active_empty_iff
#check EntropyFiber.Model.fiber_empty_of_infeasible
#print axioms EntropyFiber.Model.fiber_empty_of_infeasible
#check EntropyFiber.Model.forced_zero
#print axioms EntropyFiber.Model.forced_zero
#check EntropyFiber.Test.redundant_rows
#print axioms EntropyFiber.Test.redundant_rows
#check EntropyFiber.Test.inconsistent
#print axioms EntropyFiber.Test.inconsistent
#check EntropyFiber.Test.hole_vertices
#print axioms EntropyFiber.Test.hole_vertices
#check EntropyFiber.Test.hole
#print axioms EntropyFiber.Test.hole
#check EntropyFiber.Test.forced
#print axioms EntropyFiber.Test.forced
#check EntropyFiber.Test.zero_total
#print axioms EntropyFiber.Test.zero_total
#check EntropyFiber.Test.divisibility
#print axioms EntropyFiber.Test.divisibility
#check EntropyFiber.Test.hole_face
#print axioms EntropyFiber.Test.hole_face
#check EntropyFiber.Eliminate.step
#print axioms EntropyFiber.Eliminate.step
#check EntropyFiber.Eliminate.anext
#print axioms EntropyFiber.Eliminate.anext
#check EntropyFiber.Eliminate.anext_wf
#print axioms EntropyFiber.Eliminate.anext_wf
#check EntropyFiber.Eliminate.light_step
#print axioms EntropyFiber.Eliminate.light_step
#check EntropyFiber.Eliminate.halts
#print axioms EntropyFiber.Eliminate.halts
#check EntropyFiber.Eliminate.exists_uniform_bound
#print axioms EntropyFiber.Eliminate.exists_uniform_bound
#check EntropyFiber.Eliminate.StdRep.isRemainder
#print axioms EntropyFiber.Eliminate.StdRep.isRemainder
#check EntropyFiber.Eliminate.inv_step
#print axioms EntropyFiber.Eliminate.inv_step
#check EntropyFiber.Eliminate.isGroebnerBasis_of_inv
#print axioms EntropyFiber.Eliminate.isGroebnerBasis_of_inv
#check EntropyFiber.Eliminate.final
#print axioms EntropyFiber.Eliminate.final
#check EntropyFiber.Eliminate.isGroebnerBasis_final
#print axioms EntropyFiber.Eliminate.isGroebnerBasis_final
#check EntropyFiber.Eliminate.final_eq_iterate
#print axioms EntropyFiber.Eliminate.final_eq_iterate
#check EntropyFiber.Eliminate.eliminant
#print axioms EntropyFiber.Eliminate.eliminant
#check EntropyFiber.Eliminate.exists_mem_final_rename
#print axioms EntropyFiber.Eliminate.exists_mem_final_rename
#check EntropyFiber.Eliminate.eliminant_spec
#print axioms EntropyFiber.Eliminate.eliminant_spec
#check EntropyFiber.Eliminate.eliminant_ne_zero
#print axioms EntropyFiber.Eliminate.eliminant_ne_zero
#check EntropyFiber.Eliminate.eliminant_mem
#print axioms EntropyFiber.Eliminate.eliminant_mem
#check EntropyFiber.Eliminate.aeval_eliminant
#print axioms EntropyFiber.Eliminate.aeval_eliminant
#check EntropyFiber.Eliminate.natDegree_eliminant_pos
#print axioms EntropyFiber.Eliminate.natDegree_eliminant_pos
#check EntropyFiber.Eliminate.natDegree_eliminant_le
#print axioms EntropyFiber.Eliminate.natDegree_eliminant_le
#check EntropyFiber.Eliminate.exists_uniform_eliminant
#print axioms EntropyFiber.Eliminate.exists_uniform_eliminant
#check EntropyFiber.Eliminate.exists_uniform_bound_map
#print axioms EntropyFiber.Eliminate.exists_uniform_bound_map
#check EntropyFiber.Eliminate.eliminantAt
#print axioms EntropyFiber.Eliminate.eliminantAt
#check EntropyFiber.Eliminate.eliminantAt_ne_zero
#print axioms EntropyFiber.Eliminate.eliminantAt_ne_zero
#check EntropyFiber.Eliminate.aeval_eliminantAt
#print axioms EntropyFiber.Eliminate.aeval_eliminantAt
#check EntropyFiber.Eliminate.natDegree_eliminantAt_pos
#print axioms EntropyFiber.Eliminate.natDegree_eliminantAt_pos
#check EntropyFiber.Eliminate.exists_uniform_eliminantAt
#print axioms EntropyFiber.Eliminate.exists_uniform_eliminantAt
#check EntropyFiber.Eliminate.Reach
#print axioms EntropyFiber.Eliminate.Reach
#check EntropyFiber.Eliminate.coeffIn_iterate
#print axioms EntropyFiber.Eliminate.coeffIn_iterate
#check EntropyFiber.Eliminate.coeff_eliminant_mem
#print axioms EntropyFiber.Eliminate.coeff_eliminant_mem
#check EntropyFiber.Test.margin_uniform
#print axioms EntropyFiber.Test.margin_uniform
#check EntropyFiber.Test.margin_eliminant
#print axioms EntropyFiber.Test.margin_eliminant
#check EntropyFiber.Test.margin_root
#print axioms EntropyFiber.Test.margin_root
#check EntropyFiber.Test.sqrt_root
#print axioms EntropyFiber.Test.sqrt_root
#check MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
#print axioms MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
#check MonomialOrder.IsGroebnerBasis.comap_rename_lex
#print axioms MonomialOrder.IsGroebnerBasis.comap_rename_lex

#check EntropyFiber.fair
#print axioms EntropyFiber.fair
#check EntropyFiber.fair_singleton
#print axioms EntropyFiber.fair_singleton
#check EntropyFiber.bits
#print axioms EntropyFiber.bits
#check EntropyFiber.cyl
#print axioms EntropyFiber.cyl
#check EntropyFiber.shift
#print axioms EntropyFiber.shift
#check EntropyFiber.word
#print axioms EntropyFiber.word
#check EntropyFiber.word_length
#print axioms EntropyFiber.word_length
#check EntropyFiber.word_get
#print axioms EntropyFiber.word_get
#check EntropyFiber.mem_word
#print axioms EntropyFiber.mem_word
#check EntropyFiber.cyl_nil
#print axioms EntropyFiber.cyl_nil
#check EntropyFiber.mem_cyl_cons
#print axioms EntropyFiber.mem_cyl_cons
#check EntropyFiber.shift_zero
#print axioms EntropyFiber.shift_zero
#check EntropyFiber.mem_cyl_append
#print axioms EntropyFiber.mem_cyl_append
#check EntropyFiber.prefix_of_mem
#print axioms EntropyFiber.prefix_of_mem
#check EntropyFiber.measurableSet_cyl
#print axioms EntropyFiber.measurableSet_cyl
#check EntropyFiber.measurable_shift
#print axioms EntropyFiber.measurable_shift
#check EntropyFiber.isPiSystem_cyl
#print axioms EntropyFiber.isPiSystem_cyl
#check EntropyFiber.generateFrom_cyl
#print axioms EntropyFiber.generateFrom_cyl
#check EntropyFiber.ext_cyl
#print axioms EntropyFiber.ext_cyl
#check EntropyFiber.rows
#print axioms EntropyFiber.rows
#check EntropyFiber.drop
#print axioms EntropyFiber.drop
#check EntropyFiber.measurable_drop
#print axioms EntropyFiber.measurable_drop
#check EntropyFiber.rows_step
#print axioms EntropyFiber.rows_step
#check EntropyFiber.after
#print axioms EntropyFiber.after
#check EntropyFiber.rest
#print axioms EntropyFiber.rest
#check EntropyFiber.sees
#print axioms EntropyFiber.sees
#check EntropyFiber.requests
#print axioms EntropyFiber.requests
#check EntropyFiber.rest_apply
#print axioms EntropyFiber.rest_apply
#check EntropyFiber.measurable_rest
#print axioms EntropyFiber.measurable_rest
#check EntropyFiber.measurableSet_sees
#print axioms EntropyFiber.measurableSet_sees
#check EntropyFiber.rows_transcript
#print axioms EntropyFiber.rows_transcript
#check EntropyFiber.rows_sees
#print axioms EntropyFiber.rows_sees
#check EntropyFiber.replies
#print axioms EntropyFiber.replies
#check EntropyFiber.mem_sees
#print axioms EntropyFiber.mem_sees
#check EntropyFiber.measurable_replies
#print axioms EntropyFiber.measurable_replies
#check EntropyFiber.bits_cyl
#print axioms EntropyFiber.bits_cyl
#check EntropyFiber.replies_law
#print axioms EntropyFiber.replies_law
#check EntropyFiber.rows_curry
#print axioms EntropyFiber.rows_curry
#check EntropyFiber.bits_suffix
#print axioms EntropyFiber.bits_suffix
#check EntropyFiber.bits_suffix_cond
#print axioms EntropyFiber.bits_suffix_cond
#check EntropyFiber.Run.ext_leaf
#print axioms EntropyFiber.Run.ext_leaf
#check EntropyFiber.Run.split
#print axioms EntropyFiber.Run.split
#check EntropyFiber.Run.leaf_unique
#print axioms EntropyFiber.Run.leaf_unique
#check EntropyFiber.Run.prefixFree
#print axioms EntropyFiber.Run.prefixFree
#check EntropyFiber.Run.stops
#print axioms EntropyFiber.Run.stops
#check EntropyFiber.Run.weight
#print axioms EntropyFiber.Run.weight
#check EntropyFiber.Run.mass
#print axioms EntropyFiber.Run.mass
#check EntropyFiber.Run.along
#print axioms EntropyFiber.Run.along
#check EntropyFiber.Run.along_of_mem
#print axioms EntropyFiber.Run.along_of_mem
#check EntropyFiber.Run.along_of_diverges
#print axioms EntropyFiber.Run.along_of_diverges
#check EntropyFiber.Run.lintegral_along
#print axioms EntropyFiber.Run.lintegral_along
#check EntropyFiber.Run.measurableSet_stops
#print axioms EntropyFiber.Run.measurableSet_stops
#check EntropyFiber.Run.bits_stops
#print axioms EntropyFiber.Run.bits_stops
#check EntropyFiber.Run.mass_le_one
#print axioms EntropyFiber.Run.mass_le_one
#check EntropyFiber.Run.mass_leaf
#print axioms EntropyFiber.Run.mass_leaf
#check EntropyFiber.Run.diverges
#print axioms EntropyFiber.Run.diverges
#check EntropyFiber.Run.stops_suffix
#print axioms EntropyFiber.Run.stops_suffix
#check EntropyFiber.Run.rows_stops
#print axioms EntropyFiber.Run.rows_stops
#check EntropyFiber.Run.mean_iff
#print axioms EntropyFiber.Run.mean_iff
#check EntropyFiber.Run.event_iff
#print axioms EntropyFiber.Run.event_iff
#check EntropyFiber.Run.mean_one_iff
#print axioms EntropyFiber.Run.mean_one_iff
#check EntropyFiber.Run.weight_mono
#print axioms EntropyFiber.Run.weight_mono
#check EntropyFiber.Run.weight_congr
#print axioms EntropyFiber.Run.weight_congr
#check EntropyFiber.Run.weight_add
#print axioms EntropyFiber.Run.weight_add
#check EntropyFiber.Run.weight_mul
#print axioms EntropyFiber.Run.weight_mul
#check EntropyFiber.Run.weight_of_nil
#print axioms EntropyFiber.Run.weight_of_nil
#check EntropyFiber.Run.Joins
#print axioms EntropyFiber.Run.Joins
#check EntropyFiber.Run.bind
#print axioms EntropyFiber.Run.bind
#check EntropyFiber.Run.bind_leaf
#print axioms EntropyFiber.Run.bind_leaf
#check EntropyFiber.Run.weight_bind
#print axioms EntropyFiber.Run.weight_bind
#check EntropyFiber.Run.tick
#print axioms EntropyFiber.Run.tick
#check EntropyFiber.Run.weight_tick
#print axioms EntropyFiber.Run.weight_tick
#check EntropyFiber.Cmd.tree
#print axioms EntropyFiber.Cmd.tree
#check EntropyFiber.Cmd.tree_leaf
#print axioms EntropyFiber.Cmd.tree_leaf
#check EntropyFiber.Cmd.toRun_leaf
#print axioms EntropyFiber.Cmd.toRun_leaf
#check EntropyFiber.Cmd.run_ext
#print axioms EntropyFiber.Cmd.run_ext
#check EntropyFiber.Cmd.tree_seq
#print axioms EntropyFiber.Cmd.tree_seq
#check EntropyFiber.Cmd.tree_branch
#print axioms EntropyFiber.Cmd.tree_branch
#check EntropyFiber.Cmd.tree_loop
#print axioms EntropyFiber.Cmd.tree_loop
#check EntropyFiber.Cmd.weight_det
#print axioms EntropyFiber.Cmd.weight_det
#check EntropyFiber.Cmd.weight_readBit
#print axioms EntropyFiber.Cmd.weight_readBit
#check EntropyFiber.Cmd.weight_seq
#print axioms EntropyFiber.Cmd.weight_seq
#check EntropyFiber.Cmd.weight_branch
#print axioms EntropyFiber.Cmd.weight_branch
#check EntropyFiber.Cmd.weight_loop
#print axioms EntropyFiber.Cmd.weight_loop
#check EntropyFiber.Cmd.fixed_point
#print axioms EntropyFiber.Cmd.fixed_point
#check EntropyFiber.Cmd.retry
#print axioms EntropyFiber.Cmd.retry
#check EntropyFiber.Cmd.retry_halts
#print axioms EntropyFiber.Cmd.retry_halts
#check EntropyFiber.Test.Streams.half
#print axioms EntropyFiber.Test.Streams.half
#check EntropyFiber.Test.Streams.half_mass
#print axioms EntropyFiber.Test.Streams.half_mass
#check EntropyFiber.Test.Streams.half_diverges
#print axioms EntropyFiber.Test.Streams.half_diverges
#check EntropyFiber.Test.Streams.dead_loop
#print axioms EntropyFiber.Test.Streams.dead_loop
#check EntropyFiber.Test.Streams.trial
#print axioms EntropyFiber.Test.Streams.trial
#check EntropyFiber.Test.Streams.start
#print axioms EntropyFiber.Test.Streams.start
#check EntropyFiber.Test.Streams.result
#print axioms EntropyFiber.Test.Streams.result
#check EntropyFiber.Test.Streams.trial_weight
#print axioms EntropyFiber.Test.Streams.trial_weight
#check EntropyFiber.Test.Streams.quarter
#print axioms EntropyFiber.Test.Streams.quarter
#check EntropyFiber.Test.Streams.start_ne
#print axioms EntropyFiber.Test.Streams.start_ne
#check EntropyFiber.Test.Streams.trial_fail
#print axioms EntropyFiber.Test.Streams.trial_fail
#check EntropyFiber.Test.Streams.trial_body
#print axioms EntropyFiber.Test.Streams.trial_body
#check EntropyFiber.Test.Streams.uniform_three
#print axioms EntropyFiber.Test.Streams.uniform_three
#check EntropyFiber.Test.Streams.alternate
#print axioms EntropyFiber.Test.Streams.alternate
#check EntropyFiber.Test.Streams.alternate_requests
#print axioms EntropyFiber.Test.Streams.alternate_requests
#check EntropyFiber.Test.Streams.alternate_mass
#print axioms EntropyFiber.Test.Streams.alternate_mass
#check EntropyFiber.Test.Streams.alternate_rest
#print axioms EntropyFiber.Test.Streams.alternate_rest

#check EntropyFiber.Fit.cell
#print axioms EntropyFiber.Fit.cell
#check EntropyFiber.Fit.cell_zero
#print axioms EntropyFiber.Fit.cell_zero
#check EntropyFiber.Fit.cell_eq
#print axioms EntropyFiber.Fit.cell_eq
#check EntropyFiber.Fit.cell_continuous
#print axioms EntropyFiber.Fit.cell_continuous
#check EntropyFiber.Fit.cell_convex
#print axioms EntropyFiber.Fit.cell_convex
#check EntropyFiber.Fit.excess
#print axioms EntropyFiber.Fit.excess
#check EntropyFiber.Fit.excess_nonneg
#print axioms EntropyFiber.Fit.excess_nonneg
#check EntropyFiber.Fit.excess_eq_zero
#print axioms EntropyFiber.Fit.excess_eq_zero
#check EntropyFiber.Fit.cell_tangent
#print axioms EntropyFiber.Fit.cell_tangent
#check EntropyFiber.Fit.cell_hasDerivAt
#print axioms EntropyFiber.Fit.cell_hasDerivAt
#check EntropyFiber.Face.phi_eq
#print axioms EntropyFiber.Face.phi_eq
#check EntropyFiber.Face.phi_continuous
#print axioms EntropyFiber.Face.phi_continuous
#check EntropyFiber.Face.exists_fit
#print axioms EntropyFiber.Face.exists_fit
#check EntropyFiber.Face.fit
#print axioms EntropyFiber.Face.fit
#check EntropyFiber.Face.phi_segment
#print axioms EntropyFiber.Face.phi_segment
#check EntropyFiber.Fit.zero_off
#print axioms EntropyFiber.Fit.zero_off
#check EntropyFiber.Fit.pos
#print axioms EntropyFiber.Fit.pos
#check EntropyFiber.Fit.pos_iff
#print axioms EntropyFiber.Fit.pos_iff
#check EntropyFiber.Fit.stationary
#print axioms EntropyFiber.Fit.stationary
#check EntropyFiber.Fit.stationary_move
#print axioms EntropyFiber.Fit.stationary_move
#check EntropyFiber.Fit.binomial
#print axioms EntropyFiber.Fit.binomial
#check EntropyFiber.Fit.gap_of_stationary
#print axioms EntropyFiber.Fit.gap_of_stationary
#check EntropyFiber.Fit.gap
#print axioms EntropyFiber.Fit.gap
#check EntropyFiber.Fit.lt_of_ne
#print axioms EntropyFiber.Fit.lt_of_ne
#check EntropyFiber.Fit.unique
#print axioms EntropyFiber.Fit.unique
#check EntropyFiber.Fit.ofStationary
#print axioms EntropyFiber.Fit.ofStationary
#check EntropyFiber.Fit.empty
#print axioms EntropyFiber.Fit.empty
#check EntropyFiber.Fit.dim_zero
#print axioms EntropyFiber.Fit.dim_zero
#check EntropyFiber.Test.Fits.pair_fit
#print axioms EntropyFiber.Test.Fits.pair_fit
#check EntropyFiber.Test.Fits.sharp
#print axioms EntropyFiber.Test.Fits.sharp
#check EntropyFiber.Test.Fits.boundary
#print axioms EntropyFiber.Test.Fits.boundary
#check EntropyFiber.Test.Fits.forcedFace
#print axioms EntropyFiber.Test.Fits.forcedFace
#check EntropyFiber.Test.Fits.forced_fit
#print axioms EntropyFiber.Test.Fits.forced_fit
#check EntropyFiber.Test.Fits.hole_fit
#print axioms EntropyFiber.Test.Fits.hole_fit
#check EntropyFiber.Test.Fits.hole_binomial
#print axioms EntropyFiber.Test.Fits.hole_binomial
#check EntropyFiber.Test.Fits.zeroFace
#print axioms EntropyFiber.Test.Fits.zeroFace
#check EntropyFiber.Test.Fits.empty_fit
#print axioms EntropyFiber.Test.Fits.empty_fit

#check EntropyFiber.Grid.lower
#print axioms EntropyFiber.Grid.lower
#check EntropyFiber.Grid.upper
#print axioms EntropyFiber.Grid.upper
#check EntropyFiber.Grid.lower_le
#print axioms EntropyFiber.Grid.lower_le
#check EntropyFiber.Grid.le_upper
#print axioms EntropyFiber.Grid.le_upper
#check EntropyFiber.Grid.split
#print axioms EntropyFiber.Grid.split
#check EntropyFiber.Grid.upper_lt
#print axioms EntropyFiber.Grid.upper_lt
#check EntropyFiber.Grid.lower_done
#print axioms EntropyFiber.Grid.lower_done
#check EntropyFiber.Grid.upper_done
#print axioms EntropyFiber.Grid.upper_done
#check EntropyFiber.Grid.mem_piece
#print axioms EntropyFiber.Grid.mem_piece
#check EntropyFiber.Grid.sum_pieces
#print axioms EntropyFiber.Grid.sum_pieces
#check EntropyFiber.Grid.sum_drop
#print axioms EntropyFiber.Grid.sum_drop
#check EntropyFiber.Grid.axis_mean
#print axioms EntropyFiber.Grid.axis_mean
#check EntropyFiber.Grid.expect_axis
#print axioms EntropyFiber.Grid.expect_axis
#check EntropyFiber.Grid.product_mean
#print axioms EntropyFiber.Grid.product_mean
#check EntropyFiber.Widths.Address
#print axioms EntropyFiber.Widths.Address
#check EntropyFiber.Widths.tuple
#print axioms EntropyFiber.Widths.tuple
#check EntropyFiber.Widths.low
#print axioms EntropyFiber.Widths.low
#check EntropyFiber.Widths.high
#print axioms EntropyFiber.Widths.high
#check EntropyFiber.Widths.height
#print axioms EntropyFiber.Widths.height
#check EntropyFiber.Widths.corner_height
#print axioms EntropyFiber.Widths.corner_height
#check EntropyFiber.Widths.block_tuple
#print axioms EntropyFiber.Widths.block_tuple
#check EntropyFiber.Widths.low_le
#print axioms EntropyFiber.Widths.low_le
#check EntropyFiber.Widths.le_high
#print axioms EntropyFiber.Widths.le_high
#check EntropyFiber.Widths.block_low
#print axioms EntropyFiber.Widths.block_low
#check EntropyFiber.Widths.block_high
#print axioms EntropyFiber.Widths.block_high
#check EntropyFiber.Widths.mem_box
#print axioms EntropyFiber.Widths.mem_box
#check EntropyFiber.Widths.box_done
#print axioms EntropyFiber.Widths.box_done
#check EntropyFiber.Widths.height_nonneg
#print axioms EntropyFiber.Widths.height_nonneg
#check EntropyFiber.Widths.height_anti
#print axioms EntropyFiber.Widths.height_anti
#check EntropyFiber.Widths.height_box
#print axioms EntropyFiber.Widths.height_box
#check EntropyFiber.Widths.oscillation_open
#print axioms EntropyFiber.Widths.oscillation_open
#check EntropyFiber.Widths.oscillation
#print axioms EntropyFiber.Widths.oscillation
#check EntropyFiber.Widths.Exceptional
#print axioms EntropyFiber.Widths.Exceptional
#check EntropyFiber.Widths.Exceptional.axis
#print axioms EntropyFiber.Widths.Exceptional.axis
#check EntropyFiber.Widths.not_exceptional_done
#print axioms EntropyFiber.Widths.not_exceptional_done
#check EntropyFiber.Widths.zero_iff
#print axioms EntropyFiber.Widths.zero_iff
#check EntropyFiber.Widths.multiplicity_box
#print axioms EntropyFiber.Widths.multiplicity_box
#check EntropyFiber.Widths.exceptional_open
#print axioms EntropyFiber.Widths.exceptional_open
#check EntropyFiber.Widths.exceptional
#print axioms EntropyFiber.Widths.exceptional
#check EntropyFiber.Widths.mean_error
#print axioms EntropyFiber.Widths.mean_error
#check EntropyFiber.Test.Oscillation.piece
#print axioms EntropyFiber.Test.Oscillation.piece
#check EntropyFiber.Test.Oscillation.prefix_boxes
#print axioms EntropyFiber.Test.Oscillation.prefix_boxes
#check EntropyFiber.Test.Oscillation.table
#print axioms EntropyFiber.Test.Oscillation.table
#check EntropyFiber.Test.Oscillation.early_reject
#print axioms EntropyFiber.Test.Oscillation.early_reject
#check EntropyFiber.Test.Oscillation.jump_mean
#print axioms EntropyFiber.Test.Oscillation.jump_mean
#check EntropyFiber.Test.Oscillation.parity_mean
#print axioms EntropyFiber.Test.Oscillation.parity_mean
#check EntropyFiber.Test.Oscillation.fan
#print axioms EntropyFiber.Test.Oscillation.fan
#check EntropyFiber.Test.Oscillation.wide
#print axioms EntropyFiber.Test.Oscillation.wide
#check EntropyFiber.Test.Oscillation.lab
#print axioms EntropyFiber.Test.Oscillation.lab
#check EntropyFiber.Test.Oscillation.mode
#print axioms EntropyFiber.Test.Oscillation.mode
#check EntropyFiber.Test.Oscillation.dominated
#print axioms EntropyFiber.Test.Oscillation.dominated
#check EntropyFiber.Test.Oscillation.far
#print axioms EntropyFiber.Test.Oscillation.far
#check EntropyFiber.Test.Oscillation.side
#print axioms EntropyFiber.Test.Oscillation.side
#check EntropyFiber.Test.Oscillation.depth_zero
#print axioms EntropyFiber.Test.Oscillation.depth_zero
#check EntropyFiber.Test.Oscillation.depth_six
#print axioms EntropyFiber.Test.Oscillation.depth_six
#check EntropyFiber.Test.Oscillation.depth_three
#print axioms EntropyFiber.Test.Oscillation.depth_three
#check EntropyFiber.Test.Oscillation.width_one
#print axioms EntropyFiber.Test.Oscillation.width_one

-- Main results and the empty-list certificate.
#check @EntropyFiber.Exact.theoremAB
#print axioms EntropyFiber.Exact.theoremAB
#check @EntropyFiber.Proximity.theoremC
#print axioms EntropyFiber.Proximity.theoremC
#check @EntropyFiber.Modes.allModes_bitMachine
#print axioms EntropyFiber.Modes.allModes_bitMachine
#check @EntropyFiber.Modes.allModes_empty
#print axioms EntropyFiber.Modes.allModes_empty
#check @EntropyFiber.Refined.theoremD
#print axioms EntropyFiber.Refined.theoremD
#check EntropyFiber.Test.Near.sharp_radius
#print axioms EntropyFiber.Test.Near.sharp_radius
