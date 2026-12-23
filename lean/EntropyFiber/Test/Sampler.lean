module

public import EntropyFiber.Sampler
public import EntropyFiber.Test.Decision
public import EntropyFiber.Test.Trial
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler EntropyFiber.Decision EntropyFiber.Test.Decision
open EntropyFiber.Test.Oscillation EntropyFiber.Test.Trials

/-! ## Geometric blocks as a tuple -/

/-- One axis: the index `t = 2` is read as `110` and has probability `2^(-3)`. -/
theorem block_two : blockProb 1 ![2] = 2⁻¹ ^ 3 := by
  rw [blockProb_eq]; simp

/-- The block list `[2, 0, 5]` is the tuple `(2, 0, 5)`. -/
theorem toPoint_example : toPoint 3 [2, 0, 5] = ![2, 0, 5] := by
  funext i; fin_cases i <;> rfl

/-- `2^d V_j / W · 2^(-K-d) / V_j = 2^(-K) / W` on the pair fan (`d = 1`, `V_j = 64`, `W = 256`). -/
theorem factor_pair (t : Point (pairFace 2 two_pos).dim) :
    (labelW wide lab : ℝ≥0∞) / wide.total * (blockProb _ t * (wide.volume lab : ℝ≥0∞)⁻¹) =
      2⁻¹ ^ (∑ i, t i) / 256 := by
  rw [label_block_factor]
  have : wide.total = 256 := two_total
  rw [this]
  norm_num

/-! ## The implemented trial on the pair fan of 26 (Sections 12.1, 14.5)

`pairOracle` is the exact oracle of 26 with `CornerSpec`. The recovery charge is arbitrary. -/

noncomputable section

variable (rc : Pre fan.count (pairFace 2 two_pos).dim → ℕ)

/-- Halting with probability one. -/
theorem pair_total : (trial pairOracle ![1, 1] rc).mass (fun _ _ => True) = 1 :=
  trial_total mode dominated pairFan_patternRule pairOracle_spec

/-- Acceptance probability `Z/W = 2/256 = 1/128`, as in the ideal trial of 24. -/
theorem pair_accept :
    (trial pairOracle ![1, 1] rc).mass (fun _ tr => tr.output.isSome) = ENNReal.ofReal (1 / 128) := by
  rw [trial_isSome mode dominated pairFan_patternRule pairOracle_spec]
  exact two_accept

/-- The mode is shared by the two labels and is returned with probability `1/256`. -/
theorem pair_mode :
    (trial pairOracle ![1, 1] rc).mass (fun _ tr => tr.output = some ![1, 1]) =
      ENNReal.ofReal (1 / 256) := by
  rw [trial_some mode dominated pairFan_patternRule pairOracle_spec]
  exact (shared lab).2.2

/-- A table outside the fiber is never returned. -/
theorem pair_outside :
    (trial pairOracle ![1, 1] rc).mass (fun _ tr => tr.output = some ![3, 0]) = 0 := by
  refine (trial_prop121 (rc := rc) mode dominated pairFan_patternRule pairOracle_spec).2.1 _ ?_
  intro h
  have h1 : pair.feasible (tot 2) ![3, 0] := (pair.mem_fiber (tot 2)).mp h
  have h2 := congrFun h1 0
  simp [Matrix.mulVec, dotProduct, pair, tot, Fin.sum_univ_two] at h2

/-- Rejection has the probability `1 - 1/128` of the ideal trial. -/
theorem pair_reject :
    (trial pairOracle ![1, 1] rc).mass (fun _ tr => tr.output = none) =
      Trial.law wide {ω | Trial.outcome wide (one 2) ![1, 1] ω = none} :=
  trial_law mode dominated pairFan_patternRule pairOracle_spec none

/-- Bits before completion: at most `2J + 2d + 2(d+1)(2d+3) = 4 + 2 + 20` for `J = 2`, `d = 1`. -/
theorem pair_pre_bits :
    (preRun pairOracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 26 := by
  have h := preRun_bits (oracle := pairOracle) mode dominated pairFan_patternRule pairOracle_spec
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have hd' : ((pairFace 2 two_pos).dim : ℝ≥0∞) = 1 := by rw [hd]; simp
  have ht : ((tailConst (pairFace 2 two_pos).dim : ℕ) : ℝ≥0∞) = 5 := by
    rw [tailConst, hd]; norm_num
  have hJ : (fan.count : ℝ≥0∞) = 2 := rfl
  rw [hd', ht, hJ] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-- After acceptance at most `log₂ V_j = 6` completion bits are read; none after rejection. -/
theorem pair_leaf_bits {u : List Bool} {o : Trace (Outcome 2)}
    (h : (trial pairOracle ![1, 1] rc).leaf u = some o) :
    ∃ u₁ v p, u = u₁ ++ v ∧ (preRun pairOracle).leaf u₁ = some p ∧
      (o.output = none → v = []) ∧ (o.output.isSome → v.length ≤ 6) := by
  obtain ⟨u₁, v, p, e, hp, h0, h1⟩ := trial_leaf_bits h
  refine ⟨u₁, v, p, e, hp, h0, fun hs => ?_⟩
  have hv := (h1 hs).2
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have hvol : wide.volume p.output.j = 64 := by
    rw [Widths.volume, Fintype.prod_subsingleton _ i0, pair_side]
  rw [hvol, show ((64 : ℕ) : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two] at hv
  push_cast at hv
  exact_mod_cast (by linarith : (v.length : ℝ) ≤ 6)

end

/-! ## Recovery on the machine (Section 14.5) -/

/-- `m = 2`, `d = 1`, `y = (1,1)`, `n = 4`, `t = 1`, `a = 3`, `r = (1,-1)`: `k = 7`, `x = (8, -6)`. -/
theorem recover_example :
    (recExprs 2 1).map (fun e => e.val (recInputs ![1, 1] ![1] ![3] ![4] ![![1, -1]])) = [8, -6] := by
  decide

theorem recInputs_example : recInputs ![1, 1] ![1] ![3] ![4] ![![1, -1]] = [1, 1, 1, 3, 4, 1, -1] := by
  decide

theorem nIn_example : nIn 2 1 = 7 := rfl

/-! ## Axiom audit -/

#print axioms EntropyFiber.Sampler.weight_tsum'
#print axioms EntropyFiber.Sampler.weight_out_countable
#print axioms EntropyFiber.Sampler.weight_out_fintype
#print axioms EntropyFiber.Sampler.mass_bind_out
#print axioms EntropyFiber.Sampler.steps_bind_le
#print axioms EntropyFiber.Sampler.bits_bind
#print axioms EntropyFiber.Sampler.bits_bind_le
#print axioms EntropyFiber.Sampler.total_bind
#print axioms EntropyFiber.Sampler.mapOut_leaf
#print axioms EntropyFiber.Sampler.weight_le_const
#print axioms EntropyFiber.Sampler.charge
#print axioms EntropyFiber.Sampler.weight_charge
#print axioms EntropyFiber.Sampler.toPoint
#print axioms EntropyFiber.Sampler.toPoint_ofFn
#print axioms EntropyFiber.Sampler.blockRun
#print axioms EntropyFiber.Sampler.tsum_cons
#print axioms EntropyFiber.Sampler.blocks_weight_out
#print axioms EntropyFiber.Sampler.blockRun_weight_out
#print axioms EntropyFiber.Sampler.blockRun_total
#print axioms EntropyFiber.Sampler.sum_toPoint
#print axioms EntropyFiber.Sampler.blockRun_leaf
#print axioms EntropyFiber.Sampler.labelW
#print axioms EntropyFiber.Sampler.total_labelW
#print axioms EntropyFiber.Sampler.total_labelW_pos
#print axioms EntropyFiber.Sampler.selRun
#print axioms EntropyFiber.Sampler.Pre
#print axioms EntropyFiber.Sampler.preRun
#print axioms EntropyFiber.Sampler.recover
#print axioms EntropyFiber.Sampler.postRun
#print axioms EntropyFiber.Sampler.trial
#print axioms EntropyFiber.Sampler.weight_bind_out
#print axioms EntropyFiber.Sampler.preRun_weight_out
#print axioms EntropyFiber.Sampler.postRun_mass_out
#print axioms EntropyFiber.Sampler.decision_complete_mass
#print axioms EntropyFiber.Sampler.trial_mass_out
#print axioms EntropyFiber.Sampler.tsum_tuple
#print axioms EntropyFiber.Sampler.trialRun_recover_some
#print axioms EntropyFiber.Sampler.label_block_factor
#print axioms EntropyFiber.Sampler.trial_some
#print axioms EntropyFiber.Sampler.trial_total
#print axioms EntropyFiber.Sampler.trial_isSome
#print axioms EntropyFiber.Sampler.trial_none
#print axioms EntropyFiber.Sampler.trial_law
#print axioms EntropyFiber.Sampler.trial_prop121
#print axioms EntropyFiber.Sampler.volume_eq_pow
#print axioms EntropyFiber.Sampler.logb_volume
#print axioms EntropyFiber.Sampler.blockRun_bits
#print axioms EntropyFiber.Sampler.preRun_bits
#print axioms EntropyFiber.Sampler.postRun_leaf
#print axioms EntropyFiber.Sampler.trial_leaf_bits
#print axioms EntropyFiber.Sampler.trial_bits
#print axioms EntropyFiber.Sampler.complete_steps
#print axioms EntropyFiber.Sampler.postRun_steps
#print axioms EntropyFiber.Sampler.boxAddress
#print axioms EntropyFiber.Sampler.boxAddress_low
#print axioms EntropyFiber.Sampler.boxAddress_high
#print axioms EntropyFiber.Sampler.stepsOfWord_le
#print axioms EntropyFiber.Sampler.decision_steps
#print axioms EntropyFiber.Sampler.exponent_le
#print axioms EntropyFiber.Sampler.total_size_le
#print axioms EntropyFiber.Sampler.ofReal_mul_le
#print axioms EntropyFiber.Sampler.timeConst_mono
#print axioms EntropyFiber.Sampler.sel_time
#print axioms EntropyFiber.Sampler.budget_upto
#print axioms EntropyFiber.Sampler.add_ofReal_le
#print axioms EntropyFiber.Sampler.trial_time
#print axioms EntropyFiber.Sampler.nIn
#print axioms EntropyFiber.Sampler.recE
#print axioms EntropyFiber.Sampler.recExprs
#print axioms EntropyFiber.Sampler.recExprs_vars
#print axioms EntropyFiber.Sampler.rayFlat
#print axioms EntropyFiber.Sampler.recInputs
#print axioms EntropyFiber.Sampler.get_eq
#print axioms EntropyFiber.Sampler.get_ofFn
#print axioms EntropyFiber.Sampler.get_shift
#print axioms EntropyFiber.Sampler.recInputs_length
#print axioms EntropyFiber.Sampler.get_ray
#print axioms EntropyFiber.Sampler.recE_val
#print axioms EntropyFiber.Sampler.recProgram
#print axioms EntropyFiber.Sampler.recOutputs
#print axioms EntropyFiber.Sampler.recover_budget
#print axioms EntropyFiber.Sampler.rays
#print axioms EntropyFiber.Sampler.recConst
#print axioms EntropyFiber.Sampler.recCharge
#print axioms EntropyFiber.Sampler.len_nat_le
#print axioms EntropyFiber.Sampler.recInputs_len
#print axioms EntropyFiber.Sampler.recCharge_le
#print axioms EntropyFiber.Sampler.one_trial
#print axioms EntropyFiber.Test.Sampler.block_two
#print axioms EntropyFiber.Test.Sampler.toPoint_example
#print axioms EntropyFiber.Test.Sampler.factor_pair
#print axioms EntropyFiber.Test.Sampler.pair_total
#print axioms EntropyFiber.Test.Sampler.pair_accept
#print axioms EntropyFiber.Test.Sampler.pair_mode
#print axioms EntropyFiber.Test.Sampler.pair_outside
#print axioms EntropyFiber.Test.Sampler.pair_reject
#print axioms EntropyFiber.Test.Sampler.pair_pre_bits
#print axioms EntropyFiber.Test.Sampler.pair_leaf_bits
#print axioms EntropyFiber.Test.Sampler.recover_example
#print axioms EntropyFiber.Test.Sampler.recInputs_example
#print axioms EntropyFiber.Test.Sampler.nIn_example

end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.one_trial_rat
#print axioms EntropyFiber.Sampler.trial_leaf_coords
#print axioms EntropyFiber.Sampler.round_overhead_time
#print axioms EntropyFiber.Sampler.blockRun_exec
#print axioms EntropyFiber.Sampler.blockRun_steps
#print axioms EntropyFiber.Sampler.labelCode
#print axioms EntropyFiber.Sampler.sel_bits
#print axioms EntropyFiber.Sampler.preRun_exec_prefix
#print axioms EntropyFiber.Sampler.fillAxis
#print axioms EntropyFiber.Sampler.fillAxis_exec
#print axioms EntropyFiber.Sampler.fillCmd
#print axioms EntropyFiber.Sampler.extract_same
#print axioms EntropyFiber.Sampler.fillCmd_exec
#print axioms EntropyFiber.Sampler.fillCost
#print axioms EntropyFiber.Sampler.complete_exec
#print axioms EntropyFiber.Sampler.finishBudget
#print axioms EntropyFiber.Sampler.finishCost_le
#print axioms EntropyFiber.Sampler.nextAxis
#print axioms EntropyFiber.Sampler.nextAxis_exec
#print axioms EntropyFiber.Sampler.axisCmd
#print axioms EntropyFiber.Sampler.axisCmd_exec
#print axioms EntropyFiber.Sampler.readRound
#print axioms EntropyFiber.Sampler.readRound_exec
#print axioms EntropyFiber.Sampler.roundCost
#print axioms EntropyFiber.Sampler.preCore
#print axioms EntropyFiber.Sampler.stageFlag
#print axioms EntropyFiber.Sampler.stageExpr
#print axioms EntropyFiber.Sampler.stageExpr_val
#print axioms EntropyFiber.Sampler.stage_exec
#print axioms EntropyFiber.Sampler.cmpBudget
#print axioms EntropyFiber.Sampler.cmpCost
#print axioms EntropyFiber.Sampler.grid_len
#print axioms EntropyFiber.Sampler.cmp_exec
#print axioms EntropyFiber.Sampler.box_stage_exec
#print axioms EntropyFiber.Sampler.stage_cost_budget
#print axioms EntropyFiber.Sampler.PrefixState
#print axioms EntropyFiber.Sampler.PrefixState.step
#print axioms EntropyFiber.Sampler.PrefixState.finish
#print axioms EntropyFiber.Sampler.paired
#print axioms EntropyFiber.Sampler.pairCmd
#print axioms EntropyFiber.Sampler.pairCmd_exec
#print axioms EntropyFiber.Sampler.prefixCmd
#print axioms EntropyFiber.Sampler.prefixCmd_exec

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- At p=3 and multiplicity 3, the scaled endpoints for u=1 are 384 and 768. -/
theorem stage_strict_boundaries :
    stageExpr.val [1, 3, 768, 768] = 0 ∧ stageExpr.val [1, 3, 384, 384] = 0 ∧
    stageExpr.val [1, 3, 769, 769] = 1 ∧ stageExpr.val [1, 3, 383, 383] = -1 := by
  decide

/-- A depleted axis performs only the branch test and consumes no bits. -/
theorem depleted_axis (σ : Cmd.Store) (h : σ 0 = []) :
    Cmd.Exec (nextAxis 0) σ [] 1 0 σ := by
  apply Cmd.Exec.branch
  change Cmd.Exec (Cmd.select (σ 0) _ _ _) _ _ _ _ _
  rw [h]
  exact .skip

#print axioms stage_strict_boundaries
#print axioms depleted_axis
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.decisionCmd
#print axioms EntropyFiber.Sampler.ProbeRuns
#print axioms EntropyFiber.Sampler.decisionCmd_exec
#print axioms EntropyFiber.Sampler.decideFillCmd
#print axioms EntropyFiber.Sampler.decideFill_exec
#print axioms EntropyFiber.Sampler.stageOfWord_exec_rat
#print axioms EntropyFiber.Sampler.writeDigit
#print axioms EntropyFiber.Sampler.writeDigits
#print axioms EntropyFiber.Sampler.writeDigits_runs
#print axioms EntropyFiber.Sampler.readCell
#print axioms EntropyFiber.Sampler.readCell_runs
#print axioms EntropyFiber.Sampler.writeCell
#print axioms EntropyFiber.Sampler.writeCell_runs
#print axioms EntropyFiber.Sampler.writePoint
#print axioms EntropyFiber.Sampler.writePoint_runs
#print axioms EntropyFiber.Sampler.emitProgram
#print axioms EntropyFiber.Sampler.emitProgram_runs
#print axioms EntropyFiber.Sampler.emitCost
#print axioms EntropyFiber.Sampler.recoverEmit
#print axioms EntropyFiber.Sampler.outputFrame
#print axioms EntropyFiber.Sampler.recoverEmit_runs
#print axioms EntropyFiber.Sampler.retry_law
#print axioms EntropyFiber.Sampler.Restart.work
#print axioms EntropyFiber.Sampler.Restart.inj
#print axioms EntropyFiber.Sampler.Restart.saved
#print axioms EntropyFiber.Sampler.Restart.layout
#print axioms EntropyFiber.Sampler.Restart.low
#print axioms EntropyFiber.Sampler.Restart.high
#print axioms EntropyFiber.Sampler.Restart.guard
#print axioms EntropyFiber.Sampler.Restart.empty
#print axioms EntropyFiber.Sampler.Restart.restoreOne
#print axioms EntropyFiber.Sampler.Restart.restoreOne_runs
#print axioms EntropyFiber.Sampler.Restart.restore
#print axioms EntropyFiber.Sampler.Restart.restore_runs
#print axioms EntropyFiber.Sampler.Restart.body
#print axioms EntropyFiber.Sampler.Restart.limit
#print axioms EntropyFiber.Sampler.Restart.Result
#print axioms EntropyFiber.Sampler.Restart.body_exec
#print axioms EntropyFiber.Sampler.Restart.prepare_runs
#print axioms EntropyFiber.Sampler.Restart.Implements
#print axioms EntropyFiber.Sampler.Restart.Implements.leaf
#print axioms EntropyFiber.Sampler.Restart.Implements.no_extra
#print axioms EntropyFiber.Sampler.Restart.Implements.restart
#print axioms EntropyFiber.Sampler.Restart.Implements.mass
#print axioms EntropyFiber.Sampler.Restart.Implements.total
#print axioms EntropyFiber.Sampler.Restart.Implements.success
#print axioms EntropyFiber.Sampler.Restart.Implements.output
#print axioms EntropyFiber.Sampler.Restart.Implements.proposals
#print axioms EntropyFiber.Sampler.Restart.Implements.bits
#print axioms EntropyFiber.Sampler.Restart.Implements.steps
#print axioms EntropyFiber.Sampler.Restart.Implements.emits
#print axioms EntropyFiber.Sampler.Restart.Implements.contract
#print axioms EntropyFiber.Sampler.Restart.budget
#print axioms EntropyFiber.Sampler.Restart.limit_zero_le
#print axioms EntropyFiber.Sampler.Restart.Implements.time
#print axioms EntropyFiber.Sampler.restart_contract

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler.Restart

/-- Even a deterministic rejection restores all stacks, not just the output stack. -/
theorem restart_reject :
    let σ : Cmd.Store := fun _ => []
    ∃ n, Cmd.Exec (body 1 (.push 0 false)) (layout 1 σ σ) [] n 1 (layout 1 σ σ) ∧ n ≤ 20 := by
  intro σ
  obtain ⟨ρ, n, he, hn, ho⟩ := body_exec (m := 0) (K := 1) (L := 0) (σ := σ)
    (c := .push 0 false) (o := none) (by simp [Cmd.regs]) (by simp [σ])
    (by decide) Cmd.Exec.push (by rfl)
  change ρ = layout 1 σ σ at ho
  subst ρ
  exact ⟨n, he, hn⟩

/-- An empty tuple is still an accepted output, with the guard cleared. -/
theorem restart_accept :
    let σ : Cmd.Store := fun _ => []
    ∃ τ n, Cmd.Exec (body 1 (.push 0 true)) (layout 1 σ σ) [] n 1 τ ∧
      τ 1 = [] ∧ τ 0 = [true] := by
  intro σ
  obtain ⟨ρ, n, he, _, ho⟩ := body_exec (m := 0) (K := 1) (L := 0) (σ := σ)
    (c := .push 0 true) (o := some (fun _ => 0)) (by simp [Cmd.regs]) (by simp [σ])
    (by decide) Cmd.Exec.push (by rfl)
  exact ⟨ρ, n, he, ho⟩

#print axioms restart_reject
#print axioms restart_accept
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.throughFill_exec
#print axioms EntropyFiber.Sampler.trial_throughFill

#print axioms EntropyFiber.Sampler.trialTail_reject
#print axioms EntropyFiber.Sampler.trialCmd_exec

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- Rejecting drops stale digits even when the success path would consume a bit. -/
theorem reject_dirty :
    let σ : Cmd.Store := fun i => if i = 0 then [true, true] else [false]
    ∃ τ, Cmd.Runs (trialTail 1 0 (.readBit 0)) σ 7 τ ∧ τ 0 = [false] := by
  intro σ
  refine ⟨_, trialTail_reject (m := 1) (d := 0) (τ := σ) (.readBit 0) rfl, ?_⟩
  rw [Function.update_self]

#print axioms reject_dirty
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.prefixFee
#print axioms EntropyFiber.Sampler.prefixFee_eq
#print axioms EntropyFiber.Sampler.billed
#print axioms EntropyFiber.Sampler.billed_weight
#print axioms EntropyFiber.Sampler.billed_mass
#print axioms EntropyFiber.Sampler.billed_steps
#print axioms EntropyFiber.Sampler.trialCmd_implements
#print axioms EntropyFiber.Sampler.billed_contract
#print axioms EntropyFiber.Sampler.pre_moment_bound
#print axioms EntropyFiber.Sampler.billed_time
#print axioms EntropyFiber.Sampler.Restart.Implements.transcript_weight
#print axioms EntropyFiber.Sampler.beforeFill
#print axioms EntropyFiber.Sampler.beforeFill_eq
#print axioms EntropyFiber.Sampler.body_fill_bits
#print axioms EntropyFiber.Sampler.Decode.pop_word
#print axioms EntropyFiber.Sampler.Decode.inc
#print axioms EntropyFiber.Sampler.Decode.count
#print axioms EntropyFiber.Sampler.Decode.axis_runs
#print axioms EntropyFiber.Sampler.Decode.axes_runs
#print axioms EntropyFiber.Sampler.Decode.write_get
#print axioms EntropyFiber.Sampler.Decode.program_runs
#print axioms EntropyFiber.Sampler.decodeCmd_runs
#print axioms EntropyFiber.Sampler.decodeCmd_get
#print axioms EntropyFiber.Sampler.decode_cost_bound
#print axioms EntropyFiber.Sampler.loads_after_decode

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- The zero between two nonzero samples must not consume the next block. -/
theorem decode_mixed :
    ∃ τ, Cmd.Runs (Decode.program 3)
        (Choice.bank [false,true,false,false,true,true] []) 178 τ ∧
      τ 0 = [] ∧ τ 1 = [] ∧ τ 2 = [] ∧ τ 3 = intBits 2 ∧
      τ 4 = intBits 0 ∧ τ 5 = intBits 1 ∧ τ 6 = [] ∧ τ 7 = [] := by
  refine ⟨_, Decode.program_runs [2,0,1], ?_⟩
  decide

theorem decode_empty :
    Cmd.Runs (Decode.program 0) (Choice.bank [] []) 1 (Decode.result []) :=
  Decode.program_runs []

#print axioms decode_mixed
#print axioms decode_empty
end EntropyFiber.Test.Sampler

#print axioms EntropyFiber.Sampler.pre_moment_constant
#print axioms EntropyFiber.Sampler.decode_expected
#print axioms EntropyFiber.Sampler.Setup.unary_split
#print axioms EntropyFiber.Sampler.Setup.pick_runs
#print axioms EntropyFiber.Sampler.Setup.seed_runs
#print axioms EntropyFiber.Sampler.Setup.outside
#print axioms EntropyFiber.Sampler.Setup.inside
#print axioms EntropyFiber.Sampler.Setup.row_runs
#print axioms EntropyFiber.Sampler.Setup.init_runs
#print axioms EntropyFiber.Sampler.Setup.started_high
#print axioms EntropyFiber.Sampler.Setup.address_inj
#print axioms EntropyFiber.Sampler.Setup.place_low
#print axioms EntropyFiber.Sampler.Setup.place_high
#print axioms EntropyFiber.Sampler.Setup.place_width
#print axioms EntropyFiber.Sampler.Setup.width_length
#print axioms EntropyFiber.Sampler.Setup.initial
#print axioms EntropyFiber.Sampler.start_label
#print axioms EntropyFiber.Sampler.start_tuple
#print axioms EntropyFiber.Sampler.loadCmd_spec
#print axioms EntropyFiber.Sampler.setup_width
#print axioms EntropyFiber.Sampler.setup_width_family
#print axioms EntropyFiber.Sampler.initCost_family

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- Label one selects the second row. Width one needs no address bits. -/
theorem setup_second_row :
    let σ : Cmd.Store := fun r =>
      if r = 11 then Choice.unary 1 else if r = 9 then intBits 1 else
      if r = 10 then intBits 8 else []
    ∃ τ, Cmd.Runs (Setup.init 2 2) σ (Setup.initCost 2 2 5) τ ∧
      τ 0 = [] ∧ τ 1 = [] ∧ (τ 2).length = 3 ∧ τ 3 = [] ∧ τ 4 = [] ∧
      τ 5 = [true] ∧ τ 6 = [] ∧ τ 9 = intBits 1 ∧ τ 10 = intBits 8 ∧
      τ 11 = Choice.unary 1 := by
  intro σ
  refine ⟨_, Setup.init_runs σ (d := 2) (L := 5) (1 : Fin 2) ?_ rfl ?_, ?_⟩
  · intro r hr
    simp [σ, show r ≠ 11 by omega, show r ≠ 9 by omega, show r ≠ 10 by omega]
  · intro i hi
    interval_cases i <;> decide
  · decide

theorem setup_zero_dim :
    let σ : Cmd.Store := fun r => if r = 3 then Choice.unary 0 else []
    ∃ τ, Cmd.Runs (Setup.init 1 0) σ (Setup.initCost 1 0 0) τ ∧
      τ 0 = [] ∧ τ 1 = [true] ∧ τ 2 = [] ∧ τ 3 = Choice.unary 0 := by
  intro σ
  refine ⟨_, Setup.init_runs σ (d := 0) (L := 0) (0 : Fin 1) ?_ rfl ?_, ?_⟩
  · intro r hr
    simp [σ, show r ≠ 3 by omega]
  · intro i hi; omega
  · decide

#print axioms setup_second_row
#print axioms setup_zero_dim
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Setup.work_inj
#print axioms EntropyFiber.Sampler.Setup.cell_inj
#print axioms EntropyFiber.Sampler.Setup.place_below
#print axioms EntropyFiber.Sampler.Setup.place_cell
#print axioms EntropyFiber.Sampler.start_mode
#print axioms EntropyFiber.Sampler.start_width
#print axioms EntropyFiber.Sampler.AddressPack.one
#print axioms EntropyFiber.Sampler.AddressPack.loop_runs
#print axioms EntropyFiber.Sampler.AddressPack.axis_runs
#print axioms EntropyFiber.Sampler.AddressPack.outside
#print axioms EntropyFiber.Sampler.AddressPack.inside
#print axioms EntropyFiber.Sampler.AddressPack.axes_runs
#print axioms EntropyFiber.Sampler.arrange_after_pack

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- The empty address, an all-zero address, and 00110 have signed values
0, 0 and 6. Register 8 is the acceptance flag and must survive packing. -/
theorem pack_addresses :
    let σ : Cmd.Store := fun i =>
      if i = 3 then [false,false] else if i = 5 then [false,true,true,false,false]
      else if i = 8 then [true] else []
    ∃ τ, Cmd.Runs (AddressPack.axes 3) σ 78 τ ∧
      τ 0 = [] ∧ τ 1 = intBits 0 ∧ τ 2 = [] ∧ τ 3 = intBits 0 ∧
      τ 4 = [] ∧ τ 5 = intBits 6 ∧ τ 8 = [true] := by
  intro σ
  have h := AddressPack.axes_runs σ 3 (by intro i hi; interval_cases i <;> rfl)
  refine ⟨_,h.mono ?_,?_⟩
  · decide
  · decide

#print axioms pack_addresses
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Transfer.save_runs
#print axioms EntropyFiber.Sampler.Transfer.frame_high
#print axioms EntropyFiber.Sampler.Transfer.frame_low
#print axioms EntropyFiber.Sampler.Transfer.snoc
#print axioms EntropyFiber.Sampler.Transfer.base_runs
#print axioms EntropyFiber.Sampler.Transfer.gather_runs
#print axioms EntropyFiber.Sampler.Transfer.transfer_runs
#print axioms EntropyFiber.Sampler.Transfer.vector
#print axioms EntropyFiber.Sampler.Transfer.inputs_valid
#print axioms EntropyFiber.Sampler.Transfer.send_runs
#print axioms EntropyFiber.Sampler.kept_start
#print axioms EntropyFiber.Sampler.arrangeCmd_spec
#print axioms EntropyFiber.Sampler.Kept.transfer

#print axioms EntropyFiber.Sampler.initial_empty
#print axioms EntropyFiber.Sampler.arrange_family

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- Overlapping source and destination pairs are swapped before emitting a
negative constant. The stale word in register zero must disappear. -/
theorem transfer_overlap :
    let σ : Cmd.Store := fun i => if i = 3 then intBits 5 else
      if i = 4 then intBits 2 else if i = 0 then [true] else []
    Cmd.Runs (Transfer.gather 6 ([.inl 4,.inl 3,.inr (-1)] : List Transfer.Source).reverse)
      σ (Transfer.cost 6 3 4) (outputFrame [2,5,-1]) := by
  intro σ
  apply Transfer.transfer_runs (xs := [2,5,-1]) (L := 4)
  · exact .cons ⟨by decide,rfl⟩ (.cons ⟨by decide,rfl⟩ (.cons rfl .nil))
  · decide
  · intro i
    unfold σ
    split_ifs <;> decide
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl <;> decide
  · intro i hi
    simp [σ,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 0 by omega]

#print axioms transfer_overlap
end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.assemblyFee_le
#print axioms EntropyFiber.Sampler.assembled_trial
#print axioms EntropyFiber.Sampler.AddressPack.pack_runs
#print axioms EntropyFiber.Sampler.Stage.chargeFor_le
#print axioms EntropyFiber.Sampler.Stage.wipe
#print axioms EntropyFiber.Sampler.Stage.finish_runs
#print axioms EntropyFiber.Sampler.Stage.classify_runs
#print axioms EntropyFiber.Sampler.Stage.not_touched
#print axioms EntropyFiber.Sampler.Stage.compare_runs
#print axioms EntropyFiber.Sampler.Stage.report_runs
#print axioms EntropyFiber.Sampler.Stage.inj
#print axioms EntropyFiber.Sampler.Stage.high
#print axioms EntropyFiber.Sampler.Stage.args_fill
#print axioms EntropyFiber.Sampler.Stage.restore
#print axioms EntropyFiber.Sampler.Stage.evaluate_runs
#print axioms EntropyFiber.Sampler.Stage.ready_start
#print axioms EntropyFiber.Sampler.Stage.read_high
#print axioms EntropyFiber.Sampler.Stage.ready_read
#print axioms EntropyFiber.Sampler.Stage.reported_spec
#print axioms EntropyFiber.Sampler.Stage.probe_runs
#print axioms EntropyFiber.Sampler.Stage.supplies
#print axioms EntropyFiber.Sampler.box_data

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler Function

/-- A stale flag and an active loop guard are both replaced on every branch. -/
example (f : Option Bool) :
    let σ : Cmd.Store := update (update (fun _ => []) 1 [true]) 2 [false]
    Cmd.Runs (Stage.report 0 1 2) (update σ 0 f.toList) 9
      (update (update (fun _ => []) 1 (if f.isSome then [] else [true])) 2 f.toList) := by
  intro σ
  have h := Stage.report_runs σ (r := 0) (g := 1) (z := 2) rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) f
  simpa [σ,Stage.reported,Function.update_comm (show (1 : ℕ) ≠ 2 by decide)] using h

end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Stage.padGrid_runs
#print axioms EntropyFiber.Sampler.Stage.wideTail_runs
#print axioms EntropyFiber.Sampler.Stage.wide_runs
#print axioms EntropyFiber.Sampler.Stage.ifNil_runs
#print axioms EntropyFiber.Sampler.Stage.bits_nil
#print axioms EntropyFiber.Sampler.Stage.strip_runs
#print axioms EntropyFiber.Sampler.Stage.putBack_runs
#print axioms EntropyFiber.Sampler.Stage.ifZero_runs
#print axioms EntropyFiber.Sampler.Stage.ifPrefixZero_runs
#print axioms EntropyFiber.Sampler.Stage.hit_iff
#print axioms EntropyFiber.Sampler.Stage.testAxis_runs
#print axioms EntropyFiber.Sampler.Stage.scan_runs
#print axioms EntropyFiber.Sampler.Stage.scan_budget
#print axioms EntropyFiber.Sampler.Stage.prepares

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler Function

/-- A zero prefix with two leading zeros takes the first branch and survives inspection. -/
example :
    let σ : Cmd.Store := update (fun _ => []) 0 [false,false]
    Cmd.Runs (Stage.ifPrefixZero 0 1 2 (.push 3 true) .skip) σ 55
      (update σ 3 [true]) := by
  intro σ
  exact Stage.ifPrefixZero_runs (T := 1) (by decide) (by decide) (by decide)
    rfl rfl (by exact Cmd.Runs.push)

/-- One nonzero bit below a leading zero prevents a crossing. -/
example :
    let σ : Cmd.Store := update (fun _ => []) 0 [true,false]
    Cmd.Runs (Stage.ifPrefixZero 0 1 2 (.push 3 true) .skip) σ 54 σ := by
  intro σ
  exact Stage.ifPrefixZero_runs (T := 0) (by decide) (by decide) (by decide)
    rfl rfl (by exact Cmd.Runs.skip)

end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Stage.extendBits_runs
#print axioms EntropyFiber.Sampler.Stage.reverse_value
#print axioms EntropyFiber.Sampler.Stage.suffix_value
#print axioms EntropyFiber.Sampler.Stage.endpoint_runs
#print axioms EntropyFiber.Sampler.Stage.edge_value
#print axioms EntropyFiber.Sampler.Stage.edgeSlot_inj
#print axioms EntropyFiber.Sampler.Stage.placed_out
#print axioms EntropyFiber.Sampler.Stage.placed_in
#print axioms EntropyFiber.Sampler.Stage.block_ne
#print axioms EntropyFiber.Sampler.Stage.edges_runs
#print axioms EntropyFiber.Sampler.Stage.edgeList_all
#print axioms EntropyFiber.Sampler.Stage.edgeFrame_get
#print axioms EntropyFiber.Sampler.Stage.all_edges_runs
#print axioms EntropyFiber.Sampler.Stage.interior

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler Function

/-- Block 3, prefix 01 and two unread bits give the interval [52,55]. -/
example (v : Bool) :
    let σ : Cmd.Store := update (update (update (fun _ => []) 0 (intBits 3))
      1 [true,false]) 2 [true,false]
    Cmd.Runs (Stage.endpoint v 0 1 2 3 4 5) σ 168
      (update σ 3 (intBits (if v then 55 else 52))) := by
  intro σ
  have h := Stage.endpoint_runs v (σ := σ) (n := 3) (block := 0) (counter := 1)
    (pref := 2) (out := 3) (tmp := 4) (aux := 5) rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  cases v <;> exact h

end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Stage.edgeTime_le
#print axioms EntropyFiber.Sampler.Stage.pattern_runs
#print axioms EntropyFiber.Sampler.Stage.multiplicity_runs
#print axioms EntropyFiber.Sampler.Stage.cornerFrame_get
#print axioms EntropyFiber.Sampler.Stage.edge_size
#print axioms EntropyFiber.Sampler.Stage.eraseEdges_runs
#print axioms EntropyFiber.Sampler.Stage.frame_update
#print axioms EntropyFiber.Sampler.Stage.pair_output
#print axioms EntropyFiber.Sampler.Stage.eraseFrame_runs
#print axioms EntropyFiber.Sampler.Stage.onEdges
#print axioms EntropyFiber.Sampler.Stage.edgeTime_eq
#print axioms EntropyFiber.Sampler.Stage.allowance_le
#print axioms EntropyFiber.Sampler.Stage.account_spec
#print axioms EntropyFiber.Sampler.Stage.calls_pair
#print axioms EntropyFiber.Sampler.calls_trial

namespace EntropyFiber.Test.Sampler
open EntropyFiber.Sampler

/-- The threshold contents do not affect its decoded precision. -/
example (w : List Bool) (h : w.length = 3) :
    Cmd.Runs (Link.init ({0} : Finset (Fin 2))) (Link.raw 2 w)
      (Link.initCost 2 2 3) (Link.stamped ({0} : Finset (Fin 2)) 6 (Link.numbers 2 3)) := by
  simpa [h] using Link.init_runs ({0} : Finset (Fin 2)) 2 w

example : Link.route 2 4 1 true (Corner.outputBase 2) = Stage.slot 2 4 1 2 ∧
    Link.route 2 4 1 false (Corner.outputBase 2 + 1) = Stage.slot 2 4 1 3 := by decide

end EntropyFiber.Test.Sampler
#print axioms EntropyFiber.Sampler.Link.bank_inj
#print axioms EntropyFiber.Sampler.Link.index_inj
#print axioms EntropyFiber.Sampler.Link.route_inj
#print axioms EntropyFiber.Sampler.Link.flag_length
#print axioms EntropyFiber.Sampler.Link.stamps_runs
#print axioms EntropyFiber.Sampler.Link.init_runs
#print axioms EntropyFiber.Sampler.Link.blank
#print axioms EntropyFiber.Sampler.Link.off
#print axioms EntropyFiber.Sampler.Link.label_lt
#print axioms EntropyFiber.Sampler.Link.small_lt
#print axioms EntropyFiber.Sampler.Link.mode_lt
#print axioms EntropyFiber.Sampler.Link.prec_lt
#print axioms EntropyFiber.Sampler.Link.load_runs
#print axioms EntropyFiber.Sampler.Link.prepared_free
#print axioms EntropyFiber.Sampler.Link.input
#print axioms EntropyFiber.Sampler.Link.bank_gt
#print axioms EntropyFiber.Sampler.Link.graft_live
#print axioms EntropyFiber.Sampler.Link.tick_len
#print axioms EntropyFiber.Sampler.Link.prepared_len
#print axioms EntropyFiber.Sampler.Link.cleanup
#print axioms EntropyFiber.Sampler.Link.call_runs
#print axioms EntropyFiber.Sampler.Link.live_frame
#print axioms EntropyFiber.Sampler.Link.second
#print axioms EntropyFiber.Sampler.Link.calls
#print axioms EntropyFiber.Sampler.Link.extra_le
#print axioms EntropyFiber.Sampler.Link.actual_spec
#print axioms EntropyFiber.Sampler.Link.machine_trial
#print axioms EntropyFiber.Sampler.Link.same_support
#print axioms EntropyFiber.Sampler.Link.uniform_time
