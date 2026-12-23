module

import EntropyFiber.Refined

open EntropyFiber.Refined
#print axioms comparison
#print axioms precision
#print axioms accepted_sum
#print axioms proposal_acceptance

#print axioms average
#print axioms head_tail
#print axioms geometric_bound
#print axioms overlap
#print axioms corner_width
#print axioms undecided
#print axioms stage_bound
#print axioms pending_tail
#print axioms corner_contains
#print axioms compare_sound
#print axioms head_sound
#print axioms head_halts
#print axioms head_law
#print axioms accepted_sum_head

#print axioms EntropyFiber.Refined.Box.tuple_eq
#print axioms EntropyFiber.Refined.Box.address_pre
#print axioms EntropyFiber.Refined.Box.head
#print axioms EntropyFiber.Refined.Box.rect
#print axioms EntropyFiber.Refined.Box.block_sum
#print axioms EntropyFiber.Refined.Box.lower_add
#print axioms EntropyFiber.Refined.Box.edges
#print axioms EntropyFiber.Refined.Box.box_adjust
#print axioms EntropyFiber.Refined.Box.stage_eq
#print axioms EntropyFiber.Refined.Box.address_ae
#print axioms EntropyFiber.Refined.Box.decides_ae
#print axioms EntropyFiber.Refined.Box.total_of_decides
#print axioms EntropyFiber.Refined.Box.law_of_decides
#print axioms EntropyFiber.Refined.Box.law
#print axioms EntropyFiber.Refined.Box.tail

#print axioms EntropyFiber.Refined.leaf_support
#print axioms EntropyFiber.Refined.proposal_valid
#print axioms EntropyFiber.Refined.proposal_full
#print axioms EntropyFiber.Refined.Probe.injective
#print axioms EntropyFiber.Refined.probe_size
#print axioms EntropyFiber.Refined.probe_head
#print axioms EntropyFiber.Refined.probe_mem
#print axioms EntropyFiber.Refined.probe_range
#print axioms EntropyFiber.Refined.avg_eq
#print axioms EntropyFiber.Refined.proposal_avg
#print axioms EntropyFiber.Refined.probe_total
#print axioms EntropyFiber.Refined.probe_law
#print axioms EntropyFiber.Refined.before_weight
#print axioms EntropyFiber.Refined.trial_mass
#print axioms EntropyFiber.Refined.trial_total
#print axioms EntropyFiber.Refined.recover_weight
#print axioms EntropyFiber.Refined.trial_success_weight
#print axioms EntropyFiber.Refined.success_term
#print axioms EntropyFiber.Refined.trial_some
#print axioms EntropyFiber.Refined.trial_accept
#print axioms EntropyFiber.Refined.trial_acceptance

#print axioms EntropyFiber.Refined.headCost_bound
#print axioms EntropyFiber.Refined.probe_tail
#print axioms EntropyFiber.Refined.before_tail
#print axioms EntropyFiber.Refined.mean_depth
#print axioms EntropyFiber.Refined.comp_bits
#print axioms EntropyFiber.Refined.proposal_bits
#print axioms EntropyFiber.Refined.preBits_finite
#print axioms EntropyFiber.Refined.before_bits
#print axioms EntropyFiber.Refined.preBits_mono
#print axioms EntropyFiber.Refined.volume_le
#print axioms EntropyFiber.Refined.trial_leaf_bits
#print axioms EntropyFiber.Refined.trial_pre_bits
#print axioms EntropyFiber.Refined.proposals_iter
#print axioms EntropyFiber.Refined.proposal_law
#print axioms EntropyFiber.Refined.refined_retry
#print axioms EntropyFiber.Refined.refined_prefix
#print axioms EntropyFiber.Refined.refined_empty
#print axioms EntropyFiber.Refined.refined_zero
#print axioms EntropyFiber.Refined.of_rest

#print axioms EntropyFiber.Refined.trial_contract
#print axioms EntropyFiber.Refined.trial_refined
#print axioms EntropyFiber.Refined.split_costs
#print axioms EntropyFiber.Refined.tune
#print axioms EntropyFiber.Refined.overhead_nonneg
#print axioms EntropyFiber.Refined.acceptance_bounds
#print axioms EntropyFiber.Refined.upper
#print axioms EntropyFiber.Refined.certified

#print axioms EntropyFiber.Refined.Padded.card
#print axioms EntropyFiber.Refined.Padded.total
#print axioms EntropyFiber.Refined.Padded.total_pos
#print axioms EntropyFiber.Refined.Padded.select_leaf
#print axioms EntropyFiber.Refined.Padded.select_weight
#print axioms EntropyFiber.Refined.Padded.select_le
#print axioms EntropyFiber.Refined.Padded.select_law
#print axioms EntropyFiber.Refined.Padded.select_bits
#print axioms EntropyFiber.Refined.Padded.draw_weight

#print axioms EntropyFiber.Refined.size_pos
#print axioms EntropyFiber.Refined.block_exp
#print axioms EntropyFiber.Refined.add_pow_bound
#print axioms EntropyFiber.Refined.moment
#print axioms EntropyFiber.Refined.mean_poly
#print axioms EntropyFiber.Refined.span_pos
#print axioms EntropyFiber.Refined.span_blocks
#print axioms EntropyFiber.Refined.span_depth
#print axioms EntropyFiber.Refined.soft_offset
#print axioms EntropyFiber.Refined.mean_span

#print axioms EntropyFiber.Refined.head_steps
#print axioms EntropyFiber.Refined.probe_steps
#print axioms EntropyFiber.Refined.decision_mean
#print axioms EntropyFiber.Refined.columns_le
#print axioms EntropyFiber.Refined.weight_len
#print axioms EntropyFiber.Refined.selection_time
#print axioms EntropyFiber.Refined.comp_time
#print axioms EntropyFiber.Refined.proposal_time

#print axioms EntropyFiber.Refined.probe_exponent
#print axioms EntropyFiber.Refined.probe_fill
#print axioms EntropyFiber.Refined.fee_bound
#print axioms EntropyFiber.Refined.join_mean
#print axioms EntropyFiber.Refined.after_time
#print axioms EntropyFiber.Refined.trial_time

#print axioms EntropyFiber.Refined.mode_length
#print axioms EntropyFiber.Refined.implements_of_executes
#print axioms EntropyFiber.Refined.copyMode_read
#print axioms EntropyFiber.Refined.prepare_mode

#print axioms EntropyFiber.Refined.support_case
#print axioms EntropyFiber.Refined.close

#print axioms EntropyFiber.Refined.Work.arg_pos
#print axioms EntropyFiber.Refined.Piece.Runs.vacant
#print axioms EntropyFiber.Refined.Piece.Runs.seq
#print axioms EntropyFiber.Refined.Piece.Runs.pre
#print axioms EntropyFiber.Refined.Piece.Runs.post
#print axioms EntropyFiber.Refined.Piece.Runs.pair
#print axioms EntropyFiber.Refined.Piece.run_fixed
#print axioms EntropyFiber.Refined.Piece.measured
#print axioms EntropyFiber.Refined.Piece.Runs.start

#print axioms EntropyFiber.Refined.Vacant.bound
#print axioms EntropyFiber.Refined.Piece.time_mono
#print axioms EntropyFiber.Refined.Piece.from_bound
#print axioms EntropyFiber.Refined.Piece.linear_le
#print axioms EntropyFiber.Refined.Piece.run_linear
#print axioms EntropyFiber.Refined.Piece.move_runs
#print axioms EntropyFiber.Refined.Piece.Runs.pairRight
#print axioms EntropyFiber.Refined.Piece.time_nonneg
#print axioms EntropyFiber.Refined.Piece.branch_le
#print axioms EntropyFiber.Refined.Piece.branch_runs
#print axioms EntropyFiber.Refined.Piece.pop_runs
#print axioms EntropyFiber.Refined.Piece.unary_runs
#print axioms EntropyFiber.Refined.Piece.height_runs

#print axioms EntropyFiber.Refined.both_read
#print axioms EntropyFiber.Refined.pair_even
#print axioms EntropyFiber.Refined.pair_odd
#print axioms EntropyFiber.Refined.Vacant.both
#print axioms EntropyFiber.Refined.Vacant.update_zero
#print axioms EntropyFiber.Refined.mode_vacant
#print axioms EntropyFiber.Refined.double_runs
#print axioms EntropyFiber.Refined.rawSource_read
#print axioms EntropyFiber.Refined.loadTable_runs
#print axioms EntropyFiber.Refined.selectTable_runs

#print axioms EntropyFiber.Refined.stretch_le
#print axioms EntropyFiber.Refined.supply
#print axioms EntropyFiber.Refined.first_runs

#print axioms EntropyFiber.Refined.fixedBlocks_runs
#print axioms EntropyFiber.Refined.tailBlocks_runs
#print axioms EntropyFiber.Refined.makeBlocks_runs
#print axioms EntropyFiber.Refined.decode_runs
#print axioms EntropyFiber.Refined.base_length
#print axioms EntropyFiber.Refined.vals_length
#print axioms EntropyFiber.Refined.weight_at
#print axioms EntropyFiber.Refined.block_at
#print axioms EntropyFiber.Refined.keepColumn_runs
#print axioms EntropyFiber.Refined.collect_runs
#print axioms EntropyFiber.Refined.readBlocks_runs

#print axioms EntropyFiber.Refined.Load.back_unique
#print axioms EntropyFiber.Refined.Load.width_vars
#print axioms EntropyFiber.Refined.Load.block_vars
#print axioms EntropyFiber.Refined.Load.flag_vars
#print axioms EntropyFiber.Refined.Load.es_vars
#print axioms EntropyFiber.Refined.Load.min_val
#print axioms EntropyFiber.Refined.Load.orig
#print axioms EntropyFiber.Refined.Load.width_val
#print axioms EntropyFiber.Refined.Load.index_le
#print axioms EntropyFiber.Refined.Load.column_weight
#print axioms EntropyFiber.Refined.Load.label_eq
#print axioms EntropyFiber.Refined.Load.short_val
#print axioms EntropyFiber.Refined.Load.block_val
#print axioms EntropyFiber.Refined.Load.flag_form
#print axioms EntropyFiber.Refined.Load.flag_val

#print axioms EntropyFiber.Refined.Load.weight_size
#print axioms EntropyFiber.Refined.Load.mode_at
#print axioms EntropyFiber.Refined.Load.vals_sizes
#print axioms EntropyFiber.Refined.Load.compute
#print axioms EntropyFiber.Refined.Load.calc_runs

#print axioms EntropyFiber.Refined.Load.low
#print axioms EntropyFiber.Refined.Load.clear
#print axioms EntropyFiber.Refined.Load.kept
#print axioms EntropyFiber.Refined.Load.put_runs
#print axioms EntropyFiber.Refined.Load.initial_prefix
#print axioms EntropyFiber.Refined.Load.ready
#print axioms EntropyFiber.Refined.Load.initPiece_runs

#print axioms EntropyFiber.Refined.Load.accepted_pos
#print axioms EntropyFiber.Refined.Load.scaled_eq
#print axioms EntropyFiber.Refined.Load.stage_runs
#print axioms EntropyFiber.Refined.Load.finish_runs

#print axioms EntropyFiber.Refined.Load.resume_runs
#print axioms EntropyFiber.Refined.Load.dispatch_runs
#print axioms EntropyFiber.Refined.Load.machine_transport
#print axioms EntropyFiber.Refined.Load.machine_runs
#print axioms EntropyFiber.Refined.executes
#print axioms EntropyFiber.Refined.onSupport
#print axioms EntropyFiber.Refined.theoremD

namespace EntropyFiber.Test.Refined

#check @EntropyFiber.Refined.theoremD

variable {s m : ℕ} (A : Model s m) (w : RatWeights m)

example : TheoremD (bitMachine s m) A w := EntropyFiber.Refined.theoremD A w

-- Expand the machine to a single concrete command, chosen before the input.
-- Check that both bounds and the actual proposal counter refer to this run.
example (ε : ℝ) (hε : 0 < ε) (h₁ : ε < 1) :
    ∃ (c : Cmd) (B : Limits), ∀ b : RHS s,
      let r := c.toRun (load b) (Code.point m).option
      (TheoremA A w B b r ∧ TheoremB A w B b r) ∧
      (A.fiber b = ∅ → ∃ t, r.leaf [] = some t ∧ t.proposals = 0 ∧ t.output = none) ∧
      (∀ F : Face A b, F.dim = 0 → ∃ t, r.leaf [] = some t ∧ t.proposals = 0) ∧
      ((A.fiber b).Nonempty → ∀ F : Face A b, 0 < F.dim →
        (∀ u t, r.leaf u = some t → 0 < t.proposals) ∧
        ∃ a, r.event (fun t => t.proposals = 1) a ∧ 1 - ε ≤ a) := by
  obtain ⟨c,B,h⟩ := EntropyFiber.Refined.theoremD A w ε hε h₁
  refine ⟨c,B,fun b => ?_⟩
  obtain ⟨hj,hd,hp⟩ := h b
  refine ⟨hj,?_,fun F hF => hd (.inr ⟨F,hF⟩),hp⟩
  intro he
  obtain ⟨t,ht,hn⟩ := hd (.inl he)
  exact ⟨t,ht,hn,(hj.1.2.1 [] t ht).mpr he⟩

section Heights
open EntropyFiber.Refined Head Mixture.Link

variable {b : RHS s} {F : Face A b} {G : Fan F} {W : Widths G} {π : Params}
    {O : Corner W → IntervalResult} {y : Point m} {B : Budget} {deg : ℕ}

-- A zero-height rectangle cannot occur at any leaf of the direct draw.
example (hy : IsMode A w.toReal b y) (hw : W.Dominates w.toReal y) (hg : G.PatternRule)
    (hs : ∀ c, CornerSpec w.toReal y B deg c (O c)) (hb : 0 < π.b₀)
    (x : (setup W π).HIdx) (h : height W O π x.1 (rep W π x) = 0)
    (u : List Bool) (t : Trace (Draw W π)) (ht : (proposal W π O).leaf u = some t) :
    t.output.1 ≠ .inl x := by
  have hv := proposal_valid hy hw hg hs hb ht
  rcases t with ⟨⟨c,a⟩,n,k⟩
  change c ≠ .inl x
  rintro rfl
  exact hv.2 h

-- The smallest positive grid height still selects a head branch. The query
-- has P+1 extra precision bits and uses the original oracle's step count.
example (hs : ∀ c, CornerSpec w.toReal y B deg c (O c)) (x : (setup W π).HIdx)
    (h : height W O π x.1 (rep W π x) = (1 : ℚ) / 2^(π.P+1)) :
    Valid W π O (.inl x,fun i => (x.2.1 i : ℕ)) ∧
      Load.index W π O (.inl x) = 1 ∧
      ∀ c, (Box.scaled W π O x c).steps =
        (O ⟨c.j,c.k,c.p+π.P+1,Nat.succ_pos _⟩).steps := by
  have hn := (height_eq hs x).symm.trans h
  have he := (div_left_inj₀ (by positivity : (2 : ℚ)^(π.P+1) ≠ 0)).mp hn
  refine ⟨⟨rfl,?_⟩,?_,fun _ => rfl⟩
  · unfold Params.Retained
    rw [h]
    positivity
  · change headNum W π O x = 1
    exact_mod_cast he

-- A prefix exhausting an axis leaves exactly one address on that axis.
example (j : Fin G.count) (i : Fin F.dim) (h : W.exponent j i ≤ π.r₀) :
    (Box.short W π).n j i = 1 := by
  simp [Box.short,Widths.n,Nat.sub_eq_zero_of_le h]

end Heights

end EntropyFiber.Test.Refined
