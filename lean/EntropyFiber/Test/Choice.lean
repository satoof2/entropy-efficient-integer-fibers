module
public import EntropyFiber.ChoiceInit

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace EntropyFiber.Test.Choice
open EntropyFiber.Choice

/-! ## Section 14.2: the weights 1:4:1 of the 2×2 table in Chapter 1 -/

def W₁ : Fin 3 → ℕ := ![1, 4, 1]

example : total W₁ = 6 := by decide
example : cum W₁ 1 = 1 ∧ cum W₁ 2 = 5 ∧ cum W₁ 3 = 6 := by decide

/-- Depth 1 never decides: both halves contain a boundary 1/6 or 5/6. -/
example : pick W₁ 1 0 = none ∧ pick W₁ 1 1 = none := by decide

/-- Depth 2: `[1/4,1/2)` and `[1/2,3/4)` lie in `[1/6,5/6)`; `[0,1/4)` and `[3/4,1)` are open. -/
example : pick W₁ 2 0 = none ∧ pick W₁ 2 1 = some 1 ∧ pick W₁ 2 2 = some 1 ∧ pick W₁ 2 3 = none := by
  decide

/-- Deeper: `[0,1/8)` lies in `[0,1/6)`, and `[7/8,1)` in `[5/6,1)`. -/
example : pick W₁ 3 0 = some 0 ∧ pick W₁ 3 7 = some 2 ∧ pick W₁ 3 1 = none := by decide

/-- At most J values stay open at each depth; here two at depth 2. -/
example : ((Finset.range 4).filter (fun a => pick W₁ 2 a = none)).card = 2 := by decide

/-- Interval counts of `filter_pick`: label 1 has `⌊2^p·5/6⌋ − ⌈2^p/6⌉` values. -/
example : ((Finset.range 16).filter (fun a => pick W₁ 4 a = some 1)).card = 10 := by decide
example : (16 * 5 / 6) - (16 * 1 + 6 - 1) / 6 = 10 := by decide

def unit : ℕ → ℕ := fun _ => 1

/-- Leaves: `01` stops with label 1 after two rounds; `1` is not yet a leaf; `011` is not a leaf. -/
example : ((run W₁ unit).leaf [false, true]).map Trace.output = some 1 := by decide
example : ((run W₁ unit).leaf [false, true]).map Trace.steps = some 3 := by decide
example : (run W₁ unit).leaf [true] = none := by decide
example : (run W₁ unit).leaf [false, true, true] = none := by decide
example : ((run W₁ unit).leaf [false, false, false]).map Trace.output = some 0 := by decide
example : ((run W₁ unit).leaf [true, true, true]).map Trace.output = some 2 := by decide

theorem hS₁ : 0 < total W₁ := by decide

/-- Section 14.2: the label probabilities 1/6, 4/6, 1/6. -/
example : (run W₁ unit).mass (fun _ t => t.output = 1) = 4 / 6 := by
  rw [mass_label hS₁, show total W₁ = 6 by decide, show W₁ 1 = 4 from rfl]; norm_num

example : (run W₁ unit).mass (fun _ t => t.output = 0) = 1 / 6 := by
  rw [mass_label hS₁, show total W₁ = 6 by decide, show W₁ 0 = 1 from rfl]; norm_num

example (p : ℕ) : (run W₁ unit).mass (fun u _ => p < u.length) ≤ min 1 (2 * 3 * 2⁻¹ ^ p) := by
  simpa using tail_min (cost := unit) hS₁ p

example : (run W₁ unit).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * 3 := by
  simpa using expected_depth (cost := unit) hS₁

example : (run W₁ unit).mean (fun _ _ => 1) 1 := mean_one hS₁

/-! ## Interval selection with a heavy label reads one bit -/

def W₂ : Fin 2 → ℕ := ![1, 2 ^ 20 - 1]

example : pick W₂ 1 1 = some 1 := by decide
example : ((run W₂ unit).leaf [true]).map Trace.output = some 1 := by decide

/-! ## Machine charges -/

/-- The two tests of depth 2, value 1, label 1 of `W₁`: `4·1 ≤ 1·6` and `2·6 ≤ 4·5`. -/
example : fits W₁ 2 1 1 = true :=
  ((round_machine hS₁ (q := 2) (a := 1) (by decide) 1).2.2.2.2.2.2).trans (by decide)

example : Cmd.Runs Division.Subtract.ltCmd (Division.Subtract.input (1 * 6) (4 * 1))
    (ltCharge (2 * (2 + len W₁ + 1))) (fun r => if r = 2 then [false] else []) := by
  have := (round_machine hS₁ (q := 2) (a := 1) (by decide) 1).2.2.2.2.1
  simp only [show total W₁ = 6 by decide, show cum W₁ ((1 : Fin 3) : ℕ) = 1 by decide] at this
  simpa using this

example : (run W₁ (roundCost W₁)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (timeConst_ne_top _ _))
    (selection_time hS₁)

/-! ## Section 14.3: geometric indices -/

example : geoParse [true, true, false] = some 2 := rfl
example : geoParse [false] = some 0 := rfl
example : geoParse [true, false, true] = none := rfl
example : geoParse [true, true] = none := rfl
example : unary 3 = [true, true, true, false] := rfl

/-- Three axes: `E K = 3`, `E (3/2)^K = 8`, and every run is a.s. finished. -/
example : (blocks 3).weight (fun _ t => (t.output.sum : ℝ≥0∞)) = 3 := by
  simpa using blocks_mean 3
example : (blocks 3).weight (fun _ t => base ^ t.output.sum) = 8 := by
  rw [blocks_exp]; norm_num
example : (blocks 3).mean (fun _ _ => 1) 1 := blocks_mean_one 3

/-- A leaf of two axes with indices summing to k uses `k + 2` bits and has mass `2^(-k-2)`. -/
example {u : List Bool} {t : Trace (List ℕ)} (h : (blocks 2).leaf u = some t) :
    u.length = t.output.sum + 2 ∧ (blocks 2).mass (fun v _ => v = u) = 2⁻¹ ^ (t.output.sum + 2) :=
  ⟨(blocks_leaf 2 h).1, blocks_mass_leaf 2 h⟩

/-- The geometric law of one index: `Pr(t = n) = 2^(-n-1)`. -/
example (n : ℕ) : geo.mass (fun _ t => t.output = n) = 2⁻¹ ^ (n + 1) := by
  rw [mass_eq_weight, geo_weight, tsum_eq_single n]
  · simp
  · intro m hm; simp [hm]

#print axioms prefixVal_lt
#print axioms mem_cyl_enc
#print axioms bits_digits
#print axioms cum_succ
#print axioms fits_unique
#print axioms pick_along
#print axioms filter_pick
#print axioms card_pick_bounds
#print axioms card_none_le
#print axioms leaf_spec
#print axioms leaf_word
#print axioms stops_of_pick
#print axioms stops_label
#print axioms mass_label
#print axioms bits_open
#print axioms tail
#print axioms tail_min
#print axioms halts
#print axioms mean_one
#print axioms weight_nat
#print axioms expected_depth
#print axioms expected_time
#print axioms series_ne_top
#print axioms timeConst_ne_top
#print axioms expected_time_poly
#print axioms mulWithin
#print axioms ltRuns
#print axioms round_machine
#print axioms roundCost_le
#print axioms selection_time
#print axioms geoParse_unary
#print axioms eq_unary
#print axioms geo_weight
#print axioms weight_mapOut
#print axioms blocks_weight_succ
#print axioms blocks_leaf
#print axioms blocks_mass_leaf
#print axioms blocks_total
#print axioms blocks_mean_one
#print axioms geo_mean
#print axioms blocks_mean
#print axioms geo_exp
#print axioms blocks_exp
#print axioms poly_le_base
#print axioms blocks_moment
#print axioms blocks_moment_K


/-! Machine-level regression tests, including zero weights and depth zero. -/
def labels (J : ℕ) : Code (Fin J) where
  enc j := Code.nat.enc j.val
  prefix_free h := by
    obtain ⟨e, e'⟩ := Code.nat.prefix_free h
    exact ⟨Fin.ext e, e'⟩

example : (actual W₁ (labels 3)).mass (fun _ t => t.output = 1) = 4/6 := by
  rw [choose_label _ _ (by decide), show total W₁ = 6 by decide, show W₁ 1 = 4 by decide]
  norm_num

example : ∃ v, (actual W₁ (labels 3)).leaf [false,true] = some v ∧ v.output = 1 ∧
    v.proposals = 0 ∧ v.steps ≤ initCost W₁ + steps (loopCost (testCost W₁ (labels 3))) 2 := by
  apply choose_exec W₁ (labels 3) (t := ⟨1, steps (loopCost (testCost W₁ (labels 3))) 2, 0⟩)
  rfl

def sparse : Fin 3 → ℕ := ![0, 9, 0]

example : ∃ v, (actual sparse (labels 3)).leaf [] = some v ∧ v.output = 1 ∧
    v.proposals = 0 ∧ v.steps ≤ initCost sparse + steps (loopCost (testCost sparse (labels 3))) 0 := by
  apply choose_exec sparse (labels 3) (t := ⟨1, steps (loopCost (testCost sparse (labels 3))) 0, 0⟩)
  rfl

example : (actual W₁ (labels 3)).weight (fun _ t => (t.steps : ℝ≥0∞)) < ⊤ := by
  refine lt_of_le_of_lt (choose_time _ _ (by decide)) ?_
  exact lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (timeConst_ne_top _ _)⟩)

example : Cmd.Exec (blocksCmd 2) (bank [] []) [true, false, false] 15 0
    (bank [false, false, true] []) := by
  exact (block_exec 1 []).seq ((block_exec 0 [false,true]).seq .skip)

#print axioms EntropyFiber.Choice.selector_exec
#print axioms EntropyFiber.Choice.transfer_time
#print axioms EntropyFiber.Choice.selector_time
#print axioms EntropyFiber.Choice.bank_push
#print axioms EntropyFiber.Choice.block_loop
#print axioms EntropyFiber.Choice.block_exec
#print axioms EntropyFiber.Choice.blocks_exec
#print axioms EntropyFiber.Choice.blocks_cmd_mean
#print axioms EntropyFiber.Choice.gap_next
#print axioms EntropyFiber.Choice.gap_fits
#print axioms EntropyFiber.Choice.gap_bound
#print axioms EntropyFiber.Choice.within_width
#print axioms EntropyFiber.Choice.updateGap_runs
#print axioms EntropyFiber.Choice.advance_runs
#print axioms EntropyFiber.Choice.advance_all
#print axioms EntropyFiber.Choice.emit_runs
#print axioms EntropyFiber.Choice.sign_runs
#print axioms EntropyFiber.Choice.frame_gap
#print axioms EntropyFiber.Choice.scan_runs
#print axioms EntropyFiber.Choice.input_next
#print axioms EntropyFiber.Choice.prepare_runs
#print axioms EntropyFiber.Choice.labelTest_runs
#print axioms EntropyFiber.Choice.labelTest_spec
#print axioms EntropyFiber.Choice.label_time
#print axioms EntropyFiber.Choice.sum_all
#print axioms EntropyFiber.Choice.accum_full
#print axioms EntropyFiber.Choice.addSlot_runs
#print axioms EntropyFiber.Choice.small
#print axioms EntropyFiber.Choice.loadSlot_runs
#print axioms EntropyFiber.Choice.raw_weight
#print axioms EntropyFiber.Choice.raw_empty
#print axioms EntropyFiber.Choice.setup_runs
#print axioms EntropyFiber.Choice.setup_exec
#print axioms EntropyFiber.Choice.choose_exec
#print axioms EntropyFiber.Choice.choose_none
#print axioms EntropyFiber.Choice.choose_mass
#print axioms EntropyFiber.Choice.choose_label
#print axioms EntropyFiber.Choice.choose_tail
#print axioms EntropyFiber.Choice.choose_time

#print axioms EntropyFiber.Choice.prefixVal_congr
#print axioms EntropyFiber.Choice.measurableSet_prefixVal
#print axioms EntropyFiber.Choice.bits_prefixVal
#print axioms EntropyFiber.Choice.cum_zero
#print axioms EntropyFiber.Choice.cum_of_le
#print axioms EntropyFiber.Choice.cum_mono
#print axioms EntropyFiber.Choice.cum_le_total
#print axioms EntropyFiber.Choice.fits_iff
#print axioms EntropyFiber.Choice.fits_succ
#print axioms EntropyFiber.Choice.fits_of_pick
#print axioms EntropyFiber.Choice.pick_of_fits
#print axioms EntropyFiber.Choice.pick_eq_none
#print axioms EntropyFiber.Choice.pick_succ
#print axioms EntropyFiber.Choice.ico_bounds
#print axioms EntropyFiber.Choice.prefixVal_pad
#print axioms EntropyFiber.Choice.prefixVal_pad_append
#print axioms EntropyFiber.Choice.two_pow_mul_inv
#print axioms EntropyFiber.Choice.scale_le
#print axioms EntropyFiber.Choice.le_scale
#print axioms EntropyFiber.Choice.weight_tsum
#print axioms EntropyFiber.Choice.nat_tsum
#print axioms EntropyFiber.Choice.mass_eq_weight
#print axioms EntropyFiber.Choice.steps_tsum
#print axioms EntropyFiber.Choice.width_le
#print axioms EntropyFiber.Choice.size_le_of
#print axioms EntropyFiber.Choice.unary_succ
#print axioms EntropyFiber.Choice.unary_injective
#print axioms EntropyFiber.Choice.geoParse_append
#print axioms EntropyFiber.Choice.geo_leaf
#print axioms EntropyFiber.Choice.blocks_weight_zero
#print axioms EntropyFiber.Choice.geo_total

#print axioms EntropyFiber.Choice.length_enc
#print axioms EntropyFiber.Choice.length_unary
end EntropyFiber.Test.Choice
