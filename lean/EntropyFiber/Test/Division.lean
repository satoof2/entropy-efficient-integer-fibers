module
import EntropyFiber.Division
open EntropyFiber.Division
example : divRem (-7) 3 = (-3, 2) := by decide
example : floorDiv (-7) 3 = -3 := by decide
example : ceilDiv (-7) 3 = -2 := by decide
example : ceilDiv (-6) 3 = -2 := by decide
example : divRem 0 3 = (0, 0) := by decide
example : divRem 7 1 = (7, 0) := by decide
example : (Fraction.add ⟨1, 2, by decide⟩ ⟨1, 2, by decide⟩).den = 4 := rfl
#print axioms divRem_spec
#print axioms floor_bounds
#print axioms ceil_bounds
#print axioms Fraction.mul_value
#print axioms Fraction.add_value

#print axioms quotient_unique
example : signedScan (-7) 3 = (-3, 2) := by decide
example : signedScan (-6) 3 = (-2, 0) := by decide
example : signedScan 0 7 = (0, 0) := by decide
example : signedScan 31 5 = (6, 1) := by decide
example : signedScan (-1) 9 = (-1, 8) := by decide
#print axioms scan_spec
#print axioms signedScan_correct
#print axioms product_size
#print axioms Fraction.mul_width
#print axioms Fraction.add_width
#print axioms signedScan_size
#print axioms Fraction.mul_calls

example : newtonDiv 0 1 = (0,0) := by decide
example : newtonDiv 7 19 = (0,7) := by decide
example : newtonDiv 27 3 = (9,0) := by decide
example : newtonDiv 65535 256 = (255,255) := by decide
example : newtonDiv 123456 1 = (123456,0) := by decide
#print axioms refine_error
#print axioms inv_error
#print axioms finish_correct
#print axioms newtonDiv_correct
example : signedNewton (-27) 3 = (-9,0) := by decide
example : signedNewton (-28) 3 = (-10,2) := by decide
#print axioms signedNewton_correct
#print axioms signedNewton_size

example : calls 7 3 = [(3,8),(8,40),(3,11),(3,10),(10,34),(3,11),
    (3,10),(10,34),(3,11),(7,10),(3,2)] := by decide
#print axioms calls_length
#print axioms inv_range
#print axioms calls_range
#print axioms small_length
#print axioms rounds_log
#print axioms newton_mul_cost

example : lastWrite (.loop 9 (.branch 4 (.push 3 true) .skip (.pop 7))) = 7 := rfl
example : erased (fun _ => [true]) 3 0 = [true] := rfl
example : erased (fun _ => [true]) 3 3 = [] := rfl
example : erased (fun _ => [true]) 3 4 = [true] := rfl
#print axioms outside
#print axioms erase_runs
#print axioms FastMultiply.clean_runs
#print axioms FastMultiply.clean_affordable
#print axioms clean_newton_cost
#print axioms sum_calls
#print axioms graft_block
#print axioms FastMultiply.call_runs
#print axioms newton_call_cost
#print axioms Fraction.mulCmd_soft

example : (EntropyFiber.natBits 29).drop 2 = EntropyFiber.natBits 7 := by decide
example : (EntropyFiber.natBits 5).drop 10 = [] := by decide
example : (EntropyFiber.natBits 0).drop 0 = [false] := by decide
#print axioms truncate_runs
#print axioms pad_runs
#print axioms drop_bits
#print axioms padded_drop
#print axioms shift_runs
#print axioms scaled_runs
#print axioms shift_total
#print axioms newton_products_shifts
#print axioms copy_bound

#print axioms unpad_runs
#print axioms pow_word
#print axioms zero_runs
#print axioms power_runs
#print axioms start_runs
#print axioms extend_runs
#print axioms prepare_runs

private def initExample : EntropyFiber.Cmd.Store
  | 0 => EntropyFiber.intBits (-12)
  | 1 => EntropyFiber.intBits 5
  | _ => []

example : EntropyFiber.Cmd.Runs prepare initExample 278 (prepared initExample (-12) 5) :=
  prepare_runs _ (-12) 5 (by decide) rfl rfl rfl rfl rfl rfl
example : (prepared initExample (-12) 5 2).length = 7 := by decide
example : prepared initExample (-12) 5 3 = EntropyFiber.intBits 16 := by decide
example : prepared initExample (-12) 5 4 = EntropyFiber.intBits 128 := by decide
example : prepared initExample 0 1 3 = EntropyFiber.intBits 1 := by decide
#print axioms halve_runs
#print axioms rounds_runs
#print axioms initialize_runs
example : EntropyFiber.Cmd.Runs initNewton initExample 498 (initialized initExample (-12) 5) := by
  apply initialize_runs _ (-12) 5 (by decide) rfl rfl
  intro r hr _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm]
  rfl
example : (initialized initExample (-12) 5 7).length = 3 := by decide
example : (initialized initExample (-16) 5 7).length = 4 := by decide

open EntropyFiber.Division.Subtract
#print axioms bit_spec
#print axioms diff_length
#print axioms decompose
#print axioms diff_spec
#print axioms value_bound
#print axioms compare_spec
#print axioms read_runs
#print axioms body_runs
#print axioms loop_runs
#print axioms run_spec
#print axioms answer_lt
#print axioms answer_sub
#print axioms restore_step
#print axioms restore_runs
#print axioms subtract_runs
example : (answer [false,true] [true,true]).2 = true := by decide
example : (answer [] []).2 = false := by decide
example : (answer [true] [true,false,false]).2 = false := by decide
example : EntropyFiber.Cmd.Runs subtractCmd (state [false,false,false,true] [true] false [] [])
    129 (state (EntropyFiber.intBits 7) [] false [] []) :=
  subtract_runs _ _ (by decide)

#print axioms unpack_runs
#print axioms sub_runs
#print axioms lt_runs
example : EntropyFiber.Cmd.Runs Subtract.sub (Subtract.input 5 5) 157
    (fun r => if r = 0 then EntropyFiber.intBits 0 else []) :=
  sub_runs 5 5 (by decide)
example : EntropyFiber.Cmd.Runs ltCmd (Subtract.input 0 1) 51
    (fun r => if r = 2 then [true] else []) := lt_runs 0 1
#print axioms binary_runs
#print axioms diff_runs
#print axioms less_runs
#print axioms double_word
#print axioms candidate_runs
example : candidateStore (fun _ => []) 5 3 8 10 = EntropyFiber.intBits 10 := by decide
#print axioms increment_bits
#print axioms increment_natBits
#print axioms plusOne_runs
#print axioms trial_runs
example : trialStore (fun _ => []) 4 32 7 15 = [false] := by decide
example : trialStore (fun _ => []) 3 32 10 15 = [true] := by decide
#print axioms choose_runs
#print axioms update_runs
example : updateStore (fun _ => []) 5 3 8 3 = EntropyFiber.intBits 10 := by decide
example : updateStore (fun _ => []) 5 4 7 3 = EntropyFiber.intBits 8 := by decide
#print axioms reset_runs
#print axioms iteration_runs
#print axioms inverse_runs
#print axioms reciprocal_runs
example (M : FastMultiply) : ∃ T, EntropyFiber.Cmd.Runs (reciprocalCmd M) initExample T
    (iterState (prepared initExample (-12) 5) 25 0) := by
  have hz (r : ℕ) (hr : 2 ≤ r) : initExample r = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    rfl
  have h := reciprocal_runs M (-12) 5 (by decide) initExample rfl rfl hz
  exact h

#print axioms uniform_mul
#print axioms update_widths
#print axioms iteration_bound
#print axioms inverse_bound
#print axioms width_budget
#print axioms reciprocal_budget
#print axioms reciprocal_soft
example (M : FastMultiply) : ∃ B : EntropyFiber.Budget, ∀ a b : ℕ, 0 < b →
    ∃ t : ℕ, (t:ℝ) ≤ B.soft (a.size+b.size) ∧
      EntropyFiber.Cmd.Runs (reciprocalCmd M) (Subtract.input a b) t
        (iterState (prepared (Subtract.input a b) a b)
          (invIter b (2^(a.size+b.size)) (2^a.size) (a.size+b.size).size) 0) := by
  obtain ⟨B,h⟩ := reciprocal_soft M
  refine ⟨B,fun a b hb => ?_⟩
  have hz (r : ℕ) (hr : 2 ≤ r) : Subtract.input a b r = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    rfl
  simpa only [Int.natAbs_natCast] using h a b hb (Subtract.input a b) rfl rfl hz
#print axioms correct_runs
#print axioms finish_runs
#print axioms emit_runs
#print axioms negate_runs
#print axioms negative_runs
#print axioms magnitude_runs
#print axioms post_runs
#print axioms division_soft

private def divInput (a : ℤ) (b : ℕ) : EntropyFiber.Cmd.Store
  | 0 => EntropyFiber.intBits a
  | 1 => EntropyFiber.intBits b
  | _ => []

private theorem divExample (M : FastMultiply) (a : ℤ) (b : ℕ) (hb : 0 < b) :
    ∃ t τ, EntropyFiber.Cmd.Runs (divisionCmd M) (divInput a b) t τ ∧
      τ 20 = EntropyFiber.intBits (a / (b:ℤ)) ∧ τ 21 = EntropyFiber.intBits (a % (b:ℤ)) := by
  have hz (r : ℕ) (hr : 2 ≤ r) : divInput a b r = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    rfl
  obtain ⟨_,h⟩ := division_soft M
  obtain ⟨t,τ,_,hr⟩ := h a b hb (divInput a b) rfl rfl hz
  exact ⟨t,τ,hr⟩

example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (divisionCmd M) (divInput (-12) 5) t τ ∧
      τ 20 = EntropyFiber.intBits (-3) ∧ τ 21 = EntropyFiber.intBits 3 :=
  divExample M (-12) 5 (by decide)
example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (divisionCmd M) (divInput (-12) 4) t τ ∧
      τ 20 = EntropyFiber.intBits (-3) ∧ τ 21 = EntropyFiber.intBits 0 :=
  divExample M (-12) 4 (by decide)
example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (divisionCmd M) (divInput 0 1) t τ ∧
      τ 20 = EntropyFiber.intBits 0 ∧ τ 21 = EntropyFiber.intBits 0 :=
  divExample M 0 1 (by decide)
example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (divisionCmd M) (divInput 27 3) t τ ∧
      τ 20 = EntropyFiber.intBits 9 ∧ τ 21 = EntropyFiber.intBits 0 :=
  divExample M 27 3 (by decide)

#print axioms Fraction.sub_value
#print axioms Fraction.inv_value
#print axioms Fraction.divide_value
#print axioms Fraction.sub_width
#print axioms Fraction.divide_width
#print axioms Fraction.outward

private def minusThird : Fraction := ⟨-1,3,by decide⟩
example : (minusThird.lower 2).num = -2 := by decide
example : (minusThird.upper 2).num = -1 := by decide
example : (minusThird.divide minusThird (by decide)).num = 3 := by decide
example : (minusThird.divide minusThird (by decide)).den = 3 := by decide
example : (minusThird.sub minusThird).den = 9 := by decide
#print axioms Fraction.outward_width
#print axioms wordCall_runs
#print axioms arith_call
#print axioms Fraction.args_free
#print axioms Fraction.component_width
#print axioms Fraction.combine_runs
#print axioms Fraction.combine_soft
example : minusThird.combined minusThird false 7 = EntropyFiber.intBits (-6) := by decide
example : minusThird.combined minusThird true 7 = EntropyFiber.intBits 0 := by decide
example : minusThird.combined minusThird true 6 = EntropyFiber.intBits 9 := by decide
#print axioms Fraction.swap_read
#print axioms Fraction.invert_runs
#print axioms Fraction.divide_soft
example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (Fraction.divideCmd M) (minusThird.args minusThird) t τ ∧
      τ 4 = EntropyFiber.intBits 3 ∧ τ 5 = EntropyFiber.intBits 3 := by
  obtain ⟨_,h⟩ := Fraction.divide_soft M
  obtain ⟨t,τ,_,hr⟩ := h minusThird minusThird (by decide)
  exact ⟨t,τ,hr⟩
#print axioms flip_runs
#print axioms round_soft
example : EntropyFiber.Cmd.Runs (flipSign 0) (divInput 0 1) 9
    (Function.update (divInput 0 1) 0 (EntropyFiber.intBits 0)) :=
  flip_runs _ 0 0 rfl
#print axioms Fraction.grid_soft

private def gridInput : EntropyFiber.Cmd.Store
  | 0 => EntropyFiber.intBits (-1)
  | 1 => EntropyFiber.intBits 3
  | 2 => [false,false]
  | _ => []

example (M : FastMultiply) :
    ∃ t τ, EntropyFiber.Cmd.Runs (Fraction.gridCmd M true) gridInput t τ ∧
      τ 24 = EntropyFiber.intBits (-1) ∧ τ 3 = EntropyFiber.intBits 4 := by
  obtain ⟨_,h⟩ := Fraction.grid_soft M
  have hz (r : ℕ) (hr : 3 ≤ r) : gridInput r = [] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm]
    rfl
  obtain ⟨t,τ,_,hr⟩ := h true minusThird 2 gridInput rfl rfl rfl hz
  exact ⟨t,τ,hr⟩

#print axioms collect_runs
#print axioms collect_affordable
#print axioms Fraction.ordered_runs
#print axioms Fraction.pair_size
#print axioms Fraction.export_binary
#print axioms Fraction.mul_affordable
#print axioms Fraction.combine_affordable
#print axioms Fraction.round_affordable
example : Fraction.pairInput (minusThird,minusThird) 1 = EntropyFiber.intBits 3 := rfl
example : Fraction.pairInput (minusThird,minusThird) 2 = EntropyFiber.intBits (-1) := rfl
#print axioms Fraction.divide_affordable
#print axioms Fraction.bits_bounds
#print axioms Fraction.binary_bits
#print axioms Fraction.arithmetic_bits
#print axioms Fraction.round_bits
example (M : FastMultiply) :
    ∃ T, EntropyFiber.Cmd.Runs
      (collect (Fraction.ordered (Fraction.combineCmd M false)) 7 6)
      (Fraction.pairInput (minusThird,minusThird)) T
      (Fraction.store ⟨-6,9,by decide⟩) := by
  obtain ⟨_,_,h⟩ := Fraction.combine_affordable M false
  obtain ⟨T,_,hr⟩ := h (minusThird,minusThird)
  exact ⟨T,hr⟩
example (M : FastMultiply) :
    ∃ T, EntropyFiber.Cmd.Runs (Fraction.roundClean M true) minusThird.store T
      (wordResult (EntropyFiber.intBits 0)) := by
  obtain ⟨_,_,h⟩ := Fraction.round_affordable M true
  obtain ⟨T,_,hr⟩ := h minusThird
  exact ⟨T,hr⟩

-- Concrete EXT-07 integration. No multiplier argument is supplied by the caller.
#check program_spec
#check Fraction.roundProgram_affordable
#check Fraction.combineProgram_affordable
#check Fraction.mulProgram_affordable
#check Fraction.divideProgram_affordable
#check Fraction.gridProgram_soft
#print axioms fastMultiply
#print axioms program_affordable
#print axioms program_soft
#print axioms program_spec
#print axioms Fraction.roundProgram_affordable
#print axioms Fraction.combineProgram_affordable
#print axioms Fraction.mulProgram_affordable
#print axioms Fraction.divideProgram_affordable
#print axioms Fraction.gridProgram_soft

private theorem concreteDiv (x : Fraction) (q r : ℤ)
    (hq : x.num / (x.den:ℤ) = q) (hr : x.num % (x.den:ℤ) = r) :
    ∃ t, EntropyFiber.Cmd.Runs program x.store t
      (pairStore (EntropyFiber.intBits q) (EntropyFiber.intBits r)) := by
  rw [← hq,← hr]
  obtain ⟨_,h⟩ := program_soft
  obtain ⟨t,_,hr⟩ := h x
  exact ⟨t,hr⟩

example : ∃ t, EntropyFiber.Cmd.Runs program (Fraction.store ⟨-12,5,by decide⟩) t
    (pairStore (EntropyFiber.intBits (-3)) (EntropyFiber.intBits 3)) :=
  concreteDiv ⟨-12,5,by decide⟩ (-3) 3 (by decide) (by decide)
example : ∃ t, EntropyFiber.Cmd.Runs program (Fraction.store ⟨-12,4,by decide⟩) t
    (pairStore (EntropyFiber.intBits (-3)) (EntropyFiber.intBits 0)) :=
  concreteDiv ⟨-12,4,by decide⟩ (-3) 0 (by decide) (by decide)
example : ∃ t, EntropyFiber.Cmd.Runs program (Fraction.store ⟨0,1,by decide⟩) t
    (pairStore (EntropyFiber.intBits 0) (EntropyFiber.intBits 0)) :=
  concreteDiv ⟨0,1,by decide⟩ 0 0 (by decide) (by decide)
example : ∃ t, EntropyFiber.Cmd.Runs Fraction.divideProgram
    (Fraction.pairInput (minusThird,minusThird)) t (Fraction.store ⟨3,3,by decide⟩) := by
  obtain ⟨_,_,h⟩ := Fraction.divideProgram_affordable
  obtain ⟨t,_,hr⟩ := h ⟨(minusThird,minusThird),by decide⟩
  exact ⟨t,hr⟩
