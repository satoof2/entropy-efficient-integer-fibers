module
import EntropyFiber.Multiply
meta import EntropyFiber.Multiply
open EntropyFiber.Multiply
example : product [true, false, true] [true, true] = 15 := by decide
example : product [] [true] = 0 := by decide
example : product [false, false] [true, true] = 0 := by decide
example : signedProduct true false [true, false, true] [true, true] = -15 := by decide
example : signedProduct true true [true, true] [true, true] = 9 := by decide
example : signedProduct true false [false] [true] = 0 := by decide
#print axioms product_correct
#print axioms signedProduct_correct
example : increment [true, true, true] = [false, false, false, true] := by decide
example : add [true, true] [true] = [false, false, true] := by decide
example : add [] [] true = [true] := by decide
example : value (multiply [true, false, true] [true, true]) = 15 := by decide
example : multiply [] [true] = [] := by decide
example : value (multiply [true, true, true] [true, true, true]) = 49 := by decide
#print axioms increment_correct
#print axioms add_correct
#print axioms multiply_correct
#print axioms increment_length
#print axioms add_length
#print axioms shift_runs
#print axioms shift_correct
#print axioms shift_preserves
#print axioms value_eq_machine
#print axioms multiply_length
#print axioms signedMultiply_correct
example : signedMultiply true false [true, true] [true, true] =
    (true, [true, false, false, true]) := by decide
#print axioms bitBranch_runs
#print axioms fullAdder_runs
#print axioms fullAdder_value
#print axioms fullAdder_preserves
example : EntropyFiber.Cmd.Runs (fullAdder 0 1 2 3 4) (fun _ => [true]) 5
    (Function.update (Function.update (fun _ => [true]) 3 [true, true]) 4 [true, true]) := by
  simpa using fullAdder_runs 0 1 2 3 4 (fun _ => [true]) true true true [] [] [] rfl rfl rfl
#print axioms incStore_zero
#print axioms incStore_one
#print axioms incStore_two
#print axioms incStore_update_zero
#print axioms incStore_update_one
#print axioms incStore_update_two
#print axioms carryLoop_runs
#print axioms carryResult_correct
#print axioms carryResult_length
#print axioms incrementMachine_runs
#print axioms incrementMachine_preserves
#print axioms incrementMachine_affordable
example (σ : EntropyFiber.Cmd.Store) :
    EntropyFiber.Cmd.Runs incrementMachine (incStore σ [true, true, true] [] []) 32
      (incStore σ [false, false, false, true] [] []) := by
  exact incrementMachine_runs σ [true, true, true]
example (σ : EntropyFiber.Cmd.Store) :
    EntropyFiber.Cmd.Runs incrementMachine (incStore σ [] [] []) 8
      (incStore σ [true] [] []) := by
  exact incrementMachine_runs σ []
example (σ : EntropyFiber.Cmd.Store) :
    EntropyFiber.Cmd.Runs incrementMachine (incStore σ [false, true] [] []) 24
      (incStore σ [true, true] [] []) := by
  exact incrementMachine_runs σ [false, true]
example : convolution [1, 1, 1] [1, 1, 1] = [1, 2, 3, 2, 1] := by decide
example : carryDigits [1, 2, 3, 2, 1] 0 = [true, false, false, false, true, true] := by decide
example : value (convolutionMultiply [true, true, true] [true, true, true]) = 49 := by decide
example : value (convolutionMultiply [] [true, true]) = 0 := by decide
example : carryDigits [] 8 = [false, false, false, true] := by decide
example : value (carryDigits [7, 6, 5] 3) = 42 := by decide
#print axioms coefficientAdd_value
#print axioms coefficientValue_scale
#print axioms convolution_value
#print axioms digits_value
#print axioms carryDigits_value
#print axioms convolutionMultiply_correct
#print axioms coefficientAdd_length
#print axioms convolution_length
#print axioms coefficientAdd_bound
#print axioms convolution_bound
#print axioms digits_sum_le
#print axioms binary_convolution_bound
#print axioms carry_step_bound
#print axioms carryDigits_length
#print axioms convolutionMultiply_length
#print axioms radix_eq
#print axioms spectralProduct_coeff
#print axioms turns_of_half
#print axioms fermat_half
#print axioms fermatInv_spec
#print axioms fermat_coeff

-- (1 + X + X²)², padded to eight slots over Z/17.
example : (List.ofFn (spectralProduct 3 2 (fermatInv 2)
    (fun i => if i.val < 3 then 1 else 0)
    (fun i => if i.val < 3 then 1 else 0))).map ZMod.val =
    [1,2,3,2,1,0,0,0] := by decide +kernel
#print axioms fermat_recover
example : value (carryDigits ((List.ofFn (spectralProduct 3 2 (fermatInv 2)
    (fun i => if i.val < 3 then 1 else 0)
    (fun i => if i.val < 3 then 1 else 0))).map ZMod.val) 0) = 49 := by decide +kernel
#print axioms blocks_degree
#print axioms blocks_eval
#print axioms blocks_mass
#print axioms blockDigit_eq
#print axioms blockProduct_correct
#print axioms blockLevel_fits
#print axioms blockLevel_capacity
#print axioms transformMul_correct
#print axioms transformSigned_correct
example : blockProduct 0 1 1 = 1 := by decide +kernel
example : transformSigned (-15) 15 = EntropyFiber.intBits (-225) := by
  rw [transformSigned_correct]
  rfl
example : transformSigned (-9) 0 = [false,false] := by
  rw [transformSigned_correct, mul_zero]
  rfl
#print axioms transformWords_correct
#print axioms transformWords_length
example : transformWords [true,true] [false,true] = [true,true] := by decide +kernel
#print axioms slots_eq
#print axioms residue_fits
#print axioms child_shrink
#print axioms child_lt
#print axioms batch_bits
#print axioms child_weight
#print axioms treeCost_bound
#print axioms size_log_bound
#print axioms treeCost_soft
#print axioms recurrence_bound
example : childBits 32768 = 1025 ∧ slots 32768 = 2048 := by decide
example : treeCost 32767 = 32767 * 32767 := by rw [treeCost]; decide
example : treeCost 32768 = 2048 * (1025 * 1025) + 32768 * 16^2 := by
  rw [treeCost.eq_def, dite_eq_left (by decide), treeCost.eq_def, dite_eq_right (by decide)]
  decide
#print axioms cacheRows_eq
#print axioms cachedRadix_eq
#print axioms productLayer_spec
#print axioms recursiveProduct_spec
#print axioms recursiveProduct_leaf_soft
#print axioms word_size
#print axioms recursiveWords_eq
#print axioms recursiveWords_correct
example : recursiveProduct 32768 7 9 = (63, 2048 * (1025*1025)) := by
  rw [recursiveProduct_spec _ _ _ (by decide) (by decide), leafPairs.eq_def,
    dite_eq_left (by decide), leafPairs.eq_def, dite_eq_right (by decide)]
  decide
example : recursiveWords [true,true,true] [false,true,true] = [true,true,false,false,true] := by
  rw [recursiveWords_eq, transformWords, transformMul_correct]
  decide
example : productLayer 0 1 1 (fun u v => (u*v,1)) = (1,8) := by decide +kernel
#print axioms value_split
#print axioms split_digit
#print axioms scanDigits_get
#print axioms forward_eq
#print axioms padded_value
#print axioms padded_length
#print axioms scanStep_runs
#print axioms scanMachine_runs
#print axioms padded_add
#print axioms packed_eq
#print axioms scanDigits_packed
#print axioms packMachine_runs
#print axioms packMachine_level
example : scanDigits 3 3 [true,false,true,false,true] = [5,2,0] := by decide
example (σ : EntropyFiber.Cmd.Store) :
    EntropyFiber.Cmd.Runs packMachine
      (incStore σ [true,false,true] [] [false,false,false,false]) 38
      (incStore σ [true,false,true,false] [] []) := by
  exact packMachine_runs σ 2 2 [true,false,true] [false,false,false,false] rfl (by decide)
#print axioms clockLoop_runs
#print axioms prepareBlocks_runs
#print axioms prepareBlocks_level
example (σ : EntropyFiber.Cmd.Store) (h3 : σ 3 = [true,false]) (h4 : σ 4 = [])
    (h5 : σ 5 = [false,true]) :
    EntropyFiber.Cmd.Runs prepareBlocks (incStore σ [true,false,true] [] []) 83
      (incStore (Function.update σ 5 []) [true,false,true,false] [] []) := by
  exact prepareBlocks_runs σ [true,false,true] 2 (by simp [h3]) h4 (by simp [h5]) (by decide)
#print axioms width_get6
#print axioms width_put6
#print axioms width_get7
#print axioms width_put7
#print axioms width_get3
#print axioms width_put3
#print axioms width_get5
#print axioms width_put5
#print axioms width_get4
#print axioms quarter_runs
#print axioms level_quarter
#print axioms widthBody_runs
#print axioms widthLoop_runs
#print axioms width_inc
#print axioms sizeAndPack_runs
#print axioms sizeAndPack_affordable
example : (2^blockLevel 0, 2^blockLevel 3, 2^blockLevel 4, 2^blockLevel 16) =
    (1,2,4,8) := by decide
example (σ : EntropyFiber.Cmd.Store) (ht : σ 4 = []) :
    ∃ w : List Bool, w.length = 4 ∧
      EntropyFiber.Cmd.Runs sizeAndPack
        (incStore (widthStore σ [] [] [] []) [true,false,true,true] [] []) 1032
        (incStore (widthStore σ [] [] w [])
          ([true,false,true,true] ++ List.replicate 12 false) [] []) := by
  obtain ⟨w, hw, hr⟩ := sizeAndPack_runs σ ht [true,false,true,true]
  have e : w.length = 4 := hw
  rw [e] at hr
  exact ⟨w,e,hr⟩
#print axioms EntropyFiber.Multiply.relabel
#print axioms EntropyFiber.Multiply.PairPrep.get0
#print axioms EntropyFiber.Multiply.PairPrep.put0
#print axioms EntropyFiber.Multiply.PairPrep.get8
#print axioms EntropyFiber.Multiply.PairPrep.put8
#print axioms EntropyFiber.Multiply.PairPrep.get6
#print axioms EntropyFiber.Multiply.PairPrep.put6
#print axioms EntropyFiber.Multiply.PairPrep.get7
#print axioms EntropyFiber.Multiply.PairPrep.put7
#print axioms EntropyFiber.Multiply.PairPrep.get9
#print axioms EntropyFiber.Multiply.PairPrep.put9
#print axioms EntropyFiber.Multiply.PairPrep.get3
#print axioms EntropyFiber.Multiply.PairPrep.put3
#print axioms EntropyFiber.Multiply.PairPrep.get5
#print axioms EntropyFiber.Multiply.PairPrep.put5
#print axioms EntropyFiber.Multiply.PairPrep.get4
#print axioms EntropyFiber.Multiply.PairPrep.countMax_runs
#print axioms EntropyFiber.Multiply.PairPrep.measurePair_runs
#print axioms EntropyFiber.Multiply.PairPrep.swap_duo
#print axioms EntropyFiber.Multiply.PairPrep.padLeft_runs
#print axioms EntropyFiber.Multiply.PairPrep.padRight_runs
#print axioms EntropyFiber.Multiply.PairPrep.prep_runs
#print axioms EntropyFiber.Multiply.PairPrep.prep_affordable

-- The second word determines a four-bit width and both outputs occupy 16 bits.
example (σ : EntropyFiber.Cmd.Store) (h : σ 4 = []) :
    ∃ v : List Bool, v.length = 4 ∧
      EntropyFiber.Cmd.Runs PairPrep.prep (duo σ [true] [true,false,true,true] [] [] [] [] [])
        1750 (duo σ (true :: List.replicate 15 false)
          ([true,false,true,true] ++ List.replicate 12 false) [] [] [] v []) := by
  obtain ⟨v,hv,hr⟩ := PairPrep.prep_runs σ h [true] [true,false,true,true]
  have e : v.length = 4 := hv
  rw [e] at hr
  exact ⟨v,e,hr⟩

example (σ : EntropyFiber.Cmd.Store) (h : σ 4 = []) :
    ∃ v : List Bool, v.length = 1 ∧ EntropyFiber.Cmd.Runs PairPrep.prep
      (duo σ [] [] [] [] [] [] []) 350 (duo σ [false] [false] [] [] [] v []) := by
  obtain ⟨v,hv,hr⟩ := PairPrep.prep_runs σ h [] []
  have e : v.length = 1 := hv
  rw [e] at hr
  exact ⟨v,e,hr⟩
#print axioms EntropyFiber.Multiply.Stack.bank_zero
#print axioms EntropyFiber.Multiply.Stack.bank_one
#print axioms EntropyFiber.Multiply.Stack.bank_two
#print axioms EntropyFiber.Multiply.Stack.put_zero
#print axioms EntropyFiber.Multiply.Stack.put_one
#print axioms EntropyFiber.Multiply.Stack.put_two
#print axioms EntropyFiber.Multiply.Stack.join_assoc
#print axioms EntropyFiber.Multiply.Stack.Step.mono
#print axioms EntropyFiber.Multiply.Stack.Step.seq
#print axioms EntropyFiber.Multiply.Stack.Step.frame
#print axioms EntropyFiber.Multiply.Stack.Step.closed
#print axioms EntropyFiber.Multiply.Stack.Step.skip
#print axioms EntropyFiber.Multiply.Stack.Step.push
#print axioms EntropyFiber.Multiply.Stack.Step.pop
#print axioms EntropyFiber.Multiply.Stack.lift_inj
#print axioms EntropyFiber.Multiply.Stack.bank_graft
#print axioms EntropyFiber.Multiply.Stack.Step.lift
#print axioms EntropyFiber.Multiply.Stack.schedule_runs
#print axioms EntropyFiber.Multiply.Stack.tick_runs
#print axioms EntropyFiber.Multiply.Stack.Task.mono
#print axioms EntropyFiber.Multiply.Stack.Task.frame
#print axioms EntropyFiber.Multiply.Stack.Task.done
#print axioms EntropyFiber.Multiply.Stack.Task.spawn
#print axioms EntropyFiber.Multiply.Stack.Task.run
#print axioms EntropyFiber.Multiply.Stack.choose_step
#print axioms EntropyFiber.Multiply.Stack.bank_swap
#print axioms EntropyFiber.Multiply.Stack.Step.flip
#print axioms EntropyFiber.Multiply.Stack.tail_done
#print axioms EntropyFiber.Multiply.Stack.tail_next
#print axioms EntropyFiber.Multiply.Stack.Step.extend
#print axioms EntropyFiber.Multiply.Stack.Step.rightPush
#print axioms EntropyFiber.Multiply.Stack.Step.rightPop
#print axioms EntropyFiber.Multiply.Stack.read_bit
#print axioms EntropyFiber.Multiply.Stack.Read.mono
#print axioms EntropyFiber.Multiply.Stack.Read.prefixRun
#print axioms EntropyFiber.Multiply.Stack.Read.seq
#print axioms EntropyFiber.Multiply.Stack.series_wrap
#print axioms EntropyFiber.Multiply.Stack.scan_task
#print axioms EntropyFiber.Multiply.Stack.scan_read
#print axioms EntropyFiber.Multiply.Stack.read_word
#print axioms EntropyFiber.Multiply.Stack.bank_rotate
#print axioms EntropyFiber.Multiply.Stack.Read.stash_runs
#print axioms EntropyFiber.Multiply.Stack.Read.under_step
#print axioms EntropyFiber.Multiply.Stack.Read.send_step
#print axioms EntropyFiber.Multiply.Stack.Read.discard_step
#print axioms EntropyFiber.Multiply.Stack.fan_runs
#print axioms EntropyFiber.Multiply.Stack.Read.fork_step
#print axioms EntropyFiber.Multiply.Stack.swap_step
#print axioms EntropyFiber.Multiply.Stack.keep3_inj
#print axioms EntropyFiber.Multiply.Stack.live_graft
#print axioms EntropyFiber.Multiply.Stack.keep_live
#print axioms EntropyFiber.Multiply.Stack.Read.stash_more
#print axioms EntropyFiber.Multiply.Stack.stop_live
#print axioms EntropyFiber.Multiply.Stack.live_pop
#print axioms EntropyFiber.Multiply.Stack.Stream.loop_runs
#print axioms EntropyFiber.Multiply.Stack.Stream.run
#print axioms EntropyFiber.Multiply.Stack.chooseR_step
#print axioms EntropyFiber.Multiply.Stack.peek_step
#print axioms EntropyFiber.Multiply.Stack.peekR_step
#print axioms EntropyFiber.Multiply.Stack.read_pair
#print axioms EntropyFiber.Multiply.Stack.Ripple.add_cell
#print axioms EntropyFiber.Multiply.Stack.Ripple.sub_cell
#print axioms EntropyFiber.Multiply.Stack.Ripple.calc_length
#print axioms EntropyFiber.Multiply.Stack.Ripple.value_head
#print axioms EntropyFiber.Multiply.Stack.Ripple.calc_add
#print axioms EntropyFiber.Multiply.Stack.Ripple.calc_sub
#print axioms EntropyFiber.Multiply.Stack.Ripple.readCell_step
#print axioms EntropyFiber.Multiply.Stack.Ripple.done_step
#print axioms EntropyFiber.Multiply.Stack.Ripple.more_step
#print axioms EntropyFiber.Multiply.Stack.Ripple.pairs_wrap
#print axioms EntropyFiber.Multiply.Stack.Ripple.pairs_length
#print axioms EntropyFiber.Multiply.Stack.Ripple.trace
#print axioms EntropyFiber.Multiply.Stack.Ripple.program_step
#print axioms EntropyFiber.Multiply.Stack.Ripple.borrow_iff

section
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)

-- 7 + 1 overflows a three-bit word. The data following both inputs survives.
example (a b : Word) :
    EntropyFiber.Cmd.Runs (Ripple.program false)
      (bank ((false :: wrap [true,true,true]) ++ a, wrap [true] ++ b)) 114
      (bank (wrap [false,false,false] ++ a, true :: b)) := by
  exact Ripple.program_step false [true,true,true] [true] false (a,b)

-- Unsigned 1 - 4 mod 8, with a borrow.
example : Step (Ripple.program true) (Ripple.inputs [true] [false,false,true] false)
    (wrap [true,false,true],[true]) 114 := by
  exact Ripple.program_step true [true] [false,false,true] false

example : Step (Ripple.program true) (Ripple.inputs [] [] true)
    (wrap [],[true]) 21 := Ripple.program_step true [] [] true

example : (Ripple.ripple true 4 [true] [true,false,false,false] false).2 = false := by decide

end
#print axioms EntropyFiber.Multiply.Stack.reverse_task
#print axioms EntropyFiber.Multiply.Stack.reverse_step
#print axioms EntropyFiber.Multiply.Stack.reverseWord_step
#print axioms EntropyFiber.Multiply.Stack.strip_task
#print axioms EntropyFiber.Multiply.Stack.strip_length
#print axioms EntropyFiber.Multiply.Stack.trim_cons
#print axioms EntropyFiber.Multiply.Stack.trim_bits
#print axioms EntropyFiber.Multiply.Stack.trim_step
#print axioms EntropyFiber.Multiply.Stack.appendBit_step
#print axioms EntropyFiber.Multiply.Stack.finishCarry_step
#print axioms EntropyFiber.Multiply.Stack.value_append
#print axioms EntropyFiber.Multiply.Stack.value_single
#print axioms EntropyFiber.Multiply.Stack.plus_raw
#print axioms EntropyFiber.Multiply.Stack.natPlus_step
#print axioms EntropyFiber.Multiply.Stack.minus_raw
#print axioms EntropyFiber.Multiply.Stack.borrow_step
#print axioms EntropyFiber.Multiply.Stack.complementWord_step
#print axioms EntropyFiber.Multiply.Stack.asInt_correct
#print axioms EntropyFiber.Multiply.Stack.signOutput_step
#print axioms EntropyFiber.Multiply.Stack.absOut_step
#print axioms EntropyFiber.Multiply.Stack.diffOut_step
#print axioms EntropyFiber.Multiply.Stack.sameOut_step
#print axioms EntropyFiber.Multiply.Stack.signedBranch_step
#print axioms EntropyFiber.Multiply.Stack.signedArith_step
#print axioms EntropyFiber.Multiply.Stack.signOnly_step
#print axioms EntropyFiber.Multiply.Stack.signedLess_step
#print axioms EntropyFiber.Multiply.Stack.move_runs
#print axioms EntropyFiber.Multiply.Stack.wrapLoop_runs
#print axioms EntropyFiber.Multiply.Stack.wrapInput_runs
#print axioms EntropyFiber.Multiply.Stack.wrapSigned_runs
#print axioms EntropyFiber.Multiply.Stack.unwrap_task
#print axioms EntropyFiber.Multiply.Stack.unwrapOutput_runs
#print axioms EntropyFiber.Multiply.Stack.unwrapSigned_runs
#print axioms EntropyFiber.Multiply.Stack.input_eq
#print axioms EntropyFiber.Multiply.Stack.loadPair_runs
#print axioms EntropyFiber.Multiply.Stack.result_width
#print axioms EntropyFiber.Multiply.Stack.arithCmd_runs
#print axioms EntropyFiber.Multiply.Stack.lessCmd_runs
#print axioms EntropyFiber.Multiply.Stack.linear_affordable
#print axioms EntropyFiber.Multiply.Stack.arithCmd_affordable
#print axioms EntropyFiber.Multiply.Stack.lessCmd_affordable

section
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)

example : Step trimMachine (wrap [true,false,true,false,false],[])
    (wrap [true,false,true],[]) 362 := by
  exact trim_step [true,false,true,false,false]

example : Step natPlus (wrap [true,true],wrap [true]) (wrap [false,false,true],[]) 436 := by
  exact natPlus_step [true,true] [true]

example : EntropyFiber.Cmd.Runs (arithCmd false) (input (-42,42))
    (226*(width (-42,42)+1)) (bank ([false,false],[])) := by
  have h := arithCmd_runs false (-42) 42
  norm_num at h
  exact h

example : EntropyFiber.Cmd.Runs (arithCmd true) (input (-3,8))
    (226*(width (-3,8)+1)) (bank (EntropyFiber.intBits (-11),[])) := by
  have h := arithCmd_runs true (-3) 8
  norm_num at h
  exact h

example : EntropyFiber.Cmd.Runs lessCmd (input (-19,-6))
    (267*(width (-19,-6)+1)) (bank ([true],[])) := lessCmd_runs (-19) (-6)

end
#print axioms EntropyFiber.Multiply.Stack.value_bits
#print axioms EntropyFiber.Multiply.Stack.ticks_length
#print axioms EntropyFiber.Multiply.Stack.unary_zero
#print axioms EntropyFiber.Multiply.Stack.unary_succ
#print axioms EntropyFiber.Multiply.Stack.ticks_add
#print axioms EntropyFiber.Multiply.Stack.ticks_value
#print axioms EntropyFiber.Multiply.Stack.number_len
#print axioms EntropyFiber.Multiply.Stack.unary_len
#print axioms EntropyFiber.Multiply.Stack.cut_trace
#print axioms EntropyFiber.Multiply.Stack.cut_step
#print axioms EntropyFiber.Multiply.Stack.concat_step
#print axioms EntropyFiber.Multiply.Stack.shift_value
#print axioms EntropyFiber.Multiply.Stack.shiftUp_step
#print axioms EntropyFiber.Multiply.Stack.shiftDown_step
#print axioms EntropyFiber.Multiply.Stack.signedShift_step
#print axioms EntropyFiber.Multiply.Stack.Step.left
#print axioms EntropyFiber.Multiply.Stack.Step.right
#print axioms EntropyFiber.Multiply.Stack.Step.bury
#print axioms EntropyFiber.Multiply.Stack.Step.buryR
#print axioms EntropyFiber.Multiply.Stack.sendWord_step
#print axioms EntropyFiber.Multiply.Stack.eraseWord_step
#print axioms EntropyFiber.Multiply.Stack.dupWord_step
#print axioms EntropyFiber.Multiply.Stack.pass_step
#print axioms EntropyFiber.Multiply.Stack.passR_step
#print axioms EntropyFiber.Multiply.Stack.exchange_step
#print axioms EntropyFiber.Multiply.Stack.nonnegSub_step
#print axioms EntropyFiber.Multiply.Stack.number_add
#print axioms EntropyFiber.Multiply.Stack.number_sub
#print axioms EntropyFiber.Multiply.Stack.reduceOnce_step
#print axioms EntropyFiber.Multiply.Stack.sum_size
#print axioms EntropyFiber.Multiply.Stack.modAdd_step
#print axioms EntropyFiber.Multiply.Stack.prependMod_step
#print axioms EntropyFiber.Multiply.Stack.modSub_step
#print axioms EntropyFiber.Multiply.Stack.oneBits_step
#print axioms EntropyFiber.Multiply.Stack.makeMod_step
#print axioms EntropyFiber.Multiply.Stack.keepMod_step
#print axioms EntropyFiber.Multiply.Stack.splitProduct_step
#print axioms EntropyFiber.Multiply.Stack.product_chunks
#print axioms EntropyFiber.Multiply.Stack.modulus_size
#print axioms EntropyFiber.Multiply.Stack.reduceProduct_step
#print axioms EntropyFiber.Multiply.Stack.twiddle_step

section
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)
example : Step cut (wrap [true],unary 3) (wrap [true,false,false] ++ wrap [],[]) 92 :=
  cut_step 3 [true]

example : Step (signedShift true) (signed (-3),unary 2) (signed 0,[]) 563 :=
  signedShift_step true (-3) 2

example : Step (signedShift false) (signed (-3),unary 2) (signed (-12),[]) 563 :=
  signedShift_step false (-3) 2

example : Step modAdd (number 16,number 16 ++ number 17) (number 15,[]) 2988 :=
  modAdd_step 16 16 17 (by decide) (by decide)
example : Step modSub (number 0,number 16 ++ number 17) (number 1,[]) 5554 :=
  modSub_step 0 16 17 (by decide) (by decide)

example : Step reduceProduct (number 256,unary 4) (number 1,[]) 13947 :=
  reduceProduct_step 4 256 (by decide)
example : Step twiddle (unary 3 ++ number 5,unary 4) (number 6,[]) 14766 :=
  twiddle_step 4 3 5 (by decide) (by decide)
end
#print axioms EntropyFiber.Multiply.Stack.rows_nil
#print axioms EntropyFiber.Multiply.Stack.rows_cons
#print axioms EntropyFiber.Multiply.Stack.mass_nil
#print axioms EntropyFiber.Multiply.Stack.mass_cons
#print axioms EntropyFiber.Multiply.Stack.mass_append
#print axioms EntropyFiber.Multiply.Stack.mass_reverse
#print axioms EntropyFiber.Multiply.Stack.mass_le
#print axioms EntropyFiber.Multiply.Stack.readRows_step
#print axioms EntropyFiber.Multiply.Stack.sendRows_step
#print axioms EntropyFiber.Multiply.Stack.dupRows_step
#print axioms EntropyFiber.Multiply.Stack.Step.buryRows
#print axioms EntropyFiber.Multiply.Stack.reverseRows_task
#print axioms EntropyFiber.Multiply.Stack.reverseRows_step
#print axioms EntropyFiber.Multiply.Stack.appendRows_step
#print axioms EntropyFiber.Multiply.Stack.recordRead_step
#print axioms EntropyFiber.Multiply.Stack.recordBits_end
#print axioms EntropyFiber.Multiply.Stack.recordBits_length
#print axioms EntropyFiber.Multiply.Stack.Emits.mono
#print axioms EntropyFiber.Multiply.Stack.Emits.stop
#print axioms EntropyFiber.Multiply.Stack.Emits.more
#print axioms EntropyFiber.Multiply.Stack.Emits.run
#print axioms EntropyFiber.Multiply.Stack.split_more
#print axioms EntropyFiber.Multiply.Stack.split_trace
#print axioms EntropyFiber.Multiply.Stack.splitRows_step
#print axioms EntropyFiber.Multiply.Stack.coeff_len
#print axioms EntropyFiber.Multiply.Stack.sub_val
#print axioms EntropyFiber.Multiply.Stack.twiddle_val
#print axioms EntropyFiber.Multiply.Stack.ringOp_step
#print axioms EntropyFiber.Multiply.Stack.cell_step
#print axioms EntropyFiber.Multiply.Stack.readTwo_step
#print axioms EntropyFiber.Multiply.Stack.header_read
#print axioms EntropyFiber.Multiply.Stack.header_len
#print axioms EntropyFiber.Multiply.Stack.advance_step
#print axioms EntropyFiber.Multiply.Stack.clearHeader_step
#print axioms EntropyFiber.Multiply.Stack.layout_step
#print axioms EntropyFiber.Multiply.Stack.joinCell_step
#print axioms EntropyFiber.Multiply.Stack.vec_nil
#print axioms EntropyFiber.Multiply.Stack.vec_cons
#print axioms EntropyFiber.Multiply.Stack.vec_mass
#print axioms EntropyFiber.Multiply.Stack.wave_cons
#print axioms EntropyFiber.Multiply.Stack.merge_trace
#print axioms EntropyFiber.Multiply.Stack.mergeHalf_step
#print axioms EntropyFiber.Multiply.Stack.Read.duplicate_step
#print axioms EntropyFiber.Multiply.Stack.duplicatePair_step
#print axioms EntropyFiber.Multiply.Stack.merge_step
#print axioms EntropyFiber.Multiply.Stack.weave_ofFn
#print axioms EntropyFiber.Multiply.Stack.halve_ofFn
#print axioms EntropyFiber.Multiply.Stack.vec_split
#print axioms EntropyFiber.Multiply.Stack.fft_split
#print axioms EntropyFiber.Multiply.Stack.doubleUnary_step
#print axioms EntropyFiber.Multiply.Stack.sendHead_step
#print axioms EntropyFiber.Multiply.Stack.childHeads_step
#print axioms EntropyFiber.Multiply.Stack.fftLeaf_step
#print axioms EntropyFiber.Multiply.Stack.fftStart_step
#print axioms EntropyFiber.Multiply.Stack.fftNext_step
#print axioms EntropyFiber.Multiply.Stack.fftFinish_step
#print axioms EntropyFiber.Multiply.Stack.fftTime_succ
#print axioms EntropyFiber.Multiply.Stack.fft_task
#print axioms EntropyFiber.Multiply.Stack.fftCmd_step

section
open EntropyFiber.Multiply.Stack

example : Step splitRows (rows [[true],[],[false],[true,true]],[])
    (rows [[],[true,true]] ++ rows [[true],[false]],[]) (84*(mass [[true],[false]]+
      mass [[],[true,true]])+5) :=
  splitRows_step [[true],[false]] [[],[true,true]] rfl

example : Step fftCmd (header 0 1 1 ++ rows (vec (fun _ : Fin (2^0) => (2 : RingAt 1))),[])
    (rows (vec (fun _ : Fin (2^0) => (2 : RingAt 1))),[]) (fftTime 0 1+2) :=
  fftCmd_step (k := 0) 1 (fun _ => (2 : RingAt 1)) (by decide)

example : EntropyFiber.Cmd.Runs fftCmd
    (bank (header 3 1 4 ++ rows (vec (fun i : Fin (2^3) => (i.val : RingAt 4))),[]))
    (fftTime 3 4+2)
    (bank (rows (vec (fft (k := 3) 1 (fun i => (i.val : RingAt 4)))),[])) :=
  (fftCmd_step (k := 3) 1 (fun i => (i.val : RingAt 4)) (by decide)).closed

example : (fft (k := 3) 1 (fun i => (i.val : RingAt 4)) 0).val = 11 := by decide
example : (fft (k := 3) 1 (fun i => (i.val : RingAt 4)) 4).val = 13 := by decide
end
#print axioms EntropyFiber.Multiply.Stack.blockDigit_zero
#print axioms EntropyFiber.Multiply.Stack.blockDigit_extend
#print axioms EntropyFiber.Multiply.Stack.digits_cons
#print axioms EntropyFiber.Multiply.Stack.digitMore_step
#print axioms EntropyFiber.Multiply.Stack.digit_trace
#print axioms EntropyFiber.Multiply.Stack.readDigits_step
#print axioms EntropyFiber.Multiply.Stack.spec_read
#print axioms EntropyFiber.Multiply.Stack.spec_len
#print axioms EntropyFiber.Multiply.Stack.expand_step
#print axioms EntropyFiber.Multiply.Stack.putOne_step
#print axioms EntropyFiber.Multiply.Stack.spread_step
#print axioms EntropyFiber.Multiply.Stack.ring_width
#print axioms EntropyFiber.Multiply.Stack.row_count
#print axioms EntropyFiber.Multiply.Stack.forward_data
#print axioms EntropyFiber.Multiply.Stack.forwardCmd_step
#print axioms EntropyFiber.Multiply.Stack.flatten_task
#print axioms EntropyFiber.Multiply.Stack.flatten_length
#print axioms EntropyFiber.Multiply.Stack.flattenRows_step
#print axioms EntropyFiber.Multiply.Stack.scale_step
#print axioms EntropyFiber.Multiply.Stack.carrySplit_step
#print axioms EntropyFiber.Multiply.Stack.carry_size
#print axioms EntropyFiber.Multiply.Stack.carryCell_step
#print axioms EntropyFiber.Multiply.Stack.carryMore_step
#print axioms EntropyFiber.Multiply.Stack.carryStop_step
#print axioms EntropyFiber.Multiply.Stack.weight_cons
#print axioms EntropyFiber.Multiply.Stack.carry_next
#print axioms EntropyFiber.Multiply.Stack.carry_trace
#print axioms EntropyFiber.Multiply.Stack.carryCmd_step
#print axioms EntropyFiber.Multiply.Stack.vec_neg
#print axioms EntropyFiber.Multiply.Stack.invertIndex_step
#print axioms EntropyFiber.Multiply.Stack.subtractUnary_step
#print axioms EntropyFiber.Multiply.Stack.inverseHead_step
#print axioms EntropyFiber.Multiply.Stack.carryHead_step
#print axioms EntropyFiber.Multiply.Stack.untransform_step
#print axioms EntropyFiber.Multiply.Stack.plan_read
#print axioms EntropyFiber.Multiply.Stack.plan_len
#print axioms EntropyFiber.Multiply.Stack.dupPlan_step
#print axioms EntropyFiber.Multiply.Stack.Step.buryPlan
#print axioms EntropyFiber.Multiply.Stack.rebuild_eq
#print axioms EntropyFiber.Multiply.Stack.inverseCmd_step

section
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)

example : Step readDigits (unary 4 ++ wrap [true,false,true], unary 2)
    (rows [[true],[true],[],[]],[]) (720*(4+1)*4+110*(4+1)) :=
  readDigits_step (m := 4) (w := 2) (by decide) 4 (by decide) [true,false,true] (by decide)

example : Step forwardCmd (plan 1 ++ wrap [true,true,true,true],[])
    (rows (vec (forward 1 15)),[]) (fftTime 4 8+2000*9*16) :=
  forwardCmd_step 1 [true,true,true,true] (by decide)

example : Step carryCmd (header 2 0 4 ++ number 0,
    rows (vec (fun _ : Fin 2 => (1 : RingAt 4))))
    (number 80,[]) (12000*5*3) :=
  carryCmd_step (m := 4) 2 0 (by decide) (by decide) (by decide) (fun _ : Fin 2 => 1)

example : Step inverseCmd (plan 0 ++ rows (vec (fun _ : Fin (Width 0) =>
    (1 : FermatRing 2))),[]) (number (rebuild 0 (fun _ => 1)),[])
    (fftTime 3 4 + 20000*5*8) :=
  inverseCmd_step 0 (fun _ => 1)
end
#print axioms EntropyFiber.Multiply.Stack.weave_more
#print axioms EntropyFiber.Multiply.Stack.weave_trace
#print axioms EntropyFiber.Multiply.Stack.mass_weave
#print axioms EntropyFiber.Multiply.Stack.weaveCmd_step
#print axioms EntropyFiber.Multiply.Stack.reunite_step
#print axioms EntropyFiber.Multiply.Stack.Step.both
#print axioms EntropyFiber.Multiply.Stack.markAfter_step
#print axioms EntropyFiber.Multiply.Stack.markRows_step
#print axioms EntropyFiber.Multiply.Stack.batchLeft_step
#print axioms EntropyFiber.Multiply.Stack.batchRight_step
#print axioms EntropyFiber.Multiply.Stack.batchNext_step
#print axioms EntropyFiber.Multiply.Stack.putSize_step
#print axioms EntropyFiber.Multiply.Stack.leafLeft_step
#print axioms EntropyFiber.Multiply.Stack.leafRight_step
#print axioms EntropyFiber.Multiply.Stack.dispatchLeaf
#print axioms EntropyFiber.Multiply.Stack.dispatchBatch
#print axioms EntropyFiber.Multiply.Stack.returnLeaf
#print axioms EntropyFiber.Multiply.Stack.returnBatch
#print axioms EntropyFiber.Multiply.Stack.finishBatch
#print axioms EntropyFiber.Multiply.Stack.batchTime_succ
#print axioms EntropyFiber.Multiply.Stack.vec_space
#print axioms EntropyFiber.Multiply.Stack.batch_task
#print axioms EntropyFiber.Multiply.Stack.rebuild_product
#print axioms EntropyFiber.Multiply.Stack.footprint_lower
#print axioms EntropyFiber.Multiply.Stack.vec_footprint
#print axioms EntropyFiber.Multiply.Stack.forwardPair_step
#print axioms EntropyFiber.Multiply.Stack.planBehind_step
#print axioms EntropyFiber.Multiply.Stack.prepareBatch_step
#print axioms EntropyFiber.Multiply.Stack.layerStart_step
#print axioms EntropyFiber.Multiply.Stack.layerPost_step
#print axioms EntropyFiber.Multiply.Stack.layer_cost
#print axioms EntropyFiber.Multiply.Stack.layer_task
#print axioms EntropyFiber.Multiply.Stack.accNext_size
#print axioms EntropyFiber.Multiply.Stack.lowZero_step
#print axioms EntropyFiber.Multiply.Stack.accBody_step
#print axioms EntropyFiber.Multiply.Stack.schoolMore_step
#print axioms EntropyFiber.Multiply.Stack.schoolStop_step
#print axioms EntropyFiber.Multiply.Stack.accValue_cons
#print axioms EntropyFiber.Multiply.Stack.school_task
#print axioms EntropyFiber.Multiply.Stack.school_step
#print axioms EntropyFiber.Multiply.Stack.halfTwo_step
#print axioms EntropyFiber.Multiply.Stack.half_task
#print axioms EntropyFiber.Multiply.Stack.halve_step
#print axioms EntropyFiber.Multiply.Stack.halves_step
#print axioms EntropyFiber.Multiply.Stack.beginPlan_step
#print axioms EntropyFiber.Multiply.Stack.recursePlan_step
#print axioms EntropyFiber.Multiply.Stack.buildResume_step
#print axioms EntropyFiber.Multiply.Stack.level_width
#print axioms EntropyFiber.Multiply.Stack.buildPlan_task
#print axioms EntropyFiber.Multiply.Stack.buildPlan_step
#print axioms EntropyFiber.Multiply.Stack.prepPrefix_step
#print axioms EntropyFiber.Multiply.Stack.prep_small
#print axioms EntropyFiber.Multiply.Stack.prep_big
#print axioms EntropyFiber.Multiply.Stack.localTime_bound
#print axioms EntropyFiber.Multiply.Stack.scalar_small
#print axioms EntropyFiber.Multiply.Stack.scalar_spec
#print axioms EntropyFiber.Multiply.Stack.engine_step
#print axioms EntropyFiber.Multiply.Stack.treeCost_ge
#print axioms EntropyFiber.Multiply.Stack.countWord_task
#print axioms EntropyFiber.Multiply.Stack.countWord_step
#print axioms EntropyFiber.Multiply.Stack.capacity_step
#print axioms EntropyFiber.Multiply.Stack.unsignedCmd_step
#print axioms EntropyFiber.Multiply.Stack.asInt_mul
#print axioms EntropyFiber.Multiply.Stack.withSign_step
#print axioms EntropyFiber.Multiply.Stack.signedCmd_step
#print axioms EntropyFiber.Multiply.correct
#print axioms EntropyFiber.Multiply.output_clear
#print axioms EntropyFiber.Multiply.width_pos
#print axioms EntropyFiber.Multiply.program_runs
#print axioms EntropyFiber.Multiply.timeBound_soft
#print axioms EntropyFiber.Multiply.program_soft
#print axioms EntropyFiber.Multiply.affordable
#print axioms EntropyFiber.Multiply.affordable_rename
#print axioms EntropyFiber.Multiply.quasilinear

section
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)
open EntropyFiber (Cmd intBits)

example : Step reunite (rows [[true],[false]] ++ rows [[],[true,true]],[])
    (rows [[true],[],[false],[true,true]],[])
    (110*(mass [[true],[false]]+mass [[],[true,true]])+1) :=
  reunite_step _ _ rfl

example : Step school (wrap [true,false,true,false],wrap [true,true])
    (number 15,[]) (1800*5*5) :=
  school_step _ _ 4 (by decide) (by decide)

example : Step school (wrap [],wrap [true,true])
    (number 0,[]) (1800*3*3) :=
  school_step _ _ 2 (by decide) (by decide)

example : Step buildPlan (unary 0,[]) (plan 0,[]) 22 := buildPlan_step 0
example : Step buildPlan (unary 4,[]) (plan 2,[]) (1200*4+22) := buildPlan_step 4
example : Step prep (unary 32767,[]) (tag false ([],[])) (2100*32768) :=
  prep_small 32767 (by decide)
example : Step prep (unary 32768,[]) (tag true (plan 8,[])) (2100*32769) :=
  prep_big 32768 (by decide)

example : Step engine (mulArg 32768 [true,true] [false,true,true])
    (number 18,[]) (65000000*treeCost 32768+2) :=
  engine_step 32768 (by decide) _ _ (by decide) (by decide)

example : Step unsignedCmd (wrap [false,true,false,false],wrap [false,false,true])
    (number 8,[]) (65000300*treeCost 9) :=
  unsignedCmd_step _ _

example : Cmd.Runs EntropyFiber.Multiply.program (input (-13,11))
    (timeBound (width (-13,11))) (bank (intBits (-143),[])) := program_runs (-13) 11
example : Cmd.Runs EntropyFiber.Multiply.program (input (-37,-7))
    (timeBound (width (-37,-7))) (bank (intBits 259,[])) := program_runs (-37) (-7)
example : Cmd.Runs EntropyFiber.Multiply.program (input (0,-12345))
    (timeBound (width (0,-12345))) (bank (intBits 0,[])) := program_runs 0 (-12345)
example : Cmd.Runs EntropyFiber.Multiply.program (input (1,0))
    (timeBound (width (1,0))) (bank ([false,false],[])) := program_runs 1 0
example : Cmd.Runs EntropyFiber.Multiply.program (input (1023,1025))
    (timeBound (width (1023,1025))) (bank (intBits 1048575,[])) := program_runs 1023 1025

example (x y : ℤ) (r : ℕ) (hr : r ≠ 0) : output (x,y) r = [] := output_clear _ _ hr
example (κ : ℤ × ℤ → Cmd.Store) :
    Cmd.Affordable (EntropyFiber.Multiply.program.rename Nat.succ) width (fun _ => 1)
      (fun p => Cmd.graft Nat.succ (input p) (κ p))
      (fun p => Cmd.graft Nat.succ (output p) (κ p)) :=
  affordable_rename Nat.succ_injective κ

-- Exact contract consumed by the FastMultiply record in EXT-08.
example : ∃ (p : Cmd) (out : ℤ × ℤ → Cmd.Store),
    (∀ x, out x 0 = intBits (x.1*x.2)) ∧ Cmd.Affordable p
      (fun x => (intBits x.1).length + (intBits x.2).length)
      (fun _ => 1)
      (fun x r => if r = 1 then intBits x.1 else if r = 2 then intBits x.2 else []) out :=
  ⟨EntropyFiber.Multiply.program,output,correct,affordable⟩
end

namespace MultiplyExecution
open EntropyFiber (Cmd intBits)
open EntropyFiber.Cmd
open EntropyFiber.Multiply.Stack
open EntropyFiber.Code (wrap)

/-- Independent deterministic runner for the small instruction-level tests.
Exhausting fuel or registers, asking for a random bit, and proposing all fail. -/
private def execute : ℕ → List Cmd → Array Word → ℕ → Option (Array Word × ℕ)
  | 0, _, _, _ => none
  | _+1, [], regs, t => some (regs,t)
  | fuel+1, c::cs, regs, t =>
    match c with
    | .skip => execute fuel cs regs t
    | .seq a b => execute fuel (a::b::cs) regs t
    | .readBit _ | .propose => none
    | .push r b =>
      if h : r < regs.size then execute fuel cs (regs.set r (b::regs[r])) (t+1) else none
    | .pop r =>
      if h : r < regs.size then execute fuel cs (regs.set r regs[r].tail) (t+1) else none
    | .branch r e z o =>
      if h : r < regs.size then execute fuel (select regs[r] e z o :: cs) regs (t+1) else none
    | .loop r body =>
      if h : r < regs.size then
        execute fuel (if regs[r].isEmpty then cs else body::c::cs) regs (t+1)
      else none

private def initial (σ : Store) := Array.ofFn fun i : Fin 64 => σ i
private def runTest (c : Cmd) (σ τ : Store) (fuel : ℕ) : Option ℕ :=
  match execute fuel [c] (initial σ) 0 with
  | some (regs,t) => if regs == initial τ then some t else none
  | none => none

private def signedTest (p : ℤ × ℤ) :=
  runTest EntropyFiber.Multiply.program (input p) (bank (intBits (p.1*p.2),[])) 200000

/-- Exercise the recursive transform path at small widths, bypassing only the
outer size dispatch. All pointwise products use the regular engine. -/
private def layerTest (t x y : ℕ) :=
  runTest (layerStart ;; pop 0 ;; engine ;; returnTo layerPost ;; pop 0)
    (bank (plan t ++ number x,number y)) (bank (number (x*y),[])) 10000000

#guard [(-13,11),(-37,-7),(0,-12345),(1,0),(1023,1025)].all fun p => (signedTest p).isSome
#guard (layerTest 0 1 1).isSome
#guard (layerTest 1 13 15).isSome

end MultiplyExecution
#print axioms EntropyFiber.Multiply.soft_double
#print axioms EntropyFiber.Multiply.budget_degree
#print axioms EntropyFiber.Multiply.program_nbits
#print axioms EntropyFiber.Multiply.program_rename
#print axioms EntropyFiber.Multiply.Stack.loadShift_runs
#print axioms EntropyFiber.Multiply.Stack.shifted_length
#print axioms EntropyFiber.Multiply.Stack.shiftCmd_runs
#print axioms EntropyFiber.Multiply.Stack.shiftCmd_affordable

section
open EntropyFiber.Multiply.Stack
open EntropyFiber (Cmd intBits)

example : multiplyBudget.degree = 24 ∧ nBitBudget.degree = 24 := budget_degree
example : ∃ T : ℕ, (T : ℝ) ≤ nBitBudget.soft 6 ∧
    Cmd.Runs EntropyFiber.Multiply.program (input (-31,31)) T (bank (intBits (-961),[])) :=
  program_nbits 6 (-31) 31 (by decide) (by decide)

example (κ : Cmd.Store) (x y : ℤ) : Cmd.graft Nat.succ (output (x,y)) κ 0 = κ 0 :=
  (program_rename Nat.succ_injective κ x y).2 0 (by simp)

example : Cmd.Runs (shiftCmd true) (shiftInput (-7,1))
    (210*(shiftWidth (-7,1)+1)) (bank (intBits (-3),[])) :=
  shiftCmd_runs true (-7) 1
example : Cmd.Runs (shiftCmd true) (shiftInput (-15,4))
    (210*(shiftWidth (-15,4)+1)) (bank (intBits 0,[])) :=
  shiftCmd_runs true (-15) 4
example : Cmd.Runs (shiftCmd false) (shiftInput (-5,6))
    (210*(shiftWidth (-5,6)+1)) (bank (intBits (-320),[])) :=
  shiftCmd_runs false (-5) 6
end
