module
import EntropyFiber.ElimCost
import Mathlib.Tactic.NormNum
open EntropyFiber ElimCost RatProg

example (b : RHS 1) :
    (eval (.seq (.loadInput 0 0) (.mul 0 0 0) : RatProg 1 1)
      b (fun _ => fracZero) 0).value = (b 0 : ℚ) * (b 0 : ℚ) := by
  simp [eval, Division.Fraction.value, Division.Fraction.mul, fracOfInt]

#check maxBits_eval
#check fullCmd_soft
#print axioms maxBits_eval
#print axioms fullCmd_soft
#print axioms output_bits_linear
#print axioms eval_embed_spec

open EntropyFiber.ElimCost.ElimProg
#check elimFrom
#print axioms basisReg_inj
#print axioms branchSupport_exact
#print axioms zeroPolyProg_spec
#print axioms copyPolyProg_spec
#print axioms normalizePolyProg_spec
#print axioms elimFrom
#print axioms moveLeadProg_spec
#check extractElimProg_spec
#print axioms lastOnly_spec
#print axioms readCoeffs_spec
#print axioms extractElimProg_spec
#check reduceByProg_spec
#print axioms reduceCoeff_spec
#print axioms reduceList_spec
#print axioms reduceByProg_spec
#print axioms reduceByProg_state
#check sPolyProg_state
#print axioms shiftedProduct_spec
#print axioms sCoeff_spec
#print axioms sList_spec
#print axioms sPolyProg_state
#check moveLeadProg_state
#check appendBasis_state
#print axioms moveLeadProg_state
#print axioms appendBasis_state
#check exists_uniform_layout
#print axioms exists_uniform_layout
#check elimFrom_spec
#print axioms elimFrom_eq
#print axioms ensures_branch
#print axioms ensures_seq
#print axioms elimBody_step
#print axioms elimFrom_spec
#check uniform_elimFrom
#print axioms uniform_elimFrom
#check uniform_initElim
#print axioms load_preserves
#print axioms ready_append
#print axioms initElim_spec
#print axioms uniform_initElim
#print axioms loadTerm_spec
#print axioms loadGenerator_spec
#print axioms loaders_spec
#print axioms augGenerator_eval
#print axioms augGenerators_eval
#check fitEliminant_program
#check fitEliminant_root
#check fitEliminant_cost
#print axioms fitEliminant_program
#print axioms fitEliminant_root
#print axioms fitEliminant_cost

#check Clearing.fitInteger_cost
#print axioms Clearing.accumulate_spec
#print axioms Clearing.clearOne_spec
#print axioms Clearing.clearList_spec
#print axioms Clearing.scale_pos
#print axioms Clearing.numerator_eq
#print axioms Clearing.integerPoly_coeff
#print axioms Clearing.integerPoly_map
#print axioms Clearing.integerPoly_spec
#print axioms Clearing.compile_spec
#print axioms Clearing.fitInteger_cost

-- Clearing (-2/4) + (3/5) X should give -10 + 12 X, without reducing -2/4.
private def sampleCoeffs (i : Fin 2) : Division.Fraction :=
  if i = 0 then ⟨-2,4,by decide⟩ else ⟨3,5,by decide⟩

example : (Clearing.integerPoly sampleCoeffs).coeff 0 = -10 := by
  rw [Clearing.integerPoly_coeff, dite_eq_left (by decide)]
  apply Int.cast_injective (α := ℚ)
  rw [Clearing.numerator_eq]
  rw [Clearing.scale, Fin.prod_univ_two]
  norm_num [sampleCoeffs, Division.Fraction.value]

example : (Clearing.integerPoly sampleCoeffs).coeff 1 = 12 := by
  rw [Clearing.integerPoly_coeff, dite_eq_left (by decide)]
  apply Int.cast_injective (α := ℚ)
  rw [Clearing.numerator_eq]
  rw [Clearing.scale, Fin.prod_univ_two]
  norm_num [sampleCoeffs, Division.Fraction.value]
#print axioms Clearing.integerPoly_squarefree_iff

#print axioms SquareFreePart.Reduction.multiplicity
#print axioms SquareFreePart.Reduction.squarefree
#print axioms SquareFreePart.Reduction.spec
#print axioms SquareFreePart.part_reduction

#check fitPolynomial
#print axioms SquareFreePart.cancel_top
#print axioms SquareFreePart.divide_step
#print axioms SquareFreePart.PolyCalc.byDegree
#print axioms SquareFreePart.PolyCalc.quot
#print axioms SquareFreePart.PolyCalc.rem
#print axioms SquareFreePart.PolyCalc.gcd
#print axioms SquareFreePart.PolyCalc.part
#print axioms SquareFreePart.PolyCalc.pack
#print axioms SquareFreePart.fit_program
#print axioms fitPolynomial

-- The root survives the removal of its two extra copies.
open Polynomial in
example :
    let p : Polynomial ℚ := (X - 1)^3
    Squarefree (SquareFreePart.part p) ∧
    aeval (1 : ℝ) (SquareFreePart.part p) = 0 ∧
    ((SquareFreePart.part p).map (algebraMap ℚ ℝ)).rootMultiplicity 1 = 1 := by
  intro p
  have hn : p ≠ 0 := by simpa [p] using pow_ne_zero 3 (X_sub_C_ne_zero (1 : ℚ))
  have hz : aeval (1 : ℝ) p = 0 := by simp [p]
  have h := SquareFreePart.part_reduction p hn
  exact ⟨h.squarefree hn, (h.spec hn).2.2.2 _ hz,
    h.multiplicity hn _ (by rw [IsRoot, eval_map, ← aeval_def]; exact hz)⟩

-- Audit the remaining public helper theorems.
#print axioms EntropyFiber.ElimCost.fracZero_value
#print axioms EntropyFiber.ElimCost.fracOne_value
#print axioms EntropyFiber.ElimCost.fracOfInt_value
#print axioms EntropyFiber.ElimCost.fracOfRat_value
#print axioms EntropyFiber.ElimCost.safeDiv_eq
#print axioms EntropyFiber.ElimCost.safeDiv_value
#print axioms EntropyFiber.ElimCost.num_eq_zero_iff_value_eq_zero
#print axioms EntropyFiber.ElimCost.safeDiv_bits
#print axioms EntropyFiber.ElimCost.fracOfInt_bits
#print axioms EntropyFiber.ElimCost.intBits_len_le_inputLength
#print axioms EntropyFiber.ElimCost.RatProg.eval_seqList_nil
#print axioms EntropyFiber.ElimCost.RatProg.eval_seqList_cons
#print axioms EntropyFiber.ElimCost.RatProg.safe_seqList_nil
#print axioms EntropyFiber.ElimCost.RatProg.safe_seqList_cons
#print axioms EntropyFiber.ElimCost.RatProg.bits_le_maxBits
#print axioms EntropyFiber.ElimCost.RatProg.maxBits_update_le
#print axioms EntropyFiber.ElimCost.RatProg.storeOf_input
#print axioms EntropyFiber.ElimCost.RatProg.storeOf_numReg
#print axioms EntropyFiber.ElimCost.RatProg.storeOf_denReg
#print axioms EntropyFiber.ElimCost.RatProg.storeOf_work
#print axioms EntropyFiber.ElimCost.RatProg.storeOf_update
#print axioms EntropyFiber.ElimCost.RatProg.pushBits_runs
#print axioms EntropyFiber.ElimCost.RatProg.writeConst_runs
#print axioms EntropyFiber.ElimCost.RatProg.copyTo_runs
#print axioms EntropyFiber.ElimCost.RatProg.initRegs_runs
#print axioms EntropyFiber.ElimCost.RatProg.intBits_cases
#print axioms EntropyFiber.ElimCost.RatProg.zeroBranchCmd_runs
#print axioms EntropyFiber.ElimCost.RatProg.binaryCmd_runs
#print axioms EntropyFiber.ElimCost.RatProg.compile_affordable
#print axioms EntropyFiber.ElimCost.ElimProg.pReg_inj
#print axioms EntropyFiber.ElimCost.ElimProg.rReg_inj
#print axioms EntropyFiber.ElimCost.ElimProg.scratchReg_inj
#print axioms EntropyFiber.ElimCost.ElimProg.outReg_inj
#print axioms EntropyFiber.ElimCost.ElimProg.branchSupport_eval
#print axioms EntropyFiber.ElimCost.Clearing.src_inj
#print axioms EntropyFiber.ElimCost.Clearing.dst_inj
#print axioms EntropyFiber.ElimCost.Clearing.src_dst
#print axioms EntropyFiber.ElimCost.Clearing.src_tmp
#print axioms EntropyFiber.ElimCost.Clearing.dst_tmp
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.restrict
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.congr
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.of_program
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.const
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.branch
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.binary
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.add
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.sub
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.mul
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.div
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.sum
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.restrict
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.congr
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.zero
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.add
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.sub
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.mul
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.deriv
#print axioms EntropyFiber.ElimCost.SquareFreePart.Calc.monoTerm
#print axioms EntropyFiber.ElimCost.SquareFreePart.PolyCalc.of_program
