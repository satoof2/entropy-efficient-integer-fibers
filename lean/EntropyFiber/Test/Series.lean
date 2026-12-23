module
public import EntropyFiber.Series
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace EntropyFiber.Test.Series
open EntropyFiber.Series Finset

/-! ## Section 13.12–13.13: Directional logarithm series, denominator, and guard digits -/

/-- At `Q = 1`, `z = 0` and the directional series is identically zero. -/
theorem dir_one_zero (T : ℕ) :
    dirArgQ 1 = 0 ∧ dirSeriesQ (dirArgQ 1) T = 0 ∧ Real.log 1 - dirSeries (dirArg 1) T = 0 := by
  simp

/-- Concrete rational evaluation at `Q = 5/4` (`z = 1/9`, `A = 1`, `B = 9`, `T = 2`):
`dirDenom 9 2 = 9^3 * 3 = 2187`, `dirNum 1 9 2 = 2 * (1 * 81 * 3 + 1 * 1 * 1) = 488`. -/
theorem dir_five_fourths :
    dirArgQ (5 / 4) = 1 / 9 ∧
    dirDenom 9 2 = 2187 ∧
    dirNum 1 9 2 = 488 ∧
    (dirNum 1 9 2 : ℚ) / (dirDenom 9 2 : ℚ) = dirSeriesQ (1 / 9) 2 := by
  refine ⟨by norm_num [dirArgQ], by decide, by decide, ?_⟩
  exact dirNum_div_dirDenom 1 (by norm_num) 2

/-- Section 13.22 example: for `Q' = ((h - 1)/(h + 1))²`, `z = (Q' - 1)/(Q' + 1) = -2h / (h² + 1)`. -/
theorem shifted_diagonal_arg (h : ℚ) (hh : h ≠ -1) :
    dirArgQ (((h - 1) / (h + 1)) ^ 2) = (-2 * h) / (h ^ 2 + 1) := by
  unfold dirArgQ
  have h1 : h + 1 ≠ 0 := by intro heq; apply hh; linarith
  have h2 : h ^ 2 + 1 ≠ 0 := by positivity
  have h3 : ((h - 1) / (h + 1)) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [h1, h2, h3]
  ring

/-- Guard digits for `b_* = 12`, `d = 2`, `k = 100`: `12 + clog₂ 4 + clog₂ 101 = 21`. -/
theorem guard_bits_example :
    guardBits 12 2 100 = 21 ∧
    ∀ err : ℝ, |err| ≤ ((2 : ℝ) ^ 21)⁻¹ → (100 : ℝ) * |err| ≤ ((2 : ℝ) ^ 12)⁻¹ / 4 := by
  refine ⟨by decide, fun err herr => ?_⟩
  have h := guardBits_sufficient (bStar := 12) (d := 2) (k := 100) (b := 21)
    (by norm_num) (by decide) herr
  norm_num at h ⊢
  linarith

/-! ## Sections 13.14–13.16: Power sums at binary arguments and cell corrections -/

/-- Base cases and low degrees of `powerSumFast`: `n = 0` yields all zeros; `n = 10` matches
closed forms `S₀ = 10`, `S₁ = 55`, `S₂ = 385`, `S₃ = 3025`. -/
theorem powerSum_small_checks :
    powerSumFast 0 4 = [0, 0, 0, 0, 0] ∧
    powerSumFast 10 3 = [10, 55, 385, 3025] ∧
    powerSumRec 10 3 = 3025 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [powerSumRec_eq]
  decide

/-- Large binary argument `n = 2^20 = 1048576`: `powerSumFast` evaluates `S₀, S₁, S₂` directly
via the degree-2 recurrence without iterating `2^20` times. -/
theorem powerSum_large_binary :
    powerSumFast (2 ^ 20) 2 =
      [2 ^ 20, 2 ^ 20 * (2 ^ 20 + 1) / 2, 2 ^ 20 * (2 ^ 20 + 1) * (2 * 2 ^ 20 + 1) / 6] := by
  decide

/-- Section 13.15 example: for a decrement of size 2 (`H = -2`, `n = 1`), the first two cell
corrections are `-1/Y - 1/(2 Y²)`. -/
theorem cell_decrement_two (Y : ℕ) (hY : 0 < Y) :
    cellCorrSeriesQ Y (-2) 2 = -((1 : ℚ) / Y + 1 / (2 * (Y : ℚ) ^ 2)) := by
  have hY0 : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  simp only [cellCorrSeriesQ, show ¬(0 : ℤ) < -2 by omega, show (-2 : ℤ) < 0 by omega,
    ite_false, ite_true, show (-(-2 : ℤ)).toNat - 1 = 1 by decide, sum_range_succ]
  have h1 : powerSum 1 1 = 1 := by decide
  have h2 : powerSum 1 2 = 1 := by decide
  rw [h1, h2]
  push_cast
  field_simp [hY0]
  ring

/-- Integer fraction representation `cellNum / cellDenom = cellCorrSeriesQ` for positive,
negative, and zero displacements. -/
theorem cell_fraction_checks :
    cellDenom 100 2 = 20000 ∧
    (cellNum 100 3 2 : ℚ) / (cellDenom 100 2 : ℚ) = cellCorrSeriesQ 100 3 2 ∧
    (cellNum 100 (-3) 2 : ℚ) / (cellDenom 100 2 : ℚ) = cellCorrSeriesQ 100 (-3) 2 ∧
    cellNum 100 0 2 = 0 := by
  refine ⟨by decide, cellNum_div_cellDenom (by norm_num) 3 2,
    cellNum_div_cellDenom (by norm_num) (-3) 2, cellNum_zero 100 2⟩

/-! ## Section 13.17: Truncation order and combined error -/

/-- Concrete truncation order check: `4^T ≥ 2^(b_*) C₄ v²`. -/
theorem truncOrder_example :
    truncOrder 10 100 3 = 10 ∧
    2 ^ 10 * (100 * 3 ^ 2) ≤ 4 ^ (truncOrder 10 100 3) := by
  exact ⟨by decide, four_pow_truncOrder_ge le_rfl⟩

/-- Combined error theorem applied to one long direction (`Q = 101/100`, `k = 10`) and one
shifted cell (`Y = 100`, `H = 2`) with `b_* = 10`. -/
theorem combined_example :
    let T := truncOrder 10 (C4 1 1 1 1 1) 1
    let Sstar : ℚ :=
      (10 : ℚ) * dirSeriesQ (dirArgQ (101 / 100)) T + cellCorrSeriesQ 100 2 T
    let Lstar : ℝ :=
      (10 : ℝ) * Real.log ((101 / 100 : ℚ) : ℝ) + cellCorr 100 2
    |(Sstar : ℝ) - Lstar| ≤ ((2 : ℝ) ^ 10)⁻¹ := by
  have hlog : |Real.log ((101 / 100 : ℚ) : ℝ)| ≤ 1 / 100 := by
    have hpos : (0 : ℝ) < (101 / 100 : ℚ) := by norm_num
    have hge1 : (1 : ℝ) ≤ (101 / 100 : ℚ) := by norm_num
    have hnn : 0 ≤ Real.log ((101 / 100 : ℚ) : ℝ) := Real.log_nonneg hge1
    rw [abs_of_nonneg hnn]
    have hup := Real.log_le_sub_one_of_pos hpos
    push_cast at hup ⊢
    linarith
  have h := total_series_error (ι := Fin 1) (L := univ)
    (m := 1) (d := 1) (D0 := 1) (C0 := 1) (C2 := 1) (bStar := 10) (v := 1)
    (T := truncOrder 10 (C4 1 1 1 1 1) 1)
    (by simp)
    (k := fun _ => 10)
    (Q := fun _ => 101 / 100)
    (fun _ _ => by norm_num)
    (fun _ _ => hlog.trans (by norm_num))
    (fun _ _ => by norm_num; linarith)
    (Y := fun _ => 100)
    (H := fun _ => 2)
    (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)
    le_rfl
  simpa using h

end EntropyFiber.Test.Series
