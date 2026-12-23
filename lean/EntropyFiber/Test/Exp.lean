module

public import EntropyFiber.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

namespace EntropyFiber.Test.Exp

open EntropyFiber.Exp

/-! ## Precision schedule and common denominator -/

theorem precision_constants :
    logPrec 1 0 = 11 ∧ taylorOrder 11 = 96 ∧ radPrec 1 = 10 ∧ gridPrec 1 = 8 := by
  decide

/-- Concrete check of `taylorPoly` vs exact common-denominator integer formula at `S = -1/2, n = 4`. -/
theorem taylor_common_den_check :
    taylorPoly (-1 / 2) 4 = 29 / 48 ∧
    taylorNum (-1) 2 4 = 29 ∧
    taylorDen 2 4 = 48 ∧
    taylorPoly ((-1 : ℚ) / 2) 4 = (taylorNum (-1) 2 4 : ℚ) / (taylorDen 2 4 : ℚ) := by
  refine ⟨by norm_num [taylorPoly, Finset.sum_range_succ],
    by decide, by decide,
    taylorPoly_eq_num_div_den (by norm_num) (by norm_num)⟩

/-- Integer division formulas for dyadic floor and ceil near 0 and 1. -/
theorem dyadic_ediv_checks :
    floorDyadic (-1 / 1024) 8 = -1 / 256 ∧
    ceilDyadic (1 / 1024) 8 = 1 / 256 ∧
    floorDyadic (1 - 1 / 1024) 8 = 255 / 256 ∧
    ceilDyadic (1 + 1 / 1024) 8 = 257 / 256 ∧
    ⌊(-1 / 1024 : ℚ) * (2 : ℚ) ^ 8⌋ = -1 ∧
    ⌈(1 + 1 / 1024 : ℚ) * (2 : ℚ) ^ 8⌉ = 257 := by
  refine ⟨by norm_num [floorDyadic], by norm_num [ceilDyadic],
    by norm_num [floorDyadic], by norm_num [ceilDyadic], ?_, ?_⟩
  · rw [show (-1 / 1024 : ℚ) = mkRat (-1) 1024 by norm_num, floor_mul_two_pow_eq_ediv]; decide
  · rw [show (1 + 1 / 1024 : ℚ) = mkRat 1025 1024 by norm_num, ceil_mul_two_pow_eq_neg_ediv]; decide

/-! ## Near 0: cutoff, negative pre-clip lower endpoint, and clipping to `[0, 1]` -/

/-- Deep negative residual log `L = -12` with `p = 1, K = 0`: cutoff triggers `E = 0`,
outward rounding produces `(-1/256, 1/256)`, and clipping yields `(0, 1/256)` enclosing `exp(-12)`. -/
theorem near_zero_cutoff :
    roundOutward 0 1 = (-1 / 256, 1 / 256) ∧
    expEnclose 1 0 1 (-12) = (0, 1 / 256) ∧
    (0 : ℝ) ≤ Real.exp (-12) ∧ Real.exp (-12) ≤ (1 / 256 : ℚ) ∧
    ((1 / 256 : ℚ) - 0) ≤ 1 / 2 ^ (1 + 4) := by
  have hro : roundOutward 0 1 = (-1 / 256, 1 / 256) := by
    ext <;> norm_num [roundOutward, radPrec, gridPrec, floorDyadic, ceilDyadic]
  have hsc : scaledApprox 1 0 1 (-12) = 0 := by
    simp only [scaledApprox, expApproxProj, logPrec]
    rw [min_eq_left (by norm_num : (-12 : ℚ) ≤ 0), expApprox_of_le_neg (by norm_num)]
    ring
  have hen : expEnclose 1 0 1 (-12) = (0, 1 / 256) := by
    simp only [expEnclose, enclose, hsc, hro, clipUnit]
    ext <;> norm_num
  have hspec := expEnclose_spec 1 0 (Ps := 1) (S := -12) (L := -12)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by
      have : Real.exp (-12) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      norm_num)
  rw [hen] at hspec
  simp only [pow_zero, Rat.cast_one, one_mul] at hspec
  exact ⟨hro, hen, (Real.exp_pos _).le, hspec.2.2.1, hspec.2.2.2.2.1⟩

/-- Near 0 with `K = 2, Ps = 1/4` and positive input error `1/2^13` on `L = -14`. -/
theorem near_zero_with_input_error :
    expEnclose 1 2 (1 / 4) (-14 + 1 / 2 ^ 13) = (0, 1 / 256) ∧
    (0 : ℝ) ≤ 2 ^ 2 * ((1 / 4 : ℚ) : ℝ) * Real.exp (-14) ∧
    2 ^ 2 * ((1 / 4 : ℚ) : ℝ) * Real.exp (-14) ≤ (1 / 256 : ℚ) := by
  have hsc : scaledApprox 1 2 (1 / 4) (-14 + 1 / 2 ^ 13) = 0 := by
    simp only [scaledApprox, expApproxProj, logPrec]
    rw [min_eq_left (by norm_num), expApprox_of_le_neg (by norm_num)]
    ring
  have hen : expEnclose 1 2 (1 / 4) (-14 + 1 / 2 ^ 13) = (0, 1 / 256) := by
    simp only [expEnclose, enclose, hsc, near_zero_cutoff.1, clipUnit]
    ext <;> norm_num
  have hspec := expEnclose_spec 1 2 (Ps := 1 / 4) (S := -14 + 1 / 2 ^ 13) (L := -14)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp only [logPrec]; push_cast; norm_num)
    (by norm_num)
  rw [hen] at hspec
  exact ⟨hen, by positivity, hspec.2.2.1⟩

/-- Slightly negative rational approximation `P = -1/2048` for `z = 0` clips cleanly to `lo = 0`
while retaining `0` in the interval. -/
theorem near_zero_negative_center :
    let lh := enclose (-1 / 2048) 1
    lh.1 = 0 ∧ (lh.1 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
    lh.2 - lh.1 ≤ 1 / 2 ^ (1 + 4) := by
  have hspec := enclose_spec (P := -1 / 2048) (p := 1) (z := 0)
    (by norm_num) (by norm_num) (by simp only [radPrec]; norm_num)
  have hlo : (enclose (-1 / 2048) 1).1 = 0 := by
    dsimp only [enclose, clipUnit, roundOutward]
    apply max_eq_left
    exact (floorDyadic_le _ _).trans (by norm_num [radPrec])
  exact ⟨hlo, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩

/-! ## Near 1: projection of positive input error, upper endpoint clipping, and `K > 0` -/

/-- Exact tied mode (`L = 0, Ps = 1, K = 0`) with positive input error `S = 1/2048`:
projection gives `S' = 0`, `E = 1`, outward rounding gives `(255/256, 257/256)`,
and clipping yields `(255/256, 1)` enclosing `1`. -/
theorem near_one_exact_mode :
    roundOutward 1 1 = (255 / 256, 257 / 256) ∧
    expEnclose 1 0 1 (1 / 2048) = (255 / 256, 1) ∧
    ((255 / 256 : ℚ) : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (1 : ℚ) ∧
    ((1 : ℚ) - 255 / 256) ≤ 1 / 2 ^ (1 + 4) := by
  have hro : roundOutward 1 1 = (255 / 256, 257 / 256) := by
    ext <;> norm_num [roundOutward, radPrec, gridPrec, floorDyadic, ceilDyadic]
  have hsc : scaledApprox 1 0 1 (1 / 2048) = 1 := by
    simp only [scaledApprox, logPrec]
    rw [expApproxProj_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  have hen : expEnclose 1 0 1 (1 / 2048) = (255 / 256, 1) := by
    simp only [expEnclose, enclose, hsc, hro, clipUnit]
    ext <;> norm_num
  have hspec := expEnclose_spec 1 0 (Ps := 1) (S := 1 / 2048) (L := 0)
    (by norm_num) (by norm_num) le_rfl
    (by simp only [logPrec]; norm_num)
    (by norm_num)
  rw [hen] at hspec
  refine ⟨hro, hen, ?_, ?_, hspec.2.2.2.2.1⟩
  · simpa using hspec.2.1
  · simp

/-- `L = -1/4096` near `0` with sign-crossing input error `S = 1/4096` (`|S - L| = 1/2048 = 2^(-11)`). -/
theorem near_one_sign_crossing :
    expEnclose 1 0 1 (1 / 4096) = (255 / 256, 1) ∧
    ((255 / 256 : ℚ) : ℝ) ≤ Real.exp (-1 / 4096) ∧
    Real.exp (-1 / 4096) ≤ (1 : ℚ) := by
  have hsc : scaledApprox 1 0 1 (1 / 4096) = 1 := by
    simp only [scaledApprox, logPrec]
    rw [expApproxProj_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  have hen : expEnclose 1 0 1 (1 / 4096) = (255 / 256, 1) := by
    simp only [expEnclose, enclose, hsc, near_one_exact_mode.1, clipUnit]
    ext <;> norm_num
  have hspec := expEnclose_spec 1 0 (Ps := 1) (S := 1 / 4096) (L := -1 / 4096)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp only [logPrec]; norm_num)
    (by norm_num)
  rw [hen] at hspec
  refine ⟨hen, ?_, ?_⟩
  · simpa using hspec.2.1
  · simpa using hspec.2.2.1

/-- `K = 3, Ps = 1/8` with `L = -1/32768` near `0` and `S = 0`:
`2^K * Ps * exp(L) = exp(-1/32768)` is enclosed in `(255/256, 1)`. -/
theorem near_one_scaled_K :
    expEnclose 1 3 (1 / 8) 0 = (255 / 256, 1) ∧
    ((255 / 256 : ℚ) : ℝ) ≤ 2 ^ 3 * ((1 / 8 : ℚ) : ℝ) * Real.exp (-1 / 32768) ∧
    2 ^ 3 * ((1 / 8 : ℚ) : ℝ) * Real.exp (-1 / 32768) ≤ (1 : ℚ) := by
  have hsc : scaledApprox 1 3 (1 / 8) 0 = 1 := by
    simp only [scaledApprox, logPrec]
    rw [expApproxProj_of_nonneg le_rfl (by norm_num)]
    norm_num
  have hen : expEnclose 1 3 (1 / 8) 0 = (255 / 256, 1) := by
    simp only [expEnclose, enclose, hsc, near_one_exact_mode.1, clipUnit]
    ext <;> norm_num
  have hspec := expEnclose_spec 1 3 (Ps := 1 / 8) (S := 0) (L := -1 / 32768)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp only [logPrec]; norm_num)
    (by norm_num)
  rw [hen] at hspec
  exact ⟨hen, hspec.2.1, hspec.2.2.1⟩

/-- Interior point `L = -1/2, S = -1/2` (non-cutoff Taylor branch):
full enclosure, width, and dyadic grid properties hold. -/
theorem interior_taylor_branch :
    let lh := expEnclose 1 0 1 (-1 / 2)
    0 ≤ lh.1 ∧ (lh.1 : ℝ) ≤ Real.exp (-1 / 2) ∧ Real.exp (-1 / 2) ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
    lh.2 - lh.1 ≤ 1 / 2 ^ (1 + 4) ∧
    (∃ a : ℤ, lh.1 = (a : ℚ) / 2 ^ 8) ∧
    (∃ b : ℤ, lh.2 = (b : ℚ) / 2 ^ 8) := by
  have hspec := expEnclose_spec 1 0 (Ps := 1) (S := -1 / 2) (L := -1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num)
  simpa [gridPrec] using hspec

end EntropyFiber.Test.Exp
