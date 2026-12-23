module
public import EntropyFiber.Contracts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Logarithmic series and power sums (main.pdf, Sections 13.12–13.17, 13.20)

Rational series approximations for directional logarithms and per-cell nonlinear factorial
corrections, avoiding any loop proportional to the displacement distance.

- Sections 13.12–13.13: Directional log series `2 ∑_{l<T} z^(2l+1)/(2l+1)` with `z = (Q-1)/(Q+1)`,
  remainder bound `2 |z|^(2T+1)/(1 - |z|^2)`, weighted bound `2 M 16^(-T)`, explicit common
  denominator `B^(2T-1) ∏_{l<T} (2l+1)`, bit-length bounds, operation count, and guard digits.
- Section 13.14: Nonlinear expansion of `log(1 + x)` with remainder `≤ 2 |x|^(T+1)` and per-cell
  correction approximation via power sums `S_l(n) = ∑_{s=1}^n s^l`.
- Sections 13.15–13.16: Telescoping binomial recurrence for `S_l(n)` at binary arguments `n`,
  exact divisibility, `O(T^2)`-operation table algorithm `powerSumFast` independent of `n`,
  bit-length bounds, and cell common denominator `T! Y^T`.
- Section 13.17: Truncation order `T = O(b_* + log(C₄ v² + 1))` and combined error `≤ 2^(-b_*)`.
-/

@[expose] public section
namespace EntropyFiber.Series
open Finset

/-! ## Bit-length helper lemmas -/

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.size_le]
  have h1 : a < 2 ^ a.size := Nat.lt_size_self a
  have h2 : b < 2 ^ b.size := Nat.lt_size_self b
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt h1 h2

theorem size_pow_le (a n : ℕ) : (a ^ n).size ≤ n * a.size + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases ha : a = 0
    · simp [ha]
    rw [Nat.size_le]
    have h : a < 2 ^ a.size := Nat.lt_size_self a
    calc a ^ (k + 1) < (2 ^ a.size) ^ (k + 1) := Nat.pow_lt_pow_left h (Nat.succ_ne_zero k)
      _ = 2 ^ ((k + 1) * a.size) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ ((k + 1) * a.size + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)

theorem size_pow_le_of_pos {a n : ℕ} (hn : 0 < n) : (a ^ n).size ≤ n * a.size := by
  rw [Nat.size_le]
  have h : a < 2 ^ a.size := Nat.lt_size_self a
  calc a ^ n < (2 ^ a.size) ^ n := Nat.pow_lt_pow_left h hn.ne'
    _ = 2 ^ (n * a.size) := by rw [← pow_mul, Nat.mul_comm]

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max a.size b.size :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ, Nat.mul_two]
  omega

theorem size_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i).size ≤ (∑ i ∈ s, (f i).size) + 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    by_cases hs : s.Nonempty
    · have := size_mul_le (f a) (∏ i ∈ s, f i)
      omega
    · simp only [not_nonempty_iff_eq_empty.mp hs, prod_empty, mul_one, sum_empty, add_zero]
      omega

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le_size h

theorem size_factorial_le (T : ℕ) : T.factorial.size ≤ T * T.size + 1 := by
  calc T.factorial.size ≤ (T ^ T).size := size_le_of_le (Nat.factorial_le_pow T)
    _ ≤ T * T.size + 1 := size_pow_le T T

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-! ## Section 13.12: Rational series for the directional logarithm -/

/-- Transformed argument `z = (Q - 1) / (Q + 1)` over `ℚ`. -/
def dirArgQ (Q : ℚ) : ℚ := (Q - 1) / (Q + 1)

/-- Transformed argument `z = (Q - 1) / (Q + 1)` over `ℝ`. -/
noncomputable def dirArg (Q : ℝ) : ℝ := (Q - 1) / (Q + 1)

theorem dirArgQ_cast (Q : ℚ) : (dirArgQ Q : ℝ) = dirArg (Q : ℝ) := by
  simp [dirArgQ, dirArg]

/-- Rational partial sum `2 ∑_{l < T} z^(2l+1) / (2l+1)`. -/
def dirSeriesQ (z : ℚ) (T : ℕ) : ℚ :=
  2 * ∑ l ∈ range T, z ^ (2 * l + 1) / (2 * l + 1 : ℚ)

/-- Real partial sum `2 ∑_{l < T} z^(2l+1) / (2l+1)`. -/
noncomputable def dirSeries (z : ℝ) (T : ℕ) : ℝ :=
  2 * ∑ l ∈ range T, z ^ (2 * l + 1) / (2 * l + 1 : ℝ)

theorem dirSeriesQ_cast (z : ℚ) (T : ℕ) : (dirSeriesQ z T : ℝ) = dirSeries (z : ℝ) T := by
  simp [dirSeriesQ, dirSeries]

@[simp] theorem dirArg_one : dirArg 1 = 0 := by simp [dirArg]
@[simp] theorem dirArgQ_one : dirArgQ 1 = 0 := by simp [dirArgQ]
@[simp] theorem dirSeries_zero (T : ℕ) : dirSeries 0 T = 0 := by simp [dirSeries]
@[simp] theorem dirSeriesQ_zero (T : ℕ) : dirSeriesQ 0 T = 0 := by simp [dirSeriesQ]

section Analysis
noncomputable section

/-- `tanh t ≤ t` for `0 ≤ t`, proved via `g(t) = t (e^t + e^(-t)) - (e^t - e^(-t))`. -/
private theorem exp_sub_le_mul_exp_add {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - Real.exp (-t) ≤ t * (Real.exp t + Real.exp (-t)) := by
  set g : ℝ → ℝ := fun x => x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x))
  have hg_deriv : ∀ x, HasDerivAt g (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
      have h : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      convert h using 1
      ring
    have h2 : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp x + -Real.exp (-x)) x :=
      (Real.hasDerivAt_exp x).add h1
    have h3 : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) (Real.exp x - -Real.exp (-x)) x :=
      (Real.hasDerivAt_exp x).sub h1
    have h4 : HasDerivAt (fun y => y * (Real.exp y + Real.exp (-y)))
        (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x + -Real.exp (-x))) x :=
      (hasDerivAt_id x).mul h2
    convert h4.sub h3 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hg_deriv x).deriv]
      have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg hx.le (sub_nonneg.mpr hexp)
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [g, zero_mul, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- For `Q > 0`, `|(Q - 1) / (Q + 1)| ≤ |log Q| / 2`. -/
theorem abs_dirArg_le_half_abs_log {Q : ℝ} (hQ : 0 < Q) :
    |dirArg Q| ≤ |Real.log Q| / 2 := by
  set t := Real.log Q / 2 with ht_def
  have hQeq : Q = Real.exp (2 * t) := by
    rw [ht_def, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log hQ]
  have hz : dirArg Q = (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := by
    rw [dirArg, hQeq]
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hpos2 : 0 < Real.exp (2 * t) + 1 := by positivity
    have hpos3 : 0 < Real.exp t + Real.exp (-t) := by positivity
    rw [div_eq_div_iff hpos2.ne' hpos3.ne']
    have e1 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [two_mul, Real.exp_add]
    have e2 : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [e1]
    linear_combination 2 * Real.exp t * e2
  have hden : 0 < Real.exp t + Real.exp (-t) := by positivity
  have habs_t : |t| = |Real.log Q| / 2 := by
    rw [ht_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← habs_t, hz, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  rcases le_or_gt 0 t with ht | ht
  · have hnn : 0 ≤ Real.exp t - Real.exp (-t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonneg hnn, abs_of_nonneg ht]
    exact exp_sub_le_mul_exp_add ht
  · have hpos_nt : 0 ≤ -t := by linarith
    have hnp : Real.exp t - Real.exp (-t) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonpos hnp, abs_of_neg ht]
    have h := exp_sub_le_mul_exp_add hpos_nt
    rw [neg_neg] at h
    linarith

/-- If `Q > 0` and `|log Q| ≤ 1/2`, then `|dirArg Q| ≤ 1/4`. -/
theorem abs_dirArg_le_quarter {Q : ℝ} (hQ : 0 < Q) (hlog : |Real.log Q| ≤ 1 / 2) :
    |dirArg Q| ≤ 1 / 4 := by
  linarith [abs_dirArg_le_half_abs_log hQ]

/-- Exact remainder bound for the directional log series (Section 13.12):
for `Q > 0` and `z = (Q - 1)/(Q + 1)`, `|log Q - dirSeries z T| ≤ 2 |z|^(2T+1) / (1 - |z|^2)`. -/
theorem dirSeries_error {Q : ℝ} (hQ : 0 < Q) (T : ℕ) :
    |Real.log Q - dirSeries (dirArg Q) T| ≤
      2 * |dirArg Q| ^ (2 * T + 1) / (1 - |dirArg Q| ^ 2) := by
  set z := dirArg Q with hz_def
  have hz_lt : |z| < 1 := by
    rw [hz_def, dirArg, abs_div, abs_of_pos (by linarith : 0 < Q + 1),
      div_lt_one (by linarith : 0 < Q + 1), abs_lt]
    constructor <;> linarith
  have hQ_eq : Q = (1 + z) / (1 - z) := by
    rw [hz_def, dirArg]
    have h1 : Q + 1 ≠ 0 := by linarith
    field_simp
    ring
  set f : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - dirSeries u T
  have hf0 : f 0 = 0 := by simp [f, dirSeries]
  have hfz : f z = Real.log Q - dirSeries z T := by
    have h1 : 0 < 1 + z := by linarith [neg_abs_le z]
    have h2 : 0 < 1 - z := by linarith [le_abs_self z]
    simp only [f]
    rw [← Real.log_div h1.ne' h2.ne', ← hQ_eq]
  have hf_deriv : ∀ u, |u| < 1 → HasDerivAt f (2 * u ^ (2 * T) / (1 - u ^ 2)) u := by
    intro u hu
    have h1 : 1 + u ≠ 0 := by linarith [neg_abs_le u]
    have h2 : 1 - u ≠ 0 := by linarith [le_abs_self u]
    have h12 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]
      exact mul_ne_zero h2 h1
    have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1
    have hd2 : HasDerivAt (fun y => Real.log (1 - y)) (-(1 / (1 - u))) u := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      convert hsub.log h2 using 1
      ring
    have hd_sum : HasDerivAt (fun y => ∑ l ∈ range T, y ^ (2 * l + 1) / (2 * l + 1 : ℝ))
        (∑ l ∈ range T, u ^ (2 * l)) u := by
      have hterm : ∀ l ∈ range T, HasDerivAt (fun y : ℝ => y ^ (2 * l + 1) / (2 * l + 1 : ℝ))
          (u ^ (2 * l)) u := by
        intro l _
        have hpos : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
        have hp := (hasDerivAt_pow (2 * l + 1) u).div_const (2 * (l : ℝ) + 1)
        convert hp using 1
        push_cast
        field_simp
      exact HasDerivAt.fun_sum hterm
    have hd_ser : HasDerivAt (fun y => dirSeries y T) (2 * ∑ l ∈ range T, u ^ (2 * l)) u := by
      simpa [dirSeries] using hd_sum.const_mul 2
    have hgeom : ∑ l ∈ range T, u ^ (2 * l) = (1 - u ^ (2 * T)) / (1 - u ^ 2) := by
      have hpow : ∀ l, u ^ (2 * l) = (u ^ 2) ^ l := fun l => by rw [pow_mul]
      simp_rw [hpow]
      have h12' : u ^ 2 - 1 ≠ 0 := by intro h; exact h12 (by linarith)
      rw [geom_sum_eq (by intro heq; exact h12 (by linarith))]
      rw [← pow_mul]
      field_simp [h12, h12']
      ring
    convert (hd1.sub hd2).sub hd_ser using 1
    rw [hgeom]
    field_simp
    ring
  set C : ℝ := 2 * |z| ^ (2 * T) / (1 - |z| ^ 2)
  have hbound : ∀ u ∈ Set.Icc (-|z|) |z|, ‖deriv f u‖ ≤ C := by
    intro u hu
    have hu_le : |u| ≤ |z| := abs_le.mpr hu
    have hu_lt : |u| < 1 := hu_le.trans_lt hz_lt
    rw [(hf_deriv u hu_lt).deriv, Real.norm_eq_abs, abs_div]
    have hden_z : 0 < 1 - |z| ^ 2 := by nlinarith [abs_nonneg z]
    have hden_u : 0 < 1 - u ^ 2 := by
      have : u ^ 2 ≤ |z| ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
      linarith
    rw [abs_of_pos hden_u, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hnum : 2 * |u| ^ (2 * T) ≤ 2 * |z| ^ (2 * T) := by
      gcongr
    have hden_le : 1 - |z| ^ 2 ≤ 1 - u ^ 2 := by
      have : u ^ 2 ≤ |z| ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
      linarith
    exact div_le_div₀ (by positivity) hnum hden_z hden_le
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Set.Icc (-|z|) |z|) (C := C)
    (fun u hu => (hf_deriv u ((abs_le.mpr hu).trans_lt hz_lt)).differentiableAt)
    hbound (convex_Icc (-|z|) |z|)
    ⟨by linarith [abs_nonneg z], abs_nonneg z⟩
    ⟨neg_abs_le z, le_abs_self z⟩
  rw [hfz, hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |Real.log Q - dirSeries z T| ≤ C * |z| := hmvt
    _ = 2 * |z| ^ (2 * T + 1) / (1 - |z| ^ 2) := by
        simp only [C, pow_succ]
        ring

/-- Weighted remainder bound (Section 13.12): keeping one factor of `|z| ≤ |log Q| / 2` gives
`k |log Q - dirSeries (dirArg Q) T| ≤ 2 M * 16^(-T)` whenever `k |log Q| ≤ M`. -/
theorem dirSeries_weighted_error {Q M : ℝ} (hQ : 0 < Q) (hlog : |Real.log Q| ≤ 1 / 2)
    (k T : ℕ) (hk : (k : ℝ) * |Real.log Q| ≤ M) :
    (k : ℝ) * |Real.log Q - dirSeries (dirArg Q) T| ≤ 2 * M * ((16 : ℝ) ^ T)⁻¹ := by
  set z := dirArg Q
  have hz_log : |z| ≤ |Real.log Q| / 2 := abs_dirArg_le_half_abs_log hQ
  have hz_q : |z| ≤ 1 / 4 := abs_dirArg_le_quarter hQ hlog
  have hden : (15 : ℝ) / 16 ≤ 1 - |z| ^ 2 := by nlinarith [abs_nonneg z]
  have hpow : |z| ^ (2 * T) ≤ ((16 : ℝ) ^ T)⁻¹ := by
    have : |z| ^ (2 * T) = (|z| ^ 2) ^ T := by rw [pow_mul]
    rw [this, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg z]) T
  have herr := dirSeries_error hQ T
  have h1 : 2 * |z| ^ (2 * T + 1) / (1 - |z| ^ 2) ≤
      2 * |Real.log Q| * ((16 : ℝ) ^ T)⁻¹ := by
    rw [pow_succ, div_le_iff₀ (by linarith)]
    calc 2 * (|z| ^ (2 * T) * |z|)
        ≤ 2 * (((16 : ℝ) ^ T)⁻¹ * (|Real.log Q| / 2)) := by gcongr
      _ = |Real.log Q| * ((16 : ℝ) ^ T)⁻¹ := by ring
      _ ≤ 2 * |Real.log Q| * ((16 : ℝ) ^ T)⁻¹ * (1 - |z| ^ 2) := by
          have hnn : 0 ≤ |Real.log Q| * ((16 : ℝ) ^ T)⁻¹ := by positivity
          nlinarith
  calc (k : ℝ) * |Real.log Q - dirSeries z T|
      ≤ (k : ℝ) * (2 * |Real.log Q| * ((16 : ℝ) ^ T)⁻¹) := by
        exact mul_le_mul_of_nonneg_left (herr.trans h1) (Nat.cast_nonneg k)
    _ = 2 * ((k : ℝ) * |Real.log Q|) * ((16 : ℝ) ^ T)⁻¹ := by ring
    _ ≤ 2 * M * ((16 : ℝ) ^ T)⁻¹ := by gcongr

end
end Analysis

/-! ## Section 13.13: Explicit common denominator, integer numerator, guard digits, and ops -/

/-- Product of odd denominators `∏_{l < T} (2l + 1)`. -/
def oddProd (T : ℕ) : ℕ := ∏ l ∈ range T, (2 * l + 1)

theorem oddProd_pos (T : ℕ) : 0 < oddProd T :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem oddProd_dvd {l T : ℕ} (hl : l < T) : (2 * l + 1) ∣ oddProd T :=
  Finset.dvd_prod_of_mem _ (mem_range.mpr hl)

theorem oddProd_le (T : ℕ) : oddProd T ≤ (2 * T) ^ T := by
  calc oddProd T ≤ ∏ _l ∈ range T, (2 * T) :=
        Finset.prod_le_prod fun l hl => by have := mem_range.mp hl; omega
    _ = (2 * T) ^ T := by simp

theorem oddProd_size_le (T : ℕ) : (oddProd T).size ≤ T * (2 * T).size + 1 :=
  (size_le_of_le (oddProd_le T)).trans (size_pow_le (2 * T) T)

/-- Explicit common denominator `B^(2T-1) ∏_{l < T} (2l + 1)` (1 when `T = 0`). -/
def dirDenom (B T : ℕ) : ℕ :=
  if T = 0 then 1 else B ^ (2 * T - 1) * oddProd T

theorem dirDenom_pos {B : ℕ} (hB : 0 < B) (T : ℕ) : 0 < dirDenom B T := by
  unfold dirDenom
  split
  · exact one_pos
  · exact Nat.mul_pos (pow_pos hB _) (oddProd_pos T)

/-- Explicit integer numerator for `dirSeriesQ (A / B) T` over `dirDenom B T`. -/
def dirNum (A : ℤ) (B T : ℕ) : ℤ :=
  if T = 0 then 0
  else 2 * ∑ l ∈ range T,
    A ^ (2 * l + 1) * (B : ℤ) ^ (2 * (T - 1 - l)) * ((oddProd T / (2 * l + 1) : ℕ) : ℤ)

/-- Exact equality between the integer fraction `dirNum / dirDenom` and `dirSeriesQ`. -/
theorem dirNum_div_dirDenom (A : ℤ) {B : ℕ} (hB : 0 < B) (T : ℕ) :
    (dirNum A B T : ℚ) / (dirDenom B T : ℚ) = dirSeriesQ ((A : ℚ) / B) T := by
  by_cases hT : T = 0
  · simp [dirNum, dirDenom, dirSeriesQ, hT]
  simp only [dirNum, dirDenom, dirSeriesQ, ite_eq_right hT]
  have hB0 : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have hodd0 : (oddProd T : ℚ) ≠ 0 := by exact_mod_cast (oddProd_pos T).ne'
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_pow, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [mul_div_assoc, sum_div]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' : l < T := mem_range.mp hl
  have hdvd : (2 * l + 1) ∣ oddProd T := oddProd_dvd hl'
  have hquot : ((oddProd T / (2 * l + 1) : ℕ) : ℚ) = (oddProd T : ℚ) / (2 * l + 1 : ℚ) := by
    have hmul : (oddProd T / (2 * l + 1)) * (2 * l + 1) = oddProd T := Nat.div_mul_cancel hdvd
    have hmulq : ((oddProd T / (2 * l + 1) : ℕ) : ℚ) * (2 * l + 1 : ℚ) = (oddProd T : ℚ) := by
      exact_mod_cast hmul
    exact eq_div_of_mul_eq (by positivity) hmulq
  have hexp : 2 * (T - 1 - l) + (2 * l + 1) = 2 * T - 1 := by omega
  rw [hquot, div_pow]
  have hpow : (B : ℚ) ^ (2 * T - 1) = (B : ℚ) ^ (2 * (T - 1 - l)) * (B : ℚ) ^ (2 * l + 1) := by
    rw [← pow_add, hexp]
  rw [hpow]
  have h2l : (2 * (l : ℚ) + 1) ≠ 0 := by positivity
  field_simp

/-- Multiplying the integer numerator by `k` gives `k * dirSeriesQ (A / B) T` over the same
common denominator `dirDenom B T`. -/
theorem dirNum_mul_div_dirDenom (k : ℕ) (A : ℤ) {B : ℕ} (hB : 0 < B) (T : ℕ) :
    ((k : ℤ) * dirNum A B T : ℚ) / (dirDenom B T : ℚ) =
      (k : ℚ) * dirSeriesQ ((A : ℚ) / B) T := by
  push_cast
  rw [mul_div_assoc, dirNum_div_dirDenom A hB T]

/-- Bit-length bound for `dirDenom B T` (Section 13.13):
`O(T (bits(B) + log(T + 1)))`. -/
theorem dirDenom_size_le (B T : ℕ) :
    (dirDenom B T).size ≤ (2 * T) * B.size + T * (2 * T).size + 2 := by
  unfold dirDenom
  split
  · simp
  · next hT =>
    have h1 := size_mul_le (B ^ (2 * T - 1)) (oddProd T)
    have h2 : (B ^ (2 * T - 1)).size ≤ (2 * T - 1) * B.size + 1 := size_pow_le B (2 * T - 1)
    have h3 : (2 * T - 1) * B.size ≤ (2 * T) * B.size := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h4 := oddProd_size_le T
    omega

/-- Magnitude bound for `dirNum A B T` when `|A| ≤ B`. -/
theorem dirNum_natAbs_le {A : ℤ} {B : ℕ} (hAB : A.natAbs ≤ B) (T : ℕ) :
    (dirNum A B T).natAbs ≤ 2 * T * B ^ (2 * T - 1) * oddProd T := by
  by_cases hT : T = 0
  · simp [dirNum, hT]
  simp only [dirNum, ite_eq_right hT]
  rw [Int.natAbs_mul]
  have h2 : (2 : ℤ).natAbs = 2 := rfl
  rw [h2]
  have hsum : (∑ l ∈ range T, A ^ (2 * l + 1) * (B : ℤ) ^ (2 * (T - 1 - l)) *
      ((oddProd T / (2 * l + 1) : ℕ) : ℤ)).natAbs ≤
      T * (B ^ (2 * T - 1) * oddProd T) := by
    calc (∑ l ∈ range T, A ^ (2 * l + 1) * (B : ℤ) ^ (2 * (T - 1 - l)) *
            ((oddProd T / (2 * l + 1) : ℕ) : ℤ)).natAbs
        ≤ ∑ l ∈ range T, (A ^ (2 * l + 1) * (B : ℤ) ^ (2 * (T - 1 - l)) *
            ((oddProd T / (2 * l + 1) : ℕ) : ℤ)).natAbs := natAbs_sum_le _ _
      _ ≤ ∑ _l ∈ range T, (B ^ (2 * T - 1) * oddProd T) := by
          refine sum_le_sum fun l hl => ?_
          have hl' : l < T := mem_range.mp hl
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
            Int.natAbs_natCast, Int.natAbs_natCast]
          have hexp : 2 * l + 1 + 2 * (T - 1 - l) = 2 * T - 1 := by omega
          calc A.natAbs ^ (2 * l + 1) * B ^ (2 * (T - 1 - l)) * (oddProd T / (2 * l + 1))
              ≤ B ^ (2 * l + 1) * B ^ (2 * (T - 1 - l)) * oddProd T := by
                gcongr
                exact Nat.div_le_self _ _
            _ = B ^ (2 * T - 1) * oddProd T := by rw [← pow_add, hexp]
      _ = T * (B ^ (2 * T - 1) * oddProd T) := by simp
  calc 2 * (∑ l ∈ range T, A ^ (2 * l + 1) * (B : ℤ) ^ (2 * (T - 1 - l)) *
          ((oddProd T / (2 * l + 1) : ℕ) : ℤ)).natAbs
      ≤ 2 * (T * (B ^ (2 * T - 1) * oddProd T)) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * T * B ^ (2 * T - 1) * oddProd T := by ring

/-- Bit-length bound for `dirNum A B T` when `|A| ≤ B`. -/
theorem dirNum_size_le {A : ℤ} {B : ℕ} (hAB : A.natAbs ≤ B) (T : ℕ) :
    (dirNum A B T).natAbs.size ≤ (2 * T).size + (2 * T) * B.size + T * (2 * T).size + 4 := by
  by_cases hT : T = 0
  · simp [dirNum, hT]
  have h1 := size_le_of_le (dirNum_natAbs_le hAB T)
  have h2 := size_mul_le (2 * T * B ^ (2 * T - 1)) (oddProd T)
  have h3 := size_mul_le (2 * T) (B ^ (2 * T - 1))
  have h4 : (B ^ (2 * T - 1)).size ≤ (2 * T - 1) * B.size + 1 := size_pow_le B (2 * T - 1)
  have h5 : (2 * T - 1) * B.size ≤ (2 * T) * B.size := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h6 := oddProd_size_le T
  omega

/-- Guard bits required for a rounded log routine (Section 13.13):
`b_* + ⌈log₂(2d)⌉ + ⌈log₂(k + 1)⌉`. -/
def guardBits (bStar d k : ℕ) : ℕ :=
  bStar + Nat.clog 2 (2 * d) + Nat.clog 2 (k + 1)

/-- Guard-bit sufficiency: an error `≤ 2^(-b)` with `b ≥ guardBits b_* d k` gives weighted
error `k * |err| ≤ 2^(-b_*) / (2d)`. -/
theorem guardBits_sufficient {bStar d k b : ℕ} (hd : 0 < d)
    (hb : guardBits bStar d k ≤ b) {err : ℝ} (herr : |err| ≤ ((2 : ℝ) ^ b)⁻¹) :
    (k : ℝ) * |err| ≤ ((2 : ℝ) ^ bStar)⁻¹ / (2 * d) := by
  have h2d : (2 * d : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (2 * d) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d)
  have hk1 : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
    have : k ≤ k + 1 := Nat.le_succ k
    have h := Nat.le_pow_clog (by norm_num : 1 < 2) (k + 1)
    exact_mod_cast this.trans h
  have hpow_le : (2 : ℝ) ^ (guardBits bStar d k) ≤ (2 : ℝ) ^ b :=
    pow_le_pow_right₀ (by norm_num) hb
  have hprod : (2 : ℝ) ^ bStar * (2 * d) * k ≤ (2 : ℝ) ^ b := by
    calc (2 : ℝ) ^ bStar * (2 * d) * k
        ≤ (2 : ℝ) ^ bStar * (2 : ℝ) ^ Nat.clog 2 (2 * d) * (2 : ℝ) ^ Nat.clog 2 (k + 1) := by
          gcongr
      _ = (2 : ℝ) ^ (guardBits bStar d k) := by
          simp only [guardBits, pow_add]
      _ ≤ (2 : ℝ) ^ b := hpow_le
  have h2d_pos : (0 : ℝ) < 2 * d := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h2bs_pos : (0 : ℝ) < (2 : ℝ) ^ bStar := by positivity
  calc (k : ℝ) * |err| ≤ (k : ℝ) * ((2 : ℝ) ^ b)⁻¹ := by gcongr
    _ = (k : ℝ) / (2 : ℝ) ^ b := by rw [div_eq_mul_inv]
    _ ≤ ((2 : ℝ) ^ bStar)⁻¹ / (2 * d) := by
        rw [div_le_div_iff₀ h2b_pos h2d_pos, ← div_eq_inv_mul]
        rw [le_div_iff₀ h2bs_pos]
        linarith

/-- Operation count for evaluating `dirNum A B T` and `dirDenom B T` by successive squaring /
multiplication (Table 13.1: `O(T²)` integer operations, independent of `k` and displacement). -/
def dirOps (T : ℕ) : ℕ := 6 * T ^ 2 + 4 * T + 2

/-! ## Section 13.14: Nonlinear expansion and cell corrections -/

/-- Truncated Taylor series for `log(1 + x)`: `∑_{l < T} (-1)^l x^(l+1) / (l+1)`. -/
noncomputable def log1pSeries (x : ℝ) (T : ℕ) : ℝ :=
  ∑ l ∈ range T, (-1 : ℝ) ^ l * x ^ (l + 1) / (l + 1 : ℝ)

/-- Per-cell nonlinear correction, definitionally matching `Shift.corr`. -/
noncomputable def cellCorr (Y : ℕ) (H : ℤ) : ℝ :=
  if 0 ≤ H then -∑ l ∈ range H.toNat, Real.log (1 + ((l : ℝ) + 1) / Y)
  else ∑ l ∈ range (-H).toNat, Real.log (1 - (l : ℝ) / Y)

@[simp] theorem cellCorr_zero (Y : ℕ) : cellCorr Y 0 = 0 := by simp [cellCorr]

/-- Power sum `S_l(n) = ∑_{s=1}^n s^l`. Notice `S_0(n) = n` and `S_l(0) = 0` for all `l`. -/
def powerSum (n l : ℕ) : ℕ := ∑ s ∈ range n, (s + 1) ^ l

@[simp] theorem powerSum_zero_left (l : ℕ) : powerSum 0 l = 0 := by simp [powerSum]
@[simp] theorem powerSum_zero_right (n : ℕ) : powerSum n 0 = n := by simp [powerSum]

theorem powerSum_succ_left (n l : ℕ) : powerSum (n + 1) l = powerSum n l + (n + 1) ^ l := by
  simp [powerSum, sum_range_succ]

/-- Truncated rational cell correction (Section 13.14) written in terms of power sums. -/
def cellCorrSeriesQ (Y : ℕ) (H : ℤ) (T : ℕ) : ℚ :=
  if 0 < H then
    ∑ l ∈ range T, (-1 : ℚ) ^ (l + 1) * (powerSum H.toNat (l + 1) : ℚ) /
      ((l + 1 : ℚ) * (Y : ℚ) ^ (l + 1))
  else if H < 0 then
    -∑ l ∈ range T, (powerSum ((-H).toNat - 1) (l + 1) : ℚ) /
      ((l + 1 : ℚ) * (Y : ℚ) ^ (l + 1))
  else 0

@[simp] theorem cellCorrSeriesQ_zero (Y T : ℕ) : cellCorrSeriesQ Y 0 T = 0 := by
  simp [cellCorrSeriesQ]

section NonlinearAnalysis
noncomputable section

/-- Remainder bound for `log(1 + x)` (Section 13.14): for `|x| ≤ 1/2`,
`|log(1 + x) - log1pSeries x T| ≤ 2 |x|^(T+1)`. -/
theorem log1pSeries_error {x : ℝ} (hx : |x| ≤ 1 / 2) (T : ℕ) :
    |Real.log (1 + x) - log1pSeries x T| ≤ 2 * |x| ^ (T + 1) := by
  set f : ℝ → ℝ := fun u => Real.log (1 + u) - log1pSeries u T
  have hf0 : f 0 = 0 := by simp [f, log1pSeries]
  have hf_deriv : ∀ u, |u| ≤ 1 / 2 → HasDerivAt f ((-u) ^ T / (1 + u)) u := by
    intro u hu
    have h1 : 1 + u ≠ 0 := by linarith [neg_abs_le u]
    have hd1 : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1
    have hd_sum : HasDerivAt (fun y => log1pSeries y T)
        (∑ l ∈ range T, (-u) ^ l) u := by
      unfold log1pSeries
      refine HasDerivAt.fun_sum fun l _ => ?_
      have hpos : ((l : ℝ) + 1) ≠ 0 := by positivity
      have hp := ((hasDerivAt_pow (l + 1) u).const_mul ((-1 : ℝ) ^ l)).div_const ((l : ℝ) + 1)
      convert hp using 1
      rw [neg_eq_neg_one_mul, mul_pow]
      push_cast
      field_simp
    have hgeom : ∑ l ∈ range T, (-u) ^ l = (1 - (-u) ^ T) / (1 + u) := by
      rw [geom_sum_eq (by intro h; linarith [neg_abs_le u])]
      have : -u - 1 = -(1 + u) := by ring
      rw [this]
      field_simp
      ring
    convert hd1.sub hd_sum using 1
    rw [hgeom]
    field_simp
    ring
  set C : ℝ := 2 * |x| ^ T
  have hbound : ∀ u ∈ Set.Icc (-|x|) |x|, ‖deriv f u‖ ≤ C := by
    intro u hu
    have hu_le : |u| ≤ |x| := abs_le.mpr hu
    have hu_half : |u| ≤ 1 / 2 := hu_le.trans hx
    rw [(hf_deriv u hu_half).deriv, Real.norm_eq_abs, abs_div, abs_pow, abs_neg]
    have h1 : (1 : ℝ) / 2 ≤ 1 + u := by linarith [neg_abs_le u]
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + u)]
    calc |u| ^ T / (1 + u) ≤ |x| ^ T / (1 / 2) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg u) hu_le T)
            (by norm_num) h1
      _ = 2 * |x| ^ T := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := f) (s := Set.Icc (-|x|) |x|) (C := C)
    (fun u hu => (hf_deriv u ((abs_le.mpr hu).trans hx)).differentiableAt)
    hbound (convex_Icc (-|x|) |x|)
    ⟨by linarith [abs_nonneg x], abs_nonneg x⟩
    ⟨neg_abs_le x, le_abs_self x⟩
  rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |Real.log (1 + x) - log1pSeries x T| ≤ C * |x| := hmvt
    _ = 2 * |x| ^ (T + 1) := by simp only [C, pow_succ]; ring

/-- Rewriting `cellCorrSeriesQ` as a sum of `log1pSeries` over cell steps. -/
private theorem cellCorrSeriesQ_pos_eq {Y : ℕ} {H : ℤ} (hH : 0 < H) (T : ℕ) :
    (cellCorrSeriesQ Y H T : ℝ) =
      -∑ s ∈ range H.toNat, log1pSeries (((s : ℝ) + 1) / Y) T := by
  rw [cellCorrSeriesQ, ite_eq_left hH]
  push_cast
  simp only [log1pSeries, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp only [powerSum, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [div_pow, pow_succ (-1 : ℝ), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

private theorem cellCorrSeriesQ_neg_eq {Y : ℕ} {H : ℤ} (hH : H < 0) (T : ℕ) :
    (cellCorrSeriesQ Y H T : ℝ) =
      ∑ s ∈ range (-H).toNat, log1pSeries (-((s : ℝ) / Y)) T := by
  rw [cellCorrSeriesQ, ite_eq_right (by omega), ite_eq_left hH]
  push_cast
  have ha : 0 < (-H).toNat := by omega
  set a := (-H).toNat
  have hsplit : ∑ s ∈ range a, log1pSeries (-((s : ℝ) / Y)) T =
      ∑ s ∈ range (a - 1), log1pSeries (-(((s : ℝ) + 1) / Y)) T := by
    have ha' : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha', sum_range_succ']
    simp [log1pSeries]
  rw [hsplit]
  simp only [log1pSeries]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [powerSum, Nat.cast_sum, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hneg1 : (-1 : ℝ) ^ l * (-1 : ℝ) ^ (l + 1) = -1 := by
    rw [← pow_add, show l + (l + 1) = 2 * l + 1 by omega, pow_succ, pow_mul]
    norm_num
  rw [neg_eq_neg_one_mul (((s : ℝ) + 1) / Y), mul_pow, div_pow,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  linear_combination ((s : ℝ) + 1) ^ (l + 1) * ((l : ℝ) + 1)⁻¹ * (Y : ℝ)⁻¹ ^ (l + 1) * (-hneg1)

/-- Per-cell truncation error bound (Section 13.14):
for `0 < Y` and `4 |H| ≤ Y`, `|cellCorr Y H - cellCorrSeriesQ Y H T| ≤ 2 (H²/Y) 4^(-T)`. -/
theorem cellCorrSeries_error {Y : ℕ} {H : ℤ} (hY : 0 < Y) (hH : 4 * |(H : ℝ)| ≤ Y) (T : ℕ) :
    |cellCorr Y H - (cellCorrSeriesQ Y H T : ℝ)| ≤
      2 * ((H : ℝ) ^ 2 / Y) * ((4 : ℝ) ^ T)⁻¹ := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hq : |(H : ℝ)| / Y ≤ 1 / 4 := by rw [div_le_iff₀ hY']; linarith
  rcases lt_trichotomy H 0 with hneg | rfl | hpos
  · rw [cellCorr, ite_eq_right (not_le.mpr hneg), cellCorrSeriesQ_neg_eq hneg T, ← sum_sub_distrib]
    have ha_eq : (((-H).toNat : ℕ) : ℝ) = |(H : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast hneg)]
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -H)
    calc |∑ s ∈ range (-H).toNat,
            (Real.log (1 - (s : ℝ) / Y) - log1pSeries (-((s : ℝ) / Y)) T)|
        ≤ ∑ s ∈ range (-H).toNat,
            |Real.log (1 + -((s : ℝ) / Y)) - log1pSeries (-((s : ℝ) / Y)) T| := by
          simpa [sub_eq_add_neg] using abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ range (-H).toNat, 2 * (|(H : ℝ)| / Y) ^ (T + 1) := by
          refine sum_le_sum fun s hs => ?_
          have hs' : (s : ℝ) ≤ |(H : ℝ)| := by
            rw [← ha_eq]; exact_mod_cast (mem_range.mp hs).le
          have harg : |-((s : ℝ) / Y)| ≤ |(H : ℝ)| / Y := by
            rw [abs_neg, abs_of_nonneg (by positivity)]; gcongr
          exact (log1pSeries_error (harg.trans (hq.trans (by norm_num))) T).trans
            (by gcongr)
      _ = |(H : ℝ)| * (2 * (|(H : ℝ)| / Y) ^ (T + 1)) := by
          rw [sum_const, card_range, nsmul_eq_mul, ha_eq]
      _ = 2 * ((H : ℝ) ^ 2 / Y) * (|(H : ℝ)| / Y) ^ T := by
          rw [pow_succ, ← sq_abs (H : ℝ)]; ring
      _ ≤ 2 * ((H : ℝ) ^ 2 / Y) * ((4 : ℝ) ^ T)⁻¹ := by
          rw [← inv_pow]
          gcongr
          simpa [one_div] using hq
  · simp
  · rw [cellCorr, ite_eq_left hpos.le, cellCorrSeriesQ_pos_eq hpos T, neg_sub_neg, abs_sub_comm,
      ← sum_sub_distrib]
    have ha_eq : ((H.toNat : ℕ) : ℝ) = |(H : ℝ)| := by
      rw [abs_of_pos (by exact_mod_cast hpos)]
      exact_mod_cast Int.toNat_of_nonneg hpos.le
    calc |∑ s ∈ range H.toNat,
            (Real.log (1 + ((s : ℝ) + 1) / Y) - log1pSeries (((s : ℝ) + 1) / Y) T)|
        ≤ ∑ s ∈ range H.toNat,
            |Real.log (1 + ((s : ℝ) + 1) / Y) - log1pSeries (((s : ℝ) + 1) / Y) T| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ range H.toNat, 2 * (|(H : ℝ)| / Y) ^ (T + 1) := by
          refine sum_le_sum fun s hs => ?_
          have hs' : (s : ℝ) + 1 ≤ |(H : ℝ)| := by
            rw [← ha_eq]; exact_mod_cast (mem_range.mp hs)
          have harg : |((s : ℝ) + 1) / Y| ≤ |(H : ℝ)| / Y := by
            rw [abs_of_nonneg (by positivity)]; gcongr
          exact (log1pSeries_error (harg.trans (hq.trans (by norm_num))) T).trans
            (by gcongr)
      _ = |(H : ℝ)| * (2 * (|(H : ℝ)| / Y) ^ (T + 1)) := by
          rw [sum_const, card_range, nsmul_eq_mul, ha_eq]
      _ = 2 * ((H : ℝ) ^ 2 / Y) * (|(H : ℝ)| / Y) ^ T := by
          rw [pow_succ, ← sq_abs (H : ℝ)]; ring
      _ ≤ 2 * ((H : ℝ) ^ 2 / Y) * ((4 : ℝ) ^ T)⁻¹ := by
          rw [← inv_pow]
          gcongr
          simpa [one_div] using hq

end
end NonlinearAnalysis

/-! ## Sections 13.15–13.16: Power-sum recurrence at binary arguments, lengths, and ops -/

/-- Telescoping binomial identity (Section 13.15):
`(n + 1)^(l + 1) = 1 + ∑_{j ≤ l} C(l + 1, j) S_j(n)`. -/
theorem powerSum_binomial_identity (n l : ℕ) :
    (n + 1) ^ (l + 1) = 1 + ∑ j ∈ range (l + 1), (l + 1).choose j * powerSum n j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ∑ j ∈ range (l + 1), (l + 1).choose j * powerSum (k + 1) j =
        (∑ j ∈ range (l + 1), (l + 1).choose j * powerSum k j) +
        ∑ j ∈ range (l + 1), (l + 1).choose j * (k + 1) ^ j := by
      simp_rw [powerSum_succ_left, mul_add, sum_add_distrib]
    have hbin : (k + 2) ^ (l + 1) =
        (∑ j ∈ range (l + 1), (l + 1).choose j * (k + 1) ^ j) + (k + 1) ^ (l + 1) := by
      have h := add_pow (k + 1) 1 (l + 1)
      rw [sum_range_succ] at h
      simp only [Nat.cast_id, one_pow, mul_one, Nat.choose_self] at h
      calc (k + 2) ^ (l + 1) = ((k + 1) + 1) ^ (l + 1) := by ring
        _ = (∑ m ∈ range (l + 1), (k + 1) ^ m * (l + 1).choose m) + (k + 1) ^ (l + 1) := h
        _ = (∑ j ∈ range (l + 1), (l + 1).choose j * (k + 1) ^ j) + (k + 1) ^ (l + 1) := by
            congr 1; exact sum_congr rfl fun j _ => Nat.mul_comm _ _
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [hk2]
    omega

/-- Isolated recurrence equation:
`(l + 1) * S_l(n) = (n + 1)^(l + 1) - 1 - ∑_{j < l} C(l + 1, j) S_j(n)`. -/
theorem powerSum_recurrence_mul (n l : ℕ) :
    (l + 1) * powerSum n l =
      (n + 1) ^ (l + 1) - 1 - ∑ j ∈ range l, (l + 1).choose j * powerSum n j := by
  have h := powerSum_binomial_identity n l
  rw [sum_range_succ, Nat.choose_succ_self_right] at h
  omega

/-- Exact divisibility in the power-sum recurrence (Section 13.15). -/
theorem powerSum_recurrence_dvd (n l : ℕ) :
    (l + 1) ∣ ((n + 1) ^ (l + 1) - 1 - ∑ j ∈ range l, (l + 1).choose j * powerSum n j) :=
  ⟨powerSum n l, (powerSum_recurrence_mul n l).symm⟩

/-- Recursive evaluation of `S_l(n)` using only the recurrence in `l` (never looping to `n`). -/
def powerSumRec (n : ℕ) : ℕ → ℕ
  | 0 => n
  | l + 1 =>
      ((n + 1) ^ (l + 2) - 1 -
        (range (l + 1)).attach.sum fun ⟨j, hj⟩ =>
          have : j < l + 1 := mem_range.mp hj
          (l + 2).choose j * powerSumRec n j) / (l + 2)
termination_by l => l

/-- `powerSumRec n l` computes `powerSum n l` without iterating over `0..n`. -/
theorem powerSumRec_eq (n l : ℕ) : powerSumRec n l = powerSum n l := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero => simp [powerSumRec]
    | succ k =>
      simp only [powerSumRec]
      have hcongr : ((range (k + 1)).attach.sum fun ⟨j, _⟩ =>
          (k + 2).choose j * powerSumRec n j) =
          ∑ j ∈ range (k + 1), (k + 2).choose j * powerSum n j := by
        rw [← Finset.sum_attach (s := range (k + 1)) (f := fun j => (k + 2).choose j * powerSum n j)]
        refine sum_congr rfl fun ⟨j, hj⟩ _ => ?_
        dsimp only
        rw [ih j (mem_range.mp hj)]
      rw [hcongr, ← powerSum_recurrence_mul n (k + 1)]
      exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)

/-- Next Pascal row from the current row: `nextRow [C(r,0), …, C(r,r)] = [C(r+1,0), …, C(r+1,r+1)]`.
Takes `r + 1` additions. -/
def nextPascalRow (row : List ℕ) : List ℕ :=
  1 :: List.zipWith (· + ·) row (row.drop 1) ++ [1]

private theorem zipWith_add_eq {r : ℕ} (row : List ℕ)
    (hlen : row.length = r + 1)
    (hget : ∀ j, j < r + 1 → row[j]? = some (r.choose j)) :
    (nextPascalRow row).length = r + 2 ∧
      ∀ j, j < r + 2 → (nextPascalRow row)[j]? = some ((r + 1).choose j) := by
  have hzip_len : (List.zipWith (· + ·) row (row.drop 1)).length = r := by
    simp [hlen]
  have hlen' : (nextPascalRow row).length = r + 2 := by
    simp [nextPascalRow, hlen]
  refine ⟨hlen', fun j hj => ?_⟩
  unfold nextPascalRow
  rw [List.cons_append]
  cases j with
  | zero => simp
  | succ k =>
    rw [List.getElem?_cons_succ]
    by_cases hk : k < r
    · have hk1 : k < (List.zipWith (· + ·) row (row.drop 1)).length := by omega
      rw [List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1, List.getElem_zipWith,
        List.getElem_drop]
      have h1 : row[k]'(by omega) = r.choose k := by
        have := hget k (by omega)
        rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have h2 : row[1 + k]'(by omega) = r.choose (1 + k) := by
        have := hget (1 + k) (by omega)
        rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [h1, h2, Nat.add_comm 1 k, Nat.choose_succ_succ r k, Nat.add_comm]
    · have hkr : k = r := by omega
      subst hkr
      have hge : (List.zipWith (· + ·) row (row.drop 1)).length ≤ k := by omega
      rw [List.getElem?_append_right hge]
      simp [hlen]

/-- Inner dot product `∑_{j < l} row[j] * sums[j]` computed in `l` multiplications and `l` additions. -/
def dotPrefix (row sums : List ℕ) : ℕ :=
  (List.zipWith (· * ·) row sums).foldl (· + ·) 0

private theorem foldl_add_eq_sum (xs : List ℕ) (init : ℕ) :
    xs.foldl (· + ·) init = init + xs.sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

private theorem list_sum_eq_finset_sum (xs : List ℕ) :
    xs.sum = ∑ j ∈ range xs.length, xs[j]?.getD 0 := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.length_cons, sum_range_succ']
    simp [ih, Nat.add_comm]

/-- State of the `O(T²)`-operation power-sum table algorithm:
stores `(l, (n+1)^(l+1), pascalRow (l+1), [S_0(n), …, S_l(n)])`. -/
structure PowerSumState where
  deg : ℕ
  pow : ℕ
  row : List ℕ
  sums : List ℕ

/-- One step of the `O(T²)` power-sum recurrence (Section 13.15–13.16), advancing from degree `l`
to `l + 1` with `O(l)` integer operations and no iteration over `n`. -/
def powerSumStep (n : ℕ) (st : PowerSumState) : PowerSumState :=
  let deg' := st.deg + 1
  let pow' := st.pow * (n + 1)
  let row' := nextPascalRow st.row
  let acc := dotPrefix row' st.sums
  let s := (pow' - 1 - acc) / (deg' + 1)
  ⟨deg', pow', row', st.sums ++ [s]⟩

/-- Computes `[S_0(n), S_1(n), …, S_T(n)]` in `O(T²)` integer operations, independent of `n`. -/
def powerSumFast (n T : ℕ) : List ℕ :=
  let init : PowerSumState := ⟨0, n + 1, [1, 1], [n]⟩
  ((powerSumStep n)^[T] init).sums

private def PowerSumInv (n : ℕ) (st : PowerSumState) : Prop :=
  st.pow = (n + 1) ^ (st.deg + 1) ∧
  st.row.length = st.deg + 2 ∧
  (∀ j, j < st.deg + 2 → st.row[j]? = some ((st.deg + 1).choose j)) ∧
  st.sums.length = st.deg + 1 ∧
  (∀ j, j < st.deg + 1 → st.sums[j]? = some (powerSum n j))

private theorem powerSumStep_inv (n : ℕ) {st : PowerSumState} (h : PowerSumInv n st) :
    PowerSumInv n (powerSumStep n st) ∧ (powerSumStep n st).deg = st.deg + 1 := by
  rcases h with ⟨hpow, hrlen, hrget, hslen, hsget⟩
  have hrow := zipWith_add_eq (r := st.deg + 1) st.row hrlen hrget
  have hpow' : st.pow * (n + 1) = (n + 1) ^ (st.deg + 2) := by
    rw [hpow, ← pow_succ]
  have hacc : dotPrefix (nextPascalRow st.row) st.sums =
      ∑ j ∈ range (st.deg + 1), (st.deg + 2).choose j * powerSum n j := by
    unfold dotPrefix
    rw [foldl_add_eq_sum, zero_add, list_sum_eq_finset_sum]
    have hlen : (List.zipWith (· * ·) (nextPascalRow st.row) st.sums).length = st.deg + 1 := by
      simp [hrow.1, hslen]
    rw [hlen]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j < st.deg + 1 := mem_range.mp hj
    have hlt : j < (List.zipWith (· * ·) (nextPascalRow st.row) st.sums).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_zipWith]
    have h1 : (nextPascalRow st.row)[j]'(by omega) = (st.deg + 2).choose j := by
      have := hrow.2 j (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    have h2 : st.sums[j]'(by omega) = powerSum n j := by
      have := hsget j hj'
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [h1, h2]
  have hs_eq : (st.pow * (n + 1) - 1 - dotPrefix (nextPascalRow st.row) st.sums) /
      (st.deg + 1 + 1) = powerSum n (st.deg + 1) := by
    rw [hpow', hacc, ← powerSum_recurrence_mul n (st.deg + 1)]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)
  refine ⟨⟨hpow', hrow.1, hrow.2, by simp [powerSumStep, hslen], fun j hj => ?_⟩, rfl⟩
  simp only [powerSumStep] at hj ⊢
  by_cases hjl : j < st.deg + 1
  · rw [List.getElem?_append_left (by omega)]
    exact hsget j hjl
  · have hjeq : j = st.deg + 1 := by omega
    subst hjeq
    rw [List.getElem?_append_right (by omega)]
    simp [hslen, hs_eq]

private theorem powerSumFast_inv (n T : ℕ) :
    PowerSumInv n ((powerSumStep n)^[T] ⟨0, n + 1, [1, 1], [n]⟩) ∧
    ((powerSumStep n)^[T] ⟨0, n + 1, [1, 1], [n]⟩).deg = T := by
  induction T with
  | zero =>
    refine ⟨⟨by simp, rfl, fun j hj => ?_, rfl, fun j hj => ?_⟩, rfl⟩
    · change j < 2 at hj
      interval_cases j <;> rfl
    · change j < 1 at hj
      interval_cases j
      simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have ⟨hinv, hdeg⟩ := powerSumStep_inv n ih.1
    exact ⟨hinv, by rw [hdeg, ih.2]⟩

/-- Length of `powerSumFast n T` is `T + 1`. -/
theorem powerSumFast_length (n T : ℕ) : (powerSumFast n T).length = T + 1 := by
  have ⟨hinv, hdeg⟩ := powerSumFast_inv n T
  simpa [powerSumFast, hdeg] using hinv.2.2.2.1

/-- `powerSumFast n T` agrees with `powerSum n l` at every `l ≤ T`. -/
theorem powerSumFast_get (n T l : ℕ) (hl : l ≤ T) :
    (powerSumFast n T)[l]'(by rw [powerSumFast_length]; omega) = powerSum n l := by
  have ⟨hinv, hdeg⟩ := powerSumFast_inv n T
  have h := hinv.2.2.2.2 l (by omega)
  change (powerSumFast n T)[l]? = some (powerSum n l) at h
  rw [List.getElem?_eq_getElem (by rw [powerSumFast_length]; omega)] at h
  exact Option.some.inj h

/-- Exact operation count of `powerSumFast n T`:
at step `d = 1..T`, Pascal row uses `d` additions, power update uses `1` multiplication,
dot product uses `d` multiplications and `d` additions, plus `2` subtractions and `1` division,
for `3d + 4` operations per step, totaling `O(T²)` independent of `n`. -/
def powerSumOps (T : ℕ) : ℕ := ∑ d ∈ range T, (3 * (d + 1) + 4)

theorem powerSumOps_le (T : ℕ) : powerSumOps T ≤ 4 * T ^ 2 + 4 * T := by
  induction T with
  | zero => simp [powerSumOps]
  | succ k ih =>
    rw [powerSumOps, sum_range_succ] at *
    nlinarith

/-- Section 13.16 magnitude bound: `0 ≤ S_l(n) ≤ n^(l + 1)`. -/
theorem powerSum_le (n l : ℕ) : powerSum n l ≤ n ^ (l + 1) := by
  calc powerSum n l = ∑ s ∈ range n, (s + 1) ^ l := rfl
    _ ≤ ∑ _s ∈ range n, n ^ l := sum_le_sum fun s hs =>
        Nat.pow_le_pow_left (mem_range.mp hs) l
    _ = n * n ^ l := by simp
    _ = n ^ (l + 1) := by rw [pow_succ']

/-- Binomial coefficient bound `C(l + 1, j) ≤ 2^(l + 1)` (Section 13.16). -/
theorem choose_le_two_pow (l j : ℕ) : (l + 1).choose j ≤ 2 ^ (l + 1) := by
  by_cases hj : j ≤ l + 1
  · calc (l + 1).choose j ≤ ∑ i ∈ range (l + 2), (l + 1).choose i :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
      _ = 2 ^ (l + 1) := Nat.sum_range_choose (l + 1)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Every intermediate power, partial sum, and output `S_l(n)` in the recurrence for `l ≤ T`
is at most `(n + 1)^(T + 1)` (Section 13.16). -/
theorem powerSum_intermediates_le (n l T : ℕ) (hl : l ≤ T) :
    powerSum n l ≤ (n + 1) ^ (T + 1) ∧
    (n + 1) ^ (l + 1) ≤ (n + 1) ^ (T + 1) ∧
    (∑ j ∈ range l, (l + 1).choose j * powerSum n j) ≤ (n + 1) ^ (T + 1) := by
  have hpow : (n + 1) ^ (l + 1) ≤ (n + 1) ^ (T + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hs : powerSum n l ≤ (n + 1) ^ (T + 1) :=
    (powerSum_le n l).trans ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans hpow)
  have hpart : ∑ j ∈ range l, (l + 1).choose j * powerSum n j ≤ (n + 1) ^ (l + 1) := by
    have h := powerSum_binomial_identity n l
    rw [sum_range_succ] at h
    omega
  exact ⟨hs, hpow, hpart.trans hpow⟩

/-- Bit-length bound for every intermediate integer in `powerSumFast n T` (Section 13.16):
at most `(T + 1) * (n.size + 1)`. -/
theorem powerSum_bitLength_le (n T : ℕ) :
    ((n + 1) ^ (T + 1)).size ≤ (T + 1) * (n.size + 1) := by
  have h1 : ((n + 1) ^ (T + 1)).size ≤ (T + 1) * (n + 1).size :=
    size_pow_le_of_pos (Nat.succ_pos T)
  have h2 : (n + 1).size ≤ n.size + 1 := by
    have := size_add_le n 1
    simp at this
    by_cases hn : n = 0
    · simp [hn]
    · have : 1 ≤ n.size := Nat.pos_of_ne_zero (mt Nat.size_eq_zero.mp hn)
      omega
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-! ## Section 13.16: Cell correction common denominator, integer numerator, and ops -/

/-- Explicit common denominator `T! * Y^T` for the cell correction (Section 13.16). -/
def cellDenom (Y T : ℕ) : ℕ := T.factorial * Y ^ T

theorem cellDenom_pos {Y : ℕ} (hY : 0 < Y) (T : ℕ) : 0 < cellDenom Y T :=
  Nat.mul_pos (Nat.factorial_pos T) (pow_pos hY T)

/-- Every term denominator `(l + 1) * Y^(l + 1)` for `l < T` divides `cellDenom Y T`. -/
theorem cellDenom_dvd (Y : ℕ) {l T : ℕ} (hl : l < T) :
    (l + 1) * Y ^ (l + 1) ∣ cellDenom Y T :=
  Nat.mul_dvd_mul (Nat.dvd_factorial (Nat.succ_pos l) hl) (Nat.pow_dvd_pow Y hl)

/-- Integer numerator of the cell correction over `cellDenom Y T`, computed via `powerSumFast`
so no loop is proportional to `|H|`. -/
def cellNum (Y : ℕ) (H : ℤ) (T : ℕ) : ℤ :=
  if 0 < H then
    ∑ l ∈ range T, (-1 : ℤ) ^ (l + 1) * (((powerSumFast H.toNat T)[l + 1]?.getD 0 : ℕ) : ℤ) *
      ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)
  else if H < 0 then
    -∑ l ∈ range T, (((powerSumFast ((-H).toNat - 1) T)[l + 1]?.getD 0 : ℕ) : ℤ) *
      ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)
  else 0

@[simp] theorem cellNum_zero (Y T : ℕ) : cellNum Y 0 T = 0 := by simp [cellNum]

/-- Exact equality between the integer fraction `cellNum / cellDenom` and `cellCorrSeriesQ`. -/
theorem cellNum_div_cellDenom {Y : ℕ} (hY : 0 < Y) (H : ℤ) (T : ℕ) :
    (cellNum Y H T : ℚ) / (cellDenom Y T : ℚ) = cellCorrSeriesQ Y H T := by
  have hY0 : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  have hfac0 : (T.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos T).ne'
  have hterm : ∀ (n l : ℕ), l < T →
      (((powerSumFast n T)[l + 1]?.getD 0 : ℕ) : ℚ) *
        ((T.factorial / (l + 1) : ℕ) : ℚ) * (Y : ℚ) ^ (T - 1 - l) /
        ((T.factorial : ℚ) * (Y : ℚ) ^ T) =
      (powerSum n (l + 1) : ℚ) / ((l + 1 : ℚ) * (Y : ℚ) ^ (l + 1)) := by
    intro n l hl
    have hget : (powerSumFast n T)[l + 1]?.getD 0 = powerSum n (l + 1) := by
      have hlt : l + 1 < (powerSumFast n T).length := by rw [powerSumFast_length]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, powerSumFast_get n T (l + 1) hl]
    rw [hget]
    have hdvd : (l + 1) ∣ T.factorial := Nat.dvd_factorial (Nat.succ_pos l) hl
    have hquot : ((T.factorial / (l + 1) : ℕ) : ℚ) = (T.factorial : ℚ) / (l + 1 : ℚ) := by
      have hmul : (T.factorial / (l + 1)) * (l + 1) = T.factorial := Nat.div_mul_cancel hdvd
      have hmulq : ((T.factorial / (l + 1) : ℕ) : ℚ) * (l + 1 : ℚ) = (T.factorial : ℚ) := by
        exact_mod_cast hmul
      exact eq_div_of_mul_eq (by positivity) hmulq
    have hexp : T - 1 - l + (l + 1) = T := by omega
    have hpow : (Y : ℚ) ^ T = (Y : ℚ) ^ (T - 1 - l) * (Y : ℚ) ^ (l + 1) := by
      rw [← pow_add, hexp]
    rw [hquot, hpow]
    have hl1 : ((l : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  unfold cellNum cellCorrSeriesQ cellDenom
  split_ifs with hpos hneg
  · simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
    rw [sum_div]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l < T := mem_range.mp hl
    have h := hterm H.toNat l hl'
    calc (-1 : ℚ) ^ (l + 1) * (((powerSumFast H.toNat T)[l + 1]?.getD 0 : ℕ) : ℚ) *
            ((T.factorial / (l + 1) : ℕ) : ℚ) * (Y : ℚ) ^ (T - 1 - l) /
            ((T.factorial : ℚ) * (Y : ℚ) ^ T)
        = (-1 : ℚ) ^ (l + 1) * ((((powerSumFast H.toNat T)[l + 1]?.getD 0 : ℕ) : ℚ) *
            ((T.factorial / (l + 1) : ℕ) : ℚ) * (Y : ℚ) ^ (T - 1 - l) /
            ((T.factorial : ℚ) * (Y : ℚ) ^ T)) := by ring
      _ = (-1 : ℚ) ^ (l + 1) * ((powerSum H.toNat (l + 1) : ℚ) /
            ((l + 1 : ℚ) * (Y : ℚ) ^ (l + 1))) := by rw [h]
      _ = (-1 : ℚ) ^ (l + 1) * (powerSum H.toNat (l + 1) : ℚ) /
            ((l + 1 : ℚ) * (Y : ℚ) ^ (l + 1)) := by ring
  · simp only [Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow]
    rw [neg_div, sum_div]
    congr 1
    refine sum_congr rfl fun l hl => hterm ((-H).toNat - 1) l (mem_range.mp hl)
  · simp

/-- Bit-length bound for `cellDenom Y T` (Section 13.16): `O(T (log(T + 1) + bits(Y)))`. -/
theorem cellDenom_size_le (Y T : ℕ) :
    (cellDenom Y T).size ≤ T * T.size + T * Y.size + 2 := by
  unfold cellDenom
  have h1 := size_mul_le T.factorial (Y ^ T)
  have h2 := size_factorial_le T
  have h3 := size_pow_le Y T
  omega

/-- Magnitude bound for `cellNum Y H T` when `|H| ≤ Y`. -/
theorem cellNum_natAbs_le {Y : ℕ} {H : ℤ} (hHY : H.natAbs ≤ Y) (T : ℕ) :
    (cellNum Y H T).natAbs ≤ T * T.factorial * Y ^ (T + 1) := by
  have hterm : ∀ (n l : ℕ), n ≤ Y → l < T →
      ((powerSumFast n T)[l + 1]?.getD 0) * (T.factorial / (l + 1)) * Y ^ (T - 1 - l) ≤
      T.factorial * Y ^ (T + 1) := by
    intro n l hn hl
    have hget : (powerSumFast n T)[l + 1]?.getD 0 = powerSum n (l + 1) := by
      have hlt : l + 1 < (powerSumFast n T).length := by rw [powerSumFast_length]; omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, powerSumFast_get n T (l + 1) hl]
    rw [hget]
    have hps : powerSum n (l + 1) ≤ Y ^ (l + 2) :=
      (powerSum_le n (l + 1)).trans (Nat.pow_le_pow_left hn _)
    have hfac : T.factorial / (l + 1) ≤ T.factorial := Nat.div_le_self _ _
    have hexp : l + 2 + (T - 1 - l) = T + 1 := by omega
    calc powerSum n (l + 1) * (T.factorial / (l + 1)) * Y ^ (T - 1 - l)
        ≤ Y ^ (l + 2) * T.factorial * Y ^ (T - 1 - l) := by gcongr
      _ = T.factorial * (Y ^ (l + 2) * Y ^ (T - 1 - l)) := by ring
      _ = T.factorial * Y ^ (T + 1) := by rw [← pow_add, hexp]
  unfold cellNum
  split_ifs with hpos hneg
  · have hn : H.toNat ≤ Y := by omega
    calc (∑ l ∈ range T, (-1 : ℤ) ^ (l + 1) *
            (((powerSumFast H.toNat T)[l + 1]?.getD 0 : ℕ) : ℤ) *
            ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)).natAbs
        ≤ ∑ l ∈ range T, ((-1 : ℤ) ^ (l + 1) *
            (((powerSumFast H.toNat T)[l + 1]?.getD 0 : ℕ) : ℤ) *
            ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)).natAbs :=
          natAbs_sum_le _ _
      _ ≤ ∑ _l ∈ range T, (T.factorial * Y ^ (T + 1)) := by
          refine sum_le_sum fun l hl => ?_
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
            one_mul, Int.natAbs_natCast]
          exact hterm H.toNat l hn (mem_range.mp hl)
      _ = T * T.factorial * Y ^ (T + 1) := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
  · have hn : (-H).toNat - 1 ≤ Y := by omega
    rw [Int.natAbs_neg]
    calc (∑ l ∈ range T,
            (((powerSumFast ((-H).toNat - 1) T)[l + 1]?.getD 0 : ℕ) : ℤ) *
            ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)).natAbs
        ≤ ∑ l ∈ range T,
            ((((powerSumFast ((-H).toNat - 1) T)[l + 1]?.getD 0 : ℕ) : ℤ) *
            ((T.factorial / (l + 1) : ℕ) : ℤ) * (Y : ℤ) ^ (T - 1 - l)).natAbs :=
          natAbs_sum_le _ _
      _ ≤ ∑ _l ∈ range T, (T.factorial * Y ^ (T + 1)) := by
          refine sum_le_sum fun l hl => ?_
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact hterm ((-H).toNat - 1) l hn (mem_range.mp hl)
      _ = T * T.factorial * Y ^ (T + 1) := by rw [sum_const, card_range, smul_eq_mul, mul_assoc]
  · simp

/-- Bit-length bound for `cellNum Y H T` when `|H| ≤ Y` (Section 13.16):
`O(T (log(T + 1) + bits(Y)))`. -/
theorem cellNum_size_le {Y : ℕ} {H : ℤ} (hHY : H.natAbs ≤ Y) (T : ℕ) :
    (cellNum Y H T).natAbs.size ≤ (T + 1) * T.size + (T + 1) * Y.size + 3 := by
  have h1 := size_le_of_le (cellNum_natAbs_le hHY T)
  have h2 := size_mul_le (T * T.factorial) (Y ^ (T + 1))
  have h3 := size_mul_le T T.factorial
  have h4 := size_factorial_le T
  have h5 : (Y ^ (T + 1)).size ≤ (T + 1) * Y.size := size_pow_le_of_pos (Nat.succ_pos T)
  have h6 : T.size + T * T.size = (T + 1) * T.size := by ring
  omega

/-- Operation count for evaluating `cellNum Y H T` and `cellDenom Y T` (Table 13.1):
`powerSumOps T` plus `O(T)` factorial/power/sum operations, totaling `O(T²)`, independent of `|H|`. -/
def cellOps (T : ℕ) : ℕ := powerSumOps T + 6 * T + 2

theorem cellOps_le (T : ℕ) : cellOps T ≤ 4 * T ^ 2 + 10 * T + 2 := by
  unfold cellOps
  have := powerSumOps_le T
  omega

/-! ## Section 13.17: Truncation order and combined log approximation -/

/-- Explicit truncation order `T ≥ 1` satisfying `4^T ≥ 2^(b_*) * C4 * v²` (Section 13.17). -/
def truncOrder (bStar C4 v : ℕ) : ℕ :=
  max 1 ((bStar + Nat.clog 2 (max 1 (C4 * v ^ 2)) + 1) / 2)

theorem truncOrder_pos (bStar C4 v : ℕ) : 1 ≤ truncOrder bStar C4 v :=
  le_max_left _ _

/-- `4^T ≥ 2^(b_*) * C4 * v²` for every `T ≥ truncOrder bStar C4 v`. -/
theorem four_pow_truncOrder_ge {bStar C4 v T : ℕ} (hT : truncOrder bStar C4 v ≤ T) :
    2 ^ bStar * (C4 * v ^ 2) ≤ 4 ^ T := by
  have h2T : bStar + Nat.clog 2 (max 1 (C4 * v ^ 2)) ≤ 2 * T := by
    have : (bStar + Nat.clog 2 (max 1 (C4 * v ^ 2)) + 1) / 2 ≤ T :=
      (le_max_right _ _).trans hT
    omega
  have hclog : C4 * v ^ 2 ≤ 2 ^ Nat.clog 2 (max 1 (C4 * v ^ 2)) :=
    (le_max_right 1 _).trans (Nat.le_pow_clog (by norm_num : 1 < 2) _)
  calc 2 ^ bStar * (C4 * v ^ 2)
      ≤ 2 ^ bStar * 2 ^ Nat.clog 2 (max 1 (C4 * v ^ 2)) := Nat.mul_le_mul_left _ hclog
    _ = 2 ^ (bStar + Nat.clog 2 (max 1 (C4 * v ^ 2))) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) h2T
    _ = 4 ^ T := by rw [pow_mul]; norm_num

/-- Linear bound `T = O(b_* + log(C4 v² + 1))` (Section 13.17). -/
theorem truncOrder_le (bStar C4 v : ℕ) :
    truncOrder bStar C4 v ≤ bStar + Nat.clog 2 (max 1 (C4 * v ^ 2)) + 1 := by
  unfold truncOrder
  omega

/-- Combined constant `C₄ = 2 d D₀ C₂ + 4 m C₀²` (Section 13.17). -/
def C4 (m d D0 C0 C2 : ℕ) : ℕ := 2 * d * D0 * C2 + 4 * m * C0 ^ 2

/-- Combined error bound (Section 13.17): summing the directional rational series over long
directions `L` (`|L| ≤ d`) and the cell rational corrections over `m` cells approximates
`L_* = ∑_{i ∈ L} k_i log Q_i + ∑_h cellCorr Y_h H_h` within `2^(-b_*)` whenever
`T ≥ truncOrder b_* C4 v`. -/
theorem total_series_error {ι : Type*} (L : Finset ι) {m d D0 C0 C2 bStar v T : ℕ}
    (hcard : L.card ≤ d)
    (k : ι → ℕ) (Q : ι → ℚ)
    (hQpos : ∀ i ∈ L, 0 < Q i)
    (hQlog : ∀ i ∈ L, |Real.log (Q i : ℝ)| ≤ 1 / 2)
    (hklog : ∀ i ∈ L, (k i : ℝ) * |Real.log (Q i : ℝ)| ≤ (D0 * C2 : ℕ) * (v : ℝ) ^ 2)
    (Y : Fin m → ℕ) (H : Fin m → ℤ)
    (hY : ∀ h, H h ≠ 0 → 0 < Y h)
    (hH4 : ∀ h, H h ≠ 0 → 4 * |(H h : ℝ)| ≤ Y h)
    (hH2 : ∀ h, H h ≠ 0 → (H h : ℝ) ^ 2 / Y h ≤ 2 * (C0 : ℝ) ^ 2 * (v : ℝ) ^ 2)
    (hT : truncOrder bStar (C4 m d D0 C0 C2) v ≤ T) :
    let Sstar : ℚ :=
      (∑ i ∈ L, (k i : ℚ) * dirSeriesQ (dirArgQ (Q i)) T) +
      ∑ h : Fin m, cellCorrSeriesQ (Y h) (H h) T
    let Lstar : ℝ :=
      (∑ i ∈ L, (k i : ℝ) * Real.log (Q i : ℝ)) +
      ∑ h : Fin m, cellCorr (Y h) (H h)
    |(Sstar : ℝ) - Lstar| ≤ ((2 : ℝ) ^ bStar)⁻¹ := by
  intro Sstar Lstar
  have h16_4 : ((16 : ℝ) ^ T)⁻¹ ≤ ((4 : ℝ) ^ T)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) T)
  have hdir : |(∑ i ∈ L, (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T) -
      (∑ i ∈ L, (k i : ℝ) * Real.log (Q i : ℝ))| ≤
      (2 * d * D0 * C2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by
    rw [← sum_sub_distrib]
    calc |∑ i ∈ L, ((k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T -
            (k i : ℝ) * Real.log (Q i : ℝ))|
        ≤ ∑ i ∈ L, |(k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T -
            (k i : ℝ) * Real.log (Q i : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ L, (2 * ((D0 * C2 : ℕ) * (v : ℝ) ^ 2) * ((4 : ℝ) ^ T)⁻¹) := by
          refine sum_le_sum fun i hi => ?_
          have h1 : (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T -
              (k i : ℝ) * Real.log (Q i : ℝ) =
              -((k i : ℝ) * (Real.log (Q i : ℝ) - dirSeries (dirArg (Q i : ℝ)) T)) := by ring
          rw [h1, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hw := dirSeries_weighted_error (Rat.cast_pos_of_pos (hQpos i hi))
            (hQlog i hi) (k i) T (hklog i hi)
          exact hw.trans (by gcongr)
      _ = L.card * (2 * ((D0 * C2 : ℕ) * (v : ℝ) ^ 2) * ((4 : ℝ) ^ T)⁻¹) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (2 * ((D0 * C2 : ℕ) * (v : ℝ) ^ 2) * ((4 : ℝ) ^ T)⁻¹) := by
          gcongr
      _ = (2 * d * D0 * C2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by
          push_cast; ring
  have hcell : |(∑ h : Fin m, (cellCorrSeriesQ (Y h) (H h) T : ℝ)) -
      (∑ h : Fin m, cellCorr (Y h) (H h))| ≤
      (4 * m * C0 ^ 2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by
    rw [← sum_sub_distrib]
    calc |∑ h : Fin m, ((cellCorrSeriesQ (Y h) (H h) T : ℝ) - cellCorr (Y h) (H h))|
        ≤ ∑ h : Fin m, |(cellCorrSeriesQ (Y h) (H h) T : ℝ) - cellCorr (Y h) (H h)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _h : Fin m, (4 * (C0 : ℝ) ^ 2 * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹) := by
          refine sum_le_sum fun h _ => ?_
          by_cases h0 : H h = 0
          · simp only [h0, cellCorrSeriesQ_zero, Rat.cast_zero, cellCorr_zero, sub_self, abs_zero]
            positivity
          · rw [abs_sub_comm]
            have hc := cellCorrSeries_error (hY h h0) (hH4 h h0) T
            have h2 := hH2 h h0
            calc |cellCorr (Y h) (H h) - (cellCorrSeriesQ (Y h) (H h) T : ℝ)|
                ≤ 2 * ((H h : ℝ) ^ 2 / Y h) * ((4 : ℝ) ^ T)⁻¹ := hc
              _ ≤ 2 * (2 * (C0 : ℝ) ^ 2 * (v : ℝ) ^ 2) * ((4 : ℝ) ^ T)⁻¹ := by gcongr
              _ = 4 * (C0 : ℝ) ^ 2 * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by ring
      _ = (4 * m * C0 ^ 2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hSstar : (Sstar : ℝ) =
      (∑ i ∈ L, (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T) +
      ∑ h : Fin m, (cellCorrSeriesQ (Y h) (H h) T : ℝ) := by
    simp only [Sstar, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      dirSeriesQ_cast, dirArgQ_cast]
  have h4T : ((2 : ℝ) ^ bStar) * ((C4 m d D0 C0 C2 * v ^ 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ T := by
    exact_mod_cast four_pow_truncOrder_ge hT
  have htot : ((C4 m d D0 C0 C2 : ℕ) : ℝ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ ≤
      ((2 : ℝ) ^ bStar)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ bStar := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    calc ((C4 m d D0 C0 C2 : ℕ) : ℝ) * (v : ℝ) ^ 2 * (2 : ℝ) ^ bStar
        = (2 : ℝ) ^ bStar * ((C4 m d D0 C0 C2 * v ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (4 : ℝ) ^ T := h4T
  rw [hSstar]
  have hsplit : ((∑ i ∈ L, (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T) +
        ∑ h : Fin m, (cellCorrSeriesQ (Y h) (H h) T : ℝ)) - Lstar =
      ((∑ i ∈ L, (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T) -
        ∑ i ∈ L, (k i : ℝ) * Real.log (Q i : ℝ)) +
      ((∑ h : Fin m, (cellCorrSeriesQ (Y h) (H h) T : ℝ)) -
        ∑ h : Fin m, cellCorr (Y h) (H h)) := by
    simp only [Lstar]; ring
  rw [hsplit]
  calc |_ + _|
      ≤ |(∑ i ∈ L, (k i : ℝ) * dirSeries (dirArg (Q i : ℝ)) T) -
          ∑ i ∈ L, (k i : ℝ) * Real.log (Q i : ℝ)| +
        |(∑ h : Fin m, (cellCorrSeriesQ (Y h) (H h) T : ℝ)) -
          ∑ h : Fin m, cellCorr (Y h) (H h)| := abs_add_le _ _
    _ ≤ (2 * d * D0 * C2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ +
        (4 * m * C0 ^ 2 : ℕ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := add_le_add hdir hcell
    _ = ((C4 m d D0 C0 C2 : ℕ) : ℝ) * (v : ℝ) ^ 2 * ((4 : ℝ) ^ T)⁻¹ := by
        simp only [C4]; push_cast; ring
    _ ≤ ((2 : ℝ) ^ bStar)⁻¹ := htot

/-- Common denominator for combining all `|L| + m` rational groups (Section 13.17). -/
def combinedDenom {ι : Type*} (L : Finset ι) (B : ι → ℕ) {m : ℕ} (Y : Fin m → ℕ)
    (H : Fin m → ℤ) (T : ℕ) : ℕ :=
  (∏ i ∈ L, dirDenom (B i) T) * ∏ h : Fin m, if H h = 0 then 1 else cellDenom (Y h) T

theorem combinedDenom_pos {ι : Type*} (L : Finset ι) (B : ι → ℕ) {m : ℕ} (Y : Fin m → ℕ)
    (H : Fin m → ℤ) (T : ℕ)
    (hB : ∀ i ∈ L, 0 < B i) (hY : ∀ h, H h ≠ 0 → 0 < Y h) :
    0 < combinedDenom L B Y H T := by
  refine Nat.mul_pos (Finset.prod_pos fun i hi => dirDenom_pos (hB i hi) T) ?_
  refine Finset.prod_pos fun h _ => ?_
  split
  · exact one_pos
  · next h0 => exact cellDenom_pos (hY h h0) T

/-- Bit-length of `combinedDenom` is at most the sum of the group denominator bit-lengths plus 2
(Section 13.17). -/
theorem combinedDenom_size_le {ι : Type*} (L : Finset ι) (B : ι → ℕ) {m : ℕ} (Y : Fin m → ℕ)
    (H : Fin m → ℤ) (T : ℕ) :
    (combinedDenom L B Y H T).size ≤
      (∑ i ∈ L, (dirDenom (B i) T).size) +
      (∑ h : Fin m, (if H h = 0 then 1 else cellDenom (Y h) T).size) + 2 := by
  unfold combinedDenom
  have h1 := size_mul_le (∏ i ∈ L, dirDenom (B i) T)
    (∏ h : Fin m, if H h = 0 then 1 else cellDenom (Y h) T)
  have h2 := size_prod_le L (fun i => dirDenom (B i) T)
  have h3 := size_prod_le univ (fun h : Fin m => if H h = 0 then 1 else cellDenom (Y h) T)
  omega

/-- Total integer operation count across `d` long directions and `m` cells (Table 13.1):
`O((d + m) T²)`, completely independent of the displacement distances. -/
def totalSeriesOps (d m T : ℕ) : ℕ := d * dirOps T + m * cellOps T + (d + m)

theorem totalSeriesOps_le (d m T : ℕ) :
    totalSeriesOps d m T ≤ (6 * d + 4 * m) * T ^ 2 + (4 * d + 10 * m) * T + 3 * (d + m) := by
  unfold totalSeriesOps dirOps
  have hc := cellOps_le T
  nlinarith

end EntropyFiber.Series
