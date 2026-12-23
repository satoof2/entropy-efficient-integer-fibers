module
public import EntropyFiber.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Short directions and the remaining log (main.pdf, Sections 13.2–13.8)

For a corner k of a block, the directions whose least moved count is at most B v² are applied
exactly first. The remaining log from the shifted point y' splits into directional linear terms
`dlog` and per-cell nonlinear corrections `corr`. Under a fixed cutoff `Bstar` both parts are
bounded by constants times v², uniformly in the right-hand side, the label and the block.
-/

@[expose] public section
namespace EntropyFiber.Shift
open Finset
noncomputable section
variable {s m : ℕ}

/-! ## One cell -/

theorem abs_log_le {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x)| ≤ 2 * |x| := by
  have h1 : 1 / 2 ≤ 1 + x := by linarith [neg_abs_le x]
  have hp : 0 < 1 + x := by linarith
  have up := Real.log_le_sub_one_of_pos hp
  have lo := Real.one_sub_inv_le_log_of_pos hp
  rw [abs_le]
  constructor
  · have : -(2 * |x|) ≤ 1 - (1 + x)⁻¹ := by
      rcases le_or_gt 0 x with h | h
      · have : 0 ≤ 1 - (1 + x)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
        linarith [abs_nonneg x]
      · rw [abs_of_neg h]
        have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
        rw [e, le_div_iff₀ hp]
        have : 0 ≤ 1 + 2 * x := by linarith
        nlinarith [mul_nonneg (neg_nonneg.mpr h.le) this]
    linarith
  · linarith [le_abs_self x, abs_nonneg x]

/-- The nonlinear part of a change H of one cell that starts at Y. Removing units starts at
the index Y itself, adding units at Y + 1. -/
def corr (Y : ℕ) (H : ℤ) : ℝ :=
  if 0 ≤ H then -∑ l ∈ range H.toNat, Real.log (1 + ((l : ℝ) + 1) / Y)
  else ∑ l ∈ range (-H).toNat, Real.log (1 - (l : ℝ) / Y)

@[simp] theorem corr_zero (Y : ℕ) : corr Y 0 = 0 := by simp [corr]

/-- The linear part H log(w/Y) separated from the factorial ratio. -/
theorem cell_split {w : ℝ} (hw : 0 < w) {Y : ℕ} {H : ℤ} (hY : H ≠ 0 → 0 < Y)
    (hH : 0 ≤ (Y : ℤ) + H) :
    Ray.cell w Y - Ray.cell w ((Y : ℤ) + H).toNat = H * Real.log (w / Y) + corr Y H := by
  rcases eq_or_ne H 0 with rfl | h0
  · simp
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY h0
  have hlog : Real.log (w / Y) = Real.log w - Real.log Y := Real.log_div hw.ne' hY'.ne'
  rcases le_or_gt 0 H with hp | hn
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    have e : ((Y : ℤ) + (b : ℤ)).toNat = Y + b := by omega
    rw [e, corr, ite_eq_left hp, Int.toNat_natCast]
    have hc := Ray.cell_add (w := w) Y b
    have hterm : ∀ l ∈ range b, Real.log ((Y : ℝ) + l + 1) - Real.log w =
        (Real.log Y - Real.log w) + Real.log (1 + ((l : ℝ) + 1) / Y) := by
      intro l _
      have : Real.log ((Y : ℝ) + l + 1) = Real.log Y + Real.log (1 + ((l : ℝ) + 1) / Y) := by
        rw [← Real.log_mul hY'.ne' (by positivity)]
        congr 1
        field_simp
        ring
      linarith
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hc
    rw [hlog]
    push_cast
    linarith
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
    have haY : a ≤ Y := by omega
    have ha0 : 0 < a := by omega
    set Z := Y - a with hZ
    have hYZ : Z + a = Y := by omega
    have e : ((Y : ℤ) + H).toNat = Z := by omega
    rw [e, corr, ite_eq_right (by omega), ha, Int.toNat_natCast]
    have hc := Ray.cell_add (w := w) Z a
    rw [hYZ] at hc
    have hZr : (Z : ℝ) = Y - a := by rw [hZ, Nat.cast_sub haY]
    have hrefl : ∑ l ∈ range a, Real.log ((Z : ℝ) + l + 1) =
        ∑ l ∈ range a, Real.log ((Y : ℝ) - l) := by
      rw [← sum_range_reflect (fun l => Real.log ((Y : ℝ) - l)) a]
      refine sum_congr rfl fun l hl => ?_
      have hl := mem_range.mp hl
      congr 1
      rw [Nat.cast_sub (show l ≤ a - 1 by omega), Nat.cast_sub (show 1 ≤ a by omega), hZr]
      ring
    have hterm : ∀ l ∈ range a, Real.log ((Y : ℝ) - l) =
        Real.log Y + Real.log (1 - (l : ℝ) / Y) := by
      intro l hl
      have hl := mem_range.mp hl
      have hlt : (l : ℝ) < Y := by exact_mod_cast (by omega : l < Y)
      have hq : (l : ℝ) / Y < 1 := (div_lt_one hY').mpr hlt
      rw [← Real.log_mul hY'.ne' (by linarith)]
      congr 1
      field_simp
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hrefl
    rw [sum_sub_distrib, hrefl, sum_const, card_range, nsmul_eq_mul] at hc
    rw [hlog, show H = -(a : ℤ) by omega]
    push_cast
    linarith

/-- All corrections are nonpositive when the cell stays nonnegative. -/
theorem corr_nonpos {Y : ℕ} {H : ℤ} (hH : -H ≤ Y) : corr Y H ≤ 0 := by
  unfold corr
  split
  · exact neg_nonpos.mpr (sum_nonneg fun l _ => Real.log_nonneg (by
      have : (0 : ℝ) ≤ ((l : ℝ) + 1) / Y := by positivity
      linarith))
  · next h =>
    refine sum_nonpos fun l hl => ?_
    have hl := mem_range.mp hl
    rcases Nat.eq_zero_or_pos Y with hY | hY
    · simp [hY]
    have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
    have hlY : (l : ℝ) ≤ Y := by exact_mod_cast (by omega : l ≤ Y)
    refine Real.log_nonpos ?_ (by have : (0 : ℝ) ≤ l / Y := by positivity
                                  linarith)
    have := (div_le_one hY').mpr hlY
    linarith

/-- |B| ≤ 2 H²/Y. Each of the |H| logarithms has argument at most |H|/Y. -/
theorem abs_corr_le {Y : ℕ} {H : ℤ} (hY : 0 < Y) (hH : 2 * |(H : ℝ)| ≤ Y) :
    |corr Y H| ≤ 2 * (H : ℝ) ^ 2 / Y := by
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hhalf : |(H : ℝ)| / Y ≤ 1 / 2 := by rw [div_le_iff₀ hY']; linarith
  have key : ∀ (n : ℕ) (f : ℕ → ℝ), (n : ℝ) ≤ |(H : ℝ)| → (∀ l < n, |f l| ≤ |(H : ℝ)| / Y) →
      |∑ l ∈ range n, Real.log (1 + f l)| ≤ 2 * (H : ℝ) ^ 2 / Y := by
    intro n f hn hf
    calc |∑ l ∈ range n, Real.log (1 + f l)|
        ≤ ∑ l ∈ range n, |Real.log (1 + f l)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ range n, 2 * (|(H : ℝ)| / Y) := sum_le_sum fun l hl => by
          have := hf l (mem_range.mp hl)
          exact (abs_log_le (this.trans hhalf)).trans (by linarith)
      _ = n * (2 * (|(H : ℝ)| / Y)) := by simp
      _ ≤ |(H : ℝ)| * (2 * (|(H : ℝ)| / Y)) := by gcongr
      _ = 2 * (H : ℝ) ^ 2 / Y := by rw [← sq_abs]; ring
  unfold corr
  split
  · next h =>
    rw [abs_neg]
    have hn : ((H.toNat : ℕ) : ℝ) = |(H : ℝ)| := by
      rw [abs_of_nonneg (by exact_mod_cast h)]; exact_mod_cast Int.toNat_of_nonneg h
    refine key _ (fun l => ((l : ℝ) + 1) / Y) hn.le fun l hl => ?_
    rw [abs_of_nonneg (by positivity), ← hn]
    gcongr
    exact_mod_cast hl
  · next h =>
    have hn : (((-H).toNat : ℕ) : ℝ) = |(H : ℝ)| := by
      rw [abs_of_neg (by exact_mod_cast not_le.mp h)]
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -H)
      exact_mod_cast this
    have e := key _ (fun l => -((l : ℝ) / Y)) hn.le fun l hl => by
      rw [abs_neg, abs_of_nonneg (by positivity), ← hn]
      gcongr
    simpa [sub_eq_add_neg] using e

/-! ## Directional logarithms -/

variable (w : Weights m)

/-- log Q = ∑ g_h log(w_h / Y_h). A cell outside the support of g contributes zero. -/
def dlog (Y : Fin m → ℝ) (g : Move m) : ℝ := ∑ h, (g h : ℝ) * Real.log (w.val h / Y h)

/-- The rational Q itself, formed before any logarithm. -/
theorem exp_dlog {Y : Fin m → ℝ} {g : Move m} (hY : ∀ h, g h ≠ 0 → 0 < Y h) :
    Real.exp (dlog w Y g) = ∏ h, (w.val h / Y h) ^ g h := by
  rw [dlog, Real.exp_sum]
  refine prod_congr rfl fun h _ => ?_
  by_cases hg : g h = 0
  · simp [hg]
  have hp : 0 < w.val h / Y h := div_pos (w.property h) (hY h hg)
  rw [← Real.log_zpow, Real.exp_log (zpow_pos hp _)]

theorem dlog_neg (Y : Fin m → ℝ) (g : Move m) : dlog w Y (-g) = -dlog w Y g := by
  simp [dlog, sum_neg_distrib]

theorem dlog_sum {ι : Type*} (S : Finset ι) (c : ι → ℕ) (g : ι → Move m) (Y : Fin m → ℝ) :
    dlog w Y (fun h => ∑ i ∈ S, (c i : ℤ) * g i h) = ∑ i ∈ S, (c i : ℝ) * dlog w Y (g i) := by
  simp only [dlog]
  push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun h _ => by ring

/-- Equation (13.3): the log ratio of one move from a table z. -/
theorem log_step (z : Point m) {g : Move m} (hz : ∀ h, g h ≠ 0 → 0 < z h)
    (hg : ∀ h, 0 ≤ (z h : ℤ) + g h) :
    Real.log (q w (fun h => ((z h : ℤ) + g h).toNat) / q w z) =
      dlog w (fun h => (z h : ℝ)) g + ∑ h, corr (z h) (g h) := by
  rw [Real.log_div (q_pos w _).ne' (q_pos w z).ne', Ray.log_q, Ray.log_q, neg_sub_neg,
    dlog, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun h _ => cell_split (w.property h) (hz h) (hg h)

variable {A : Model s m} {b : RHS s} {F : Face A b} {y : Point m}

theorem kernel_neg {g : Move m} (hk : F.kernel g) : F.kernel (-g) :=
  ⟨by rw [Matrix.mulVec_neg, hk.1, neg_zero], fun i hi => by simp [hk.2 i hi]⟩

theorem minCount_neg (y : Point m) (g : Move m) : Ray.minCount y (-g) = Ray.minCount y g := by
  simp only [Ray.minCount, Pi.neg_apply, ne_eq, neg_eq_zero]

/-- One mode inequality: the forward step. -/
theorem step_bound (hy : IsMode A w b y) {g : Move m} (hk : F.kernel g) {Ge : ℕ}
    (hG : ∀ h, (g h).natAbs ≤ Ge) (hM : 2 * Ge + 2 ≤ Ray.minCount y g) :
    dlog w (fun h => (y h : ℝ)) g ≤ 4 * m * Ge ^ 2 / Ray.minCount y g := by
  set M := Ray.minCount y g
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hyh : ∀ h, g h ≠ 0 → 2 * Ge + 1 ≤ y h := fun h hh => by
    have := Ray.minCount_le (y := y) hh; omega
  have hnn : ∀ h, 0 ≤ (y h : ℤ) + g h := by
    intro h
    by_cases hh : g h = 0
    · simp [hh]
    · have := hyh h hh; have := hG h; omega
  have hpos : ∀ h, g h ≠ 0 → 0 < y h := fun h hh => by have := hyh h hh; omega
  have hmem := shift_mem hy.1 hk hnn
  have hle : Real.log (q w (fun h => ((y h : ℤ) + g h).toNat) / q w y) ≤ 0 :=
    Real.log_nonpos (div_nonneg (q_pos w _).le (q_pos w y).le)
      ((div_le_one (q_pos w y)).mpr (hy.2 _ hmem))
  rw [log_step w y hpos hnn] at hle
  have hc : ∀ h, |corr (y h) (g h)| ≤ 4 * Ge ^ 2 / M := by
    intro h
    by_cases hh : g h = 0
    · rw [hh, corr_zero, abs_zero]; positivity
    have h1 := hyh h hh
    have hy0 : (0 : ℝ) < y h := by exact_mod_cast (by omega : 0 < y h)
    have hy1 : (2 * Ge + 1 : ℝ) ≤ y h := by exact_mod_cast h1
    have habs : |(g h : ℝ)| ≤ Ge := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hG h
    refine (abs_corr_le (by omega) (by linarith)).trans ?_
    have hMy : (M : ℝ) ≤ 2 * y h := by
      have : (M : ℝ) ≤ y h + 1 := by exact_mod_cast Ray.minCount_le (y := y) hh
      linarith
    rw [div_le_div_iff₀ hy0 hM0]
    have hsq : (g h : ℝ) ^ 2 ≤ Ge ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [mul_le_mul_of_nonneg_right hsq hM0.le,
      mul_le_mul_of_nonneg_left hMy (sq_nonneg (Ge : ℝ))]
  have hs : |∑ h, corr (y h) (g h)| ≤ m * (4 * Ge ^ 2 / M) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => hc h).trans ?_)
    simp
  have e : (m : ℝ) * (4 * Ge ^ 2 / M) = 4 * m * Ge ^ 2 / M := by ring
  linarith [neg_abs_le (∑ h, corr (y h) (g h))]

/-- Equation (13.4): both steps are feasible on a long direction, so the unshifted directional
log is small. -/
theorem dlog_mode (hy : IsMode A w b y) {g : Move m} (hk : F.kernel g) {Ge : ℕ}
    (hG : ∀ h, (g h).natAbs ≤ Ge) (hM : 2 * Ge + 2 ≤ Ray.minCount y g) :
    |dlog w (fun h => (y h : ℝ)) g| ≤ 4 * m * Ge ^ 2 / Ray.minCount y g := by
  have h1 := step_bound w hy hk hG hM
  have h2 := step_bound w hy (kernel_neg hk) (g := -g) (fun h => by simpa using hG h)
    (by rwa [minCount_neg])
  rw [dlog_neg, minCount_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-! ## Applying a subset of the directions -/

variable {G : Fan F} (j : Fin G.count) (k : Point F.dim)

/-- ∑_{i ∈ S} k_i g_i in cell coordinates. -/
def part (S : Finset (Fin F.dim)) : Move m := fun h => ∑ i ∈ S, (k i : ℤ) * G.ray j i h

/-- The tuple with the coordinates outside S set to zero. -/
def keep (S : Finset (Fin F.dim)) (k : Point F.dim) : Point F.dim :=
  fun i => if i ∈ S then k i else 0

theorem keep_le (S : Finset (Fin F.dim)) : keep S k ≤ k := fun i => by
  show (if i ∈ S then k i else 0) ≤ k i
  split <;> omega

theorem shifted_keep (y : Point m) (S : Finset (Fin F.dim)) :
    shifted (G := G) y j (keep S k) = fun h => y h + part j k S h := by
  funext h
  simp [shifted, part, keep, sum_ite_mem]

theorem shifted_split (y : Point m) (S : Finset (Fin F.dim)) (h : Fin m) :
    (y h : ℤ) + part j k S h + part j k Sᶜ h = shifted (G := G) y j k h := by
  simp only [shifted, part, add_assoc, sum_add_sum_compl]

/-- The directions of one label never cancel in a cell, so every partial corner is feasible
when the corner is. -/
theorem part_nonneg (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim))
    (h : Fin m) : 0 ≤ (y h : ℤ) + part j k S h := by
  have hf := hf h
  set a : Fin F.dim → ℤ := fun i => (k i : ℤ) * G.ray j i h with ha
  have hprod : ∀ i i', 0 ≤ a i * a i' := fun i i' => by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℤ) (k i)) (Nat.cast_nonneg (k i')))
      (G.compatible j i i' h)
    simp only [a]
    linarith [show (k i : ℤ) * G.ray j i h * ((k i' : ℤ) * G.ray j i' h) =
      ((k i : ℤ) * k i') * (G.ray j i h * G.ray j i' h) by ring]
  have hsplit := sum_add_sum_compl S a
  have hf' : 0 ≤ (y h : ℤ) + ∑ i, a i := hf
  change 0 ≤ (y h : ℤ) + ∑ i ∈ S, a i
  by_cases hn : ∃ i, a i < 0
  · obtain ⟨i, hi⟩ := hn
    have hall : ∀ i', a i' ≤ 0 := fun i' => by
      by_contra hc
      exact absurd (hprod i i') (not_le.mpr (mul_neg_of_neg_of_pos hi (not_le.mp hc)))
    have : ∑ i ∈ Sᶜ, a i ≤ 0 := sum_nonpos fun i _ => hall i
    linarith
  · push Not at hn
    have : 0 ≤ ∑ i ∈ S, a i := sum_nonneg fun i _ => hn i
    linarith [Nat.cast_nonneg (α := ℤ) (y h)]

/-- The table y' after the moves in S. -/
def base (y : Point m) (S : Finset (Fin F.dim)) : Point m :=
  fun h => ((y h : ℤ) + part j k S h).toNat

theorem base_cast (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim)) (h : Fin m) :
    ((base j k y S h : ℕ) : ℤ) = y h + part j k S h :=
  Int.toNat_of_nonneg (part_nonneg j k hf S h)

theorem base_real (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim)) (h : Fin m) :
    ((base j k y S h : ℕ) : ℝ) = y h + part j k S h := by
  have := base_cast j k hf S h
  exact_mod_cast this

/-- P_s = q(y')/q(y). -/
theorem rel_keep (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim)) :
    G.rel w y j (keep S k) = q w (base j k y S) / q w y := by
  rw [Fan.rel, shifted_keep, ratio, ite_eq_left (part_nonneg j k hf S)]
  rfl

/-- L_*, the log of the ratio from y' to the corner. -/
def rest (y : Point m) (S : Finset (Fin F.dim)) : ℝ :=
  dlog w (fun h => (base j k y S h : ℝ)) (part j k Sᶜ) +
    ∑ h, corr (base j k y S h) (part j k Sᶜ h)

/-- Equation (13.3): R_j(k) = P_s exp(L_*), the linear terms grouped by direction. -/
theorem split (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim))
    (hpos : ∀ h, part j k Sᶜ h ≠ 0 → 0 < base j k y S h) :
    G.rel w y j k = G.rel w y j (keep S k) * Real.exp (rest w j k y S) := by
  have hnn : ∀ h, 0 ≤ (base j k y S h : ℤ) + part j k Sᶜ h := by
    intro h; rw [base_cast j k hf, shifted_split]; exact hf h
  have hx : (fun h => ((base j k y S h : ℤ) + part j k Sᶜ h).toNat) =
      fun h => (shifted (G := G) y j k h).toNat := by
    funext h; rw [base_cast j k hf, shifted_split]
  rw [rest, ← log_step w _ hpos hnn, Real.exp_log (div_pos (q_pos _ _) (q_pos _ _)),
    rel_keep w j k hf, Fan.rel, ratio, ite_eq_left hf, hx]
  have := (q_pos w (base j k y S)).ne'
  have := (q_pos w y).ne'
  field_simp

theorem dlog_part (Y : Fin m → ℝ) (S : Finset (Fin F.dim)) :
    dlog w Y (part j k S) = ∑ i ∈ S, (k i : ℝ) * dlog w Y (G.ray j i) :=
  dlog_sum w S k (fun i => G.ray j i) Y

/-- All directions short: the remaining log vanishes. -/
theorem rest_univ (y : Point m) : rest w j k y univ = 0 := by
  simp [rest, part, dlog]

/-- All directions long: y' = y and P_s = 1. -/
theorem keep_empty : keep ∅ k = 0 := funext fun _ => by simp [keep]

theorem base_empty (y : Point m) : base j k y ∅ = y := funext fun h => by simp [base, part]

/-- An infeasible corner has target zero. -/
theorem infeasible (hn : ¬∀ h, 0 ≤ shifted (G := G) y j k h) : G.rel w y j k = 0 :=
  le_antisymm (not_lt.mp fun h => hn (G.rel_pos_iff.mp h)) (G.rel_nonneg _ _)

/-! ## The cutoff and the constants -/

/-- D₀. -/
def D0 (Ge : ℕ) : ℕ := 2 ^ Ray.multExp Ge
/-- C₀ = d G D₀. -/
def C0 (d Ge : ℕ) : ℕ := d * Ge * D0 Ge
/-- C₂ = 4 m G² + 4 m G C₀. -/
def C2 (m d Ge : ℕ) : ℕ := 4 * m * Ge ^ 2 + 4 * m * Ge * C0 d Ge
/-- C₃ = d D₀ C₂ + 4 m C₀². -/
def C3 (m d Ge : ℕ) : ℕ := d * D0 Ge * C2 m d Ge + 4 * m * C0 d Ge ^ 2
def cc (m d Ge : ℕ) : ℕ := 1 + C0 d Ge + C2 m d Ge + Ge
/-- B_*, the square of 8 (1 + C₀ + C₂ + G). -/
def Bstar (m d Ge : ℕ) : ℕ := (8 * cc m d Ge) ^ 2

/-- A direction is short when M_i ≤ B v². -/
def shortSet (y : Point m) (B v : ℕ) : Finset (Fin F.dim) :=
  univ.filter fun i => Ray.minCount y (G.ray j i) ≤ B * v ^ 2

/-- Standing assumptions for one corner. -/
structure Hyp (y : Point m) (Ge B v : ℕ) : Prop where
  mode : IsMode A w b y
  entry : ∀ i h, (G.ray j i h).natAbs ≤ Ge
  cut : Bstar m F.dim Ge ≤ B
  one : 1 ≤ v
  size : ∀ i, (k i : ℝ) ≤ D0 Ge * v * √(Ray.minCount y (G.ray j i) : ℝ)
  feasible : ∀ h, 0 ≤ shifted (G := G) y j k h

/-- (13.1) from the widths of Chapter 11: k_i < (t_i + 1) n_ji ≤ D₀ v √M_i when Σ t + 1 ≤ v. -/
theorem size_of_block (hy : IsMode A w b y) (Ge : ℕ) (t : Point F.dim) {v : ℕ}
    (hk : ∀ i, k i < (Ray.widths G w y Ge).n j i * (t i + 1)) (hv : ∑ i, t i + 1 ≤ v) (i) :
    (k i : ℝ) ≤ D0 Ge * v * √(Ray.minCount y (G.ray j i) : ℝ) := by
  have hn : ((Ray.widths G w y Ge).n j i : ℝ) ≤ 2 ^ Ray.multExp Ge * √(Ray.minCount y (G.ray j i) : ℝ) :=
    Ray.width_le (Ray.ray_ne_zero G j i) (Ray.rho_le_one (G.kernel j i) hy)
  have ht : ((t i + 1 : ℕ) : ℝ) ≤ v := by
    have := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact_mod_cast (by omega : t i + 1 ≤ v)
  have hk' : (k i : ℝ) ≤ (Ray.widths G w y Ge).n j i * ((t i + 1 : ℕ) : ℝ) := by
    exact_mod_cast (hk i).le
  calc (k i : ℝ) ≤ (2 ^ Ray.multExp Ge * √(Ray.minCount y (G.ray j i) : ℝ)) * v :=
        hk'.trans (mul_le_mul hn ht (by positivity) (by positivity))
    _ = _ := by simp [D0]; ring

variable {w j k} {Ge B v : ℕ}

theorem part_abs_le (H : Hyp w j k y Ge B v) (S : Finset (Fin F.dim)) (h : Fin m) :
    |(part j k S h : ℝ)| ≤ C0 F.dim Ge * v * √((y h : ℝ) + 1) := by
  have e : (part j k S h : ℝ) = ∑ i ∈ S, (k i : ℝ) * (G.ray j i h : ℝ) := by simp [part]
  have term : ∀ i, |(k i : ℝ) * (G.ray j i h : ℝ)| ≤ D0 Ge * v * √((y h : ℝ) + 1) * Ge := by
    intro i
    by_cases hg : G.ray j i h = 0
    · simp only [hg, Int.cast_zero, mul_zero, abs_zero]; positivity
    have hM : (Ray.minCount y (G.ray j i) : ℝ) ≤ y h + 1 := by
      exact_mod_cast Ray.minCount_le (y := y) hg
    have hge : |(G.ray j i h : ℝ)| ≤ Ge := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast H.entry i h
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul ((H.size i).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM)
      (by positivity))) hge (abs_nonneg _) (by positivity)
  rw [e]
  calc |∑ i ∈ S, (k i : ℝ) * (G.ray j i h : ℝ)|
      ≤ ∑ i ∈ S, |(k i : ℝ) * (G.ray j i h : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, D0 Ge * v * √((y h : ℝ) + 1) * Ge := sum_le_sum fun i _ => term i
    _ ≤ ∑ _i : Fin F.dim, D0 Ge * v * √((y h : ℝ) + 1) * Ge :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => by positivity
    _ = C0 F.dim Ge * v * √((y h : ℝ) + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast [C0]; ring

/-- A long direction has 8 (1 + C₀ + C₂ + G) v < √M_i. -/
theorem long_sqrt (H : Hyp w j k y Ge B v) {i : Fin F.dim} (hi : i ∉ shortSet j y B v) :
    8 * (cc m F.dim Ge : ℝ) * v < √(Ray.minCount y (G.ray j i) : ℝ) := by
  have hl : B * v ^ 2 < Ray.minCount y (G.ray j i) := by simpa [shortSet] using hi
  have hb : (8 * cc m F.dim Ge) ^ 2 * v ^ 2 ≤ B * v ^ 2 := Nat.mul_le_mul_right _ H.cut
  rw [Real.lt_sqrt (by positivity)]
  have : ((8 * cc m F.dim Ge) ^ 2 * v ^ 2 : ℕ) < Ray.minCount y (G.ray j i) := by omega
  calc (8 * (cc m F.dim Ge : ℝ) * v) ^ 2 = (((8 * cc m F.dim Ge) ^ 2 * v ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
    _ < _ := by exact_mod_cast this

theorem cc_ge (m d Ge : ℕ) : 1 ≤ cc m d Ge ∧ C0 d Ge ≤ cc m d Ge ∧ C2 m d Ge ≤ cc m d Ge ∧
    Ge ≤ cc m d Ge := by
  unfold cc; omega

/-- Equation (13.2): a cell moved by a long direction keeps Y between 3/4 (y+1) and beyond,
and the remaining change H satisfies 4|H| ≤ Y and H² ≤ 2 C₀² v² Y. -/
theorem cell_bounds (H : Hyp w j k y Ge B v) {h : Fin m}
    (ht : ∃ i ∉ shortSet j y B v, G.ray j i h ≠ 0) :
    3 / 4 * ((y h : ℝ) + 1) ≤ y h + part j k (shortSet j y B v) h ∧
    4 * |(part j k (shortSet j y B v)ᶜ h : ℝ)| ≤ y h + part j k (shortSet j y B v) h ∧
    (part j k (shortSet j y B v)ᶜ h : ℝ) ^ 2 ≤
      2 * (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2 * (y h + part j k (shortSet j y B v) h) := by
  obtain ⟨i, hi, hg⟩ := ht
  set S := shortSet j y B v
  set r := √((y h : ℝ) + 1) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (y h : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hM : (Ray.minCount y (G.ray j i) : ℝ) ≤ y h + 1 := by
    exact_mod_cast Ray.minCount_le (y := y) hg
  have hbig : 8 * (cc m F.dim Ge : ℝ) * v < r :=
    (long_sqrt H hi).trans_le (Real.sqrt_le_sqrt hM)
  obtain ⟨c1, c0, -, -⟩ := cc_ge m F.dim Ge
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast H.one
  have hc0 : (C0 F.dim Ge : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c0
  have hc1 : (1 : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c1
  have hC0 : (0 : ℝ) ≤ C0 F.dim Ge := by positivity
  have hcv : (C0 F.dim Ge : ℝ) * v ≤ cc m F.dim Ge * v := by gcongr
  have h8 : 8 * (C0 F.dim Ge : ℝ) * v ≤ r := by linarith
  have hmain : (C0 F.dim Ge : ℝ) * v * r ≤ r ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_right h8 hr0
    rw [sq]; linarith
  have h1v : (1 : ℝ) ≤ cc m F.dim Ge * v := one_le_mul_of_one_le_of_one_le hc1 hv
  have hr8 : 8 ≤ r := by linarith
  have h64 : 64 ≤ r ^ 2 := by
    have := mul_le_mul hr8 hr8 (by norm_num) hr0
    rw [sq]; linarith
  have hS := part_abs_le H S h
  have hL := part_abs_le H Sᶜ h
  rw [← hr] at hS hL
  have hP := neg_abs_le (part j k S h : ℝ)
  have hY : 3 / 4 * ((y h : ℝ) + 1) ≤ y h + part j k S h := by linarith
  refine ⟨hY, by linarith, ?_⟩
  have hsq : (part j k Sᶜ h : ℝ) ^ 2 ≤ (C0 F.dim Ge * v * r) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hL 2
  have : (C0 F.dim Ge * v * r : ℝ) ^ 2 = (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2 * r ^ 2 := by ring
  rw [this, hr2] at hsq
  have hcv0 : (0 : ℝ) ≤ (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2 := by positivity
  have hY2 : (y h : ℝ) + 1 ≤ 2 * (y h + part j k S h) := by linarith [Nat.cast_nonneg (α := ℝ) (y h)]
  have := mul_le_mul_of_nonneg_left hY2 hcv0
  linarith

/-- Equation (13.5): the shifted directional log of a long direction. -/
theorem long_dlog (H : Hyp w j k y Ge B v) {i : Fin F.dim} (hi : i ∉ shortSet j y B v) :
    |dlog w (fun h => (y h : ℝ) + part j k (shortSet j y B v) h) (G.ray j i)| ≤
      C2 m F.dim Ge * v / √(Ray.minCount y (G.ray j i) : ℝ) := by
  set S := shortSet j y B v
  set g := G.ray j i
  set sM := √(Ray.minCount y g : ℝ)
  have hbig := long_sqrt H hi
  obtain ⟨c1, c0, c2, cg⟩ := cc_ge m F.dim Ge
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast H.one
  have hcc : (1 : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c1
  have h1v : (1 : ℝ) ≤ cc m F.dim Ge * v := one_le_mul_of_one_le_of_one_le hcc hv
  have hs8 : 8 ≤ sM := by linarith
  have hs0 : 0 < sM := by linarith
  have hC0 : (0 : ℝ) ≤ C0 F.dim Ge := by positivity
  have hC0c : (C0 F.dim Ge : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c0
  -- the unshifted term
  have hM2 : 2 * Ge + 2 ≤ Ray.minCount y g := by
    have hsq : (8 * (cc m F.dim Ge : ℝ) * v) ^ 2 < Ray.minCount y g := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg (Ray.minCount y g))]
      exact pow_lt_pow_left₀ hbig (by positivity) two_ne_zero
    have hge : (Ge : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast cg
    have hX : 8 * (cc m F.dim Ge : ℝ) ≤ 8 * cc m F.dim Ge * v :=
      le_mul_of_one_le_right (by positivity) hv
    have hX2 : 8 * (8 * (cc m F.dim Ge : ℝ) * v) ≤ (8 * cc m F.dim Ge * v) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : ((2 * Ge + 2 : ℕ) : ℝ) < Ray.minCount y g := by push_cast; linarith
    exact_mod_cast this.le
  have hu := dlog_mode w H.mode (G.kernel j i) (H.entry i) hM2
  have hMs : (Ray.minCount y g : ℝ) = sM * sM := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hu' : |dlog w (fun h => (y h : ℝ)) g| ≤ 4 * m * Ge ^ 2 * v / sM := by
    refine hu.trans ?_
    rw [hMs]
    calc 4 * (m : ℝ) * Ge ^ 2 / (sM * sM) ≤ 4 * m * Ge ^ 2 / sM :=
          div_le_div_of_nonneg_left (by positivity) hs0 (le_mul_of_one_le_right hs0.le (by linarith))
      _ ≤ 4 * m * Ge ^ 2 * v / sM :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hv) hs0.le
  -- the effect of the short moves, cell by cell
  have hcell : ∀ h, |(g h : ℝ) * Real.log (w.val h / (y h + part j k S h)) -
      (g h : ℝ) * Real.log (w.val h / y h)| ≤ Ge * (4 * C0 F.dim Ge * v / sM) := by
    intro h
    by_cases hg : g h = 0
    · simp only [hg, Int.cast_zero, zero_mul, sub_zero, abs_zero]; positivity
    obtain ⟨hY, -, -⟩ := cell_bounds H ⟨i, hi, hg⟩
    set r := √((y h : ℝ) + 1) with hr
    have hr2 : r ^ 2 = (y h : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hM : (Ray.minCount y g : ℝ) ≤ y h + 1 := by exact_mod_cast Ray.minCount_le (y := y) hg
    have hsr : sM ≤ r := Real.sqrt_le_sqrt hM
    have hr8 : 8 ≤ r := hs8.trans hsr
    have hr0 : 0 < r := by linarith
    have hy1 : (1 : ℝ) ≤ y h := by
      have := mul_le_mul hr8 hr8 (by norm_num) hr0.le
      have e : r * r = (y h : ℝ) + 1 := by rw [← sq, hr2]
      linarith
    have hy0 : (0 : ℝ) < y h := by linarith
    have hPa := part_abs_le H S h
    rw [← hr] at hPa
    set P := (part j k S h : ℝ)
    have hYp : 0 < (y h : ℝ) + P := by linarith
    have hx : |P / y h| ≤ 2 * C0 F.dim Ge * v / r := by
      rw [abs_div, abs_of_pos hy0, div_le_div_iff₀ hy0 hr0]
      have hcv : (0 : ℝ) ≤ C0 F.dim Ge * v := by positivity
      calc |P| * r ≤ C0 F.dim Ge * v * r * r := mul_le_mul_of_nonneg_right hPa hr0.le
        _ = C0 F.dim Ge * v * r ^ 2 := by ring
        _ = C0 F.dim Ge * v * (y h + 1) := by rw [hr2]
        _ ≤ C0 F.dim Ge * v * (y h + y h) := by gcongr
        _ = 2 * C0 F.dim Ge * v * y h := by ring
    have hx2 : 2 * C0 F.dim Ge * v / r ≤ 1 / 2 := by
      have : (C0 F.dim Ge : ℝ) * v ≤ cc m F.dim Ge * v := by gcongr
      rw [div_le_iff₀ hr0]; linarith
    have hlog : Real.log (w.val h / (y h + P)) - Real.log (w.val h / y h) =
        -Real.log (1 + P / y h) := by
      rw [Real.log_div (w.property h).ne' hYp.ne', Real.log_div (w.property h).ne' hy0.ne',
        show 1 + P / y h = (y h + P) / y h by field_simp, Real.log_div hYp.ne' hy0.ne']
      ring
    rw [← mul_sub, hlog, abs_mul, abs_neg]
    have hge : |(g h : ℝ)| ≤ Ge := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast H.entry i h
    refine mul_le_mul hge ?_ (abs_nonneg _) (by positivity)
    refine (abs_log_le (hx.trans hx2)).trans ?_
    calc 2 * |P / y h| ≤ 2 * (2 * C0 F.dim Ge * v / r) := by linarith
      _ = 4 * C0 F.dim Ge * v / r := by ring
      _ ≤ 4 * C0 F.dim Ge * v / sM := div_le_div_of_nonneg_left (by positivity) hs0 hsr
  have hdiff : |dlog w (fun h => (y h : ℝ) + part j k S h) g - dlog w (fun h => (y h : ℝ)) g| ≤
      m * (Ge * (4 * C0 F.dim Ge * v / sM)) := by
    rw [dlog, dlog, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => hcell h).trans ?_)
    simp
  have e : C2 m F.dim Ge * (v : ℝ) / sM =
      4 * m * Ge ^ 2 * v / sM + m * (Ge * (4 * C0 F.dim Ge * v / sM)) := by
    push_cast [C2]; ring
  rw [e]
  have := abs_sub_abs_le_abs_sub (dlog w (fun h => (y h : ℝ) + part j k S h) g)
    (dlog w (fun h => (y h : ℝ)) g)
  linarith

/-- (13.5) and (13.6): |log Q'_i| ≤ 1/2 and k_i |log Q'_i| ≤ D₀ C₂ v². -/
theorem long_bounds (H : Hyp w j k y Ge B v) {i : Fin F.dim} (hi : i ∉ shortSet j y B v) :
    |dlog w (fun h => (y h : ℝ) + part j k (shortSet j y B v) h) (G.ray j i)| ≤ 1 / 2 ∧
    k i * |dlog w (fun h => (y h : ℝ) + part j k (shortSet j y B v) h) (G.ray j i)| ≤
      D0 Ge * C2 m F.dim Ge * v ^ 2 := by
  have hd := long_dlog H hi
  have hbig := long_sqrt H hi
  obtain ⟨c1, -, c2, -⟩ := cc_ge m F.dim Ge
  have hv : (1 : ℝ) ≤ v := by exact_mod_cast H.one
  have hcc : (1 : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c1
  have hC2 : (C2 m F.dim Ge : ℝ) ≤ cc m F.dim Ge := by exact_mod_cast c2
  set sM := √(Ray.minCount y (G.ray j i) : ℝ)
  have h1v : (1 : ℝ) ≤ cc m F.dim Ge * v := one_le_mul_of_one_le_of_one_le hcc hv
  have hs0 : 0 < sM := by linarith
  refine ⟨hd.trans ?_, ?_⟩
  · have : (C2 m F.dim Ge : ℝ) * v ≤ cc m F.dim Ge * v := by gcongr
    rw [div_le_iff₀ hs0]; linarith
  · calc (k i : ℝ) * |dlog w _ (G.ray j i)| ≤ (D0 Ge * v * sM) * (C2 m F.dim Ge * v / sM) :=
          mul_le_mul (H.size i) hd (abs_nonneg _) (by positivity)
      _ = D0 Ge * C2 m F.dim Ge * v ^ 2 * (sM / sM) := by ring
      _ = D0 Ge * C2 m F.dim Ge * v ^ 2 := by rw [div_self hs0.ne', mul_one]

/-- Equation (13.7) and the sign of L_*. -/
theorem rest_bounds (H : Hyp w j k y Ge B v) :
    let S := shortSet j y B v
    (∀ h, part j k Sᶜ h ≠ 0 → 0 < base j k y S h) ∧
    G.rel w y j k = G.rel w y j (keep S k) * Real.exp (rest w j k y S) ∧
    0 < G.rel w y j (keep S k) ∧ G.rel w y j (keep S k) ≤ 1 ∧
    |rest w j k y S| ≤ C3 m F.dim Ge * v ^ 2 ∧ rest w j k y S ≤ 0 := by
  intro S
  have hb := base_real j k H.feasible S
  have touched : ∀ h, part j k Sᶜ h ≠ 0 → ∃ i ∉ S, G.ray j i h ≠ 0 := by
    intro h hh
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hh
    exact ⟨i, mem_compl.mp hi, right_ne_zero_of_mul hne⟩
  have hpos : ∀ h, part j k Sᶜ h ≠ 0 → 0 < base j k y S h := by
    intro h hh
    obtain ⟨hY, -, -⟩ := cell_bounds H (touched h hh)
    have : (0 : ℝ) < base j k y S h := by rw [hb]; linarith [Nat.cast_nonneg (α := ℝ) (y h)]
    exact_mod_cast this
  have hsplit := split w j k H.feasible S hpos
  have hP0 : 0 < G.rel w y j (keep S k) := by
    rw [rel_keep w j k H.feasible]; exact div_pos (q_pos _ _) (q_pos _ _)
  have hP1 : G.rel w y j (keep S k) ≤ 1 := G.rel_le_one H.mode j _
  refine ⟨hpos, hsplit, hP0, hP1, ?_, ?_⟩
  · have hY : (fun h => (base j k y S h : ℝ)) = fun h => (y h : ℝ) + part j k S h := funext hb
    have hlin : |dlog w (fun h => (base j k y S h : ℝ)) (part j k Sᶜ)| ≤
        F.dim * (D0 Ge * C2 m F.dim Ge * v ^ 2) := by
      rw [hY, dlog_part]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Sᶜ, |(k i : ℝ) * dlog w _ (G.ray j i)|
          ≤ ∑ _i ∈ Sᶜ, (D0 Ge * C2 m F.dim Ge * v ^ 2 : ℝ) := sum_le_sum fun i hi => by
            rw [abs_mul, Nat.abs_cast]; exact (long_bounds H (mem_compl.mp hi)).2
        _ ≤ ∑ _i : Fin F.dim, (D0 Ge * C2 m F.dim Ge * v ^ 2 : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcorr : ∀ h, |corr (base j k y S h) (part j k Sᶜ h)| ≤ 4 * (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2 := by
      intro h
      by_cases hh : part j k Sᶜ h = 0
      · rw [hh, corr_zero, abs_zero]; positivity
      obtain ⟨hY1, hY2, hY3⟩ := cell_bounds H (touched h hh)
      rw [← hb] at hY1 hY2 hY3
      have hB0 : (0 : ℝ) < base j k y S h := by linarith [Nat.cast_nonneg (α := ℝ) (y h)]
      refine (abs_corr_le (hpos h hh) (by linarith [abs_nonneg (part j k Sᶜ h : ℝ)])).trans ?_
      rw [div_le_iff₀ hB0]
      linarith
    have hnl : |∑ h, corr (base j k y S h) (part j k Sᶜ h)| ≤ m * (4 * (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2) :=
      (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun h _ => hcorr h).trans
        (le_of_eq (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])))
    have e : (C3 m F.dim Ge : ℝ) * v ^ 2 =
        F.dim * (D0 Ge * C2 m F.dim Ge * v ^ 2) + m * (4 * (C0 F.dim Ge : ℝ) ^ 2 * v ^ 2) := by
      push_cast [C3]; ring
    rw [rest, e]
    exact (abs_add_le _ _).trans (add_le_add hlin hnl)
  · have hmono := G.rel_antitone H.mode j (keep_le k S)
    rw [hsplit] at hmono
    have : Real.exp (rest w j k y S) ≤ 1 :=
      le_of_mul_le_mul_left (by linarith : G.rel w y j (keep S k) * Real.exp (rest w j k y S) ≤
        G.rel w y j (keep S k) * 1) hP0
    exact Real.exp_le_one_iff.mp this

/-- (13.1) for the short directions: k_i ≤ D₀ √B v² and the shift is at most C₀ √B v². -/
theorem short_bounds (H : Hyp w j k y Ge B v) :
    (∀ i ∈ shortSet j y B v, (k i : ℝ) ≤ D0 Ge * √(B : ℝ) * v ^ 2) ∧
    ∀ h, |(part j k (shortSet j y B v) h : ℝ)| ≤ C0 F.dim Ge * √(B : ℝ) * v ^ 2 := by
  have hk : ∀ i ∈ shortSet j y B v, (k i : ℝ) ≤ D0 Ge * √(B : ℝ) * v ^ 2 := by
    intro i hi
    have hM : (Ray.minCount y (G.ray j i) : ℝ) ≤ B * v ^ 2 := by
      have : Ray.minCount y (G.ray j i) ≤ B * v ^ 2 := (mem_filter.mp hi).2
      exact_mod_cast this
    have hs : √(Ray.minCount y (G.ray j i) : ℝ) ≤ √(B : ℝ) * v := by
      rw [show (√(B : ℝ) * v) = √((B : ℝ) * v ^ 2) by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]]
      exact Real.sqrt_le_sqrt hM
    calc (k i : ℝ) ≤ D0 Ge * v * √(Ray.minCount y (G.ray j i) : ℝ) := H.size i
      _ ≤ D0 Ge * v * (√(B : ℝ) * v) := by gcongr
      _ = _ := by ring
  refine ⟨hk, fun h => ?_⟩
  have e : (part j k (shortSet j y B v) h : ℝ) =
      ∑ i ∈ shortSet j y B v, (k i : ℝ) * (G.ray j i h : ℝ) := by simp [part]
  rw [e]
  calc |∑ i ∈ shortSet j y B v, (k i : ℝ) * (G.ray j i h : ℝ)|
      ≤ ∑ i ∈ shortSet j y B v, |(k i : ℝ) * (G.ray j i h : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ shortSet j y B v, D0 Ge * √(B : ℝ) * v ^ 2 * Ge := sum_le_sum fun i hi => by
        rw [abs_mul, Nat.abs_cast]
        refine mul_le_mul (hk i hi) ?_ (abs_nonneg _) (by positivity)
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast H.entry i h
    _ ≤ ∑ _i : Fin F.dim, D0 Ge * √(B : ℝ) * v ^ 2 * Ge :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast [C0]; ring

/-! ## Allocating the error backwards (Section 13.8) -/

theorem exp_sub_le {a c : ℝ} (ha : a ≤ 0) (hc : c ≤ 0) :
    |Real.exp a - Real.exp c| ≤ |a - c| := by
  wlog h : a ≤ c generalizing a c
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hc ha (le_of_not_ge h)
  have h1 := Real.add_one_le_exp (a - c)
  have h2 : Real.exp (a - c) * Real.exp c = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp c ≤ 1 := Real.exp_le_one_iff.mpr hc
  have h4 := Real.exp_pos c
  rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]

/-- Projecting an approximation of L_* ≤ 0 onto the negative half-line keeps the error. -/
theorem project {L S δ : ℝ} (hL : L ≤ 0) (h : |S - L| ≤ δ) :
    |Real.exp (min S 0) - Real.exp L| ≤ δ := by
  refine (exp_sub_le (min_le_right _ _) hL).trans ?_
  rcases le_total S 0 with hs | hs
  · rwa [min_eq_left hs]
  · rw [min_eq_right hs, zero_sub, abs_neg, abs_of_nonpos hL]
    rw [abs_of_nonneg (by linarith)] at h
    linarith

/-- With b_* = p + K + 10, an error 2 δ in exp(L_*) costs at most 2^(-p-9) after scaling. -/
theorem budget (p K : ℕ) {P E L : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hE : |E - Real.exp L| ≤ 2 * (1 / 2) ^ (p + K + 10)) :
    |2 ^ K * P * E - 2 ^ K * P * Real.exp L| ≤ (1 / 2) ^ (p + 9) := by
  have e : (2 : ℝ) ^ K * (2 * (1 / 2) ^ (p + K + 10)) = (1 / 2) ^ (p + 9) := by
    have : (2 : ℝ) ^ K * (1 / 2) ^ K = 1 := by rw [← mul_pow]; norm_num
    rw [show p + K + 10 = K + (p + 9) + 1 by ring, pow_add, pow_add]
    linear_combination (2 * (1 / 2) ^ (p + 9) * (1 / 2) ^ 1) * this
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← e]
  calc 2 ^ K * P * |E - Real.exp L| ≤ 2 ^ K * 1 * (2 * (1 / 2) ^ (p + K + 10)) := by gcongr
    _ = _ := by ring

end
end EntropyFiber.Shift
