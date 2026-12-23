module
public import EntropyFiber.Contracts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
namespace EntropyFiber.Ray
noncomputable section
variable {m : ℕ}

/-! ## Points and relative masses on one ray -/

def step (y : Point m) (g : Move m) (k : ℕ) : Move m := fun h => y h + k * g h

def Open (y : Point m) (g : Move m) (k : ℕ) : Prop := ∀ h, 0 ≤ step y g k h

/-- Relative mass at distance k, zero outside the nonnegative points. -/
def mass (w : Weights m) (y : Point m) (g : Move m) (k : ℕ) : ℝ := ratio w y (step y g k)

theorem Open.mono {y : Point m} {g : Move m} {j k : ℕ} (h : Open y g k) (hj : j ≤ k) :
    Open y g j := by
  intro i
  have hi := h i
  have hj' : (j : ℤ) ≤ k := by exact_mod_cast hj
  simp only [step] at hi ⊢
  rcases le_total 0 (g i) with hg|hg
  · positivity
  · nlinarith

theorem open_zero (y : Point m) (g : Move m) : Open y g 0 := by
  intro h; simp [step]

def cell (w : ℝ) (a : ℕ) : ℝ := Real.log a.factorial - a * Real.log w

theorem log_q (w : Weights m) (x : Point m) :
    Real.log (q w x) = -∑ h, cell (w.val h) (x h) := by
  rw [q, Real.log_prod (fun h _ => (div_pos (pow_pos (w.property h) _)
    (by exact_mod_cast Nat.factorial_pos (x h))).ne'), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Real.log_div (pow_pos (w.property h) _).ne' (by exact_mod_cast (Nat.factorial_pos _).ne'),
    Real.log_pow, cell]
  ring

theorem cell_add {w : ℝ} (a b : ℕ) :
    cell w (a + b) - cell w a =
      ∑ l ∈ Finset.range b, (Real.log ((a : ℝ) + l + 1) - Real.log w) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ← ih, ← add_assoc]
    simp only [cell]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos _).ne')]
    push_cast
    ring

/-- Negative log mass relative to the start. -/
def loss (w : Weights m) (y : Point m) (g : Move m) (k : ℕ) : ℝ :=
  ∑ h, (cell (w.val h) (step y g k h).toNat - cell (w.val h) (y h))

def diff (w : Weights m) (y : Point m) (g : Move m) (t : ℕ) (h : Fin m) : ℝ :=
  cell (w.val h) (step y g (t + 1) h).toNat - cell (w.val h) (step y g t h).toNat

theorem mass_open {w : Weights m} {y : Point m} {g : Move m} {k : ℕ} (hk : Open y g k) :
    mass w y g k = Real.exp (-loss w y g k) := by
  have hq := q_pos w (fun h => (step y g k h).toNat)
  rw [mass, ratio, ite_eq_left (show ∀ h, 0 ≤ step y g k h from hk), ← Real.exp_log (div_pos hq (q_pos w y)),
    Real.log_div hq.ne' (q_pos w y).ne', log_q, log_q, loss, Finset.sum_sub_distrib]
  congr 1
  ring

theorem mass_closed {w : Weights m} {y : Point m} {g : Move m} {k : ℕ} (hk : ¬ Open y g k) :
    mass w y g k = 0 := ite_eq_right hk

theorem mass_nonneg (w : Weights m) (y : Point m) (g : Move m) (k : ℕ) : 0 ≤ mass w y g k := by
  by_cases h : Open y g k
  · rw [mass_open h]; positivity
  · rw [mass_closed h]

theorem mass_pos_iff {w : Weights m} {y : Point m} {g : Move m} {k : ℕ} :
    0 < mass w y g k ↔ Open y g k := by
  refine ⟨fun h => by_contra fun hn => h.ne' (mass_closed hn), fun h => ?_⟩
  rw [mass_open h]; positivity

theorem mass_zero (w : Weights m) (y : Point m) (g : Move m) : mass w y g 0 = 1 := by
  rw [mass_open (open_zero y g)]
  simp [loss, step]

theorem loss_sum (w : Weights m) (y : Point m) (g : Move m) (k : ℕ) :
    loss w y g k = ∑ t ∈ Finset.range k, ∑ h, diff w y g t h := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold diff
  rw [Finset.sum_range_sub (fun t => cell (w.val h) (step y g t h).toNat)]
  simp [step]

/-! ## First differences, cell by cell -/

theorem diff_up (w : Weights m) (y : Point m) (g : Move m) (t : ℕ) (h : Fin m) {b : ℕ}
    (hb : g h = b) : diff w y g t h =
      ∑ l ∈ Finset.range b, (Real.log ((y h : ℝ) + t * b + l + 1) - Real.log (w.val h)) := by
  have h0 : (step y g t h).toNat = y h + t * b := by
    rw [step, hb]; exact_mod_cast Int.toNat_natCast (y h + t * b)
  have h1 : (step y g (t + 1) h).toNat = y h + t * b + b := by
    rw [step, hb, show ((y h : ℤ) + ((t + 1 : ℕ) : ℤ) * b) = ((y h + t * b + b : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  rw [diff, h0, h1, cell_add]
  push_cast
  rfl

theorem diff_down (w : Weights m) (y : Point m) (g : Move m) (t : ℕ) (h : Fin m) {b : ℕ}
    (hb : g h = -b) (ho : 0 ≤ step y g (t + 1) h) : diff w y g t h =
      -∑ l ∈ Finset.range b,
        (Real.log ((y h : ℝ) - (t + 1) * b + l + 1) - Real.log (w.val h)) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le ho
  have h0 : step y g t h = ((a + b : ℕ) : ℤ) := by
    simp only [step, hb] at ha ⊢
    push_cast at ha ⊢
    linarith
  have hr : (y h : ℝ) - (t + 1) * b = a := by
    have : (y h : ℤ) - (t + 1) * b = a := by
      simp only [step, hb] at ha
      push_cast at ha
      linarith
    exact_mod_cast this
  rw [diff, h0, ha, Int.toNat_natCast, Int.toNat_natCast, hr, ← cell_add]
  ring

theorem diff_mono (w : Weights m) {y : Point m} {g : Move m} {t u : ℕ} (htu : t ≤ u)
    (ho : Open y g (u + 1)) (h : Fin m) : diff w y g t h ≤ diff w y g u h := by
  have htu' : (t : ℝ) ≤ u := by exact_mod_cast htu
  rcases le_total 0 (g h) with hg|hg
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hg
    rw [diff_up w y g t h hb, diff_up w y g u h hb]
    gcongr
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hg)
    have hb' : g h = -b := by omega
    have hu := ho h
    rw [diff_down w y g t h hb' (ho.mono (by omega) h), diff_down w y g u h hb' hu]
    have hr : (0 : ℝ) ≤ (y h : ℝ) - (u + 1) * b := by
      simp only [step, hb'] at hu
      have : (0 : ℤ) ≤ (y h : ℤ) - (u + 1) * b := by push_cast at hu; linarith
      exact_mod_cast this
    gcongr

/-- The cell attaining the minimum gives curvature even at a tie. -/
theorem diff_low (w : Weights m) {y : Point m} {g : Move m} {t G : ℕ} (h : Fin m)
    (hg : g h ≠ 0) (hG : (g h).natAbs ≤ G) (ho : Open y g (t + 1)) :
    (t : ℝ) / ((y h + 1 : ℕ) + G * t) ≤ diff w y g t h - diff w y g 0 h := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hy : (0 : ℝ) ≤ y h := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hg with hn|hp
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn.le)
    have hb' : g h = -b := by omega
    have hb1 : 1 ≤ b := by omega
    have hbG : (b : ℝ) ≤ G := by exact_mod_cast (by omega : b ≤ G)
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hu := ho h
    rw [diff_down w y g t h hb' hu, diff_down w y g 0 h hb' (ho.mono (by omega) h)]
    have hr : (0 : ℝ) ≤ (y h : ℝ) - (t + 1) * b := by
      simp only [step, hb'] at hu
      have : (0 : ℤ) ≤ (y h : ℤ) - (t + 1) * b := by push_cast at hu; linarith
      exact_mod_cast this
    have hpos : (0 : ℝ) < (y h : ℝ) - t * b := by linarith
    have hyp : (0 : ℝ) < y h := by nlinarith
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    have hterm := Finset.single_le_sum (s := Finset.range b)
      (f := fun l : ℕ => (Real.log ((y h : ℝ) - ((0 : ℕ) + 1) * b + l + 1) - Real.log (w.val h)) -
        (Real.log ((y h : ℝ) - (t + 1) * b + l + 1) - Real.log (w.val h)))
      (fun l _ => by
        have : Real.log ((y h : ℝ) - (t + 1) * b + l + 1) ≤
            Real.log ((y h : ℝ) - ((0 : ℕ) + 1) * b + l + 1) := by
          apply Real.log_le_log (by positivity)
          push_cast
          nlinarith
        linarith) (Finset.mem_range.mpr (by omega : b - 1 < b))
    refine le_trans ?_ hterm
    have e1 : (y h : ℝ) - ((0 : ℕ) + 1) * b + ((b - 1 : ℕ) : ℝ) + 1 = y h := by
      rw [Nat.cast_sub hb1]; push_cast; ring
    have e2 : (y h : ℝ) - (t + 1) * b + ((b - 1 : ℕ) : ℝ) + 1 = y h - t * b := by
      rw [Nat.cast_sub hb1]; push_cast; ring
    rw [e1, e2]
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hyp hpos)
    rw [Real.log_div hyp.ne' hpos.ne', inv_div] at hl
    have hc : (t : ℝ) / ((y h + 1 : ℕ) + G * t) ≤ 1 - ((y h : ℝ) - t * b) / y h := by
      rw [one_sub_div hyp.ne', div_le_div_iff₀ (by positivity) hyp]
      push_cast
      have : 0 ≤ (t : ℝ) * b * (1 + G * t) := by positivity
      nlinarith [mul_nonneg (mul_nonneg ht hy) (sub_nonneg.mpr hbr)]
    linarith
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hp.le
    have hb1 : 1 ≤ b := by omega
    have hbG : (b : ℝ) ≤ G := by exact_mod_cast (by omega : b ≤ G)
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    rw [diff_up w y g t h hb, diff_up w y g 0 h hb, ← Finset.sum_sub_distrib]
    have hterm := Finset.single_le_sum (s := Finset.range b)
      (f := fun l : ℕ => (Real.log ((y h : ℝ) + t * b + l + 1) - Real.log (w.val h)) -
        (Real.log ((y h : ℝ) + (0 : ℕ) * b + l + 1) - Real.log (w.val h)))
      (fun l _ => by
        have : Real.log ((y h : ℝ) + (0 : ℕ) * b + l + 1) ≤
            Real.log ((y h : ℝ) + t * b + l + 1) := by
          gcongr
          exact Nat.zero_le t
        linarith) (Finset.mem_range.mpr (by omega : 0 < b))
    refine le_trans ?_ hterm
    have hM : (0 : ℝ) < y h + 1 := by positivity
    have hN : (0 : ℝ) < y h + 1 + t * b := by positivity
    have e1 : (y h : ℝ) + t * b + (0 : ℕ) + 1 = y h + 1 + t * b := by push_cast; ring
    have e2 : (y h : ℝ) + (0 : ℕ) * b + (0 : ℕ) + 1 = y h + 1 := by push_cast; ring
    rw [e1, e2]
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos hN hM)
    rw [Real.log_div hN.ne' hM.ne', inv_div] at hl
    have hc : (t : ℝ) / ((y h + 1 : ℕ) + G * t) ≤ 1 - ((y h : ℝ) + 1) / (y h + 1 + t * b) := by
      rw [one_sub_div hN.ne', div_le_div_iff₀ (by positivity) hN]
      push_cast
      have h1 : 0 ≤ (t : ℝ) * (y h + 1) * (b - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hbr)
      have h2 : 0 ≤ (t : ℝ) * t * b * (G - 1) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith

theorem sum_range_le {b : ℕ} {f : ℕ → ℝ} {c : ℝ} (h : ∀ l ∈ Finset.range b, f l ≤ c) :
    ∑ l ∈ Finset.range b, f l ≤ b * c := by
  simpa using Finset.sum_le_sum h

theorem log_ratio_le {a c : ℝ} (hc : 0 < c) (hac : c ≤ a) (h : a ≤ 2 * c) :
    Real.log a - Real.log c ≤ 2 * (a - c) / a := by
  have ha : 0 < a := hc.trans_le hac
  have hl := Real.log_le_sub_one_of_pos (div_pos ha hc)
  rw [Real.log_div ha.ne' hc.ne'] at hl
  refine hl.trans ?_
  rw [div_sub_one hc.ne', div_le_div_iff₀ hc ha]
  nlinarith [mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr h)]

/-- Upper curvature bound, used only on an initial segment. -/
theorem diff_high (w : Weights m) {y : Point m} {g : Move m} {t G M : ℕ} (h : Fin m)
    (hG1 : 1 ≤ G) (hG : (g h).natAbs ≤ G) (hM : g h ≠ 0 → M ≤ y h + 1)
    (hk : 4 * G * (t + 1) ≤ M) (ho : Open y g (t + 1)) :
    diff w y g t h - diff w y g 0 h ≤ 4 * G ^ 2 * t / M := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by nlinarith : 0 < M)
  have hG0 : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hkr : 4 * (G : ℝ) * (t + 1) ≤ M := by exact_mod_cast hk
  have card {b : ℕ} (hbG : (b : ℝ) ≤ G) : (b : ℝ) * (4 * G * t / M) ≤ 4 * G ^ 2 * t / M := by
    calc (b : ℝ) * (4 * G * t / M) ≤ G * (4 * G * t / M) := by gcongr
      _ = _ := by ring
  rcases le_total 0 (g h) with hp|hn
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hp
    have hbG : (b : ℝ) ≤ G := by exact_mod_cast (by omega : b ≤ G)
    rw [diff_up w y g t h hb, diff_up w y g 0 h hb, ← Finset.sum_sub_distrib]
    refine le_trans (sum_range_le (c := 4 * G * t / M) fun l hl => ?_) ?_
    · have hbM : (M : ℝ) ≤ y h + 1 := by
        have := hM (by have := Finset.mem_range.mp hl; omega)
        exact_mod_cast this
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hc : (0 : ℝ) < y h + l + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (show (0 : ℝ) < y h + t * b + l + 1 by positivity) hc)
      rw [Real.log_div (by positivity) hc.ne', div_sub_one hc.ne'] at hlog
      have hq : ((y h : ℝ) + t * b + l + 1 - (y h + l + 1)) / (y h + l + 1) ≤ 4 * G * t / M := by
        rw [div_le_div_iff₀ hc hM0]
        have h1 : (t : ℝ) * b * M ≤ t * G * (y h + l + 1) := by gcongr; linarith
        have h2 : 0 ≤ (t : ℝ) * G * (y h + l + 1) := by positivity
        nlinarith
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith
    · exact card hbG
  · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hn)
    have hb' : g h = -b := by omega
    have hbG : (b : ℝ) ≤ G := by exact_mod_cast (by omega : b ≤ G)
    rw [diff_down w y g t h hb' (ho h), diff_down w y g 0 h hb' (ho.mono (by omega) h),
      neg_sub_neg, ← Finset.sum_sub_distrib]
    refine le_trans (sum_range_le (c := 4 * G * t / M) fun l hl => ?_) ?_
    · have hbM : (M : ℝ) ≤ y h + 1 := by
        have := hM (by have := Finset.mem_range.mp hl; omega)
        exact_mod_cast this
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have htb : (t : ℝ) * b ≤ t * G := by gcongr
      have hbt : (t + 1 : ℝ) * b ≤ (t + 1) * G := by gcongr
      set a : ℝ := (y h : ℝ) - b + l + 1 with ha
      have haM : 3 * (M : ℝ) / 4 ≤ a := by nlinarith
      have hc : (0 : ℝ) < a - t * b := by nlinarith
      have hlog := log_ratio_le hc (by nlinarith [mul_nonneg ht (Nat.cast_nonneg (α := ℝ) b)])
        (show a ≤ 2 * (a - t * b) by nlinarith)
      have e1 : (y h : ℝ) - ((0 : ℕ) + 1) * b + l + 1 = a := by rw [ha]; push_cast; ring
      have e2 : (y h : ℝ) - (t + 1) * b + l + 1 = a - t * b := by rw [ha]; ring
      rw [e1, e2]
      have ha0 : 0 < a := by linarith
      have hq : 2 * (a - (a - t * b)) / a ≤ 4 * G * t / M := by
        rw [div_le_div_iff₀ ha0 hM0]
        have h1 : (t : ℝ) * b * M ≤ t * G * (4 * a / 3) := by gcongr; linarith
        have h2 : 0 ≤ (t : ℝ) * G * a := by positivity
        nlinarith
      linarith
    · exact card hbG

/-! ## Discrete convexity and the two loss bounds -/

theorem loss_one (w : Weights m) (y : Point m) (g : Move m) :
    loss w y g 1 = ∑ h, diff w y g 0 h := by rw [loss_sum, Finset.sum_range_one]

theorem loss_add {w : Weights m} {y : Point m} {g : Move m} {t n : ℕ} (ho : Open y g (t + n)) :
    loss w y g t + loss w y g n ≤ loss w y g (t + n) := by
  rw [loss_sum w y g (t + n), Finset.sum_range_add, ← loss_sum, loss_sum w y g n]
  gcongr with l hl h
  exact diff_mono w (Nat.le_add_left l t)
    (ho.mono (by have := Finset.mem_range.mp hl; omega)) h

theorem mass_mul {w : Weights m} {y : Point m} {g : Move m} {t n : ℕ} (ho : Open y g (t + n)) :
    mass w y g (t + n) ≤ mass w y g t * mass w y g n := by
  rw [mass_open ho, mass_open (ho.mono (Nat.le_add_right t n)),
    mass_open (ho.mono (Nat.le_add_left n t)), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [loss_add (w := w) ho]

/-- Least count plus one among the changing cells. -/
def minCount (y : Point m) (g : Move m) : ℕ := sInf ((fun h => y h + 1) '' {h | g h ≠ 0})

theorem minCount_le {y : Point m} {g : Move m} {h : Fin m} (hg : g h ≠ 0) :
    minCount y g ≤ y h + 1 := Nat.sInf_le ⟨h, hg, rfl⟩

theorem minCount_mem (y : Point m) {g : Move m} (hg : g ≠ 0) :
    ∃ h, g h ≠ 0 ∧ y h + 1 = minCount y g := by
  obtain ⟨h, hh⟩ := Function.ne_iff.mp hg
  exact Nat.sInf_mem (s := (fun h => y h + 1) '' {h | g h ≠ 0}) ⟨_, h, hh, rfl⟩

theorem minCount_pos (y : Point m) {g : Move m} (hg : g ≠ 0) : 0 < minCount y g := by
  obtain ⟨h, _, hh⟩ := minCount_mem y hg
  omega

/-- Last feasible step, attained at a decreasing cell. -/
def limit (y : Point m) (g : Move m) : ℕ := sInf ((fun h => y h / (g h).natAbs) '' {h | g h < 0})

theorem open_iff (y : Point m) {g : Move m} (hd : ∃ h, g h < 0) (k : ℕ) :
    Open y g k ↔ k ≤ limit y g := by
  have hcell (h : Fin m) (hg : g h < 0) : 0 ≤ step y g k h ↔ k ≤ y h / (g h).natAbs := by
    rw [Nat.le_div_iff_mul_le (by omega), step]
    have : (k : ℤ) * g h = -((k * (g h).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_neg hg]
      ring
    rw [this]
    omega
  constructor
  · intro ho
    obtain ⟨h, hh⟩ := hd
    obtain ⟨i, hi, he⟩ := Nat.sInf_mem (s := (fun h => y h / (g h).natAbs) '' {h | g h < 0})
      ⟨_, h, hh, rfl⟩
    rw [limit, ← he]
    exact (hcell i hi).mp (ho i)
  · intro hk h
    rcases lt_or_ge (g h) 0 with hg|hg
    · exact (hcell h hg).mpr (hk.trans (Nat.sInf_le ⟨h, hg, rfl⟩))
    · simp only [step]; positivity

theorem open_near {y : Point m} {g : Move m} {G k : ℕ} (hG : ∀ h, (g h).natAbs ≤ G)
    (hk : 4 * G * k ≤ minCount y g) : Open y g k := by
  intro h
  by_cases hg : g h = 0
  · simp [step, hg]
  have h1 := minCount_le (y := y) hg
  have h2 : k * (g h).natAbs ≤ k * G := Nat.mul_le_mul_left k (hG h)
  have h3 : -((k * (g h).natAbs : ℕ) : ℤ) ≤ k * g h := by
    push_cast
    nlinarith [neg_abs_le (g h), Int.natCast_nonneg k]
  have h4 : 4 * G * k = 4 * (k * G) := by ring
  simp only [step]
  omega

theorem sum_id (k : ℕ) : ∑ t ∈ Finset.range k, (t : ℝ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem loss_low (w : Weights m) {y : Point m} {g : Move m} {G k : ℕ} (hg : g ≠ 0)
    (hG : ∀ h, (g h).natAbs ≤ G) (ho : Open y g k) :
    k * loss w y g 1 + k * (k - 1) / (2 * (minCount y g + G * k)) ≤ loss w y g k := by
  obtain ⟨i, hi, hM⟩ := minCount_mem y hg
  have hM0 : (0 : ℝ) < minCount y g := by exact_mod_cast minCount_pos y hg
  have hD : ∀ t ∈ Finset.range k,
      loss w y g 1 + t / (minCount y g + G * k) ≤ ∑ h, diff w y g t h := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    have hot : Open y g (t + 1) := ho.mono (by omega)
    have h1 := diff_low w i hi (hG i) hot
    rw [hM] at h1
    have h2 := Finset.single_le_sum (f := fun h => diff w y g t h - diff w y g 0 h)
      (fun h _ => sub_nonneg.mpr (diff_mono w (Nat.zero_le t) hot h)) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← loss_one] at h2
    have h3 : (t : ℝ) / (minCount y g + G * k) ≤ t / (minCount y g + G * t) := by gcongr
    linarith
  rw [loss_sum w y g k]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hD)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_id]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_div]

theorem loss_high (w : Weights m) {y : Point m} {g : Move m} {G k : ℕ} (hG1 : 1 ≤ G)
    (hG : ∀ h, (g h).natAbs ≤ G) (hk : 4 * G * k ≤ minCount y g) :
    loss w y g k ≤ k * loss w y g 1 + 2 * m * G ^ 2 * (k * (k - 1)) / minCount y g := by
  have ho := open_near hG hk
  have hD : ∀ t ∈ Finset.range k, ∑ h, diff w y g t h ≤
      loss w y g 1 + t * (4 * m * G ^ 2 / minCount y g) := by
    intro t ht
    have ht' : t + 1 ≤ k := Finset.mem_range.mp ht
    have h1 : ∑ h, (diff w y g t h - diff w y g 0 h) ≤
        ∑ _h : Fin m, 4 * (G : ℝ) ^ 2 * t / minCount y g :=
      Finset.sum_le_sum fun h _ => diff_high w h hG1 (hG h) (fun hg => minCount_le hg)
        ((Nat.mul_le_mul_left _ ht').trans hk) (ho.mono ht')
    rw [Finset.sum_sub_distrib, ← loss_one] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (m : ℝ) * (4 * (G : ℝ) ^ 2 * t / minCount y g) =
      t * (4 * m * G ^ 2 / minCount y g) := by ring
    linarith
  rw [loss_sum w y g k]
  refine (Finset.sum_le_sum hD).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_id]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ## The width -/

def rho (w : Weights m) (y : Point m) (g : Move m) : ℝ := mass w y g 1

/-- T = 2 ^ timeExp, with timeExp = floor (log₂ M / 2). -/
def timeExp (y : Point m) (g : Move m) : ℕ := Nat.log 2 (minCount y g) / 2

def drop (w : Weights m) (y : Point m) (g : Move m) : ℝ :=
  1 - rho w y g + 1 / 2 ^ timeExp y g

/-- s = 2 ^ scaleExp. -/
def scaleExp (w : Weights m) (y : Point m) (g : Move m) : ℕ :=
  ⌈Real.logb 2 (max 1 (1 / drop w y g))⌉₊

/-- D₀ = 2 ^ multExp G is the least power of two at least 32 (G+1). -/
def multExp (G : ℕ) : ℕ := Nat.clog 2 (32 * (G + 1))

def widthExp (w : Weights m) (y : Point m) (g : Move m) (G : ℕ) : ℕ :=
  multExp G + scaleExp w y g

def width (w : Weights m) (y : Point m) (g : Move m) (G : ℕ) : ℕ := 2 ^ widthExp w y g G

def eta (m G : ℕ) : ℝ := 1 / (16 * m * G ^ 2)

def initial (w : Weights m) (y : Point m) (g : Move m) (G : ℕ) : ℕ :=
  ⌊eta m G * 2 ^ scaleExp w y g⌋₊

variable {w : Weights m} {y : Point m} {g : Move m} {G : ℕ}

theorem drop_pos (hr : rho w y g ≤ 1) : 0 < drop w y g := by
  have : (0 : ℝ) < 1 / 2 ^ timeExp y g := by positivity
  unfold drop
  linarith

/-- Integer characterization of the rounded scale, including equality. -/
theorem scaleExp_le_iff (hr : rho w y g ≤ 1) (k : ℕ) :
    scaleExp w y g ≤ k ↔ 1 ≤ 2 ^ k * drop w y g := by
  rw [scaleExp, Nat.ceil_le, Real.logb_le_iff_le_rpow one_lt_two (by positivity),
    Real.rpow_natCast, max_le_iff, div_le_iff₀ (drop_pos hr)]
  exact and_iff_right (one_le_pow₀ one_le_two)

theorem scale_mul (hr : rho w y g ≤ 1) : 1 ≤ 2 ^ scaleExp w y g * drop w y g :=
  (scaleExp_le_iff hr _).mp le_rfl

theorem scale_min (hr : rho w y g ≤ 1) (hs : 0 < scaleExp w y g) :
    2 ^ scaleExp w y g * drop w y g < 2 := by
  have h := mt (scaleExp_le_iff hr (scaleExp w y g - 1)).mpr (by omega)
  have he : (2 : ℝ) ^ scaleExp w y g = 2 * 2 ^ (scaleExp w y g - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  rw [he]
  linarith [not_le.mp h]

theorem scaleExp_le_time (hr : rho w y g ≤ 1) : scaleExp w y g ≤ timeExp y g := by
  rw [scaleExp_le_iff hr, drop, mul_add, mul_one_div_cancel (by positivity)]
  have : (0 : ℝ) ≤ 2 ^ timeExp y g * (1 - rho w y g) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem time_sq (y : Point m) {g : Move m} (hg : g ≠ 0) :
    ((2 : ℝ) ^ timeExp y g) ^ 2 ≤ minCount y g ∧
    (minCount y g : ℝ) < 4 * ((2 : ℝ) ^ timeExp y g) ^ 2 := by
  have hM := (minCount_pos y hg).ne'
  constructor
  · have : (2 ^ timeExp y g) ^ 2 ≤ minCount y g := by
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ 2)).trans
        (Nat.pow_log_le_self 2 hM)
    exact_mod_cast this
  · have : minCount y g < 4 * (2 ^ timeExp y g) ^ 2 := by
      have h := Nat.lt_pow_succ_log_self one_lt_two (minCount y g)
      refine h.trans_le ?_
      rw [← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by unfold timeExp; omega)
    exact_mod_cast this

theorem mult_ge (G : ℕ) : 32 * (G + 1) ≤ 2 ^ multExp G := Nat.le_pow_clog one_lt_two _

theorem width_pos : 0 < width w y g G := Nat.two_pow_pos _

theorem width_eq : (width w y g G : ℝ) = 2 ^ multExp G * 2 ^ scaleExp w y g := by
  simp [width, widthExp, pow_add]

theorem width_le (hg : g ≠ 0) (hr : rho w y g ≤ 1) :
    (width w y g G : ℝ) ≤ 2 ^ multExp G * √(minCount y g) := by
  rw [width_eq]
  gcongr
  exact (pow_le_pow_right₀ one_le_two (scaleExp_le_time hr)).trans
    (Real.le_sqrt_of_sq_le (time_sq y hg).1)

theorem loss_one_nonneg (hr : rho w y g ≤ 1) (ho : Open y g 1) : 0 ≤ loss w y g 1 := by
  rw [rho, mass_open ho, Real.exp_le_one_iff] at hr
  linarith

theorem le_one (hg : g ≠ 0) (hr : rho w y g ≤ 1) (k : ℕ) : mass w y g k ≤ 1 := by
  by_cases ho : Open y g k
  · rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact (mass_zero w y g).le
    have h1 := loss_low w hg (fun h => Finset.le_sup (f := fun h => (g h).natAbs)
      (Finset.mem_univ h)) ho
    have h2 := loss_one_nonneg hr (ho.mono hk)
    have h3 : (0 : ℝ) ≤ k - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [mass_open ho, Real.exp_le_one_iff, neg_nonpos]
    exact le_trans (by positivity) h1
  · rw [mass_closed ho]; exact zero_le_one

/-- One full width halves the mass, also for a tie or a blocked ray. -/
theorem half (hg : g ≠ 0) (hG : ∀ h, (g h).natAbs ≤ G) (hr : rho w y g ≤ 1) :
    mass w y g (width w y g G) ≤ 1 / 2 := by
  by_cases ho : Open y g (width w y g G)
  swap
  · rw [mass_closed ho]; norm_num
  have ho1 : Open y g 1 := ho.mono width_pos
  have ha := loss_one_nonneg hr ho1
  have hlow := loss_low w hg hG ho
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hM0 : (0 : ℝ) < minCount y g := by exact_mod_cast minCount_pos y hg
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hD : 32 * ((G : ℝ) + 1) ≤ 2 ^ multExp G := by exact_mod_cast mult_ge G
  have hG1 : (1 : ℝ) ≤ G := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    have hi' : g i ≠ 0 := hi
    have := hG i
    exact_mod_cast (by omega : 1 ≤ G)
  have hs1 : (1 : ℝ) ≤ 2 ^ scaleExp w y g := one_le_pow₀ one_le_two
  have hsu := scale_mul hr
  have hrho : 1 - rho w y g ≤ loss w y g 1 := by
    rw [rho, mass_open ho1]
    linarith [Real.add_one_le_exp (-loss w y g 1)]
  have hT := (time_sq y hg).2
  have hT0 : (0 : ℝ) < 2 ^ timeExp y g := by positivity
  rw [drop, mul_add, mul_one_div] at hsu
  have hwe := width_eq (w := w) (y := y) (g := g) (G := G)
  suffices h : Real.log 2 ≤ loss w y g (width w y g G) by
    rw [mass_open ho, one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg h)
  generalize (width w y g G : ℝ) = n at hlow hwe
  generalize (2 : ℝ) ^ multExp G = D at hD hwe
  generalize (2 : ℝ) ^ scaleExp w y g = s at hs1 hsu hwe
  generalize (2 : ℝ) ^ timeExp y g = T at hT hT0 hsu
  have hDs : 64 * s ≤ n := by rw [hwe]; nlinarith
  have hn : 64 ≤ n := by linarith
  have hcurv : 0 ≤ n * (n - 1) / (2 * (minCount y g + G * n)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  rcases le_total (1 / 2) (s * (1 - rho w y g)) with h1|h1
  · have h2 : 1 / 2 ≤ s * loss w y g 1 := h1.trans (by gcongr)
    have h3 : 32 ≤ n * loss w y g 1 := by
      rw [hwe, mul_assoc]
      nlinarith
    linarith
  · have h2 : 1 / 2 ≤ s / T := by linarith
    rw [div_le_div_iff₀ two_pos hT0] at h2
    have h3 : (minCount y g : ℝ) ≤ 16 * s ^ 2 := by nlinarith
    have h4 : 4096 * s ^ 2 ≤ n ^ 2 := by nlinarith
    have h5 : 32 * (G : ℝ) * n ≤ n ^ 2 := by
      have : 32 * (G : ℝ) ≤ n := by rw [hwe]; nlinarith
      nlinarith
    have h6 : 1 ≤ n * (n - 1) / (2 * (minCount y g + G * n)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h7 : 0 ≤ n * loss w y g 1 := mul_nonneg (by linarith) ha
    linarith

/-- The geometric envelope along one ray. -/
theorem decay (hg : g ≠ 0) (hG : ∀ h, (g h).natAbs ≤ G) (hr : rho w y g ≤ 1) (k : ℕ) :
    mass w y g k ≤ (1 / 2) ^ (k / width w y g G) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases ho : Open y g k
    swap
    · rw [mass_closed ho]; positivity
    rcases lt_or_ge k (width w y g G) with hk|hk
    · rw [Nat.div_eq_of_lt hk, pow_zero]
      exact le_one hg hr k
    · have hp := width_pos (w := w) (y := y) (g := g) (G := G)
      have he : k - width w y g G + width w y g G = k := Nat.sub_add_cancel hk
      rw [Nat.div_eq_sub_div hp hk, pow_succ]
      calc mass w y g k
          ≤ mass w y g (k - width w y g G) * mass w y g (width w y g G) := by
            conv_lhs => rw [← he]
            exact mass_mul (by rwa [he])
        _ ≤ _ := mul_le_mul (ih _ (by omega)) (half hg hG hr) (mass_nonneg ..) (by positivity)

/-- The initial segment has at least half the starting mass at every point. -/
theorem start (hg : g ≠ 0) (hG : ∀ h, (g h).natAbs ≤ G) (hr : rho w y g ≤ 1) {k : ℕ}
    (hk : k ≤ initial w y g G) : 1 / 2 ≤ mass w y g k := by
  rcases Nat.eq_zero_or_pos k with rfl|hk0
  · rw [mass_zero]; norm_num
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
  have hi' : g i ≠ 0 := hi
  have hG1 : 1 ≤ G := by have := hG i; omega
  have hm1 : 1 ≤ m := i.pos
  have hG1r : (1 : ℝ) ≤ G := by exact_mod_cast hG1
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hGG : (G : ℝ) ≤ G ^ 2 := by nlinarith
  have hmG : (G : ℝ) ^ 2 ≤ m * G ^ 2 := by nlinarith [sq_nonneg (G : ℝ)]
  have hks : 16 * (m * (G : ℝ) ^ 2) * k ≤ 2 ^ scaleExp w y g := by
    have h := (Nat.le_floor_iff (by unfold eta; positivity)).mp hk
    rw [eta, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hs0 : 0 < scaleExp w y g := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hks
    nlinarith
  have hsu := scale_min hr hs0
  have hsT := pow_le_pow_right₀ (one_le_two (α := ℝ)) (scaleExp_le_time hr)
  have hTM := (time_sq y hg).1
  have hT : (0 : ℝ) < 1 / 2 ^ timeExp y g := by positivity
  rw [drop] at hsu
  generalize (2 : ℝ) ^ scaleExp w y g = s at hks hsu hsT
  have hP : 1 ≤ m * (G : ℝ) ^ 2 := by linarith
  have hsk : 16 * k ≤ s := by nlinarith
  have hs : 16 ≤ s := by linarith
  have hsM : s ^ 2 ≤ minCount y g := le_trans (by gcongr) hTM
  have hnear : 4 * G * k ≤ minCount y g := by
    have : 4 * (G : ℝ) * k ≤ minCount y g := by nlinarith
    exact_mod_cast this
  have ho := open_near hG hnear
  have ho1 := ho.mono hk0
  have hrs : s * (1 - rho w y g) < 2 := by nlinarith
  have hrho : 7 / 8 ≤ rho w y g := by nlinarith
  have hloss : loss w y g 1 ≤ 2 * (1 - rho w y g) := by
    have h1 : loss w y g 1 = Real.log (rho w y g)⁻¹ := by
      rw [rho, mass_open ho1, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hr0 : 0 < rho w y g := by linarith
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
    have h3 : (rho w y g)⁻¹ - 1 ≤ 2 * (1 - rho w y g) := by
      rw [inv_eq_one_div, div_sub_one hr0.ne', div_le_iff₀ hr0]
      nlinarith
    linarith
  have hhigh := loss_high w hG1 hG hnear
  have hM0 : (0 : ℝ) < minCount y g := lt_of_lt_of_le (by positivity) hsM
  have h1 : k * loss w y g 1 ≤ 1 / 4 := by
    have : 16 * (k * loss w y g 1) ≤ 4 := by
      calc 16 * (k * loss w y g 1) ≤ 16 * (k * (2 * (1 - rho w y g))) := by gcongr
        _ = 2 * (16 * k * (1 - rho w y g)) := by ring
        _ ≤ 2 * (s * (1 - rho w y g)) := by
          have : 0 ≤ 1 - rho w y g := by linarith
          gcongr
        _ ≤ 4 := by linarith
    linarith
  have h2 : 2 * m * (G : ℝ) ^ 2 * (k * (k - 1)) / minCount y g ≤ 1 / 4 := by
    rw [div_le_iff₀ hM0]
    have a1 : 2 * m * (G : ℝ) ^ 2 * (k * (k - 1)) ≤ (16 * (m * (G : ℝ) ^ 2) * k) * k / 8 := by
      have : 0 ≤ m * (G : ℝ) ^ 2 * k := by positivity
      nlinarith
    have a2 : (16 * (m * (G : ℝ) ^ 2) * k) * k ≤ s * s := by gcongr; linarith
    nlinarith
  have hlog := Real.log_two_gt_d9
  rw [mass_open ho, one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
  exact Real.exp_le_exp.mpr (by linarith)

theorem start_sum (hg : g ≠ 0) (hG : ∀ h, (g h).natAbs ≤ G) (hr : rho w y g ≤ 1) :
    ((initial w y g G : ℝ) + 1) / 2 ≤
      ∑ k ∈ Finset.range (initial w y g G + 1), mass w y g k := by
  have h := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (initial w y g G + 1)) =>
    start hg hG hr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  push_cast at h
  linarith

/-- The initial count is proportional to the width, even when it is a single point. -/
theorem initial_width (w : Weights m) (y : Point m) (g : Move m) (G : ℕ) :
    eta m G / 2 ^ multExp G * width w y g G ≤ initial w y g G + 1 := by
  rw [width_eq]
  have he : eta m G / 2 ^ multExp G * (2 ^ multExp G * 2 ^ scaleExp w y g) =
      eta m G * 2 ^ scaleExp w y g := by field_simp
  rw [he]
  exact (Nat.lt_floor_add_one _).le

/-! ## Blocked, tied and short directions -/

theorem blocked (hd : ∃ h, g h < 0) (hl : limit y g = 0) :
    rho w y g = 0 ∧ scaleExp w y g = 0 ∧ ∀ k, 0 < k → mass w y g k = 0 := by
  have hc (k : ℕ) (hk : 0 < k) : mass w y g k = 0 :=
    mass_closed (by rw [open_iff y hd]; omega)
  have hr : rho w y g = 0 := hc 1 one_pos
  refine ⟨hr, Nat.le_zero.mp ((scaleExp_le_iff (hr.trans_le zero_le_one) 0).mpr ?_), hc⟩
  have : (0 : ℝ) < 1 / 2 ^ timeExp y g := by positivity
  rw [drop, hr]
  linarith

theorem tied (hr : rho w y g = 1) : scaleExp w y g = timeExp y g := by
  refine le_antisymm (scaleExp_le_time hr.le) ?_
  have h := scale_mul hr.le
  rw [drop, hr, sub_self, zero_add, mul_one_div, one_le_div₀ (by positivity)] at h
  exact (pow_le_pow_iff_right₀ one_lt_two).mp h

theorem short (hr : rho w y g ≤ 1) (hM : minCount y g < 4) : scaleExp w y g = 0 := by
  have h : timeExp y g = 0 := by
    have := Nat.log_lt_of_lt_pow' (b := 2) (x := 2) two_ne_zero hM
    unfold timeExp
    omega
  exact Nat.le_zero.mp (h ▸ scaleExp_le_time hr)

/-! ## Rays of a fan -/

variable {s : ℕ} {A : Model s m} {b : RHS s} {F : Face A b}

theorem kernel_sum (hk : F.kernel g) : ∑ h, g h = 0 := by
  simpa [Matrix.mulVec, dotProduct, A.ones] using congrFun hk.1 A.total

theorem exists_neg (hk : F.kernel g) (hg : g ≠ 0) : ∃ h, g h < 0 := by
  by_contra! hn
  exact hg (funext fun h =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp (kernel_sum hk) h (Finset.mem_univ h))

theorem rho_le_one (hk : F.kernel g) (hy : IsMode A w b y) : rho w y g ≤ 1 := by
  by_cases ho : Open y g 1
  swap
  · rw [rho, mass_closed ho]; exact zero_le_one
  have hmem : (fun h => (step y g 1 h).toNat) ∈ A.fiber b := by
    rw [Model.mem_fiber, Model.feasible]
    have he : (fun h => ((step y g 1 h).toNat : ℤ)) = (fun h => (y h : ℤ)) + g := by
      funext h
      rw [Int.toNat_of_nonneg (ho h)]
      simp [step]
    rw [he, Matrix.mulVec_add, hk.1, add_zero]
    exact (A.mem_fiber b).mp hy.1
  rw [rho, mass, ratio, ite_eq_left (show ∀ h, 0 ≤ step y g 1 h from ho)]
  exact (div_le_one (q_pos w y)).mpr (hy.2 _ hmem)

theorem ray_ne_zero (fan : Fan F) (j : Fin fan.count) (i : Fin F.dim) : fan.ray j i ≠ 0 := by
  intro hz
  obtain ⟨z, _, hu⟩ := fan.basis j 0 ⟨Matrix.mulVec_zero _, fun _ _ => rfl⟩
  have h0 := hu 0 (by simp)
  have h1 := hu (Pi.single i 1) (by intro h; simp [Pi.single_apply, hz])
  have := congrFun (h0.trans h1.symm) i
  simp at this

/-- Largest entry among all generators, at least one. -/
def bound (fan : Fan F) : ℕ :=
  max 1 (Finset.univ.sup fun p : Fin fan.count × Fin F.dim × Fin m =>
    (fan.ray p.1 p.2.1 p.2.2).natAbs)

theorem le_bound (fan : Fan F) (j i h) : (fan.ray j i h).natAbs ≤ bound fan :=
  le_max_of_le_right (Finset.le_sup (f := fun p : Fin fan.count × Fin F.dim × Fin m =>
    (fan.ray p.1 p.2.1 p.2.2).natAbs) (Finset.mem_univ (j, i, h)))

/-- G may exceed the bound of this fan, so one value can serve several faces. -/
def widths (fan : Fan F) (w : Weights m) (y : Point m) (G : ℕ) : Widths fan where
  exponent j i := widthExp w y (fan.ray j i) G

theorem shifted_axis (fan : Fan F) (y : Point m) (j : Fin fan.count) (i : Fin F.dim) (k : ℕ) :
    shifted (G := fan) y j (Pi.single i k) = step y (fan.ray j i) k := by
  funext h
  simp [shifted, step, Pi.single_apply]

/-- Chapter 11, widths for every generator with one D₀ and one η. -/
theorem axis (fan : Fan F) (hG : ∀ j i h, (fan.ray j i h).natAbs ≤ G) (hy : IsMode A w b y)
    (j : Fin fan.count) (i : Fin F.dim) :
    (∀ k, ratio w y (shifted (G := fan) y j (Pi.single i k)) ≤
      (1 / 2) ^ (k / (widths fan w y G).n j i)) ∧
    (∀ k ≤ initial w y (fan.ray j i) G,
      1 / 2 ≤ ratio w y (shifted (G := fan) y j (Pi.single i k))) ∧
    eta m G / 2 ^ multExp G * (widths fan w y G).n j i ≤ initial w y (fan.ray j i) G + 1 ∧
    ((widths fan w y G).n j i : ℝ) ≤ 2 ^ multExp G * √(minCount y (fan.ray j i)) := by
  have hg := ray_ne_zero fan j i
  have hr := rho_le_one (fan.kernel j i) hy
  simp only [shifted_axis]
  exact ⟨decay hg (hG j i) hr, fun k hk => start hg (hG j i) hr hk,
    initial_width w y _ G, width_le hg hr⟩

end
end EntropyFiber.Ray
