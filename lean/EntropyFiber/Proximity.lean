module
public import EntropyFiber.Fit
public import EntropyFiber.Circuits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
namespace EntropyFiber.Proximity
open Matrix Circuits
noncomputable section
variable {s m : ℕ}

/-! ## Factorial differences in one cell -/

/-- log of w^n/n!. -/
def logTerm (w : ℝ) (n : ℕ) : ℝ := Real.log (w ^ n / n.factorial)

theorem logTerm_succ {w : ℝ} (hw : 0 < w) (n : ℕ) :
    logTerm w n - logTerm w (n + 1) = Real.log ((n + 1 : ℕ) / w) := by
  have h₁ : 0 < w ^ n / n.factorial := by positivity
  have h₂ : 0 < w ^ (n + 1) / (n + 1).factorial := by positivity
  rw [logTerm, logTerm, ← Real.log_div h₁.ne' h₂.ne', Nat.factorial_succ]
  congr 1
  push_cast
  field_simp
  ring

/-- Removing k units while staying above a. The smallest numerator is at least a + 1. -/
theorem down {w a : ℝ} (hw : 0 < w) (ha : 0 < a) {z : ℕ} (hz : a ≤ z) (k : ℕ) :
    k * Real.log (a / w) ≤ logTerm w z - logTerm w (z + k) ∧
      (0 < k → k * Real.log (a / w) < logTerm w z - logTerm w (z + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlog : Real.log (a / w) < Real.log ((z + k + 1 : ℕ) / w) := by
      refine Real.log_lt_log (div_pos ha hw) (div_lt_div_of_pos_right ?_ hw)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := logTerm_succ hw (z + k)
    have : ((k + 1 : ℕ) : ℝ) * Real.log (a / w) <
        logTerm w z - logTerm w (z + (k + 1)) := by
      rw [← add_assoc]
      push_cast at h hlog ⊢
      linarith [ih.1]
    exact ⟨this.le, fun _ => this⟩

/-- Adding k units while staying below a. Equality can occur. -/
theorem up {w a : ℝ} (hw : 0 < w) {y : ℕ} (k : ℕ) (hz : ((y + k : ℕ) : ℝ) ≤ a) :
    -(k * Real.log (a / w)) ≤ logTerm w (y + k) - logTerm w y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hz' : ((y + k + 1 : ℕ) : ℝ) ≤ a := by rwa [add_assoc]
    have hk := ih (le_trans (by push_cast; linarith) hz')
    have hlog : Real.log ((y + k + 1 : ℕ) / w) ≤ Real.log (a / w) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hz' hw.le)
    have h := logTerm_succ hw (y + k)
    rw [← add_assoc]
    push_cast at h hlog ⊢
    linarith

/-- One cell of a step from y to z = y - c that ends between y and a. -/
theorem cell_step {w a : ℝ} (hw : 0 < w) {y z : ℕ} {c : ℤ} (he : (z : ℤ) = y - c)
    (ha : c ≠ 0 → 0 < a) (hp : 0 < c → a ≤ z) (hn : c < 0 → (z : ℝ) ≤ a) :
    c * Real.log (a / w) ≤ logTerm w z - logTerm w y ∧
      (0 < c → c * Real.log (a / w) < logTerm w z - logTerm w y) := by
  rcases lt_trichotomy c 0 with h | h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr h.le)
    obtain rfl : z = y + k := by omega
    obtain rfl : c = -(k : ℤ) := by omega
    refine ⟨?_, fun h' => absurd h' h.not_gt⟩
    simpa using up hw k (hn h)
  · obtain rfl : z = y := by omega
    simp [h]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h.le
    obtain rfl : y = z + k := by omega
    obtain rfl : c = (k : ℤ) := hk
    have := down hw (ha h.ne') (hp h) k
    exact ⟨by simpa using this.1, fun _ => by simpa using this.2 (by omega)⟩

theorem log_q (w : Weights m) (x : Point m) : Real.log (q w x) = ∑ i, logTerm (w.val i) (x i) :=
  Real.log_prod fun i _ =>
    (div_pos (pow_pos (w.property i) _) (by exact_mod_cast (x i).factorial_pos)).ne'

/-! ## A strictly better backward step -/

variable {M : Model s m} {b : RHS s} {F : Face M b} {w : Weights m}

theorem move_sum {g : Move m} (hg : F.kernel g) : ∑ i, g i = 0 := by
  simpa [mulVec, dotProduct, M.ones] using congrFun hg.1 M.total

theorem exists_pos {g : Move m} (hg : F.kernel g) (hne : g ≠ 0) : ∃ i, 0 < g i := by
  by_contra! h
  exact hne (funext fun i =>
    (Finset.sum_eq_zero_iff_of_nonpos fun i _ => h i).mp (move_sum hg) i (Finset.mem_univ i))

/-- Undo a nonzero kernel move c when it does not cross the fit. The mass strictly increases. -/
theorem step (f : Fit F w) {y : Point m} (hy : y ∈ M.fiber b) {c : Move m} (hc : F.kernel c)
    (hne : c ≠ 0) (hp : ∀ i, 0 < c i → f.a i ≤ y i - c i) (hn : ∀ i, c i < 0 → y i - c i ≤ f.a i) :
    ∃ z ∈ M.fiber b, (∀ i, (z i : ℤ) = y i - c i) ∧ q w y < q w z := by
  have h0 : ∀ i, 0 ≤ (y i : ℤ) - c i := by
    intro i
    rcases le_or_gt (c i) 0 with h | h
    · omega
    · have := (f.feasible.1 i).trans (hp i h)
      exact_mod_cast this
  choose z hz using fun i => Int.eq_ofNat_of_zero_le (h0 i)
  have hz' : ∀ i, (z i : ℤ) = y i - c i := fun i => (hz i).symm
  have hzr : ∀ i, (z i : ℝ) = y i - c i := fun i => by exact_mod_cast hz' i
  have hzM : z ∈ M.fiber b := by
    rw [Model.mem_fiber] at hy ⊢
    have : (fun i => (z i : ℤ)) = (fun i => (y i : ℤ)) - c := funext hz'
    rw [Model.feasible, this, mulVec_sub, hc.1, sub_zero]
    exact hy
  have hcell : ∀ i, _ := fun i => cell_step (w := w.val i) (a := f.a i) (w.property i) (hz' i)
    (fun h => f.pos (by by_contra hi; exact h (hc.2 i hi)))
    (fun h => (hzr i).symm ▸ hp i h) (fun h => (hzr i).symm ▸ hn i h)
  obtain ⟨k, hk⟩ := exists_pos hc hne
  have hlt := Finset.sum_lt_sum (fun i _ => (hcell i).1) ⟨k, Finset.mem_univ k, (hcell k).2 hk⟩
  rw [f.stationary_move hc, Finset.sum_sub_distrib, ← log_q, ← log_q, sub_pos] at hlt
  exact ⟨z, hzM, hz', (Real.log_lt_log_iff (q_pos w y) (q_pos w z)).mp hlt⟩

/-! ## Theorem C -/

/-- In the conformal decomposition of y - a at a mode every coefficient is below one. -/
theorem mode_decompose (f : Fit F w) {y : Point m} (hy : IsMode M w b y) :
    ∃ n ≤ F.dim, ∃ (c : Fin n → Move m) (t : Fin n → ℝ), (∀ l, Circuit F (c l)) ∧
      (∀ l, 0 < t l ∧ t l < 1) ∧ LinearIndependent ℝ (fun l => real (c l)) ∧
      (∀ i, (y i : ℝ) - f.a i = ∑ l, t l * c l i) ∧
      ∀ i, |(y i : ℝ) - f.a i| = ∑ l, t l * |(c l i : ℝ)| := by
  obtain ⟨n, hn, c, t, hc, ht, hi, hs, he⟩ :=
    decompose (sub_mem (F := F) (Model.real_of_mem hy.1) f.feasible)
  have habs := abs_eq hs he
  refine ⟨n, hn, c, t, hc, fun l => ⟨ht l, ?_⟩, hi, he, habs⟩
  by_contra! hl
  have hge : ∀ i, |(c l i : ℝ)| ≤ |(y i : ℝ) - f.a i| := by
    intro i
    refine le_trans ?_ ((Finset.single_le_sum (f := fun l => t l * |(c l i : ℝ)|)
      (fun l _ => mul_nonneg (ht l).le (abs_nonneg _)) (Finset.mem_univ l)).trans (habs i).ge)
    exact le_mul_of_one_le_left (abs_nonneg _) hl
  have hsgn : ∀ i, c l i ≠ 0 → 0 < (c l i : ℝ) * (y i - f.a i) := fun i h =>
    hs l i (by simpa using h)
  obtain ⟨z, hz, _, hq⟩ := step f hy.1 (hc l).1 (hc l).2.1
    (fun i h => by
      have hr : (0 : ℝ) < c l i := by exact_mod_cast h
      have := hge i
      rw [abs_of_pos hr, abs_of_pos (pos_of_mul_pos_right (hsgn i h.ne') hr.le)] at this
      linarith)
    (fun i h => by
      have hr : (c l i : ℝ) < 0 := by exact_mod_cast h
      have := hge i
      rw [abs_of_neg hr, abs_of_neg (neg_of_mul_pos_right (hsgn i h.ne) hr.le)] at this
      linarith)
  exact absurd (hy.2 z hz) (not_le.mpr hq)

/-- Strict proximity at every mode, ties included. -/
theorem proximity (f : Fit F w) {C : ℕ} (hC : CircuitMax F C) {y : Point m}
    (hy : IsMode M w b y) (i : Fin m) : |(y i : ℝ) - f.a i| < ((F.dim * C : ℕ) : ℝ) := by
  obtain ⟨n, hn, c, t, hc, ht, _, _, habs⟩ := mode_decompose f hy
  have hC0 : (0 : ℝ) < C := by exact_mod_cast max_pos hC
  have hd : (0 : ℝ) < F.dim := by exact_mod_cast max_iff.mp ⟨C, hC⟩
  rw [habs i]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa using mul_pos hd hC0
  calc ∑ l, t l * |(c l i : ℝ)| < ∑ _l : Fin n, (C : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn0⟩, Finset.mem_univ _⟩ fun l _ => ?_
        have : |(c l i : ℝ)| ≤ C := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hC.1 _ (hc l) i
        calc t l * |(c l i : ℝ)| ≤ t l * C := by gcongr; exact (ht l).1.le
          _ < C := by nlinarith [(ht l).2]
    _ = n * C := by simp
    _ ≤ F.dim * C := by gcongr

/-- Theorem C, for arbitrary positive real weights. -/
theorem theoremC (A : Model s m) (w : Weights m) : TheoremC A w := fun _ F =>
  ⟨F.fit w, fun h _ hy => (F.fit w).dim_zero h hy, fun h =>
    let ⟨C, hC⟩ := max_exists h
    ⟨C, hC, fun _ hy => proximity (F.fit w) hC hy⟩⟩

end
end EntropyFiber.Proximity
