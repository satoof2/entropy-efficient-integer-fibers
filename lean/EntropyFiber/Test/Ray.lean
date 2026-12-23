module
public import EntropyFiber.Ray
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test
open EntropyFiber.Ray
noncomputable section

def one (m : ℕ) : Weights m := ⟨fun _ => 1, fun _ => one_pos⟩

theorem minCount_eq {m n : ℕ} {y : Point m} {g : Move m} (i : Fin m) (hi : g i ≠ 0)
    (he : y i + 1 = n) (hl : ∀ h, g h ≠ 0 → n ≤ y h + 1) : minCount y g = n := by
  obtain ⟨j, hj, hm⟩ := minCount_mem y (g := g) (fun h => hi (congrFun h i))
  exact le_antisymm (he ▸ minCount_le hi) (hm ▸ hl j hj)

theorem mult_one : multExp 1 = 6 := by
  rw [multExp, show 32 * (1 + 1) = 2 ^ 6 by norm_num, Nat.clog_pow _ _ one_lt_two]

/-! Chapter 11, layers (255,255,1). -/
def strip : Point 12 := ![255,255,255,255, 255,255,255,255, 1,1,1,1]
def diagonal : Move 12 := ![1,-1,-1,1, -1,1,1,-1, 0,0,0,0]
def horizontal : Move 12 := ![1,-1,-1,1, 0,0,0,0, -1,1,1,-1]

theorem diagonal_rho : rho (one 12) strip diagonal = (255 / 256) ^ 4 := by
  rw [rho, mass, ratio, ite_eq_left (by intro h; fin_cases h <;> simp [step, strip, diagonal])]
  simp only [q, Fin.prod_univ_succ, one, step, strip, diagonal]
  norm_num [Nat.factorial_succ]

theorem horizontal_rho : rho (one 12) strip horizontal = (255 / 256) ^ 2 / 4 := by
  rw [rho, mass, ratio, ite_eq_left (by intro h; fin_cases h <;> simp [step, strip, horizontal])]
  simp only [q, Fin.prod_univ_succ, one, step, strip, horizontal]
  norm_num [Nat.factorial_succ]

theorem diagonal_width : width (one 12) strip diagonal 1 = 1024 := by
  have hr : rho (one 12) strip diagonal ≤ 1 := by rw [diagonal_rho]; norm_num
  have hM : minCount strip diagonal = 256 := by
    apply minCount_eq 0 <;> [simp [diagonal]; simp [strip]; skip]
    intro h; fin_cases h <;> simp [strip, diagonal]
  have hT : timeExp strip diagonal = 4 := by
    rw [timeExp, hM, show 256 = 2 ^ 8 by norm_num, Nat.log_pow one_lt_two]
  have h4 : scaleExp (one 12) strip diagonal ≤ 4 := by
    rw [scaleExp_le_iff hr, drop, hT, diagonal_rho]; norm_num
  have h3 : ¬ scaleExp (one 12) strip diagonal ≤ 3 := by
    rw [scaleExp_le_iff hr, drop, hT, diagonal_rho]; norm_num
  rw [width, widthExp, mult_one, show scaleExp (one 12) strip diagonal = 4 by omega]
  norm_num

theorem horizontal_width : width (one 12) strip horizontal 1 = 64 := by
  have hr : rho (one 12) strip horizontal ≤ 1 := by rw [horizontal_rho]; norm_num
  have hM : minCount strip horizontal ≤ 2 := minCount_le (h := 8) (by simp [horizontal])
  rw [width, widthExp, mult_one, short hr (by omega)]
  norm_num

/-- The small layer leaves a segment containing only the mode. -/
theorem horizontal_initial : initial (one 12) strip horizontal 1 = 0 := by
  have hr : rho (one 12) strip horizontal ≤ 1 := by rw [horizontal_rho]; norm_num
  have hM : minCount strip horizontal ≤ 2 := minCount_le (h := 8) (by simp [horizontal])
  rw [initial, short hr (by omega), Nat.floor_eq_zero, eta]
  norm_num

/-! A tie with a curved ray, and a blocked ray. -/
def swap : Move 2 := ![-1,1]

theorem tie_rho : rho (one 2) ![16,15] swap = 1 := by
  rw [rho, mass, ratio, ite_eq_left (by intro h; fin_cases h <;> simp [step, swap])]
  simp only [q, Fin.prod_univ_succ, one, step, swap]
  norm_num [Nat.factorial_succ]

theorem tie_width : width (one 2) ![16,15] swap 1 = 256 := by
  have hM : minCount ![16,15] swap = 16 := by
    apply minCount_eq 1 <;> [simp [swap]; simp; skip]
    intro h; fin_cases h <;> simp
  rw [width, widthExp, mult_one, tied tie_rho, timeExp, hM, show 16 = 2 ^ 4 by norm_num,
    Nat.log_pow one_lt_two]
  norm_num

theorem blocked_width : width (one 2) ![0,2] swap 1 = 64 ∧
    ∀ k, 0 < k → mass (one 2) ![0,2] swap k = 0 := by
  have hl : limit ![0,2] swap = 0 :=
    Nat.le_zero.mp (Nat.sInf_le ⟨0, by simp [swap], by simp⟩)
  obtain ⟨_, hs, hz⟩ := blocked (w := one 2) ⟨0, by simp [swap]⟩ hl
  exact ⟨by rw [width, widthExp, mult_one, hs]; norm_num, hz⟩

end
end EntropyFiber.Test
