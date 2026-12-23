module
public import EntropyFiber.Shift
public import EntropyFiber.Test.Envelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test.Shifts
open Shift Finset
noncomputable section

/-! ## Constants -/

/-- m = 2, d = 1, G = 1: D₀ = 64, C₀ = 64, C₂ = 520, C₃ = 66048, B_* = 4688². -/
theorem constants : D0 1 = 64 ∧ C0 1 1 = 64 ∧ C2 2 1 1 = 520 ∧ C3 2 1 1 = 66048 ∧
    Bstar 2 1 1 = 4688 ^ 2 := by
  simp only [Bstar, cc, C3, C2, C0, D0, mult_one]
  norm_num

/-! ## One cell -/

/-- Two units added to a cell of 4: the indices are 5 and 6. -/
theorem corr_add : corr 4 2 = -(Real.log (5 / 4) + Real.log (3 / 2)) := by
  rw [corr, ite_eq_left (by norm_num), show (2 : ℤ).toNat = 2 from rfl, sum_range_succ,
    sum_range_one]
  norm_num

/-- Two units removed from a cell of 4: the indices are 4 and 3. -/
theorem corr_remove : corr 4 (-2) = Real.log (3 / 4) := by
  rw [corr, ite_eq_right (by norm_num), show (-(-2 : ℤ)).toNat = 2 from rfl, sum_range_succ,
    sum_range_one]
  norm_num

/-- Both groups touch one cell: the short moves take 10 to 7, the long ones take 7 to 9.
The factorial ratio splits exactly, the linear term uses the shifted count 7. -/
theorem shared_cell {w : ℝ} (hw : 0 < w) :
    Ray.cell w 10 - Ray.cell w 9 =
      (Ray.cell w 10 - Ray.cell w 7) + (2 * Real.log (w / 7) + corr 7 2) ∧
    |corr 7 2| ≤ 8 / 7 ∧ corr 7 2 ≤ 0 := by
  have h := cell_split hw (Y := 7) (H := 2) (fun _ => by norm_num) (by norm_num)
  rw [show ((7 : ℕ) : ℤ) + 2 = ((9 : ℕ) : ℤ) by norm_num, Int.toNat_natCast] at h
  push_cast at h
  refine ⟨by linarith, ?_, corr_nonpos (by norm_num)⟩
  have := abs_corr_le (Y := 7) (H := 2) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-! ## The pair model at (1,1) -/

abbrev Gp : Fan (pairFace 2 two_pos) := pairFan 2 two_pos

def kone : Point (pairFace 2 two_pos).dim := fun _ => 1

def i₀ : Fin (pairFace 2 two_pos).dim := ⟨0, by rw [pair_dim]; exact one_pos⟩

instance : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [pair_dim]; infer_instance

theorem shifted_one (j : Fin Gp.count) (h : Fin 2) :
    shifted (G := Gp) ![1,1] j kone h = (![1,1] : Point 2) h + pairRay j h := by
  simp only [shifted, Fintype.sum_subsingleton _ i₀, kone]
  simp [Gp, pairFan]

theorem ray_vals : ∀ j h : Fin 2, 0 ≤ (![1,1] : Point 2) h + pairRay j h ∧ pairRay j 0 ≠ 0 := by
  decide

theorem two_mode : IsMode pair (one 2) (tot 2) ![1,1] :=
  pair_mode rfl (by intro i; fin_cases i <;> simp)

theorem q_vals (j : Fin 2) :
    q (one 2) (fun h => ((![1,1] : Point 2) h + pairRay j h).toNat) = 1 / 2 ∧
    q (one 2) ![1,1] = 1 := by
  fin_cases j <;> simp [pairRay, q, one, Fin.prod_univ_two]

theorem feasible_one (j : Fin Gp.count) : ∀ h, 0 ≤ shifted (G := Gp) ![1,1] j kone h := by
  intro h
  rw [shifted_one]
  exact (ray_vals j h).1

theorem minCount_one (j : Fin Gp.count) (i) : Ray.minCount ![1,1] (Gp.ray j i) ≤ 2 := by
  have : Gp.ray j i 0 ≠ 0 := (ray_vals j 0).2
  simpa using Ray.minCount_le (y := ![1,1]) this

/-- The standing assumptions hold at the mode (1,1) with k = 1, v = 1 and B = B_*. -/
theorem hyp (j : Fin Gp.count) :
    Hyp (one 2) j kone ![1,1] 1 (Bstar 2 (pairFace 2 two_pos).dim 1) 1 where
  mode := two_mode
  entry := fun i h => pairRay_le j h
  cut := le_rfl
  one := le_rfl
  size := fun i => by
    have hM : (1 : ℝ) ≤ Ray.minCount ![1,1] (Gp.ray j i) := by
      exact_mod_cast Ray.minCount_pos _ (Ray.ray_ne_zero Gp j i)
    have hs : 1 ≤ √(Ray.minCount ![1,1] (Gp.ray j i) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; simpa using hM
    rw [constants.1]
    simp only [kone, Nat.cast_one]
    push_cast
    linarith
  feasible := feasible_one j

/-- All directions short: S is everything, L_* = 0 and the target is the exact factor
q(2,0)/q(1,1) = 1/2. -/
theorem all_short (j : Fin Gp.count) :
    shortSet j ![1,1] (Bstar 2 (pairFace 2 two_pos).dim 1) 1 = univ ∧
    rest (one 2) j kone ![1,1] univ = 0 ∧
    Gp.rel (one 2) ![1,1] j kone = 1 / 2 := by
  refine ⟨eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩, rest_univ _ _ _ _, ?_⟩
  · refine (minCount_one j i).trans ?_
    rw [Nat.one_pow, Nat.mul_one]
    calc 2 ≤ 1 * 2 := le_refl _
      _ ≤ _ := by
        simp only [Bstar]
        have : 1 ≤ cc 2 (pairFace 2 two_pos).dim 1 := (cc_ge _ _ _).1
        nlinarith
  · rw [Fan.rel, ratio, ite_eq_left (feasible_one j)]
    have e : (fun h => (shifted (G := Gp) ![1,1] j kone h).toNat) =
        fun h => ((![1,1] : Point 2) h + pairRay j h).toNat := funext fun h => by rw [shifted_one]
    rw [e, (q_vals j).1, (q_vals j).2, div_one]

/-- All directions long (cutoff zero): S = ∅, y' = y, P_s = 1 and R = exp(L_*). -/
theorem all_long (j : Fin Gp.count) :
    shortSet j ![1,1] 0 1 = ∅ ∧ base j kone ![1,1] ∅ = ![1,1] ∧
    Gp.rel (one 2) ![1,1] j (keep ∅ kone) = 1 ∧
    Gp.rel (one 2) ![1,1] j kone = Real.exp (rest (one 2) j kone ![1,1] ∅) := by
  have hS : shortSet j ![1,1] 0 1 = ∅ := filter_eq_empty_iff.mpr fun i _ => by
    have := Ray.minCount_pos ![1,1] (Ray.ray_ne_zero Gp j i)
    omega
  have hp : Gp.rel (one 2) ![1,1] j (keep ∅ kone) = 1 := by rw [keep_empty, Fan.rel_zero]
  refine ⟨hS, base_empty _ _ _, hp, ?_⟩
  have := split (one 2) j kone (feasible_one j) ∅ fun h _ => by
    rw [base_empty]; fin_cases h <;> simp
  rw [this, hp, one_mul]

/-- The uniform bounds at the mode (1,1): 0 < P_s ≤ 1, |L_*| ≤ C₃ and L_* ≤ 0. -/
theorem bounds (j : Fin Gp.count) :
    let S := shortSet j ![1,1] (Bstar 2 (pairFace 2 two_pos).dim 1) 1
    0 < Gp.rel (one 2) ![1,1] j (keep S kone) ∧ Gp.rel (one 2) ![1,1] j (keep S kone) ≤ 1 ∧
    |rest (one 2) j kone ![1,1] S| ≤ C3 2 (pairFace 2 two_pos).dim 1 ∧
    rest (one 2) j kone ![1,1] S ≤ 0 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := rest_bounds (hyp j)
  exact ⟨h1, h2, by simpa using h3, h4⟩

/-! ## Precision -/

/-- p = 0, K = 3: an error 2⁻¹² in exp(L_*) costs at most 2⁻⁹ after the factor 2³ P_s. -/
theorem precision {E L : ℝ} (h : |E - Real.exp L| ≤ 2 * (1 / 2) ^ 13) :
    |2 ^ 3 * (1 / 2) * E - 2 ^ 3 * (1 / 2) * Real.exp L| ≤ (1 / 2) ^ 9 :=
  budget 0 3 (by norm_num) (by norm_num) h

/-- Projection onto L ≤ 0: an approximation 0.1 of L = -0.05 is replaced by 0. -/
theorem projected : |Real.exp (min (1 / 10) 0) - Real.exp (-1 / 20)| ≤ 3 / 20 :=
  project (by norm_num) (by norm_num [abs_of_pos])

end
end EntropyFiber.Test.Shifts
