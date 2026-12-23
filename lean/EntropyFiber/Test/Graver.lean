module

public import EntropyFiber.Graver

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace EntropyFiber.Test.GraverTest

open EntropyFiber EntropyFiber.Graver Matrix

/-! ## Example 1: Two cells with equal weights (ties and Figure 9.1) -/

/-- Two cells with only the total row `(1, 1)`. -/
def pairModel : Model 1 2 := ⟨!![1, 1], 0, by decide⟩

def unitWeights2 : RatWeights 2 := ⟨![1, 1], by intro i; fin_cases i <;> norm_num⟩

theorem pairModel_kernel {g : Move 2} :
    pairModel.A.mulVec g = 0 ↔ g 0 + g 1 = 0 := by
  rw [funext_iff]
  simp [pairModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem pairModel_graver_mem {g : Move 2} :
    g ∈ graver pairModel ↔ g = ![1, -1] ∨ g = ![-1, 1] := by
  rw [mem_graver]
  constructor
  · rintro ⟨hker, hne, hmin⟩
    have hsum := pairModel_kernel.mp hker
    have hg0 : g 0 ≠ 0 := by
      intro h0
      apply hne
      funext i
      fin_cases i
      · exact h0
      · show g 1 = 0; omega
    rcases lt_or_gt_of_ne hg0 with hneg | hpos
    · right
      have hconf : ConformalLe ![-1, 1] g := by
        rw [conformalLe_iff_box]
        intro i
        fin_cases i <;> dsimp <;> constructor <;> intro <;> omega
      exact (hmin ![-1, 1] (pairModel_kernel.mpr (by decide)) (by decide) hconf).symm
    · left
      have hconf : ConformalLe ![1, -1] g := by
        rw [conformalLe_iff_box]
        intro i
        fin_cases i <;> dsimp <;> constructor <;> intro <;> omega
      exact (hmin ![1, -1] (pairModel_kernel.mpr (by decide)) (by decide) hconf).symm
  · rintro (rfl | rfl)
    · refine ⟨pairModel_kernel.mpr (by decide), by decide, fun h hker hne hconf => ?_⟩
      have hsum := pairModel_kernel.mp hker
      have hb0 := (conformalLe_iff_box.mp hconf 0).1 (by simp)
      have hb1 := (conformalLe_iff_box.mp hconf 1).2 (by simp)
      simp at hb0 hb1
      have hh0 : h 0 = 1 := by
        by_contra hc
        apply hne
        funext i
        fin_cases i
        · show h 0 = 0; omega
        · show h 1 = 0; omega
      funext i
      fin_cases i
      · exact hh0
      · show h 1 = -1; omega
    · refine ⟨pairModel_kernel.mpr (by decide), by decide, fun h hker hne hconf => ?_⟩
      have hsum := pairModel_kernel.mp hker
      have hb0 := (conformalLe_iff_box.mp hconf 0).2 (by simp)
      have hb1 := (conformalLe_iff_box.mp hconf 1).1 (by simp)
      simp at hb0 hb1
      have hh0 : h 0 = -1 := by
        by_contra hc
        apply hne
        funext i
        fin_cases i
        · show h 0 = 0; omega
        · show h 1 = 0; omega
      funext i
      fin_cases i
      · exact hh0
      · show h 1 = 1; omega

/-- Tie preservation: for total 3 and equal weights, both `(1, 2)` and `(2, 1)` are modes. -/
theorem tie_mode_left : IsMode pairModel unitWeights2.toReal ![3] ![1, 2] := by
  have hx : (![1, 2] : Point 2) ∈ pairModel.fiber ![3] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i
    simp [pairModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro g hg _
  rcases pairModel_graver_mem.mp hg with rfl | rfl <;>
    norm_num [stepRatioRat, cellStepRatioRat, unitWeights2, Fin.prod_univ_two]

theorem tie_mode_right : IsMode pairModel unitWeights2.toReal ![3] ![2, 1] := by
  have hx : (![2, 1] : Point 2) ∈ pairModel.fiber ![3] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i
    simp [pairModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro g hg _
  rcases pairModel_graver_mem.mp hg with rfl | rfl <;>
    norm_num [stepRatioRat, cellStepRatioRat, unitWeights2, Fin.prod_univ_two]

/-- Boundary point `(0, 3)` is not a mode: moving by `(1, -1)` has ratio `3 > 1`. -/
theorem tie_nonmode : ¬ IsMode pairModel unitWeights2.toReal ![3] ![0, 3] := by
  have hx : (![0, 3] : Point 2) ∈ pairModel.fiber ![3] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i
    simp [pairModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro h
  have hle := h ![1, -1] (pairModel_graver_mem.mpr (Or.inl rfl)) (by intro i; fin_cases i <;> decide)
  norm_num [stepRatioRat, cellStepRatioRat, unitWeights2, Fin.prod_univ_two] at hle

/-- Figure 9.1: total 6, equal weights. `(3, 3)` is a mode; `(2, 4)` has step ratio `4/3 > 1`. -/
theorem fig91_center_mode : IsMode pairModel unitWeights2.toReal ![6] ![3, 3] := by
  have hx : (![3, 3] : Point 2) ∈ pairModel.fiber ![6] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i
    simp [pairModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro g hg _
  rcases pairModel_graver_mem.mp hg with rfl | rfl <;>
    norm_num [stepRatioRat, cellStepRatioRat, unitWeights2, Fin.prod_univ_two]

theorem fig91_adjacent_ratio :
    stepRatioRat unitWeights2 ![2, 4] ![1, -1] = 4 / 3 := by
  norm_num [stepRatioRat, cellStepRatioRat, unitWeights2, Fin.prod_univ_two]

/-! ## Example 2: Section 9.14 (2×2 table, margins 6, total 12, weight 2 on cell 0) -/

/-- 2×2 contingency table constraints: total, first row sum, first column sum. -/
def table2x2 : Model 3 4 :=
  ⟨!![1, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0], 0, by decide⟩

def weights2x2 : RatWeights 4 :=
  ⟨![2, 1, 1, 1], by intro i; fin_cases i <;> norm_num⟩

theorem table2x2_kernel {g : Move 4} :
    table2x2.A.mulVec g = 0 ↔ g 1 = -g 0 ∧ g 2 = -g 0 ∧ g 3 = g 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [table2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2
    omega
  · rintro ⟨h1, h2, h3⟩
    funext i
    fin_cases i <;> simp [table2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3]

theorem table2x2_graver_mem {g : Move 4} :
    g ∈ graver table2x2 ↔ g = ![1, -1, -1, 1] ∨ g = ![-1, 1, 1, -1] := by
  rw [mem_graver]
  constructor
  · rintro ⟨hker, hne, hmin⟩
    have hk := table2x2_kernel.mp hker
    have hg0 : g 0 ≠ 0 := by
      intro h0
      apply hne
      funext i
      fin_cases i
      · exact h0
      · show g 1 = 0; omega
      · show g 2 = 0; omega
      · show g 3 = 0; omega
    rcases lt_or_gt_of_ne hg0 with hneg | hpos
    · right
      have hconf : ConformalLe ![-1, 1, 1, -1] g := by
        rw [conformalLe_iff_box]
        intro i
        fin_cases i <;> dsimp <;> constructor <;> intro <;> omega
      exact (hmin ![-1, 1, 1, -1] (table2x2_kernel.mpr (by decide)) (by decide) hconf).symm
    · left
      have hconf : ConformalLe ![1, -1, -1, 1] g := by
        rw [conformalLe_iff_box]
        intro i
        fin_cases i <;> dsimp <;> constructor <;> intro <;> omega
      exact (hmin ![1, -1, -1, 1] (table2x2_kernel.mpr (by decide)) (by decide) hconf).symm
  · rintro (rfl | rfl)
    · refine ⟨table2x2_kernel.mpr (by decide), by decide, fun h hker hne hconf => ?_⟩
      have hk := table2x2_kernel.mp hker
      have hb0 := (conformalLe_iff_box.mp hconf 0).1 (by simp)
      simp at hb0
      have hh0 : h 0 = 1 := by
        by_contra hc
        apply hne
        funext i
        fin_cases i
        · show h 0 = 0; omega
        · show h 1 = 0; omega
        · show h 2 = 0; omega
        · show h 3 = 0; omega
      funext i
      fin_cases i
      · exact hh0
      · show h 1 = -1; omega
      · show h 2 = -1; omega
      · show h 3 = 1; omega
    · refine ⟨table2x2_kernel.mpr (by decide), by decide, fun h hker hne hconf => ?_⟩
      have hk := table2x2_kernel.mp hker
      have hb0 := (conformalLe_iff_box.mp hconf 0).2 (by simp)
      simp at hb0
      have hh0 : h 0 = -1 := by
        by_contra hc
        apply hne
        funext i
        fin_cases i
        · show h 0 = 0; omega
        · show h 1 = 0; omega
        · show h 2 = 0; omega
        · show h 3 = 0; omega
      funext i
      fin_cases i
      · exact hh0
      · show h 1 = 1; omega
      · show h 2 = 1; omega
      · show h 3 = -1; omega

/-- Section 9.14 exact forward step ratios at `t = 2, 3, 4, 5`: `32/9, 9/8, 8/25, 1/18`. -/
theorem sec914_ratios :
    stepRatioRat weights2x2 ![2, 4, 4, 2] ![1, -1, -1, 1] = 32 / 9 ∧
    stepRatioRat weights2x2 ![3, 3, 3, 3] ![1, -1, -1, 1] = 9 / 8 ∧
    stepRatioRat weights2x2 ![4, 2, 2, 4] ![1, -1, -1, 1] = 8 / 25 ∧
    stepRatioRat weights2x2 ![5, 1, 1, 5] ![1, -1, -1, 1] = 1 / 18 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [stepRatioRat, cellStepRatioRat, weights2x2, Fin.prod_univ_four]

/-- Section 9.14: `t = 4`, i.e., `![4, 2, 2, 4]`, is locally certified as a mode. -/
theorem sec914_t4_mode : IsMode table2x2 weights2x2.toReal ![12, 6, 6] ![4, 2, 2, 4] := by
  have hx : (![4, 2, 2, 4] : Point 4) ∈ table2x2.fiber ![12, 6, 6] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i <;>
      simp [table2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro g hg _
  rcases table2x2_graver_mem.mp hg with rfl | rfl <;>
    norm_num [stepRatioRat, cellStepRatioRat, weights2x2, Fin.prod_univ_four]

/-- Section 9.14: `t = 3` fails the forward test (`9/8 > 1`), `t = 5` fails the backward test. -/
theorem sec914_t3_not_mode : ¬ IsMode table2x2 weights2x2.toReal ![12, 6, 6] ![3, 3, 3, 3] := by
  have hx : (![3, 3, 3, 3] : Point 4) ∈ table2x2.fiber ![12, 6, 6] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i <;>
      simp [table2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro h
  have hle := h ![1, -1, -1, 1] (table2x2_graver_mem.mpr (Or.inl rfl))
    (by intro i; fin_cases i <;> decide)
  norm_num [stepRatioRat, cellStepRatioRat, weights2x2, Fin.prod_univ_four] at hle

theorem sec914_t5_not_mode : ¬ IsMode table2x2 weights2x2.toReal ![12, 6, 6] ![5, 1, 1, 5] := by
  have hx : (![5, 1, 1, 5] : Point 4) ∈ table2x2.fiber ![12, 6, 6] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i <;>
      simp [table2x2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [isMode_iff_graver_stepRatioRat_le_one hx]
  intro h
  have hle := h ![-1, 1, 1, -1] (table2x2_graver_mem.mpr (Or.inr rfl))
    (by intro i; fin_cases i <;> decide)
  norm_num [stepRatioRat, cellStepRatioRat, weights2x2, Fin.prod_univ_four] at hle

/-! ## Example 3: Trivial kernel (zero-dimensional fiber) -/

def trivialModel : Model 2 2 := ⟨!![1, 1; 1, 0], 0, by decide⟩

theorem trivialModel_graver_empty : graver trivialModel = ∅ := by
  apply graver_eq_empty_of_trivial
  intro g hker
  have h0 := congrFun hker 0
  have h1 := congrFun hker 1
  simp [trivialModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  funext i
  fin_cases i
  · exact h1
  · show g 1 = 0; omega

theorem trivialModel_unique_mode : IsMode trivialModel unitWeights2.toReal ![5, 2] ![2, 3] := by
  have hx : (![2, 3] : Point 2) ∈ trivialModel.fiber ![5, 2] := by
    rw [Model.mem_fiber]
    funext i; fin_cases i <;>
      simp [trivialModel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [isMode_iff_graver_ratio_le_one hx, trivialModel_graver_empty]
  simp

end EntropyFiber.Test.GraverTest
