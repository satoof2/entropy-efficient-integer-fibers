module
public import EntropyFiber.Oscillation
public import EntropyFiber.Test.Envelope
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace EntropyFiber.Test.Oscillation
open Finset
open scoped BigOperators

/-- The interval of one axis at depth p, for width 2^b and block index zero. -/
def piece (b p a : ℕ) : ℕ × ℕ := (Grid.lower b p a, Grid.upper b p a)

/-- Section 12.4, widths 16 and 4 at depth two. -/
theorem prefix_boxes : (piece 4 2 0b0110, piece 2 2 0) = ((4,7),(0,0)) ∧
    (piece 4 2 0b0010, piece 2 2 1) = ((0,3),(1,1)) := by decide

/-- Table 12.1, widths 1024 and 64 with residues 2 or 3 and 1. -/
theorem table : ∀ a ∈ [2,3], [1,5,6,7,8,9].map (fun p => (piece 10 p a, piece 6 p 1)) =
    [((0,511),(0,31)), ((0,31),(0,1)), ((0,15),(1,1)), ((0,7),(1,1)), ((0,3),(1,1)),
      ((2,3),(1,1))] := by decide

/-- Section 12.12, prefixes 01 and 01. -/
theorem early_reject : (piece 10 2 0b0100000000, piece 6 2 0b010000) = ((256,511),(16,31)) := by
  decide

/-- One jump inside a piece attains the one-axis bound. -/
theorem jump_mean : 𝔼 x : Fin (2 ^ 4), ((if Grid.lower 4 2 x < 5 then (1 : ℝ) else 0) -
    if Grid.upper 4 2 x < 5 then 1 else 0) = (1 / 2) ^ 2 := by
  have h₁ : #{x : Fin (2 ^ 4) | Grid.lower 4 2 x < 5} = 8 := by decide
  have h₂ : #{x : Fin (2 ^ 4) | Grid.upper 4 2 x < 5} = 4 := by decide
  rw [Fintype.expect_eq_sum_div_card, sum_sub_distrib, sum_boole, sum_boole, h₁, h₂]
  norm_num

/-- Without monotonicity the bound fails. The indicator of even residues has mean drop one. -/
theorem parity_mean : 𝔼 x : Fin (2 ^ 4), ((if Grid.lower 4 3 x % 2 = 0 then (1 : ℝ) else 0) -
    if Grid.upper 4 3 x % 2 = 0 then 1 else 0) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_succ, Grid.lower, Grid.upper]

noncomputable section

abbrev fan := pairFan 2 two_pos
abbrev wide : Widths fan := Ray.widths fan (one 2) ![1,1] 1
abbrev lab := first 2 two_pos

theorem mode : IsMode pair (one 2) (tot 2) ![1,1] :=
  pair_mode rfl (by intro i; fin_cases i <;> simp)

theorem dominated : wide.Dominates (one 2) ![1,1] :=
  widths_dominate (fun j _ h => pairRay_le j h) mode

/-- Two moves already leave the support. -/
theorem far {k : Point (pairFace 2 two_pos).dim} (i) (hk : 2 ≤ k i) :
    fan.rel (one 2) ![1,1] lab k = 0 := by
  refine le_antisymm (not_lt.mp fun h => ?_) (Fan.rel_nonneg _ _ _)
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [pair_dim]; infer_instance
  have := (Fan.rel_pos_iff _).mp h 1
  rw [shifted, Fintype.sum_subsingleton _ i] at this
  have hr : fan.ray lab i 1 = -1 := rfl
  rw [hr] at this
  simp at this
  omega

theorem side (i) : wide.n lab i = 64 := by
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [pair_dim]; infer_instance
  have h := (pair_total two_pos (y := ![1,1]) rfl (by intro i; fin_cases i <;> simp)).1 lab
  rwa [Widths.volume, Fintype.prod_subsingleton _ i] at h

/-- With no digit read, block zero attains both bounds d 2^(-p) = 1. -/
theorem depth_zero :
    𝔼 a : wide.Address lab, (wide.height (one 2) ![1,1] lab (wide.low lab 0 0 a) -
      wide.height (one 2) ![1,1] lab (wide.high lab 0 0 a)) = 1 ∧
    𝔼 a : wide.Address lab, (if wide.Exceptional lab 0 0 a then (1 : ℝ) else 0) = 1 := by
  let i₀ : Fin (pairFace 2 two_pos).dim := ⟨0, by rw [pair_dim]; exact one_pos⟩
  have hl (a : wide.Address lab) : wide.low lab 0 0 a = 0 := funext fun i => by
    have h : (a i : ℕ) / 2 ^ wide.exponent lab i = 0 := Nat.div_eq_of_lt (a i).isLt
    simp [Widths.low, Widths.tuple, Grid.lower, h]
  have hh (a : wide.Address lab) : wide.high lab 0 0 a i₀ = 63 := by
    have h : (a i₀ : ℕ) / 2 ^ wide.exponent lab i₀ = 0 := Nat.div_eq_of_lt (a i₀).isLt
    have hn : 2 ^ wide.exponent lab i₀ = 64 := side i₀
    rw [hn] at h
    simp only [Widths.high, Widths.tuple, Grid.upper, Grid.lower, Nat.sub_zero, h, hn]
    simp
  constructor
  · rw [expect_congr rfl fun a _ => (?_ : _ = (1 : ℝ)), expect_const univ_nonempty]
    rw [hl, Widths.height, Widths.height, far (k := wide.high lab 0 0 a) i₀ (by rw [hh]; omega),
      Fan.rel_zero]
    simp [Widths.block]
  · rw [expect_congr rfl fun a _ => ite_eq_left ⟨i₀, by rw [hl]; rfl, by rw [hh]; omega⟩,
      expect_const univ_nonempty]

/-- After six digits the box is a point in every block, and the zero pattern is known. -/
theorem depth_six (t) (a : wide.Address lab) :
    wide.low lab t 6 a = wide.high lab t 6 a ∧ ¬ wide.Exceptional lab t 6 a := by
  have h (i) : wide.exponent lab i ≤ 6 :=
    (Nat.pow_right_injective le_rfl (side i : 2 ^ _ = 2 ^ 6)).le
  exact ⟨(Widths.box_done h a).1.trans (Widths.box_done h a).2.symm,
    Widths.not_exceptional_done h a⟩

/-- The two estimates at depth three for this fan. -/
theorem depth_three (t) :
    𝔼 a : wide.Address lab, (wide.height (one 2) ![1,1] lab (wide.low lab t 3 a) -
      wide.height (one 2) ![1,1] lab (wide.high lab t 3 a)) ≤ 1 / 8 ∧
    𝔼 a : wide.Address lab, (if wide.Exceptional lab t 3 a then (1 : ℝ) else 0) ≤ 1 / 8 := by
  have h₁ := Widths.oscillation mode dominated lab t 3
  have h₂ := Widths.exceptional wide lab t 3
  have e : ((pairFace 2 two_pos).dim : ℝ) * (1 / 2) ^ 3 = 1 / 8 := by rw [pair_dim]; norm_num
  exact ⟨h₁.trans_eq e, h₂.trans_eq e⟩

/-- Width one: the residue is always zero, but the box is never exceptional. -/
theorem width_one (j : Fin fan.count) (t p) (a : (⟨fun _ _ => 0⟩ : Widths fan).Address j) :
    ¬ (⟨fun _ _ => 0⟩ : Widths fan).Exceptional j t p a :=
  Widths.not_exceptional_done (fun _ => Nat.zero_le _) a

end
end EntropyFiber.Test.Oscillation
