module

public import EntropyFiber.Head
public import EntropyFiber.Test.Decision
public import EntropyFiber.Test.Corner
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Test.Head
open EntropyFiber.Head
open EntropyFiber.Test.Oscillation
open EntropyFiber.Test.Decision

/-! ## Rounding of Section 15.2 -/

/-- Rounding up to the grid 2^(-4) ℤ. -/
theorem round_up : roundUp 3 (1 / 20) = 1 / 16 := by norm_num [roundUp, Int.ceil_eq_iff]

/-- A grid value is kept. -/
theorem round_exact : roundUp 2 (1 / 2) = 1 / 2 := by norm_num [roundUp]

/-- Clipping at one. -/
theorem round_clip : roundUp 0 (3 / 4) = 1 := by norm_num [roundUp, Int.ceil_eq_iff]

/-- A tiny true maximum still receives the floor 2^(-P-1); here P = 11 gives 2^(-12). -/
theorem round_floor : roundUp 11 (1 / 10 ^ 9) = 1 / 4096 := by
  norm_num [roundUp, Int.ceil_eq_iff]

/-- Only an exactly zero enclosure is removed. -/
theorem round_zero : roundUp 3 0 = 0 := by norm_num [roundUp]

/-! ## Parameters from dyadic bounds -/

/-- ε = 1/10 ≥ 2^(-4), C ≤ 2^3 and d ≤ 1 give b₀ = 10, r₀ = 11, P = 9. -/
theorem dyadic_params : Params.ofDyadic 1 3 4 = ⟨10, 11, 9⟩ := rfl

/-- Then (15.1) has relative excess 2^(-8) ≤ ε / C. -/
theorem dyadic_sum :
    (1 : ℕ) * (1 / 2 : ℝ) ^ 10 + 2 * (1 : ℕ) * (1 / 2) ^ 11 + (1 / 2) ^ 9 = 1 / 256 ∧
      (1 / 256 : ℝ) ≤ (1 / 10) / 8 := by norm_num

theorem dyadic_general :
    (1 : ℕ) * (1 / 2 : ℝ) ^ (Params.ofDyadic 1 3 4).b₀ +
      2 * (1 : ℕ) * (1 / 2) ^ (Params.ofDyadic 1 3 4).r₀ + (1 / 2) ^ (Params.ofDyadic 1 3 4).P ≤
        (1 / 10) / 8 :=
  ofDyadic_le le_rfl (by norm_num) (by norm_num) (by norm_num)

/-! ## The two-cell fan: widths 64, mode (1,1), exact corner values -/

noncomputable section

theorem expo (j : Fin fan.count) (i : Fin (pairFace 2 two_pos).dim) : wide.exponent j i = 6 := by
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [pair_dim]; infer_instance
  have h := (pair_total two_pos (y := ![1,1]) rfl (by intro i; fin_cases i <;> simp)).1 j
  rw [Widths.volume, Fintype.prod_subsingleton _ i] at h
  exact Nat.pow_right_injective le_rfl (h : 2 ^ _ = 2 ^ 6)

/-- Singletons in the head block zero: b₀ = 1, r₀ = 6, P = 2. -/
def π₀ : Params := ⟨1, 6, 2⟩

def pt (n : ℕ) : Point (pairFace 2 two_pos).dim := fun _ => n

theorem split_pt (j : Fin fan.count) {n : ℕ} (hn : n < 64) :
    split wide j (pt n) = (0, fun _ => ⟨n, by rw [Widths.n, expo]; exact hn⟩) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
  · simp [split, pt, Widths.n, expo, Nat.div_eq_of_lt hn]
  · simp [split, pt, Widths.n, expo, Nat.mod_eq_of_lt hn]

theorem near_pt (j : Fin fan.count) {n : ℕ} (hn : n < 64) : near wide π₀ j (pt n) = pt n := by
  funext i
  simp [near, split_pt j hn, Widths.low, Widths.tuple, Grid.lower, π₀, expo, pt]

theorem closed_pt (j : Fin fan.count) (n : ℕ) : ¬ π₀.Open wide j (pt n) := by
  unfold Params.Open
  exact Widths.not_exceptional_done (fun i => (expo j i).le) _

theorem head_pt (j : Fin fan.count) {n : ℕ} (hn : n < 64) : π₀.InHead wide (j, pt n) := by
  intro i
  simp [split_pt j hn, π₀]

/-- The origin is shared by both labels, so f = 2^0 R / m = 1/2 there. -/
theorem copies_origin (j : Fin fan.count) : Trial.copies (j, pt 0) = 2 := by
  have : fan.displacement j (pt 0) = 0 := by funext h; simp [Fan.displacement, pt]
  rw [Trial.copies, this, Fan.origin]
  rfl

/-- Section 15.1: dividing by the multiplicity, the height at the shared origin is 1/2, not 1. -/
theorem height_origin (j : Fin fan.count) : height wide pairOracle π₀ j (pt 0) = 1 / 2 := by
  have hk : (corner wide π₀ j (pt 0)).k i0 = 0 := by simp [corner, near_pt j (by norm_num : 0 < 64), pt]
  rw [height, ite_eq_right (closed_pt j _), near_pt j (by norm_num), copies_origin,
    pairOracle, ite_eq_left hk]
  norm_num [roundUp, π₀]

/-- Two moves from the mode leave the support: the rectangle {2} is removed. -/
theorem height_two (j : Fin fan.count) : height wide pairOracle π₀ j (pt 2) = 0 := by
  have hk : (corner wide π₀ j (pt 2)).k i0 = 2 := by simp [corner, near_pt j (by norm_num : 2 < 64), pt]
  rw [height, ite_eq_right (closed_pt j _), pairOracle, ite_eq_right (by rw [hk]; decide),
    ite_eq_right (by rw [hk]; decide)]
  norm_num [roundUp]

theorem removed_two (j : Fin fan.count) : Trial.threshold wide (one 2) ![1,1] (j, pt 2) = 0 :=
  threshold_removed mode dominated pairFan_patternRule pairOracle_spec (height_two j)
    (π₀.rect_self j (pt 2))

/-- The refined envelope at the origin is e u_Q = 1/2 and at (j, 2) it is zero. -/
theorem refined_values (j : Fin fan.count) :
    refined wide pairOracle π₀ (j, pt 0) = 1 / 2 ∧ refined wide pairOracle π₀ (j, pt 2) = 0 := by
  have hb (n : ℕ) (hn : n < 64) : base wide (j, pt n) = 1 := by
    simp [base, Widths.block, pt, Widths.n, expo, Nat.div_eq_of_lt hn]
  constructor
  · rw [refined, ite_eq_left (head_pt j (by norm_num)), hb 0 (by norm_num), height_origin]
    norm_num
  · rw [refined, ite_eq_left (head_pt j (by norm_num)), hb 2 (by norm_num), height_two]
    norm_num

/-- Rectangles at depth 3: the residues 2 and 7 share the prefix 000, 8 does not. -/
theorem rect_depth_three (j : Fin fan.count) :
    (⟨1, 3, 2⟩ : Params).Rect wide j (pt 2) (pt 7) ∧
      ¬ (⟨1, 3, 2⟩ : Params).Rect wide j (pt 2) (pt 8) := by
  rw [Params.rect_iff, Params.rect_iff, split_pt j (by norm_num), split_pt j (by norm_num),
    split_pt j (by norm_num)]
  refine ⟨⟨rfl, fun i => ?_⟩, fun ⟨_, h⟩ => ?_⟩
  · simp [expo]
  · have := h ⟨0, by rw [pair_dim]; exact one_pos⟩
    simp [expo] at this

/-- At most J b₀^d 2^(d r₀) = 2 · 1 · 64 head rectangles. -/
theorem count_rectangles : Fintype.card (HeadIndex wide π₀) ≤ 128 := by
  refine (card_headIndex (W := wide) π₀).trans ?_
  rw [pair_dim, show fan.count = 2 from rfl]
  norm_num [π₀]

/-- Section 15.3 on this fan with the exact oracle: Z = 2, W = 256 ≤ 128 Z, and the parameters
for ε = 1/2, C ≤ 2^7, d ≤ 1 give acceptance at least 1/2. -/
theorem pair_acceptance :
    1 - 1 / 2 ≤ relMass pair (one 2) (tot 2) ![1,1] / mass wide pairOracle (Params.ofDyadic 1 7 1) := by
  have hT : (wide.total : ℝ) = 256 := by
    simp [Widths.total, Widths.volume, Widths.n, expo, pair_dim, show fan.count = 2 from rfl]
  have hZ := pair_two.1
  refine (acceptance mode dominated pairFan_patternRule pairOracle_spec _ (C := 128) (by norm_num)
    (by norm_num) (by rw [hT, hZ]; norm_num) ?_).2
  have := ofDyadic_le (d := (pairFace 2 two_pos).dim) (pair_dim 2 two_pos).le (c := 7) (q := 1)
    (C := 128) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact this

/-! ## Any model: an exact enclosure meets `CornerSpec` -/

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}

/-- The scaled ratio rounded outwards to 2^(-p-4) ℤ, with no recorded cost. Not computable. It
shows that the hypothesis of `Head.family` can be met; ticket 30 supplies the implementation. -/
def exactOracle (W : Widths G) (w : Weights m) (y : Point m) (c : Corner W) : IntervalResult :=
  let z := (2 : ℝ) ^ c.K * ratio w y (shifted (G := G) y c.j c.k)
  ⟨(⌊z * (2 : ℝ) ^ (c.p + 4)⌋ : ℚ) / (2 : ℚ) ^ (c.p + 4),
    (⌈z * (2 : ℝ) ^ (c.p + 4)⌉ : ℚ) / (2 : ℚ) ^ (c.p + 4), 0⟩

theorem exactOracle_spec {W : Widths G} {w : Weights m} {y : Point m} (hW : W.Dominates w y)
    (B : Budget) (deg : ℕ) (c : Corner W) : CornerSpec w y B deg c (exactOracle W w y c) := by
  have hz := hW.scaled c.j c.k
  set z := (2 : ℝ) ^ c.K * ratio w y (shifted (G := G) y c.j c.k) with hzdef
  have hz' : z = 2 ^ W.block c.j c.k * G.rel w y c.j c.k := rfl
  rw [← hz'] at hz
  have hN : (0 : ℝ) < 2 ^ (c.p + 4) := by positivity
  have hNq : (0 : ℚ) < 2 ^ (c.p + 4) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (Int.cast_nonneg_iff.mpr (Int.floor_nonneg.mpr (mul_nonneg hz.1 hN.le))) hNq.le
  · simp only [exactOracle]
    push_cast
    rw [div_le_iff₀ hN]
    exact Int.floor_le _
  · simp only [exactOracle]
    push_cast
    rw [le_div_iff₀ hN]
    exact Int.le_ceil _
  · simp only [exactOracle]
    rw [div_le_one hNq]
    have : ⌈z * (2 : ℝ) ^ (c.p + 4)⌉ ≤ (2 ^ (c.p + 4) : ℤ) :=
      Int.ceil_le.mpr (by push_cast; nlinarith)
    calc ((⌈z * (2 : ℝ) ^ (c.p + 4)⌉ : ℤ) : ℚ) ≤ ((2 ^ (c.p + 4) : ℤ) : ℚ) := Int.cast_le.mpr this
      _ = 2 ^ (c.p + 4) := by push_cast; ring
  · simp only [exactOracle]
    rw [← sub_div, div_le_div_iff_of_pos_right hNq]
    have := Int.ceil_le_floor_add_one (z * (2 : ℝ) ^ (c.p + 4))
    have : ((⌈z * (2 : ℝ) ^ (c.p + 4)⌉ : ℤ) : ℚ) ≤ (⌊z * (2 : ℝ) ^ (c.p + 4)⌋ : ℚ) + 1 := by
      exact_mod_cast this
    linarith
  · rintro ⟨i, hi⟩
    have h0 : z = 0 := by
      rw [hzdef, ratio, ite_eq_right (fun h => absurd (h i) (not_le.mpr hi)), mul_zero]
    simp [exactOracle, ← hzdef, h0]
  · simp only [exactOracle, Nat.cast_zero, Budget.soft]
    have := B.positive
    have : 0 ≤ Real.log (2 + ((inputLength b + (c.p + c.K + 2) : ℕ) : ℝ)) :=
      Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (inputLength b + (c.p + c.K + 2)); linarith)
    positivity

/-- Sections 15.1–15.3 instantiated with the exact enclosure, for any model and fan family. -/
theorem family_exact (T : FanFamily A) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Params, ∀ {b : RHS s} (F : Face A b) {w : Weights m} {y : Point m}
      (_ : IsMode A w b y),
      1 - ε ≤ relMass A w b y / mass (T.widths w F y) (exactOracle (T.widths w F y) w y) π := by
  obtain ⟨π, h⟩ := Head.family T hε
  exact ⟨π, fun {b} F {w y} hy => (h F hy _ (exactOracle_spec (T.envelope F hy).1 ⟨1, one_pos, 0⟩ 0)).2.2.2.2.1⟩

/-! ## The corner routine of ticket 30 -/

/-- The pair model with rational unit weights at the mode (1,1), for any fan family: with
`cornerOracle` the acceptance is at least 1/2 for the parameters chosen at ε = 1/2, and every
retained rectangle has height at least 2^(-P-1). No hypothesis on the corner routine remains. -/
theorem pair_corner (T : FanFamily EntropyFiber.Test.pair) :
    ∃ π : Params,
      1 - 1 / 2 ≤ relMass EntropyFiber.Test.pair Test.Corner.oneQ.toReal (EntropyFiber.Test.tot 2) ![1,1] /
        mass (T.widths Test.Corner.oneQ.toReal (EntropyFiber.Test.pairFace 2 two_pos) ![1,1])
          (Corner.cornerOracle (G := T.fan (EntropyFiber.Test.pairFace 2 two_pos))
            Test.Corner.oneQ ![1,1] T.entry) π ∧
      ∀ j k, π.Retained (T.widths Test.Corner.oneQ.toReal (EntropyFiber.Test.pairFace 2 two_pos) ![1,1])
          (Corner.cornerOracle (G := T.fan (EntropyFiber.Test.pairFace 2 two_pos))
            Test.Corner.oneQ ![1,1] T.entry) j k →
        1 / 2 ^ (π.P + 1) ≤
          height (T.widths Test.Corner.oneQ.toReal (EntropyFiber.Test.pairFace 2 two_pos) ![1,1])
            (Corner.cornerOracle (G := T.fan (EntropyFiber.Test.pairFace 2 two_pos))
              Test.Corner.oneQ ![1,1] T.entry) π j k := by
  obtain ⟨π, h⟩ := family_corner T (by norm_num : (0 : ℝ) < 1 / 2)
  have H := h Test.Corner.oneQ (EntropyFiber.Test.pairFace 2 two_pos) Test.Corner.oneQ_mode
  exact ⟨π, H.2.2.2.2.1, H.2.2.2.2.2⟩

/-- The pair model has a fan family, so `pair_corner` is not vacuous. -/
theorem pair_family : Nonempty (FanFamily EntropyFiber.Test.pair) :=
  fanFamily_exists EntropyFiber.Test.pair

/-- One choice of b₀, r₀, P serves every positive rational weight vector: for any model and fan
family, the acceptance bound with `cornerOracle` holds at all weights, right-hand sides, faces and
modes at once. -/
theorem corner_uniform (T : FanFamily A) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Params, ∀ (w : RatWeights m) {b : RHS s} (F : Face A b) {y : Point m}
      (_ : IsMode A w.toReal b y),
      1 - ε ≤ relMass A w.toReal b y /
        mass (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π := by
  obtain ⟨π, h⟩ := family_corner T hε
  exact ⟨π, fun w {b} F {y} hy => (h w F hy).2.2.2.2.1⟩

end
end EntropyFiber.Test.Head
