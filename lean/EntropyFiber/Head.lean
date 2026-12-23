module

public import EntropyFiber.Trial
public import EntropyFiber.Oscillation
public import EntropyFiber.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Chapter 15.1–15.3: the refined envelope and its excess mass

Ticket 37. The sections below take the corner routine as an explicit argument
`oracle : Corner W → IntervalResult` with the hypothesis that it satisfies `CornerSpec` at every
corner. `family_corner` at the end instantiates it with the routine `cornerOracle` of ticket 30
through `FanFamily.corner_spec`, so that theorem carries no hypothesis on the corner routine. -/

@[expose] public section
namespace EntropyFiber.Head
open Finset
open scoped BigOperators
noncomputable section

/-! ## Rounding up to the grid 2^(-P-1) ℤ -/

/-- Round up to the grid of spacing δ/2 = 2^(-P-1) and clip at one (Section 15.2). -/
def roundUp (P : ℕ) (x : ℚ) : ℚ := min 1 ((⌈x * 2 ^ (P + 1)⌉ : ℚ) / 2 ^ (P + 1))

theorem roundUp_le_one (P : ℕ) (x : ℚ) : roundUp P x ≤ 1 := min_le_left _ _

theorem le_roundUp {P : ℕ} {x : ℚ} (h : x ≤ 1) : x ≤ roundUp P x := by
  refine le_min h ?_
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem roundUp_le (P : ℕ) (x : ℚ) : roundUp P x ≤ x + 1 / 2 ^ (P + 1) := by
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact (Int.ceil_lt_add_one _).le

theorem roundUp_nonneg (P : ℕ) {x : ℚ} (h : 0 ≤ x) : 0 ≤ roundUp P x :=
  le_min zero_le_one (div_nonneg (by exact_mod_cast Int.ceil_nonneg (by positivity)) (by positivity))

/-- The rounded value lies on the grid. -/
theorem roundUp_grid (P : ℕ) (x : ℚ) : ∃ n : ℤ, roundUp P x = n / 2 ^ (P + 1) := by
  unfold roundUp
  rcases min_choice (1 : ℚ) ((⌈x * 2 ^ (P + 1)⌉ : ℚ) / 2 ^ (P + 1)) with h | h <;> rw [h]
  · exact ⟨2 ^ (P + 1), by push_cast; rw [div_self (by positivity)]⟩
  · exact ⟨_, rfl⟩

/-- A positive rounded value is at least one grid step. -/
theorem roundUp_pos {P : ℕ} {x : ℚ} (h : 0 < roundUp P x) : 1 / 2 ^ (P + 1) ≤ roundUp P x := by
  obtain ⟨n, hn⟩ := roundUp_grid P x
  rw [hn] at h ⊢
  have hn' : (0 : ℚ) < n := by
    by_contra hc
    exact absurd h (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) (by positivity)))
  have : (1 : ℚ) ≤ n := by exact_mod_cast (Int.cast_pos.mp hn' : (0 : ℤ) < n)
  exact div_le_div_of_nonneg_right this (by positivity)

/-! ## Head, rectangles and heights -/

/-- The refinement parameters b₀, r₀ and P, with δ = 2^(-P). -/
structure Params where
  b₀ : ℕ
  r₀ : ℕ
  P : ℕ

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G)

/-- Block indices and residues of a tuple (Euclidean division by the widths). -/
def split (j : Fin G.count) : Point F.dim ≃ Point F.dim × W.Address j where
  toFun k := (fun i => k i / W.n j i, fun i => ⟨k i % W.n j i, Nat.mod_lt _ (W.n_pos j i)⟩)
  invFun r := W.tuple j r.1 fun i => r.2 i
  left_inv k := funext fun i => Nat.div_add_mod (k i) (W.n j i)
  right_inv r := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
    · simp only [Widths.tuple]
      rw [Nat.mul_add_div (W.n_pos j i), Nat.div_eq_of_lt (r.2 i).isLt, add_zero]
    · simp only [Widths.tuple]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r.2 i).isLt]

theorem split_symm (j : Fin G.count) (t : Point F.dim) (a : W.Address j) :
    (split W j).symm (t, a) = W.tuple j t fun i => a i := rfl

theorem split_tuple (j : Fin G.count) (t : Point F.dim) (a : W.Address j) :
    split W j (W.tuple j t fun i => a i) = (t, a) :=
  (split W j).apply_symm_apply (t, a)

/-- The basic envelope e = 2^(-K) on the labeled space. -/
def base (p : Fin G.count × Point F.dim) : ℝ := (1 / 2) ^ W.block p.1 p.2

/-- The head: every block index is below b₀. -/
def Params.InHead (π : Params) (p : Fin G.count × Point F.dim) : Prop :=
  ∀ i, (split W p.1 p.2).1 i < π.b₀

instance (π : Params) (p : Fin G.count × Point F.dim) : Decidable (π.InHead W p) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The near corner l of the depth-r₀ rectangle Q containing (j,k), in the same block. -/
def near (π : Params) (j : Fin G.count) (k : Point F.dim) : Point F.dim :=
  W.low j (split W j k).1 π.r₀ (split W j k).2

/-- The rectangle has an unresolved zero pattern. -/
def Params.Open (π : Params) (j : Fin G.count) (k : Point F.dim) : Prop :=
  W.Exceptional j (split W j k).1 π.r₀ (split W j k).2

noncomputable instance (π : Params) (j : Fin G.count) (k : Point F.dim) :
    Decidable (π.Open W j k) := by unfold Params.Open; infer_instance

/-- The corner request at the near corner, precision P + 1, so width at most 2^(-P-5). -/
def corner (π : Params) (j : Fin G.count) (k : Point F.dim) : Corner W where
  j := j
  k := near W π j k
  p := π.P + 1
  positive := Nat.le_add_left 1 π.P

variable (oracle : Corner W → IntervalResult)

/-- The height u_Q of Section 15.2: one on an open rectangle, otherwise the rounded upper
endpoint of the enclosure of the near-corner maximum divided by the multiplicity. -/
def height (π : Params) (j : Fin G.count) (k : Point F.dim) : ℚ :=
  if π.Open W j k then 1 else
    roundUp π.P ((oracle (corner W π j k)).hi / (Trial.copies (j, near W π j k) : ℚ))

/-- The refined envelope e′ of Section 15.3. A zero height removes the rectangle. -/
def refined (π : Params) (p : Fin G.count × Point F.dim) : ℝ :=
  if π.InHead W p then base W p * height W oracle π p.1 p.2 else base W p

/-- W′, the total refined mass. -/
def mass (π : Params) : ℝ := ∑' p, refined W oracle π p

/-- A retained head rectangle. -/
def Params.Retained (π : Params) (j : Fin G.count) (k : Point F.dim) : Prop :=
  height W oracle π j k ≠ 0

/-! ## Infinite sums over the labeled space -/

theorem hasSum_pairs {n : ℕ} {β : Type*} {f : Fin n × β → ℝ} {a : Fin n → ℝ}
    (h0 : ∀ p, 0 ≤ f p) (h : ∀ j, HasSum (fun k => f (j, k)) (a j)) : HasSum f (∑ j, a j) := by
  have hs : Summable f := (summable_prod_of_nonneg fun p => h0 p).mpr
    ⟨fun j => (h j).summable, Summable.of_finite⟩
  have := hs.hasSum.prod_fiberwise h
  rw [(hasSum_fintype a).unique this]
  exact hs.hasSum

theorem base_nonneg (p : Fin G.count × Point F.dim) : 0 ≤ base W p := by unfold base; positivity

/-- W = ∑ e. -/
theorem hasSum_base : HasSum (base W) W.total := by
  have := hasSum_pairs (f := base W) (fun p => base_nonneg W p) fun j => W.hasSum_envelope j
  rw [← Finset.mul_sum] at this
  simpa [Widths.total] using this

/-- ∑_t 2^(-∑ t) = 2^d. -/
theorem hasSum_blocks (d : ℕ) : HasSum (fun t : Point d => (1 / 2 : ℝ) ^ (∑ i, t i)) (2 ^ d) := by
  have := hasSum_pi (f := fun (_ : Fin d) (s : ℕ) => (1 / 2 : ℝ) ^ s) (a := fun _ => 2)
    (fun _ _ => by positivity) fun _ => hasSum_geometric_two
  simpa [Finset.prod_pow_eq_pow_sum] using this

theorem hasSum_far_axis (b₀ : ℕ) :
    HasSum (fun s : ℕ => if b₀ ≤ s then (1 / 2 : ℝ) ^ s else 0) (2 * (1 / 2) ^ b₀) := by
  have h := hasSum_geometric_two.mul_left ((1 / 2 : ℝ) ^ b₀)
  rw [mul_comm] at h
  refine (Function.Injective.hasSum_iff (g := fun n => n + b₀) (add_left_injective b₀)
    fun x hx => ?_).mp (h.congr_fun fun n => ?_)
  · rw [ite_eq_right]
    rintro hb
    exact hx ⟨x - b₀, Nat.sub_add_cancel hb⟩
  · simp only [Function.comp, Nat.le_add_left, ite_true, pow_add, mul_comm]

/-- The basic probability that the axis i leaves the head, times 2^d. -/
theorem hasSum_far {d : ℕ} (i : Fin d) (b₀ : ℕ) :
    HasSum (fun t : Point d => if b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0)
      (2 ^ d * (1 / 2) ^ b₀) := by
  have := hasSum_pi
    (f := fun (l : Fin d) (s : ℕ) => if l = i then (if b₀ ≤ s then (1 / 2 : ℝ) ^ s else 0)
      else (1 / 2) ^ s)
    (a := fun l => if l = i then 2 * (1 / 2) ^ b₀ else 2)
    (fun l s => by split_ifs <;> positivity)
    fun l => by
      split_ifs
      · exact hasSum_far_axis b₀
      · exact hasSum_geometric_two
  convert this using 1
  · funext t
    by_cases h : b₀ ≤ t i
    · rw [ite_eq_left h, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst hl; simp [h]
      · simp [hl]
    · rw [ite_eq_right h, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])
  · have (l : Fin d) : (if l = i then 2 * (1 / 2 : ℝ) ^ b₀ else 2) =
        2 * (if i = l then (1 / 2) ^ b₀ else 1) := by
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl, Ne.symm hl]
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

/-! ## Z as the sum of e f -/

variable {w : Weights m} {y : Point m}

/-- Section 15.1: summing e f = R/m over the labeled space gives exactly Z. -/
theorem hasSum_target (hy : y ∈ A.fiber b) (hW : W.Dominates w y) :
    HasSum (fun p => base W p * Trial.threshold W w y p) (relMass A w b y) := by
  have hT : (0 : ℝ) < W.total := by exact_mod_cast Trial.total_pos W
  have f0 := Trial.threshold_nonneg (W := W) (w := w) (y := y)
  have g0 (p : Fin G.count × Point F.dim) :
      0 ≤ base W p * Trial.threshold W w y p / W.total :=
    div_nonneg (mul_nonneg (base_nonneg W p) (f0 p)) hT.le
  have hs : Summable fun p => base W p * Trial.threshold W w y p / W.total :=
    ((hasSum_base W).summable.div_const _).of_nonneg_of_le g0 fun p =>
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (base_nonneg W p)
        (Trial.threshold_le_one hW p)) hT.le
  have key : Trial.law W (Trial.accept W w y) =
      ∑' p, ENNReal.ofReal (base W p * Trial.threshold W w y p / W.total) := by
    rw [Trial.law, MeasureTheory.Measure.prod_apply Trial.measurable_accept,
      MeasureTheory.lintegral_countable']
    refine tsum_congr fun p => ?_
    have hpre : Prod.mk p ⁻¹' Trial.accept W w y = {u | u < Trial.threshold W w y p} := by
      ext u
      simp only [Set.mem_preimage, Trial.accept, Trial.outcome, Set.mem_ofPred_eq]
      split <;> simp_all
    rw [hpre, Trial.uniform_lt (Trial.threshold_le_one hW p), Trial.proposal_singleton, mul_comm,
      Trial.cancel]
    congr 1
    have hc : (0 : ℝ) < Trial.copies p := by exact_mod_cast Trial.copies_pos p
    have h2 : (1 / 2 : ℝ) ^ W.block p.1 p.2 * 2 ^ W.block p.1 p.2 = 1 := by
      rw [← mul_pow]; norm_num
    unfold base Trial.threshold
    field_simp
    linear_combination (-G.rel w y p.1 p.2) * h2
  rw [Trial.law_accept hy hW, ← ENNReal.ofReal_tsum_of_nonneg g0 hs] at key
  have hZ := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (zero_le_one.trans (one_le_relMass hy))
    hT.le) (tsum_nonneg g0)).mp key
  have h := hs.hasSum
  rw [← hZ] at h
  convert h.mul_left (W.total : ℝ) using 1
  · funext p; field_simp
  · field_simp

/-! ## Rectangles -/

/-- The rectangle Q containing (j,k): the box between its two corners. -/
def Params.Rect (π : Params) (j : Fin G.count) (k k' : Point F.dim) : Prop :=
  near W π j k ≤ k' ∧ k' ≤ W.high j (split W j k).1 π.r₀ (split W j k).2

variable {W}

theorem tuple_split (j : Fin G.count) (k : Point F.dim) :
    (W.tuple j (split W j k).1 fun i => (split W j k).2 i) = k :=
  (split W j).symm_apply_apply k

theorem Params.rect_self (π : Params) (j : Fin G.count) (k : Point F.dim) : π.Rect W j k k := by
  constructor
  · have := W.low_le (t := (split W j k).1) (p := π.r₀) (split W j k).2
    rwa [tuple_split] at this
  · have := W.le_high (t := (split W j k).1) (p := π.r₀) (split W j k).2
    rwa [tuple_split] at this

theorem Params.near_mem (π : Params) (j : Fin G.count) (k : Point F.dim) :
    π.Rect W j k (near W π j k) :=
  ⟨le_rfl, (π.rect_self j k).1.trans (π.rect_self j k).2⟩

theorem lower_congr {e p x z : ℕ} (h : x / 2 ^ (e - p) = z / 2 ^ (e - p)) :
    Grid.lower e p x = Grid.lower e p z := by
  simp only [Grid.lower, h]

/-- Every tuple of the rectangle has the same rectangle, hence the same near corner. -/
theorem Params.rect_split {π : Params} {j : Fin G.count} {k k' : Point F.dim}
    (h : π.Rect W j k k') : (split W j k').1 = (split W j k).1 ∧
      near W π j k' = near W π j k ∧
      W.high j (split W j k').1 π.r₀ (split W j k').2 =
        W.high j (split W j k).1 π.r₀ (split W j k).2 := by
  obtain ⟨c, rfl, hc⟩ := (W.mem_box (split W j k).2).mp h
  rw [split_tuple]
  refine ⟨rfl, funext fun i => ?_, funext fun i => ?_⟩
  · simp only [near, split_tuple, Widths.low, Widths.tuple, lower_congr (hc i)]
  · simp only [Widths.high, Widths.tuple, Grid.upper, lower_congr (hc i)]

theorem Params.rect_open {π : Params} {j : Fin G.count} {k k' : Point F.dim}
    (h : π.Rect W j k k') : π.Open W j k' ↔ π.Open W j k := by
  obtain ⟨-, hl, hh⟩ := π.rect_split h
  simp only [Params.Open, Widths.Exceptional]
  rw [show W.low j (split W j k').1 π.r₀ (split W j k').2 = near W π j k' from rfl, hl, hh]
  rfl

theorem Params.rect_head {π : Params} {j : Fin G.count} {k k' : Point F.dim}
    (h : π.Rect W j k k') : π.InHead W (j, k') ↔ π.InHead W (j, k) := by
  simp only [Params.InHead, (π.rect_split h).1]

/-- The height depends only on the rectangle. -/
theorem height_rect {π : Params} {j : Fin G.count} {k k' : Point F.dim}
    (h : π.Rect W j k k') : height W oracle π j k' = height W oracle π j k := by
  have hc : corner W π j k' = corner W π j k := by
    simp only [corner, (π.rect_split h).2.1]
  simp only [height, π.rect_open h, hc, (π.rect_split h).2.1]

/-- Rectangles are the classes of equal block index and equal r₀-prefix of the residues. -/
theorem Params.rect_iff {π : Params} {j : Fin G.count} {k k' : Point F.dim} :
    π.Rect W j k k' ↔ (split W j k').1 = (split W j k).1 ∧
      ∀ i, ((split W j k').2 i : ℕ) / 2 ^ (W.exponent j i - π.r₀) =
        (split W j k).2 i / 2 ^ (W.exponent j i - π.r₀) := by
  constructor
  · intro h
    obtain ⟨c, rfl, hc⟩ := (W.mem_box (split W j k).2).mp h
    rw [split_tuple]
    exact ⟨rfl, hc⟩
  · rintro ⟨ht, hc⟩
    refine (W.mem_box (split W j k).2).mpr ⟨(split W j k').2, ?_, hc⟩
    rw [← ht]
    exact (tuple_split j k').symm

theorem prefix_lt {e r a : ℕ} (h : a < 2 ^ e) : a / 2 ^ (e - r) < 2 ^ min e r := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Grid.split]
  exact h

variable (W) in
/-- Index of a head rectangle: label, block indices below b₀, and r₀-prefixes. -/
abbrev HeadIndex (π : Params) :=
  Σ j : Fin G.count, (Fin F.dim → Fin π.b₀) × ∀ i, Fin (2 ^ min (W.exponent j i) π.r₀)

/-- The rectangle of a head point. -/
def Params.index (π : Params) {p : Fin G.count × Point F.dim} (hp : π.InHead W p) :
    HeadIndex W π :=
  ⟨p.1, fun i => ⟨(split W p.1 p.2).1 i, hp i⟩,
    fun i => ⟨(split W p.1 p.2).2 i / 2 ^ (W.exponent p.1 i - π.r₀), prefix_lt ((split W p.1 p.2).2 i).isLt⟩⟩

/-- Section 15.2: at most J b₀^d 2^(d r₀) head rectangles, independently of the input. -/
theorem card_headIndex (π : Params) :
    Fintype.card (HeadIndex W π) ≤ G.count * (π.b₀ ^ F.dim * 2 ^ (F.dim * π.r₀)) := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi,
    Fintype.card_fin]
  refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  calc ∏ i, 2 ^ min (W.exponent j i) π.r₀ ≤ ∏ _i : Fin F.dim, 2 ^ π.r₀ :=
        Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right two_pos (min_le_right _ _)
    _ = 2 ^ (F.dim * π.r₀) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ## The corner guarantee at the near corner -/

variable {oracle} {B : Budget} {deg : ℕ}

/-- The parts of `CornerSpec` used here, at the near corner with precision P + 1. -/
theorem spec_near (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params)
    (j : Fin G.count) (k : Point F.dim) :
    0 ≤ (oracle (corner W π j k)).lo ∧
    ((oracle (corner W π j k)).lo : ℝ) ≤ W.height w y j (near W π j k) ∧
    W.height w y j (near W π j k) ≤ (oracle (corner W π j k)).hi ∧
    (oracle (corner W π j k)).hi ≤ 1 ∧
    ((oracle (corner W π j k)).hi : ℝ) - (oracle (corner W π j k)).lo ≤ 1 / 2 ^ (π.P + 5) := by
  obtain ⟨h0, hlo, hhi, h1, hw, -, -⟩ := hspec (corner W π j k)
  refine ⟨h0, hlo, hhi, h1, ?_⟩
  have : (((oracle (corner W π j k)).hi - (oracle (corner W π j k)).lo : ℚ) : ℝ) ≤
      ((1 / 2 ^ (π.P + 1 + 4) : ℚ) : ℝ) := by exact_mod_cast hw
  push_cast at this
  simpa [add_assoc] using this

theorem copies_pos' (p : Fin G.count × Point F.dim) : (1 : ℝ) ≤ Trial.copies p := by
  exact_mod_cast Trial.copies_pos p

theorem height_nonneg (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params)
    (j : Fin G.count) (k : Point F.dim) : 0 ≤ height W oracle π j k := by
  unfold height
  split
  · exact zero_le_one
  · obtain ⟨h0, hlo, hhi, -, -⟩ := spec_near hspec π j k
    have : (0 : ℝ) ≤ (oracle (corner W π j k)).hi :=
      (W.height_nonneg (w := w) (y := y) _).trans hhi
    exact roundUp_nonneg _ (div_nonneg (by exact_mod_cast this) (Nat.cast_nonneg _))

theorem height_le_one (π : Params) (j : Fin G.count) (k : Point F.dim) :
    height W oracle π j k ≤ 1 := by
  unfold height; split
  · exact le_rfl
  · exact roundUp_le_one _ _

/-- On a resolved rectangle f is largest at the near corner, with the same multiplicity. -/
theorem threshold_rect (hy : IsMode A w b y) (hG : G.PatternRule) {π : Params} {j : Fin G.count}
    {k k' : Point F.dim} (hn : ¬ π.Open W j k) (h : π.Rect W j k k') :
    Trial.copies (j, k') = Trial.copies (j, near W π j k) ∧
      W.height w y j (W.high j (split W j k).1 π.r₀ (split W j k).2) ≤ W.height w y j k' ∧
      W.height w y j k' ≤ W.height w y j (near W π j k) ∧
      Trial.threshold W w y (j, k') ≤ Trial.threshold W w y (j, near W π j k) := by
  have hm : Trial.copies (j, k') = Trial.copies (j, near W π j k) :=
    Widths.multiplicity_box hG hn h.1 h.2
  obtain ⟨h1, h2⟩ := Widths.height_box hy (split W j k).2 h.1 h.2
  refine ⟨hm, h1, h2, ?_⟩
  change W.height w y j k' / Trial.copies (j, k') ≤
    W.height w y j (near W π j k) / Trial.copies (j, near W π j k)
  rw [hm]
  exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)

/-- Section 15.2: sup_Q f ≤ u_Q. -/
theorem threshold_le_height (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) {π : Params} {j : Fin G.count}
    {k k' : Point F.dim} (h : π.Rect W j k k') :
    Trial.threshold W w y (j, k') ≤ height W oracle π j k := by
  unfold height
  split
  · next => exact_mod_cast Trial.threshold_le_one hW _
  · next hn =>
    obtain ⟨-, -, -, hf⟩ := threshold_rect hy hG hn h
    obtain ⟨h0, hlo, hhi, h1, -⟩ := spec_near hspec π j k
    have hc := copies_pos' (j, near W π j k)
    have hq : (((oracle (corner W π j k)).hi / (Trial.copies (j, near W π j k) : ℚ) : ℚ) : ℝ) ≤
        (roundUp π.P ((oracle (corner W π j k)).hi / (Trial.copies (j, near W π j k) : ℚ)) : ℝ) := by
      refine Rat.cast_le.mpr (le_roundUp ?_)
      rw [div_le_one (by exact_mod_cast Trial.copies_pos _)]
      exact h1.trans (by exact_mod_cast Trial.copies_pos _)
    refine hf.trans (le_trans ?_ hq)
    push_cast
    exact div_le_div_of_nonneg_right hhi (Nat.cast_nonneg _)

/-- Section 15.2: on a resolved rectangle u_Q ≤ sup_Q f + δ, the supremum at the near corner. -/
theorem height_le_threshold (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) {π : Params}
    {j : Fin G.count} {k : Point F.dim} (hn : ¬ π.Open W j k) :
    (height W oracle π j k : ℝ) ≤ Trial.threshold W w y (j, near W π j k) + (1 / 2) ^ π.P := by
  rw [height, ite_eq_right hn]
  obtain ⟨h0, hlo, hhi, h1, hw⟩ := spec_near hspec π j k
  set r := oracle (corner W π j k)
  set c : ℝ := (Trial.copies (j, near W π j k) : ℝ)
  have hc : 1 ≤ c := copies_pos' _
  have hr := roundUp_le π.P (r.hi / (Trial.copies (j, near W π j k) : ℚ))
  have hr' : (roundUp π.P (r.hi / (Trial.copies (j, near W π j k) : ℚ)) : ℝ) ≤
      (r.hi : ℝ) / c + 1 / 2 ^ (π.P + 1) := by
    have := (Rat.cast_le (K := ℝ)).mpr hr
    push_cast at this
    exact this
  have hhi' : (r.hi : ℝ) / c ≤ W.height w y j (near W π j k) / c + 1 / 2 ^ (π.P + 5) := by
    rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
    have : (1 : ℝ) / 2 ^ (π.P + 5) ≤ 1 / 2 ^ (π.P + 5) * c :=
      le_mul_of_one_le_right (by positivity) hc
    linarith
  change _ ≤ W.height w y j (near W π j k) / c + _
  have e1 : (1 : ℝ) / 2 ^ (π.P + 1) = (1 / 2) ^ π.P / 2 := by rw [← one_div_pow, pow_succ]; ring
  have e5 : (1 : ℝ) / 2 ^ (π.P + 5) = (1 / 2) ^ π.P / 32 := by
    rw [← one_div_pow, pow_add]; norm_num; ring
  have : (0 : ℝ) ≤ (1 / 2) ^ π.P := by positivity
  linarith

/-- An exactly zero height removes a rectangle on which f vanishes. -/
theorem threshold_removed (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) {π : Params} {j : Fin G.count}
    {k k' : Point F.dim} (h0 : height W oracle π j k = 0) (h : π.Rect W j k k') :
    Trial.threshold W w y (j, k') = 0 :=
  le_antisymm (by simpa [h0] using threshold_le_height hy hW hG hspec (oracle := oracle) h)
    (Trial.threshold_nonneg _)

/-- Every retained height is at least 2^(-P-1), however small the true maximum. -/
theorem height_floor (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) {π : Params}
    {j : Fin G.count} {k : Point F.dim} (h : π.Retained W oracle j k) :
    1 / 2 ^ (π.P + 1) ≤ height W oracle π j k := by
  have hpos := lt_of_le_of_ne (height_nonneg hspec π j k) (Ne.symm h)
  unfold height at hpos ⊢
  by_cases hn : π.Open W j k
  · rw [ite_eq_left hn]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · rw [ite_eq_right hn] at hpos ⊢
    exact roundUp_pos hpos

/-- The heights lie on the grid 2^(-P-1) ℤ. -/
theorem height_grid (π : Params) (j : Fin G.count) (k : Point F.dim) :
    ∃ n : ℤ, height W oracle π j k = n / 2 ^ (π.P + 1) := by
  unfold height; split
  · exact ⟨2 ^ (π.P + 1), by push_cast; rw [div_self (by positivity)]⟩
  · exact roundUp_grid _ _

/-! ## Section 15.3: pointwise bounds -/

theorem head_tuple {π : Params} {j : Fin G.count} {t : Point F.dim} {a : W.Address j} :
    π.InHead W (j, W.tuple j t fun i => a i) ↔ ∀ i, t i < π.b₀ := by
  simp only [Params.InHead, split_tuple]

theorem base_tuple (j : Fin G.count) (t : Point F.dim) (a : W.Address j) :
    base W (j, W.tuple j t fun i => a i) = (1 / 2) ^ (∑ i, t i) := by
  unfold base; rw [Widths.block_tuple fun i => (a i).isLt]

/-- e f ≤ e′ ≤ e at every labeled point. -/
theorem refined_bounds (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params)
    (p : Fin G.count × Point F.dim) :
    base W p * Trial.threshold W w y p ≤ refined W oracle π p ∧ refined W oracle π p ≤ base W p := by
  have he := base_nonneg W p
  unfold refined
  split
  · refine ⟨mul_le_mul_of_nonneg_left (threshold_le_height hy hW hG hspec (π.rect_self _ _)) he,
      mul_le_of_le_one_right he (by exact_mod_cast height_le_one π p.1 p.2)⟩
  · exact ⟨mul_le_of_le_one_right he (Trial.threshold_le_one hW p), le_rfl⟩

/-- On a resolved rectangle the excess u_Q − f is at most the drop of h_j plus δ. -/
theorem excess_point (hy : IsMode A w b y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) {π : Params} {j : Fin G.count}
    {k : Point F.dim} (hn : ¬ π.Open W j k) :
    (height W oracle π j k : ℝ) - Trial.threshold W w y (j, k) ≤
      W.height w y j (near W π j k) -
        W.height w y j (W.high j (split W j k).1 π.r₀ (split W j k).2) + (1 / 2) ^ π.P := by
  have hu := height_le_threshold (w := w) (y := y) hspec hn
  obtain ⟨hm, hl, hk, -⟩ := threshold_rect hy hG hn (π.rect_self j k)
  have hc := copies_pos' (j, near W π j k)
  have hdiff : Trial.threshold W w y (j, near W π j k) - Trial.threshold W w y (j, k) ≤
      W.height w y j (near W π j k) - W.height w y j k := by
    change W.height w y j (near W π j k) / Trial.copies (j, near W π j k) -
      W.height w y j k / Trial.copies (j, k) ≤ _
    rw [hm, ← sub_div]
    exact div_le_self (sub_nonneg.mpr hk) hc
  linarith

/-- Lemma 12.3 and the exceptional estimate on one head block at depth r₀. -/
theorem block_excess (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) (j : Fin G.count)
    (t : Point F.dim) :
    ∑ a : W.Address j, (refined W oracle π (j, W.tuple j t fun i => a i) -
        base W (j, W.tuple j t fun i => a i) *
          Trial.threshold W w y (j, W.tuple j t fun i => a i)) ≤
      (1 / 2) ^ (∑ i, t i) * W.volume j *
        (if ∀ i, t i < π.b₀ then (2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P : ℝ) else 1) := by
  have hcard : (Fintype.card (W.Address j) : ℝ) = W.volume j := by
    simp [Fintype.card_pi, Widths.volume]
  split
  · next ht =>
    have term (a : W.Address j) : refined W oracle π (j, W.tuple j t fun i => a i) -
        base W (j, W.tuple j t fun i => a i) *
          Trial.threshold W w y (j, W.tuple j t fun i => a i) =
        (1 / 2) ^ (∑ i, t i) * ((height W oracle π j (W.tuple j t fun i => a i) : ℝ) -
          Trial.threshold W w y (j, W.tuple j t fun i => a i)) := by
      rw [refined, ite_eq_left (head_tuple.mpr ht), base_tuple]; ring
    simp_rw [term, ← Finset.mul_sum]
    have hm := W.mean_error hy hW j t π.r₀ (r := (1 / 2) ^ π.P) (by positivity)
      (f := fun a => (height W oracle π j (W.tuple j t fun i => a i) : ℝ) -
        Trial.threshold W w y (j, W.tuple j t fun i => a i))
      (fun a => by
        have := Trial.threshold_nonneg (W := W) (w := w) (y := y) (j, W.tuple j t fun i => a i)
        have := height_le_one (oracle := oracle) π j (W.tuple j t fun i => a i)
        have : (height W oracle π j (W.tuple j t fun i => a i) : ℝ) ≤ 1 := by exact_mod_cast this
        linarith)
      (fun a ha => by
        have hn : ¬ π.Open W j (W.tuple j t fun i => a i) := by
          simpa [Params.Open, split_tuple] using ha
        have := excess_point hy hG hspec hn
        simpa [near, split_tuple] using this)
    rw [Fintype.expect_eq_sum_div_card, hcard, div_le_iff₀ (by exact_mod_cast W.volume_pos j)]
      at hm
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  · next ht =>
    calc _ ≤ ∑ _a : W.Address j, (1 / 2 : ℝ) ^ (∑ i, t i) := Finset.sum_le_sum fun a _ => by
          have := mul_nonneg (base_nonneg W (j, W.tuple j t fun i => a i))
            (Trial.threshold_nonneg (W := W) (w := w) (y := y) (j, W.tuple j t fun i => a i))
          rw [refined, ite_eq_right (by rwa [head_tuple]), ← base_tuple j t a]
          linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]; ring

/-! ## Section 15.3: Z ≤ W′ ≤ W and the excess mass -/

theorem refined_nonneg (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params)
    (p : Fin G.count × Point F.dim) : 0 ≤ refined W oracle π p :=
  (mul_nonneg (base_nonneg W p) (Trial.threshold_nonneg p)).trans
    (refined_bounds hy hW hG hspec π p).1

theorem hasSum_refined (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) :
    HasSum (refined W oracle π) (mass W oracle π) :=
  ((hasSum_base W).summable.of_nonneg_of_le (refined_nonneg hy hW hG hspec π)
    fun p => (refined_bounds hy hW hG hspec π p).2).hasSum

/-- Z ≤ W′ ≤ W. -/
theorem mass_bounds (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) :
    relMass A w b y ≤ mass W oracle π ∧ mass W oracle π ≤ W.total :=
  ⟨hasSum_le (fun p => (refined_bounds hy hW hG hspec π p).1) (hasSum_target W hy.1 hW)
      (hasSum_refined hy hW hG hspec π),
    hasSum_le (fun p => (refined_bounds hy hW hG hspec π p).2) (hasSum_refined hy hW hG hspec π)
      (hasSum_base W)⟩

/-- (15.1): 0 ≤ W′ − Z ≤ W (d 2^(-b₀) + 2d 2^(-r₀) + 2^(-P)). -/
theorem excess (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) :
    mass W oracle π - relMass A w b y ≤
      W.total * (F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P) := by
  set g := fun p => refined W oracle π p - base W p * Trial.threshold W w y p with hg
  have g0 (p) : 0 ≤ g p := sub_nonneg.mpr (refined_bounds hy hW hG hspec π p).1
  have hsum : HasSum g (mass W oracle π - relMass A w b y) :=
    (hasSum_refined hy hW hG hspec π).sub (hasSum_target W hy.1 hW)
  set c₀ : ℝ := 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P
  have hc₀ : 0 ≤ c₀ := by positivity
  -- one label
  have label (j : Fin G.count) : ∑' k, g (j, k) ≤
      W.volume j * (2 ^ F.dim * c₀ + ∑ _i : Fin F.dim, 2 ^ F.dim * (1 / 2) ^ π.b₀) := by
    have hk : HasSum (fun k => g (j, k)) (∑' k, g (j, k)) := (hsum.summable.prod_factor j).hasSum
    have hr := (split W j).symm.hasSum_iff.mpr hk
    have ht := hr.prod_fiberwise fun t => hasSum_fintype (fun a => g (j, (split W j).symm (t, a)))
    have hb : HasSum (fun t : Point F.dim => W.volume j * ((1 / 2 : ℝ) ^ (∑ i, t i) * c₀ +
        ∑ i, if π.b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0))
        (W.volume j * (2 ^ F.dim * c₀ + ∑ _i : Fin F.dim, 2 ^ F.dim * (1 / 2) ^ π.b₀)) :=
      (((hasSum_blocks F.dim).mul_right c₀).add
        (hasSum_sum fun i _ => hasSum_far i π.b₀)).mul_left _
    refine hasSum_le (fun t => ?_) ht hb
    refine (block_excess hy hW hG hspec π j t).trans ?_
    have hV : (0 : ℝ) ≤ W.volume j := Nat.cast_nonneg _
    have hp : (0 : ℝ) ≤ (1 / 2) ^ (∑ i, t i) := by positivity
    have hf : 0 ≤ ∑ i, if π.b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0 :=
      Finset.sum_nonneg fun i _ => by split <;> positivity
    split
    · nlinarith
    · next ht =>
      push Not at ht
      obtain ⟨i, hi⟩ := ht
      have : (1 / 2 : ℝ) ^ (∑ i, t i) ≤ ∑ i, if π.b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0 :=
        (Finset.single_le_sum (f := fun i => if π.b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0)
          (fun i _ => by split <;> positivity) (Finset.mem_univ i)).trans_eq' (by simp [hi])
      have := mul_le_mul_of_nonneg_left
        (show (1 / 2 : ℝ) ^ (∑ i, t i) ≤ (1 / 2 : ℝ) ^ (∑ i, t i) * c₀ +
          ∑ i, if π.b₀ ≤ t i then (1 / 2 : ℝ) ^ (∑ l, t l) else 0 by nlinarith [mul_nonneg hp hc₀]) hV
      linarith
  have hpairs := hasSum_pairs g0 fun j => (hsum.summable.prod_factor j).hasSum
  rw [hsum.unique hpairs]
  refine (Finset.sum_le_sum fun j _ => label j).trans_eq ?_
  have hW' : ((W.total : ℕ) : ℝ) = 2 ^ F.dim * ∑ j, (W.volume j : ℝ) := by simp [Widths.total]
  rw [hW', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem excess_nonneg (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) :
    0 ≤ mass W oracle π - relMass A w b y :=
  sub_nonneg.mpr (mass_bounds hy hW hG hspec π).1

/-- Section 15.3: with W ≤ C Z and the parenthesized sum at most ε / C,
W′ ≤ (1 + ε) Z and the acceptance rate Z / W′ is at least 1 − ε. -/
theorem acceptance (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (π : Params) {C ε : ℝ} (hC0 : 0 < C)
    (hε : 0 ≤ ε) (hC : (W.total : ℝ) ≤ C * relMass A w b y)
    (hπ : F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ ε / C) :
    mass W oracle π ≤ (1 + ε) * relMass A w b y ∧
      1 - ε ≤ relMass A w b y / mass W oracle π := by
  have hZ : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  have hT : (0 : ℝ) ≤ W.total := Nat.cast_nonneg _
  have hx := excess hy hW hG hspec (oracle := oracle) π
  have h1 : (W.total : ℝ) * (F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ +
      (1 / 2) ^ π.P) ≤ ε * relMass A w b y := by
    calc _ ≤ (W.total : ℝ) * (ε / C) := mul_le_mul_of_nonneg_left hπ hT
      _ ≤ C * relMass A w b y * (ε / C) :=
          mul_le_mul_of_nonneg_right hC (div_nonneg hε hC0.le)
      _ = ε * relMass A w b y := by field_simp
  have hup : mass W oracle π ≤ (1 + ε) * relMass A w b y := by linarith
  have hM : 0 < mass W oracle π := hZ.trans_le (mass_bounds hy hW hG hspec π).1
  refine ⟨hup, ?_⟩
  rw [le_div_iff₀ hM]
  by_cases hε1 : ε ≤ 1
  · nlinarith [mul_le_mul_of_nonneg_left hup (sub_nonneg.mpr hε1), sq_nonneg ε]
  · nlinarith

/-! ## Choosing b₀, r₀, P from fixed dyadic bounds -/

/-- For 2^(-q) ≤ ε, C ≤ 2^c and d ≤ D. No real number is computed. -/
def Params.ofDyadic (D c q : ℕ) : Params where
  b₀ := q + c + D + 2
  r₀ := q + c + D + 3
  P := q + c + 2

theorem ofDyadic_sum {d D : ℕ} (hd : d ≤ D) (c q : ℕ) :
    let π := Params.ofDyadic D c q
    (d : ℝ) * (1 / 2) ^ π.b₀ + 2 * d * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ (1 / 2) ^ q * (1 / 2) ^ c := by
  intro π
  have hD : (d : ℝ) * (1 / 2) ^ D ≤ 1 := by
    have : (d : ℝ) ≤ 2 ^ D := by exact_mod_cast hd.trans (Nat.lt_two_pow_self).le
    calc (d : ℝ) * (1 / 2) ^ D ≤ 2 ^ D * (1 / 2) ^ D :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have hx : (0 : ℝ) ≤ (1 / 2) ^ q * (1 / 2) ^ c := by positivity
  simp only [π, Params.ofDyadic, pow_add]
  nlinarith

theorem ofDyadic_le {d D : ℕ} (hd : d ≤ D) {c q : ℕ} {C ε : ℝ} (hC0 : 0 < C)
    (hC : C ≤ 2 ^ c) (hε : (1 / 2) ^ q ≤ ε) :
    let π := Params.ofDyadic D c q
    (d : ℝ) * (1 / 2) ^ π.b₀ + 2 * d * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ ε / C := by
  refine (ofDyadic_sum hd c q).trans ?_
  rw [le_div_iff₀ hC0]
  have : (1 / 2 : ℝ) ^ c * C ≤ 1 := by
    calc (1 / 2 : ℝ) ^ c * C ≤ (1 / 2) ^ c * 2 ^ c := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ q * (1 / 2) ^ c * C = (1 / 2) ^ q * ((1 / 2) ^ c * C) := by ring
    _ ≤ ε * 1 := mul_le_mul hε this (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans hε)
    _ = ε := mul_one ε

theorem dyadic_exists {ε : ℝ} (hε : 0 < ε) : ∃ q : ℕ, (1 / 2 : ℝ) ^ q ≤ ε := by
  obtain ⟨q, hq⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨q, hq.le⟩

/-! ## Fixed ε for a fixed model -/

/-- Sections 15.1–15.3 for the fan family of a fixed model. For each ε > 0 the parameters
b₀, r₀, P are chosen from a dyadic 2^(-q) ≤ ε and a power 2^c ≥ C, before the right-hand side,
the face, the weights, the mode and the corner routine. The corner routine is any function
satisfying `CornerSpec`; ticket 30 supplies one. -/
theorem family (T : FanFamily A) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Params, ∀ {b : RHS s} (F : Face A b) {w : Weights m} {y : Point m}
      (_ : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult) {B : Budget}
      {deg : ℕ} (_ : ∀ c, CornerSpec w y B deg c (oracle c)),
      (∀ p, base (T.widths w F y) p * Trial.threshold (T.widths w F y) w y p ≤
          refined (T.widths w F y) oracle π p ∧
        refined (T.widths w F y) oracle π p ≤ base (T.widths w F y) p) ∧
      relMass A w b y ≤ mass (T.widths w F y) oracle π ∧
      mass (T.widths w F y) oracle π ≤ (T.widths w F y).total ∧
      mass (T.widths w F y) oracle π - relMass A w b y ≤ (T.widths w F y).total *
        (F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P) ∧
      1 - ε ≤ relMass A w b y / mass (T.widths w F y) oracle π ∧
      ∀ j k, π.Retained (T.widths w F y) oracle j k →
        1 / 2 ^ (π.P + 1) ≤ height (T.widths w F y) oracle π j k := by
  obtain ⟨q, hq⟩ := dyadic_exists hε
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max T.loss 1) (by norm_num : (1 : ℝ) < 2)
  refine ⟨Params.ofDyadic m c q, fun {b} F {w y} hy oracle {B deg} hspec => ?_⟩
  obtain ⟨hW, -, -, hC, -⟩ := T.envelope (w := w) F hy
  have hG := T.pattern F
  have hZ : 0 ≤ relMass A w b y := zero_le_one.trans (one_le_relMass hy.1)
  have hC' : ((T.widths w F y).total : ℝ) ≤ max T.loss 1 * relMass A w b y :=
    hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ)
  have hπ := ofDyadic_le (d := F.dim) F.dim_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hc.le hq
  obtain ⟨h1, h2⟩ := mass_bounds hy hW hG hspec (Params.ofDyadic m c q)
  exact ⟨refined_bounds hy hW hG hspec _, h1, h2, excess hy hW hG hspec _,
    (acceptance hy hW hG hspec _ (lt_of_lt_of_le one_pos (le_max_right _ _)) hε.le hC' hπ).2,
    fun j k h => height_floor hspec h⟩

/-- Sections 15.1–15.3 with the corner routine `cornerOracle` of ticket 30. For a fixed model and
fan family, the parameters b₀, r₀, P are chosen from ε before the positive rational weights, the
right-hand side, the face and the mode. -/
theorem family_corner (T : FanFamily A) {ε : ℝ} (hε : 0 < ε) :
    ∃ π : Params, ∀ (w : RatWeights m) {b : RHS s} (F : Face A b) {y : Point m}
      (_ : IsMode A w.toReal b y),
      (∀ p, base (T.widths w.toReal F y) p * Trial.threshold (T.widths w.toReal F y) w.toReal y p ≤
          refined (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π p ∧
        refined (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π p ≤
          base (T.widths w.toReal F y) p) ∧
      relMass A w.toReal b y ≤
        mass (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π ∧
      mass (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π ≤
        (T.widths w.toReal F y).total ∧
      mass (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π -
          relMass A w.toReal b y ≤ (T.widths w.toReal F y).total *
        (F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P) ∧
      1 - ε ≤ relMass A w.toReal b y /
        mass (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π ∧
      ∀ j k, π.Retained (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry)
          j k →
        1 / 2 ^ (π.P + 1) ≤
          height (T.widths w.toReal F y) (Corner.cornerOracle (G := T.fan F) w y T.entry) π j k := by
  obtain ⟨π, h⟩ := family T hε
  refine ⟨π, fun w {b} F {y} hy => ?_⟩
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_spec T w
  exact h F hy _ (fun c => (hcs F hy c).1)

end
end EntropyFiber.Head
