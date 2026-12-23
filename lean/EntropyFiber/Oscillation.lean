module

public import EntropyFiber.Envelope
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace EntropyFiber
open Finset
open scoped BigOperators

/-! ## Binary prefixes on one axis -/

namespace Grid

/-- Least residue with the same first min(b,p) of b binary digits. -/
def lower (b p a : ℕ) : ℕ := a / 2 ^ (b - p) * 2 ^ (b - p)

/-- Greatest residue with the same first min(b,p) of b binary digits. -/
def upper (b p a : ℕ) : ℕ := lower b p a + (2 ^ (b - p) - 1)

theorem lower_le (b p a : ℕ) : lower b p a ≤ a := Nat.div_mul_le_self _ _

theorem le_upper (b p a : ℕ) : a ≤ upper b p a := by
  have := Nat.lt_div_mul_add (a := a) (Nat.two_pow_pos (b - p))
  unfold upper lower; omega

theorem split (b p : ℕ) : 2 ^ b = 2 ^ min b p * 2 ^ (b - p) := by
  rw [← pow_add]; congr 1; omega

theorem upper_lt {b a : ℕ} (p : ℕ) (h : a < 2 ^ b) : upper b p a < 2 ^ b := by
  have hu := Nat.two_pow_pos (b - p)
  have h1 : a / 2 ^ (b - p) < 2 ^ min b p := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← split])
  have h2 := Nat.mul_le_mul_right (2 ^ (b - p)) h1
  rw [← split, Nat.succ_mul] at h2
  unfold upper lower; omega

/-- A completed axis is a singleton. -/
theorem lower_done {b p : ℕ} (h : b ≤ p) (a : ℕ) : lower b p a = a := by
  simp [lower, Nat.sub_eq_zero_of_le h]

theorem upper_done {b p : ℕ} (h : b ≤ p) (a : ℕ) : upper b p a = a := by
  simp [upper, lower_done h, Nat.sub_eq_zero_of_le h]

/-- The piece is exactly the set of residues with the given prefix. -/
theorem mem_piece {b p a c : ℕ} : lower b p a ≤ c ∧ c ≤ upper b p a ↔
    c / 2 ^ (b - p) = a / 2 ^ (b - p) := by
  have hu := Nat.two_pow_pos (b - p)
  rw [Nat.div_eq_iff hu]
  unfold upper lower
  omega

/-! ## One monotone function -/

theorem sum_pieces (M : ℕ) {u : ℕ} (hu : 0 < u) (g : ℕ → ℝ) :
    ∑ x ∈ range (M * u), g (x / u) = u * ∑ s ∈ range M, g s := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun x hx => by
      rw [Nat.mul_comm M u, Nat.mul_add_div hu, Nat.div_eq_of_lt (mem_range.mp hx), add_zero]]
    simp

/-- Section 12.7. The decreases inside consecutive pieces telescope. -/
theorem sum_drop {g : ℕ → ℝ} (hg : Antitone g) (u M : ℕ) :
    ∑ s ∈ range (M + 1), (g (s * u) - g (s * u + (u - 1))) ≤ g 0 - g (M * u + (u - 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have : g ((M + 1) * u) ≤ g (M * u + (u - 1)) := hg (by rw [Nat.succ_mul]; omega)
    linarith

/-- Mean decrease on the piece of a uniform residue. A completed axis contributes zero. -/
theorem axis_mean {g : ℕ → ℝ} (hg : Antitone g) (h0 : ∀ x, 0 ≤ g x) (h1 : g 0 ≤ 1) (b p : ℕ) :
    𝔼 x : Fin (2 ^ b), (g (lower b p x) - g (upper b p x)) ≤ if p < b then (1 / 2) ^ p else 0 := by
  split
  · next h =>
    have hs : (2 : ℝ) ^ b = 2 ^ p * 2 ^ (b - p) := by rw [← pow_add]; congr 1; omega
    have hn : 2 ^ b = 2 ^ p * 2 ^ (b - p) := by rw [← pow_add]; congr 1; omega
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.two_pow_pos p).ne'
    have hd := sum_drop hg (2 ^ (b - p)) M
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun x => g (lower b p x) - g (upper b p x))]
    have e := sum_pieces (2 ^ p) (Nat.two_pow_pos (b - p))
      (fun s => g (s * 2 ^ (b - p)) - g (s * 2 ^ (b - p) + (2 ^ (b - p) - 1)))
    rw [← hn] at e
    unfold upper lower
    rw [e, hM]
    push_cast
    rw [hs, div_le_iff₀ (by positivity), ← mul_assoc, ← mul_pow, one_div,
      inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    exact mul_le_of_le_one_right (by positivity)
      (hd.trans ((sub_le_self _ (h0 _)).trans h1))
  · next h => simp [lower_done (not_lt.mp h), upper_done (not_lt.mp h)]

/-! ## Product grids -/

/-- A bound that holds after averaging one axis holds for the whole average. -/
theorem expect_axis {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    [∀ i, Nonempty (β i)] (i : ι) (f : (∀ k, β k) → ℝ) {B : ℝ}
    (h : ∀ a, 𝔼 x, f (Function.update a i x) ≤ B) : 𝔼 a, f a ≤ B := by
  rw [Fintype.expect_equiv (Equiv.piSplitAt i β) f (fun z => f ((Equiv.piSplitAt i β).symm z))
    fun a => congrArg f ((Equiv.piSplitAt i β).symm_apply_apply a).symm, ← univ_product_univ,
    expect_product, expect_comm]
  refine expect_le univ_nonempty fun r _ => ?_
  obtain ⟨x₀⟩ : Nonempty (β i) := inferInstance
  convert h ((Equiv.piSplitAt i β).symm (x₀, r)) using 3 with x
  funext k
  by_cases hk : k = i
  · subst hk; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hk]

/-- Lemma 12.3 for a function of the residues, with only the unfinished axes counted. -/
theorem product_mean {d : ℕ} {g : Point d → ℝ} (hg : Antitone g) (h0 : ∀ x, 0 ≤ g x)
    (h1 : g 0 ≤ 1) (e : Fin d → ℕ) (p : ℕ) :
    𝔼 a : ∀ i, Fin (2 ^ e i), (g (fun i => lower (e i) p (a i)) - g (fun i => upper (e i) p (a i))) ≤
      #{i | p < e i} * (1 / 2 : ℝ) ^ p := by
  let v (r : ℕ) (a : ∀ i, Fin (2 ^ e i)) : Point d := fun k =>
    if k.val < r then upper (e k) p (a k) else lower (e k) p (a k)
  have tel (a) : g (fun i => lower (e i) p (a i)) - g (fun i => upper (e i) p (a i)) =
      ∑ i : Fin d, (g (v i a) - g (v (i + 1) a)) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => g (v r a) - g (v (r + 1) a)), sum_range_sub']
    congr 2
    funext k; simp [v]
  have axis (i : Fin d) : 𝔼 a, (g (v i a) - g (v (i + 1) a)) ≤ if p < e i then (1 / 2) ^ p else 0 := by
    refine expect_axis i _ fun a => ?_
    let c (x : ℕ) : Point d := Function.update (v i a) i x
    have hc : Antitone fun x => g (c x) := fun x x' hx => hg (by
      intro k
      by_cases hk : k = i
      · subst hk; simpa [c] using hx
      · simp [c, hk])
    refine le_of_eq_of_le (expect_congr rfl fun x _ => ?_)
      (axis_mean hc (fun _ => h0 _) ((hg fun _ => Nat.zero_le _).trans h1) (e i) p)
    congr 2 <;> funext k <;> by_cases hk : k = i
    · subst hk; simp [v, c]
    · simp [v, c, hk]
    · subst hk; simp [v, c]
    · have : k.val < i.val + 1 ↔ k.val < i.val := by
        have := Fin.val_ne_of_ne hk
        omega
      simp [v, c, hk, this]
  rw [expect_congr rfl fun a _ => tel a, expect_sum_comm]
  refine (sum_le_sum fun i _ => axis i).trans_eq ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

end Grid

/-! ## Boxes of an address prefix -/

namespace Widths
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G)
variable (w : Weights m) (y : Point m)

/-- All residues of one block. -/
abbrev Address (j : Fin G.count) := ∀ i, Fin (W.n j i)

instance (j : Fin G.count) (i : Fin F.dim) : NeZero (W.n j i) := ⟨(W.n_pos j i).ne'⟩

/-- Block indices t and residues a give the tuple n t + a. -/
def tuple (j : Fin G.count) (t a : Point F.dim) : Point F.dim := fun i => W.n j i * t i + a i

/-- The corner l of the box at depth p. -/
def low (j : Fin G.count) (t : Point F.dim) (p : ℕ) (a : W.Address j) : Point F.dim :=
  W.tuple j t fun i => Grid.lower (W.exponent j i) p (a i)

/-- The opposite corner of the box at depth p. -/
def high (j : Fin G.count) (t : Point F.dim) (p : ℕ) (a : W.Address j) : Point F.dim :=
  W.tuple j t fun i => Grid.upper (W.exponent j i) p (a i)

/-- The rescaled mass h of (12.1). -/
noncomputable def height (j : Fin G.count) (k : Point F.dim) : ℝ :=
  2 ^ W.block j k * G.rel w y j k

theorem corner_height (c : Corner W) :
    2 ^ c.K * ratio w y (shifted (G := G) y c.j c.k) = W.height w y c.j c.k := rfl

variable {W w y} {j : Fin G.count} {t : Point F.dim} {p : ℕ}

theorem block_tuple {a : Point F.dim} (ha : ∀ i, a i < W.n j i) :
    W.block j (W.tuple j t a) = ∑ i, t i :=
  sum_congr rfl fun i _ => by
    rw [tuple, Nat.mul_add_div (W.n_pos j i), Nat.div_eq_of_lt (ha i), add_zero]

theorem low_le (a : W.Address j) : W.low j t p a ≤ W.tuple j t fun i => a i :=
  fun _ => Nat.add_le_add_left (Grid.lower_le _ _ _) _

theorem le_high (a : W.Address j) : (W.tuple j t fun i => a i) ≤ W.high j t p a :=
  fun _ => Nat.add_le_add_left (Grid.le_upper _ _ _) _

theorem block_low (a : W.Address j) : W.block j (W.low j t p a) = ∑ i, t i :=
  block_tuple fun i => (Grid.lower_le _ _ _).trans_lt (a i).isLt

theorem block_high (a : W.Address j) : W.block j (W.high j t p a) = ∑ i, t i :=
  block_tuple fun i => Grid.upper_lt p (a i).isLt

/-- The box contains exactly the tuples of the same block with the same prefixes. -/
theorem mem_box (a : W.Address j) {k : Point F.dim} :
    W.low j t p a ≤ k ∧ k ≤ W.high j t p a ↔ ∃ c : W.Address j, (k = W.tuple j t fun i => c i) ∧
      ∀ i, (c i : ℕ) / 2 ^ (W.exponent j i - p) = a i / 2 ^ (W.exponent j i - p) := by
  constructor
  · rintro ⟨h, h'⟩
    have hl (i) : W.n j i * t i + Grid.lower (W.exponent j i) p (a i) ≤ k i := h i
    have hh (i) : k i ≤ W.n j i * t i + Grid.upper (W.exponent j i) p (a i) := h' i
    have hu (i) : Grid.upper (W.exponent j i) p (a i) < W.n j i := Grid.upper_lt p (a i).isLt
    refine ⟨fun i => ⟨k i - W.n j i * t i, by have := hh i; have := hu i; omega⟩, ?_, fun i => ?_⟩
    · funext i
      have := hl i
      simp only [tuple]; omega
    · have := hl i
      have := hh i
      exact Grid.mem_piece.mp ⟨by simp only; omega, by simp only; omega⟩
  · rintro ⟨c, rfl, h⟩
    exact ⟨fun i => Nat.add_le_add_left (Grid.mem_piece.mpr (h i)).1 _,
      fun i => Nat.add_le_add_left (Grid.mem_piece.mpr (h i)).2 _⟩

/-- Once every axis is complete the box is the proposed tuple. -/
theorem box_done (h : ∀ i, W.exponent j i ≤ p) (a : W.Address j) :
    W.low j t p a = (W.tuple j t fun i => a i) ∧ W.high j t p a = W.tuple j t fun i => a i :=
  ⟨funext fun i => by rw [low, tuple, tuple, Grid.lower_done (h i)],
    funext fun i => by rw [high, tuple, tuple, Grid.upper_done (h i)]⟩

theorem height_nonneg (k : Point F.dim) : 0 ≤ W.height w y j k :=
  mul_nonneg (by positivity) (G.rel_nonneg _ _)

/-- Lemma 12.2. The rescaled mass decreases coordinatewise inside a fixed block. -/
theorem height_anti (hy : IsMode A w b y) {k l : Point F.dim} (h : k ≤ l)
    (hK : W.block j k = W.block j l) : W.height w y j l ≤ W.height w y j k := by
  rw [height, height, hK]
  exact mul_le_mul_of_nonneg_left (G.rel_antitone hy j h) (by positivity)

/-- Both corners bound the rescaled mass on the box. -/
theorem height_box (hy : IsMode A w b y) (a : W.Address j) {k : Point F.dim}
    (hl : W.low j t p a ≤ k) (hh : k ≤ W.high j t p a) :
    W.height w y j (W.high j t p a) ≤ W.height w y j k ∧
      W.height w y j k ≤ W.height w y j (W.low j t p a) := by
  have hk : W.block j k = ∑ i, t i := by
    obtain ⟨c, rfl, -⟩ := (mem_box a).mp ⟨hl, hh⟩
    exact block_tuple fun i => (c i).isLt
  exact ⟨height_anti hy hh (hk.trans (block_high a).symm),
    height_anti hy hl ((block_low a).trans hk.symm)⟩

/-- Lemma 12.3, counting only the axes with unread digits. -/
theorem oscillation_open (hy : IsMode A w b y) (hW : W.Dominates w y) (j : Fin G.count)
    (t : Point F.dim) (p : ℕ) :
    𝔼 a : W.Address j, (W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a)) ≤
      #{i | p < W.exponent j i} * (1 / 2 : ℝ) ^ p := by
  let g (a : Point F.dim) : ℝ := 2 ^ (∑ i, t i) * G.rel w y j (W.tuple j t a)
  have hg : Antitone g := fun a a' h => mul_le_mul_of_nonneg_left
    (G.rel_antitone hy j fun i => Nat.add_le_add_left (h i) _) (by positivity)
  have h1 : g 0 ≤ 1 := by
    have := (hW.scaled j (W.tuple j t 0)).2
    rwa [block_tuple (a := 0) fun i => W.n_pos j i] at this
  refine le_of_eq_of_le (expect_congr rfl fun a _ => ?_) (Grid.product_mean hg
    (fun _ => mul_nonneg (by positivity) (G.rel_nonneg _ _)) h1 (W.exponent j) p)
  rw [height, height, block_low, block_high]; rfl

/-- Lemma 12.3. The bound is uniform in the label and in the block. -/
theorem oscillation (hy : IsMode A w b y) (hW : W.Dominates w y) (j : Fin G.count)
    (t : Point F.dim) (p : ℕ) :
    𝔼 a : W.Address j, (W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a)) ≤
      F.dim * (1 / 2 : ℝ) ^ p :=
  (oscillation_open hy hW j t p).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)) (by positivity))

/-! ## Boxes with an unresolved zero pattern -/

/-- Some coordinate may still be zero or positive. -/
def Exceptional (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) (a : W.Address j) :
    Prop := ∃ i, W.low j t p a i = 0 ∧ 0 < W.high j t p a i

noncomputable instance (a : W.Address j) : Decidable (W.Exceptional j t p a) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- An exceptional axis has block index zero, unread digits and only zeros in its prefix. -/
theorem Exceptional.axis {a : W.Address j} (h : W.Exceptional j t p a) :
    ∃ i, t i = 0 ∧ p < W.exponent j i ∧ (a i : ℕ) < 2 ^ (W.exponent j i - p) := by
  obtain ⟨i, h0, h1⟩ := h
  have hl : W.n j i * t i + Grid.lower (W.exponent j i) p (a i) = 0 := h0
  have hh : 0 < W.n j i * t i + Grid.upper (W.exponent j i) p (a i) := h1
  obtain ⟨ht, hz⟩ := Nat.add_eq_zero_iff.mp hl
  refine ⟨i, (Nat.mul_eq_zero.mp ht).resolve_left (W.n_pos j i).ne', ?_, ?_⟩
  · by_contra hp
    rw [ht, Grid.upper_done (not_lt.mp hp), ← Grid.lower_done (not_lt.mp hp) (a i), hz] at hh
    exact absurd hh (by simp)
  · have hu := Grid.le_upper (W.exponent j i) p (a i)
    have := Nat.two_pow_pos (W.exponent j i - p)
    rw [Grid.upper, hz] at hu
    omega

theorem not_exceptional_done (h : ∀ i, W.exponent j i ≤ p) (a : W.Address j) :
    ¬ W.Exceptional j t p a := fun he => by
  obtain ⟨i, -, hp, -⟩ := he.axis
  exact absurd (h i) (not_le.mpr hp)

/-- On any other box all tuples have the same zero coordinates. -/
theorem zero_iff {a : W.Address j} (h : ¬ W.Exceptional j t p a) {k : Point F.dim}
    (hl : W.low j t p a ≤ k) (hh : k ≤ W.high j t p a) (i : Fin F.dim) :
    k i = 0 ↔ W.low j t p a i = 0 := by
  have h1 : W.low j t p a i ≤ k i := hl i
  have h2 : k i ≤ W.high j t p a i := hh i
  have : ¬ (W.low j t p a i = 0 ∧ 0 < W.high j t p a i) := fun hi => h ⟨i, hi⟩
  omega

/-- Hence the number of labels containing the point is known at the near corner. -/
theorem multiplicity_box (hG : G.PatternRule) {a : W.Address j} (h : ¬ W.Exceptional j t p a)
    {k : Point F.dim} (hl : W.low j t p a ≤ k) (hh : k ≤ W.high j t p a) :
    G.multiplicity (G.displacement j k) = G.multiplicity (G.displacement j (W.low j t p a)) :=
  G.multiplicity_pattern hG j _ _ (zero_iff h hl hh)

/-- The exceptional probability, counting only axes with unread digits. -/
theorem exceptional_open (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    𝔼 a : W.Address j, (if W.Exceptional j t p a then (1 : ℝ) else 0) ≤
      #{i | p < W.exponent j i} * (1 / 2 : ℝ) ^ p := by
  let z (x : ℕ) : ℝ := if x = 0 then 1 else 0
  have hz : Antitone z := fun x x' h => by
    simp only [z]
    split <;> split <;> first | omega | norm_num
  have z0 (x) : 0 ≤ z x := by simp only [z]; split <;> norm_num
  have point (a : W.Address j) : (if W.Exceptional j t p a then (1 : ℝ) else 0) ≤
      ∑ i, (z (W.low j t p a i) - z (W.high j t p a i)) := by
    have hn (i) : 0 ≤ z (W.low j t p a i) - z (W.high j t p a i) :=
      sub_nonneg.mpr (hz (((low_le a).trans (le_high a)) i))
    split
    · next h =>
      obtain ⟨i, h0, h1⟩ := h
      refine le_trans ?_ (single_le_sum (fun i _ => hn i) (mem_univ i))
      simp [z, h0, h1.ne']
    · exact sum_nonneg fun i _ => hn i
  have axis (i) : 𝔼 a : W.Address j, (z (W.low j t p a i) - z (W.high j t p a i)) ≤
      if p < W.exponent j i then (1 / 2) ^ p else 0 := by
    refine Grid.expect_axis i _ fun a => ?_
    refine le_of_eq_of_le (expect_congr rfl fun x _ => ?_)
      (Grid.axis_mean (g := fun x => z (W.n j i * t i + x))
        (fun x x' h => hz (Nat.add_le_add_left h _)) (fun _ => z0 _)
        (by simp only [z]; split <;> norm_num) (W.exponent j i) p)
    simp [low, high, tuple]
  refine (expect_le_expect fun a _ => point a).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum fun i _ => axis i).trans_eq ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Section 12.9. The estimate does not depend on the weights or on the mode. -/
theorem exceptional (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    𝔼 a : W.Address j, (if W.Exceptional j t p a then (1 : ℝ) else 0) ≤
      F.dim * (1 / 2 : ℝ) ^ p :=
  (exceptional_open W j t p).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)) (by positivity))

/-- Any error of size one on exceptional boxes and of size drop + r elsewhere has a small mean.
The interval length of Section 12.9 is the case r = 2 δ. -/
theorem mean_error (hy : IsMode A w b y) (hW : W.Dominates w y) (j : Fin G.count)
    (t : Point F.dim) (p : ℕ) {r : ℝ} (hr : 0 ≤ r) {f : W.Address j → ℝ} (h1 : ∀ a, f a ≤ 1)
    (h : ∀ a, ¬ W.Exceptional j t p a →
      f a ≤ W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a) + r) :
    𝔼 a, f a ≤ 2 * F.dim * (1 / 2 : ℝ) ^ p + r := by
  have point (a : W.Address j) : f a ≤ (if W.Exceptional j t p a then (1 : ℝ) else 0) +
      (W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a)) + r := by
    split
    · have := height_anti (w := w) (k := W.low j t p a) (l := W.high j t p a) hy
        ((low_le a).trans (le_high a)) ((block_low a).trans (block_high a).symm)
      linarith [h1 a]
    · next he => linarith [h a he]
  refine (expect_le_expect fun a _ => point a).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_const univ_nonempty]
  linarith [oscillation hy hW j t p, exceptional W j t p]

end Widths
end EntropyFiber
