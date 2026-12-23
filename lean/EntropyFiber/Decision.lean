module

public import EntropyFiber.Oscillation
public import EntropyFiber.Streams
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Finset Set
open scoped BigOperators ENNReal

namespace EntropyFiber.Decision

/-! ## Binary prefixes and real thresholds -/

/-- MSB-first integer formed by the first `p` bits of an infinite stream. -/
def prefixNat (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => 2 * prefixNat s p + (s p).toNat

/-- MSB-first integer formed by a finite bit list. -/
def bitsToNat (u : List Bool) : ℕ :=
  u.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- MSB-first `b`-bit representation of a natural number `k`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, k => natToBits b (k / 2) ++ [decide (k % 2 = 1)]

theorem prefixNat_lt (s : ℕ → Bool) : ∀ p, prefixNat s p < 2 ^ p
  | 0 => by simp [prefixNat]
  | p + 1 => by
    have ih := prefixNat_lt s p
    rw [prefixNat, pow_succ']
    cases s p <;> simp <;> omega

theorem prefixNat_inj {s t : ℕ → Bool} : ∀ {p}, prefixNat s p = prefixNat t p → ∀ i < p, s i = t i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | p + 1, h, i, hi => by
    have h₁ : prefixNat s p = prefixNat t p ∧ s p = t p := by
      simp only [prefixNat] at h
      cases hs : s p <;> cases ht : t p <;> simp [hs, ht] at h ⊢ <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact prefixNat_inj h₁.1 i hi
    · exact h₁.2

theorem prefixNat_congr {s t : ℕ → Bool} : ∀ {p}, (∀ i < p, s i = t i) → prefixNat s p = prefixNat t p
  | 0, _ => rfl
  | p + 1, h => by
    rw [prefixNat, prefixNat, prefixNat_congr fun i hi => h i (Nat.lt_succ_of_lt hi),
      h p (Nat.lt_succ_self p)]

theorem prefixNat_add (s : ℕ → Bool) (p : ℕ) :
    ∀ k, prefixNat s (p + k) = prefixNat s p * 2 ^ k + prefixNat (shift p s) k
  | 0 => by simp [prefixNat]
  | k + 1 => by
    rw [← Nat.add_assoc, prefixNat, prefixNat_add s p k, prefixNat, pow_succ, shift]
    ring

theorem prefixNat_div (s : ℕ → Bool) (b p : ℕ) :
    prefixNat s b / 2 ^ (b - p) = prefixNat s (min b p) := by
  by_cases h : b ≤ p
  · simp [Nat.sub_eq_zero_of_le h, Nat.min_eq_left h]
  · have hlt : p < b := not_le.mp h
    have hb : b = p + (b - p) := by omega
    rw [Nat.min_eq_right hlt.le]
    conv_lhs => rw [hb]
    rw [Nat.add_sub_cancel_left, prefixNat_add, mul_comm (prefixNat s p),
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (prefixNat_lt _ _), add_zero]

theorem lower_prefixNat (s : ℕ → Bool) (b p : ℕ) :
    Grid.lower b p (prefixNat s b) = prefixNat s (min b p) * 2 ^ (b - p) := by
  rw [Grid.lower, prefixNat_div]

theorem upper_prefixNat (s : ℕ → Bool) (b p : ℕ) :
    Grid.upper b p (prefixNat s b) = prefixNat s (min b p) * 2 ^ (b - p) + (2 ^ (b - p) - 1) := by
  rw [Grid.upper, lower_prefixNat]

theorem bitsToNat_foldl (acc : ℕ) (u : List Bool) :
    u.foldl (fun a b => 2 * a + b.toNat) acc = acc * 2 ^ u.length + bitsToNat u := by
  induction u generalizing acc with
  | nil => simp [bitsToNat]
  | cons c u ih =>
    simp only [bitsToNat, List.foldl_cons, List.length_cons, pow_succ']
    rw [ih, ih (2 * 0 + c.toNat)]
    ring

theorem bitsToNat_append (u v : List Bool) :
    bitsToNat (u ++ v) = bitsToNat u * 2 ^ v.length + bitsToNat v := by
  rw [bitsToNat, List.foldl_append]
  exact bitsToNat_foldl _ v

theorem bitsToNat_lt (u : List Bool) : bitsToNat u < 2 ^ u.length := by
  induction u with
  | nil => simp [bitsToNat]
  | cons c u ih =>
    have h := bitsToNat_append [c] u
    simp only [List.singleton_append, List.length_cons] at h ⊢
    rw [h, pow_succ']
    have hc : bitsToNat [c] ≤ 1 := by cases c <;> decide
    nlinarith

theorem bitsToNat_ofFn (s : ℕ → Bool) : ∀ p, bitsToNat (List.ofFn fun i : Fin p => s i) = prefixNat s p
  | 0 => rfl
  | p + 1 => by
    have h : (List.ofFn fun i : Fin (p + 1) => s i) =
        (List.ofFn fun i : Fin p => s i) ++ [s p] := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn]
      by_cases hp : i < p
      · rw [List.getElem_append_left (by simp [hp])]
        simp
      · have hi' : i = p := by omega
        subst hi'
        rw [List.getElem_append_right (by simp)]
        simp
    rw [h, bitsToNat_append, bitsToNat_ofFn s p, prefixNat]
    cases s p <;> simp [bitsToNat] <;> ring

theorem natToBits_length : ∀ b k, (natToBits b k).length = b
  | 0, _ => rfl
  | b + 1, k => by simp [natToBits, natToBits_length b (k / 2)]

theorem bitsToNat_natToBits : ∀ b k, k < 2 ^ b → bitsToNat (natToBits b k) = k
  | 0, k, hk => by simp [natToBits, bitsToNat]; omega
  | b + 1, k, hk => by
    rw [natToBits, bitsToNat_append, bitsToNat_natToBits b (k / 2) (by rw [pow_succ'] at hk; omega)]
    simp only [List.length_singleton, pow_one]
    have hm : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hm with h | h <;> simp [bitsToNat, h] <;> omega

theorem prefixNat_eq_iff_cyl {b k : ℕ} (hk : k < 2 ^ b) (s : ℕ → Bool) :
    prefixNat s b = k ↔ s ∈ cyl (natToBits b k) := by
  constructor
  · intro h i hi
    have hib : i < b := by rwa [natToBits_length] at hi
    let t : ℕ → Bool := fun j => (natToBits b k).getD j false
    have ht : prefixNat t b = k := by
      rw [← bitsToNat_ofFn]
      have hl : (List.ofFn fun j : Fin b => t j) = natToBits b k := by
        refine List.ext_getElem (by simp [natToBits_length]) fun j hj _ => ?_
        have hjb : j < (natToBits b k).length := by simpa [natToBits_length] using hj
        simp [t, List.getD, hjb]
      rw [hl, bitsToNat_natToBits b k hk]
    have heq := prefixNat_inj (h.trans ht.symm) i hib
    simpa [t, List.getD, hi] using heq
  · intro h
    rw [← bitsToNat_ofFn, ← bitsToNat_natToBits b k hk]
    congr 1
    refine List.ext_getElem (by simp [natToBits_length]) fun i hi _ => ?_
    simp only [List.getElem_ofFn]
    exact h i (by rw [natToBits_length]; simpa using hi)

theorem bits_prefixNat_eq {b k : ℕ} (hk : k < 2 ^ b) :
    bits {s | prefixNat s b = k} = 2⁻¹ ^ b := by
  have : {s | prefixNat s b = k} = cyl (natToBits b k) := by
    ext s; exact prefixNat_eq_iff_cyl hk s
  rw [this, bits_cyl, natToBits_length]

theorem measurableSet_prefixNat_eq (b k : ℕ) : MeasurableSet {s | prefixNat s b = k} := by
  by_cases hk : k < 2 ^ b
  · have : {s | prefixNat s b = k} = cyl (natToBits b k) := by
      ext s; exact prefixNat_eq_iff_cyl hk s
    rw [this]; exact measurableSet_cyl _
  · have : {s | prefixNat s b = k} = ∅ := by
      ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hk (h ▸ prefixNat_lt s b)
    rw [this]; exact MeasurableSet.empty

theorem bits_prefixNat_lt (b k : ℕ) (hk : k ≤ 2 ^ b) :
    bits {s | prefixNat s b < k} = (k : ℝ≥0∞) * 2⁻¹ ^ b := by
  have heq : {s | prefixNat s b < k} = ⋃ m ∈ Finset.range k, {s | prefixNat s b = m} := by
    ext s; simp
  rw [heq, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun m hm =>
      bits_prefixNat_eq ((Finset.mem_range.mp hm).trans_le hk)]
    simp
  · intro m₁ _ m₂ _ hne
    exact Set.disjoint_left.mpr fun s h₁ h₂ => hne (h₁.symm.trans h₂)
  · intro m _; exact measurableSet_prefixNat_eq b m

/-! ## Binary real value of a fair bit stream -/

/-- The real number in `[0, 1]` whose binary digits are given by `s`. -/
noncomputable def realVal (s : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if s n then (1 / 2 : ℝ) ^ (n + 1) else 0

/-- Lower endpoint of the closed depth-`p` dyadic interval `J_p`. -/
def uLo (s : ℕ → Bool) (p : ℕ) : ℚ := (prefixNat s p : ℚ) / 2 ^ p

/-- Upper endpoint of the closed depth-`p` dyadic interval `J_p`. -/
def uHi (s : ℕ → Bool) (p : ℕ) : ℚ := ((prefixNat s p + 1 : ℕ) : ℚ) / 2 ^ p

theorem summable_half_pow_succ : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
  have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; rw [pow_succ']
  rw [this]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem summable_realVal_term (s : ℕ → Bool) :
    Summable (fun n : ℕ => if s n then (1 / 2 : ℝ) ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le (fun n => by split <;> positivity)
    (fun n => by split <;> [exact le_rfl; positivity]) summable_half_pow_succ

theorem tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    funext n; rw [pow_succ']
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem realVal_nonneg (s : ℕ → Bool) : 0 ≤ realVal s :=
  tsum_nonneg fun _ => by split <;> positivity

theorem realVal_le_one (s : ℕ → Bool) : realVal s ≤ 1 := by
  rw [← tsum_half_pow_succ]
  exact (summable_realVal_term s).tsum_le_tsum
    (fun n => by split <;> [exact le_rfl; positivity]) summable_half_pow_succ

theorem sum_range_realVal (s : ℕ → Bool) :
    ∀ p, (∑ n ∈ range p, if s n then (1 / 2 : ℝ) ^ (n + 1) else 0) = (prefixNat s p : ℝ) / 2 ^ p
  | 0 => by simp [prefixNat]
  | p + 1 => by
    rw [Finset.sum_range_succ, sum_range_realVal s p, prefixNat]
    cases s p <;> simp <;> field_simp <;> ring

theorem realVal_split (s : ℕ → Bool) (p : ℕ) :
    realVal s = (prefixNat s p : ℝ) / 2 ^ p + (1 / 2 : ℝ) ^ p * realVal (shift p s) := by
  rw [realVal, ← (summable_realVal_term s).sum_add_tsum_nat_add p, sum_range_realVal]
  congr 1
  rw [realVal, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [shift, Nat.add_comm m p]
  by_cases hs : s (p + m) = true <;> simp [hs, pow_add, mul_comm, mul_left_comm]

theorem uLo_le_realVal (s : ℕ → Bool) (p : ℕ) : (uLo s p : ℝ) ≤ realVal s := by
  rw [realVal_split s p, uLo]
  push_cast
  have := realVal_nonneg (shift p s)
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p) this]

theorem realVal_le_uHi (s : ℕ → Bool) (p : ℕ) : realVal s ≤ (uHi s p : ℝ) := by
  rw [realVal_split s p, uHi]
  push_cast
  have h1 : realVal (shift p s) ≤ 1 := realVal_le_one _
  have h2 : (1 / 2 : ℝ) ^ p * realVal (shift p s) ≤ (1 / 2 : ℝ) ^ p :=
    mul_le_of_le_one_right (by positivity) h1
  have h3 : ((prefixNat s p : ℝ) + 1) / 2 ^ p = (prefixNat s p : ℝ) / 2 ^ p + (1 / 2 : ℝ) ^ p := by
    rw [one_div, inv_pow, div_eq_mul_inv, add_mul, one_mul, div_eq_mul_inv]
  linarith

theorem uHi_sub_uLo (s : ℕ → Bool) (p : ℕ) : (uHi s p : ℝ) - (uLo s p : ℝ) = (1 / 2 : ℝ) ^ p := by
  simp only [uHi, uLo]
  push_cast
  rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, add_mul, one_mul]
  ring

theorem measurable_realVal : Measurable realVal := by
  refine measurable_of_tendsto_metrizable (f := fun p s => ∑ n ∈ range p,
      if s n then (1 / 2 : ℝ) ^ (n + 1) else 0) (fun p => ?_) (tendsto_pi_nhds.mpr fun s =>
      (summable_realVal_term s).hasSum.tendsto_sum_nat)
  exact Finset.measurable_sum _ fun n _ =>
    (measurable_of_countable (fun b : Bool => if b then (1 / 2 : ℝ) ^ (n + 1) else 0)).comp
      (measurable_pi_apply n)

private theorem pow_half_tendsto (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Filter.Tendsto (fun p : ℕ => c * (2⁻¹ : ℝ≥0∞) ^ p) Filter.atTop (nhds 0) := by
  simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by simp : (2⁻¹ : ℝ≥0∞) < 1)) (Or.inr hc)

/-- A fixed real threshold is hit with probability zero. -/
theorem bits_realVal_eq_zero (x : ℝ) : bits {s | realVal s = x} = 0 := by
  refine le_antisymm (ge_of_tendsto' (pow_half_tendsto 2 ENNReal.ofNat_ne_top) fun p => ?_) zero_le
  have hsub : {s | realVal s = x} ⊆
      {s | prefixNat s p = ⌊2 ^ p * x⌋₊} ∪ {s | prefixNat s p = ⌊2 ^ p * x⌋₊ - 1} := by
    intro s hs
    have hlo := uLo_le_realVal s p
    have hhi := realVal_le_uHi s p
    rw [hs] at hlo hhi
    simp only [uLo, uHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hlo hhi
    have h1 : (prefixNat s p : ℝ) ≤ 2 ^ p * x := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hlo
    have h2 : 2 ^ p * x ≤ (prefixNat s p : ℝ) + 1 := by
      have : x * 2 ^ p ≤ ((prefixNat s p + 1 : ℕ) : ℝ) := (le_div_iff₀ (by positivity)).mp hhi
      push_cast at this; linarith
    have h3 : prefixNat s p ≤ ⌊2 ^ p * x⌋₊ := Nat.le_floor h1
    have h4 : ⌊2 ^ p * x⌋₊ ≤ prefixNat s p + 1 := Nat.floor_le_of_le (by exact_mod_cast h2)
    simp only [mem_union, mem_ofPred_eq]
    omega
  have hm (k : ℕ) : bits {s | prefixNat s p = k} ≤ 2⁻¹ ^ p := by
    by_cases hk : k < 2 ^ p
    · exact (bits_prefixNat_eq hk).le
    · have : {s | prefixNat s p = k} = ∅ := by
        ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hk (h ▸ prefixNat_lt s p)
      rw [this, measure_empty]; exact zero_le
  calc bits {s | realVal s = x}
      ≤ bits ({s | prefixNat s p = ⌊2 ^ p * x⌋₊} ∪ {s | prefixNat s p = ⌊2 ^ p * x⌋₊ - 1}) :=
        measure_mono hsub
    _ ≤ bits {s | prefixNat s p = ⌊2 ^ p * x⌋₊} + bits {s | prefixNat s p = ⌊2 ^ p * x⌋₊ - 1} :=
        measure_union_le _ _
    _ ≤ 2⁻¹ ^ p + 2⁻¹ ^ p := add_le_add (hm _) (hm _)
    _ = 2 * 2⁻¹ ^ p := (two_mul _).symm

/-- For `x ∈ [0, 1]`, `realVal` is strictly below `x` with probability `x`. -/
theorem bits_realVal_lt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    bits {s | realVal s < x} = ENNReal.ofReal x := by
  have hle : ∀ p : ℕ, bits {s | realVal s < x} ≤ ENNReal.ofReal (x + (1 / 2 : ℝ) ^ p) := by
    intro p
    let k := min (2 ^ p) (⌊2 ^ p * x⌋₊ + 1)
    have hk : k ≤ 2 ^ p := Nat.min_le_left _ _
    have hsub : {s | realVal s < x} ⊆ {s | prefixNat s p < k} := by
      intro s hs
      refine Nat.lt_min.mpr ⟨prefixNat_lt s p, ?_⟩
      have hlo := uLo_le_realVal s p
      simp only [uLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hlo
      have hlt : (prefixNat s p : ℝ) < 2 ^ p * x := by
        have : (prefixNat s p : ℝ) / 2 ^ p < x := lt_of_le_of_lt hlo hs
        rwa [div_lt_iff₀ (by positivity), mul_comm] at this
      have hle' : prefixNat s p ≤ ⌊2 ^ p * x⌋₊ := Nat.le_floor hlt.le
      omega
    calc bits {s | realVal s < x}
        ≤ bits {s | prefixNat s p < k} := measure_mono hsub
      _ = (k : ℝ≥0∞) * 2⁻¹ ^ p := bits_prefixNat_lt p k hk
      _ ≤ ((⌊2 ^ p * x⌋₊ + 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ p :=
          mul_le_mul_left (Nat.cast_le.mpr (Nat.min_le_right _ _)) _
      _ = ENNReal.ofReal (((⌊2 ^ p * x⌋₊ + 1 : ℕ) : ℝ) / 2 ^ p) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
      _ ≤ ENNReal.ofReal (x + (1 / 2 : ℝ) ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hfl : (⌊2 ^ p * x⌋₊ : ℝ) ≤ 2 ^ p * x := Nat.floor_le (by positivity)
          push_cast
          rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
          linarith
  have hge : ∀ p : ℕ, ENNReal.ofReal (x - (1 / 2 : ℝ) ^ p) ≤ bits {s | realVal s < x} := by
    intro p
    let k := ⌊2 ^ p * x⌋₊
    have hk : k ≤ 2 ^ p := by
      refine Nat.floor_le_of_le ?_
      have : 2 ^ p * x ≤ (2 : ℝ) ^ p * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      simpa using this
    have hsub : {s | prefixNat s p < k} ⊆ {s | realVal s < x} ∪ {s | realVal s = x} := by
      intro s hs
      have hhi := realVal_le_uHi s p
      simp only [uHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at hhi
      have h1 : (prefixNat s p + 1 : ℕ) ≤ k := hs
      have h2 : ((prefixNat s p + 1 : ℕ) : ℝ) ≤ 2 ^ p * x :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      have h3 : realVal s ≤ x := hhi.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
      rcases lt_or_eq_of_le h3 with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    have hlt_floor : 2 ^ p * x - 1 < (k : ℝ) := by
      have := Nat.lt_floor_add_one (2 ^ p * x)
      linarith
    calc ENNReal.ofReal (x - (1 / 2 : ℝ) ^ p)
        ≤ ENNReal.ofReal ((k : ℝ) / 2 ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ (by positivity), sub_mul, one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
          linarith
      _ = (k : ℝ≥0∞) * 2⁻¹ ^ p := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
      _ = bits {s | prefixNat s p < k} := (bits_prefixNat_lt p k hk).symm
      _ ≤ bits ({s | realVal s < x} ∪ {s | realVal s = x}) := measure_mono hsub
      _ ≤ bits {s | realVal s < x} + bits {s | realVal s = x} := measure_union_le _ _
      _ = bits {s | realVal s < x} := by rw [bits_realVal_eq_zero x, add_zero]
  have hpow : Filter.Tendsto (fun p : ℕ => (1 / 2 : ℝ) ^ p) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht1 : Filter.Tendsto (fun p : ℕ => ENNReal.ofReal (x + (1 / 2 : ℝ) ^ p))
      Filter.atTop (nhds (ENNReal.ofReal x)) := by
    have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := x).add hpow)
    simpa [Function.comp_def] using this
  have ht2 : Filter.Tendsto (fun p : ℕ => ENNReal.ofReal (x - (1 / 2 : ℝ) ^ p))
      Filter.atTop (nhds (ENNReal.ofReal x)) := by
    have := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := x).sub hpow)
    simpa [Function.comp_def] using this
  exact le_antisymm (ge_of_tendsto' ht1 hle) (le_of_tendsto' ht2 hge)

/-- Any closed interval `[a, b]` has probability at most `b - a` under `realVal`. -/
theorem bits_realVal_Icc_le {a b : ℝ} (hab : a ≤ b) :
    bits {s | a ≤ realVal s ∧ realVal s ≤ b} ≤ ENNReal.ofReal (b - a) := by
  let a' := max 0 (min 1 a)
  let b' := max 0 (min 1 b)
  have ha'0 : 0 ≤ a' := le_max_left _ _
  have ha'1 : a' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hb'0 : 0 ≤ b' := le_max_left _ _
  have hb'1 : b' ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab)
  have hdiff : b' - a' ≤ b - a := by
    dsimp only [a', b']
    rcases le_total a 0 with ha0 | ha0 <;> rcases le_total a 1 with ha1 | ha1 <;>
      rcases le_total b 0 with hb0 | hb0 <;> rcases le_total b 1 with hb1 | hb1 <;>
      simp [*] <;> linarith
  have hsub : {s | a ≤ realVal s ∧ realVal s ≤ b} ⊆
      ({s | realVal s < b'} \ {s | realVal s < a'}) ∪ ({s | realVal s = b} ∪ {s | realVal s = 1}) := by
    rintro s ⟨hsa, hsb⟩
    rcases lt_or_eq_of_le hsb with hlt | heq
    · rcases lt_or_eq_of_le (realVal_le_one s) with hs1 | hs1
      · left
        have h0 := realVal_nonneg s
        refine ⟨?_, not_lt.mpr (max_le h0 ((min_le_right _ _).trans hsa))⟩
        dsimp only [b']
        rcases lt_or_ge b 1 with hb1 | hb1
        · rw [min_eq_right hb1.le, max_eq_right (h0.trans hlt.le)]; exact hlt
        · rw [min_eq_left hb1, max_eq_right zero_le_one]; exact hs1
      · exact Or.inr (Or.inr hs1)
    · exact Or.inr (Or.inl heq)
  have hlt_sub : {s | realVal s < a'} ⊆ {s | realVal s < b'} := fun s hs => lt_of_lt_of_le hs hab'
  have hm_a : MeasurableSet {s | realVal s < a'} := measurableSet_lt measurable_realVal measurable_const
  calc bits {s | a ≤ realVal s ∧ realVal s ≤ b}
      ≤ bits (({s | realVal s < b'} \ {s | realVal s < a'}) ∪
          ({s | realVal s = b} ∪ {s | realVal s = 1})) := measure_mono hsub
    _ ≤ bits ({s | realVal s < b'} \ {s | realVal s < a'}) +
          (bits {s | realVal s = b} + bits {s | realVal s = 1}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ = bits {s | realVal s < b'} - bits {s | realVal s < a'} := by
        rw [bits_realVal_eq_zero b, bits_realVal_eq_zero 1, add_zero, add_zero,
          measure_sdiff hlt_sub hm_a.nullMeasurableSet (measure_ne_top _ _)]
    _ = ENNReal.ofReal b' - ENNReal.ofReal a' := by
        rw [bits_realVal_lt hb'0 hb'1, bits_realVal_lt ha'0 ha'1]
    _ = ENNReal.ofReal (b' - a') := (ENNReal.ofReal_sub _ ha'0).symm
    _ ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hdiff

/-- If the closed dyadic interval `J_p` meets `[lo, hi]`, then `realVal s` lies in the
`2^(-p)`-enlargement of `[lo, hi]`, which has probability at most `(hi - lo) + 2 * 2^(-p)`. -/
theorem bits_interval_meets_le {lo hi : ℝ} (h : lo ≤ hi) (p : ℕ) :
    bits {s | lo ≤ (uHi s p : ℝ) ∧ (uLo s p : ℝ) ≤ hi} ≤
      ENNReal.ofReal ((hi - lo) + 2 * (1 / 2 : ℝ) ^ p) := by
  have hsub : {s | lo ≤ (uHi s p : ℝ) ∧ (uLo s p : ℝ) ≤ hi} ⊆
      {s | lo - (1 / 2 : ℝ) ^ p ≤ realVal s ∧ realVal s ≤ hi + (1 / 2 : ℝ) ^ p} := by
    rintro s ⟨h1, h2⟩
    have hlo := uLo_le_realVal s p
    have hhi := realVal_le_uHi s p
    have hlen := uHi_sub_uLo s p
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ?_
  have hle : lo - (1 / 2 : ℝ) ^ p ≤ hi + (1 / 2 : ℝ) ^ p := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    linarith
  refine (bits_realVal_Icc_le hle).trans_eq ?_
  congr 1; ring

/-! ## Extracting bits per row from a transcript -/

/-- Extract the replies belonging to row `r` from a request list `L` and reply list `u`. -/
def extract {ρ : Type*} [DecidableEq ρ] : List ρ → List Bool → ρ → List Bool
  | [], _, _ => []
  | _, [], _ => []
  | r' :: L, b :: u, r => if r' = r then b :: extract L u r else extract L u r

theorem extract_append {ρ : Type*} [DecidableEq ρ] :
    ∀ {L₁ L₂ : List ρ} {u₁ u₂ : List Bool} (r : ρ), L₁.length = u₁.length →
      extract (L₁ ++ L₂) (u₁ ++ u₂) r = extract L₁ u₁ r ++ extract L₂ u₂ r
  | [], _, [], _, _, _ => rfl
  | r' :: L₁, L₂, b :: u₁, u₂, r, h => by
    simp only [List.cons_append, extract]
    have h' : L₁.length = u₁.length := by simpa using h
    split <;> simp [extract_append r h']
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h

theorem extract_length {ρ : Type*} [DecidableEq ρ] [BEq ρ] [LawfulBEq ρ] :
    ∀ {L : List ρ} {u : List Bool} (r : ρ), L.length = u.length →
      (extract L u r).length = L.count r
  | [], [], _, _ => rfl
  | r' :: L, b :: u, r, h => by
    have h' : L.length = u.length := by simpa using h
    simp only [extract, List.count_cons, beq_iff_eq]
    by_cases he : r' = r
    · subst he; simp [extract_length r' h']
    · simp [he, extract_length r h']
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- Along any adaptive strategy, extracting row `r` from the replies recovers the exact
prefix of row `r` of the underlying multi-row configuration. -/
theorem extract_sees {ρ : Type*} [DecidableEq ρ] [BEq ρ] [LawfulBEq ρ] (u : List Bool) :
    ∀ (ask : List Bool → ρ) (ω : ρ × ℕ → Bool) (r : ρ), ω ∈ sees ask u →
      extract (requests ask u) u r =
        List.ofFn fun k : Fin ((requests ask u).count r) => ω (r, k) := by
  induction u with
  | nil => intro ask ω r _; simp [requests, extract]
  | cons b u ih =>
    intro ask ω r hω
    obtain ⟨h0, hrest⟩ := hω
    have hrec := ih (after ask b) (drop (ask []) ω) r hrest
    simp only [requests, extract, List.count_cons, beq_iff_eq]
    by_cases hr : ask [] = r
    · subst hr
      simp only [ite_true, hrec]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      cases i with
      | zero => simp [h0]
      | succ i => simp [drop]
    · have hne : r ≠ ask [] := Ne.symm hr
      simp only [hr, ite_false, add_zero, hrec]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [drop, hne]

theorem requests_length {ρ : Type*} (ask : List Bool → ρ) (u : List Bool) :
    (requests ask u).length = u.length := by
  induction u generalizing ask with
  | nil => rfl
  | cons b u ih => simp [requests, ih]

/-! ## Multi-row experiment for a fixed label and block -/

section Experiment
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}

/-- One row for the uniform threshold (`none`) and one row per coordinate (`some i`). -/
abbrev Row (d : ℕ) := Option (Fin d)

/-- The threshold bit stream. -/
def uStream {d : ℕ} (ω : Row d × ℕ → Bool) : ℕ → Bool := fun n => ω (none, n)

/-- The address bit stream on axis `i`. -/
def aStream {d : ℕ} (ω : Row d × ℕ → Bool) (i : Fin d) : ℕ → Bool := fun n => ω (some i, n)

/-- The complete address determined by the first `b_i` bits of each axis row. -/
def fullAddress (W : Widths G) (j : Fin G.count) (ω : Row F.dim × ℕ → Bool) : W.Address j :=
  fun i => ⟨prefixNat (aStream ω i) (W.exponent j i), prefixNat_lt _ _⟩

/-- The complete integer tuple `n_ji t_i + a_i`. -/
def fullTuple (W : Widths G) (j : Fin G.count) (t : Point F.dim)
    (ω : Row F.dim × ℕ → Bool) : Point F.dim :=
  W.tuple j t fun i => fullAddress W j ω i

/-- Equation (12.1): the ideal acceptance threshold `f_j(k) = h_j(k) / m(U_j k)`. -/
noncomputable def trueThreshold (W : Widths G) (w : Weights m) (y : Point m)
    (j : Fin G.count) (k : Point F.dim) : ℝ :=
  W.height w y j k / G.multiplicity (G.displacement j k)

/-- The ideal acceptance event `U < f_j(k)` on the multi-row space. -/
def idealAccept (W : Widths G) (w : Weights m) (y : Point m)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool) : Prop :=
  realVal (uStream ω) < trueThreshold W w y j (fullTuple W j t ω)

/-- The tie event `U = f_j(k)`. -/
def tieEvent (W : Widths G) (w : Weights m) (y : Point m)
    (j : Fin G.count) (t : Point F.dim) : Set (Row F.dim × ℕ → Bool) :=
  {ω | realVal (uStream ω) = trueThreshold W w y j (fullTuple W j t ω)}

theorem trueThreshold_nonneg (W : Widths G) (w : Weights m) (y : Point m)
    (j : Fin G.count) (k : Point F.dim) : 0 ≤ trueThreshold W w y j k :=
  div_nonneg (Widths.height_nonneg k) (Nat.cast_nonneg _)

theorem trueThreshold_le_one {W : Widths G} {w : Weights m} {y : Point m}
    (hW : W.Dominates w y) (j : Fin G.count) (k : Point F.dim) :
    trueThreshold W w y j k ≤ 1 := by
  have hm : (1 : ℝ) ≤ G.multiplicity (G.displacement j k) := by
    exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j k)
  exact (div_le_one (by linarith)).mpr ((hW.scaled j k).2.trans hm)

theorem prod_inv_two_pow_exponent (W : Widths G) (j : Fin G.count) :
    (∏ i : Fin F.dim, (2⁻¹ : ℝ≥0∞) ^ W.exponent j i) = (W.volume j : ℝ≥0∞)⁻¹ := by
  rw [Widths.volume, Nat.cast_prod, ENNReal.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Widths.n, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]
  · intro i _ l _ _
    exact Or.inr (ENNReal.natCast_ne_top _)

/-- The full address is uniform on `W.Address j` and independent of the threshold stream `uStream`. -/
theorem rows_address_and_threshold (W : Widths G) (j : Fin G.count) (a : W.Address j)
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    rows (Row F.dim) {ω | fullAddress W j ω = a ∧ uStream ω ∈ B} =
      (W.volume j : ℝ≥0∞)⁻¹ * bits B := by
  let curry : (Row F.dim × ℕ → Bool) → (Row F.dim → ℕ → Bool) := fun ω r n => ω (r, n)
  have hcurry : Measurable curry :=
    Measurable.of_eval fun r => Measurable.of_eval fun n => measurable_pi_apply (r, n)
  let T : Row F.dim → Set (ℕ → Bool) := fun r => match r with
    | none => B
    | some i => {s | prefixNat s (W.exponent j i) = a i}
  have hT : ∀ r ∈ (Finset.univ : Finset (Row F.dim)), MeasurableSet (T r) := by
    intro r _
    cases r with
    | none => exact hB
    | some i => exact measurableSet_prefixNat_eq (W.exponent j i) (a i)
  have hpre : curry ⁻¹' (Set.pi (Finset.univ : Finset (Row F.dim)) T) =
      {ω | fullAddress W j ω = a ∧ uStream ω ∈ B} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_univ, forall_true_left,
      mem_ofPred_eq, Option.forall, T, curry]
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h
      funext i
      exact Fin.ext (h i)
    · intro h i
      exact congrArg Fin.val (congrFun h i)
  rw [← hpre, ← Measure.map_apply hcurry
      (MeasurableSet.pi (Finset.countable_toSet _) fun r hr => hT r hr),
    rows_curry (Row F.dim), Measure.infinitePi_pi _ hT, Fintype.prod_option]
  simp only [T]
  rw [Finset.prod_congr rfl fun i _ => bits_prefixNat_eq (a i).isLt,
    prod_inv_two_pow_exponent, mul_comm]

theorem measurableSet_fullAddress_eq (W : Widths G) (j : Fin G.count) (a : W.Address j) :
    MeasurableSet {ω | fullAddress W j ω = a} := by
  have heq : {ω | fullAddress W j ω = a} =
      ⋂ i : Fin F.dim, (fun ω => aStream ω i) ⁻¹' {s | prefixNat s (W.exponent j i) = a i} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Set.mem_preimage]
    constructor
    · intro h i; exact congrArg Fin.val (congrFun h i)
    · intro h; funext i; exact Fin.ext (h i)
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (Measurable.of_eval fun n => measurable_pi_apply (some i, n))
      (measurableSet_prefixNat_eq (W.exponent j i) (a i))

theorem measurable_uStream {d : ℕ} : Measurable (uStream (d := d)) :=
  Measurable.of_eval fun n => measurable_pi_apply (none, n)

/-- Averaging any measurable address-dependent threshold event over the uniform address. -/
theorem rows_address_event (W : Widths G) (j : Fin G.count)
    (E : W.Address j → Set (ℕ → Bool)) (hE : ∀ a, MeasurableSet (E a)) :
    rows (Row F.dim) {ω | uStream ω ∈ E (fullAddress W j ω)} =
      (W.volume j : ℝ≥0∞)⁻¹ * ∑ a : W.Address j, bits (E a) := by
  have hunion : {ω | uStream ω ∈ E (fullAddress W j ω)} =
      ⋃ a ∈ (Finset.univ : Finset (W.Address j)),
        {ω | fullAddress W j ω = a ∧ uStream ω ∈ E a} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun h => ⟨fullAddress W j ω, rfl, h⟩, fun ⟨a, ha, h⟩ => ha ▸ h⟩
  rw [hunion, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun a _ => rows_address_and_threshold W j a (hE a), ← Finset.mul_sum]
  · intro a₁ _ a₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hne (h₁.1.symm.trans h₂.1)
  · intro a _
    exact (measurableSet_fullAddress_eq W j a).inter (measurable_uStream (hE a))

theorem card_address (W : Widths G) (j : Fin G.count) :
    Fintype.card (W.Address j) = W.volume j := by
  simp [Widths.Address, Widths.volume, Fintype.card_pi, Fintype.card_fin]

theorem rows_address_event_le_expect (W : Widths G) (j : Fin G.count)
    (E : W.Address j → Set (ℕ → Bool)) (hE : ∀ a, MeasurableSet (E a))
    (g : W.Address j → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hbound : ∀ a, bits (E a) ≤ ENNReal.ofReal (g a)) :
    rows (Row F.dim) {ω | uStream ω ∈ E (fullAddress W j ω)} ≤
      ENNReal.ofReal (𝔼 a : W.Address j, g a) := by
  rw [rows_address_event W j E hE, Fintype.expect_eq_sum_div_card, card_address]
  have hvol : (0 : ℝ) < W.volume j := by exact_mod_cast W.volume_pos j
  rw [ENNReal.ofReal_div_of_pos hvol, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_sum_of_nonneg fun a _ => hg a]
  exact mul_le_mul_left (Finset.sum_le_sum fun a _ => hbound a) _

/-- Equality with the ideal acceptance threshold is a null event. -/
theorem rows_tieEvent_eq_zero (W : Widths G) (w : Weights m) (y : Point m)
    (j : Fin G.count) (t : Point F.dim) :
    rows (Row F.dim) (tieEvent W w y j t) = 0 := by
  let E : W.Address j → Set (ℕ → Bool) := fun a =>
    {s | realVal s = trueThreshold W w y j (W.tuple j t fun i => a i)}
  have hE : ∀ a, MeasurableSet (E a) := fun a =>
    measurable_realVal (measurableSet_singleton _)
  have heq : tieEvent W w y j t = {ω | uStream ω ∈ E (fullAddress W j ω)} := rfl
  rw [heq, rows_address_event W j E hE]
  simp [E, bits_realVal_eq_zero]

/-- Ideal acceptance probability for a fixed address `a`. -/
theorem rows_idealAccept_address {W : Widths G} {w : Weights m} {y : Point m}
    (hW : W.Dominates w y) (j : Fin G.count) (t : Point F.dim) (a : W.Address j) :
    rows (Row F.dim) {ω | fullAddress W j ω = a ∧ idealAccept W w y j t ω} =
      (W.volume j : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (trueThreshold W w y j (W.tuple j t fun i => a i)) := by
  let B : Set (ℕ → Bool) :=
    {s | realVal s < trueThreshold W w y j (W.tuple j t fun i => a i)}
  have hB : MeasurableSet B := measurableSet_lt measurable_realVal measurable_const
  have heq : {ω | fullAddress W j ω = a ∧ idealAccept W w y j t ω} =
      {ω | fullAddress W j ω = a ∧ uStream ω ∈ B} := by
    ext ω
    simp only [mem_ofPred_eq, idealAccept, fullTuple, B]
    exact and_congr_right fun h => by rw [h]
  rw [heq, rows_address_and_threshold W j a hB,
    bits_realVal_lt (trueThreshold_nonneg W w y j _) (trueThreshold_le_one hW j _)]

/-- Total ideal acceptance probability conditional on `(j, t)`. -/
theorem rows_idealAccept {W : Widths G} {w : Weights m} {y : Point m}
    (hW : W.Dominates w y) (j : Fin G.count) (t : Point F.dim) :
    rows (Row F.dim) {ω | idealAccept W w y j t ω} =
      ENNReal.ofReal (𝔼 a : W.Address j, trueThreshold W w y j (W.tuple j t fun i => a i)) := by
  let E : W.Address j → Set (ℕ → Bool) := fun a =>
    {s | realVal s < trueThreshold W w y j (W.tuple j t fun i => a i)}
  have hE : ∀ a, MeasurableSet (E a) := fun _ =>
    measurableSet_lt measurable_realVal measurable_const
  have heq : {ω | idealAccept W w y j t ω} = {ω | uStream ω ∈ E (fullAddress W j ω)} := rfl
  rw [heq, rows_address_event W j E hE, Fintype.expect_eq_sum_div_card, card_address]
  have hvol : (0 : ℝ) < W.volume j := by exact_mod_cast W.volume_pos j
  rw [ENNReal.ofReal_div_of_pos hvol, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_sum_of_nonneg fun a _ => trueThreshold_nonneg W w y j _]
  congr 1
  exact Finset.sum_congr rfl fun a _ =>
    bits_realVal_lt (trueThreshold_nonneg W w y j _) (trueThreshold_le_one hW j _)

/-! ## Safe box interval `I_Q` from `CornerSpec` (Section 12.5) -/

/-- Box lower corner computed from depth-`p` address prefixes. -/
def boxLow (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ)
    (pref : Fin F.dim → ℕ) : Point F.dim :=
  W.tuple j t fun i => pref i * 2 ^ (W.exponent j i - p)

/-- Box upper corner computed from depth-`p` address prefixes. -/
def boxHigh (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ)
    (pref : Fin F.dim → ℕ) : Point F.dim :=
  W.tuple j t fun i => pref i * 2 ^ (W.exponent j i - p) + (2 ^ (W.exponent j i - p) - 1)

theorem boxLow_eq_low (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ)
    (ω : Row F.dim × ℕ → Bool) :
    boxLow W j t p (fun i => prefixNat (aStream ω i) (min (W.exponent j i) p)) =
      W.low j t p (fullAddress W j ω) := by
  funext i
  simp [boxLow, Widths.low, Widths.tuple, fullAddress, lower_prefixNat]

theorem boxHigh_eq_high (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ)
    (ω : Row F.dim × ℕ → Bool) :
    boxHigh W j t p (fun i => prefixNat (aStream ω i) (min (W.exponent j i) p)) =
      W.high j t p (fullAddress W j ω) := by
  funext i
  simp [boxHigh, Widths.high, Widths.tuple, fullAddress, upper_prefixNat]

/-- Section 12.5: safe interval `I_Q` on the box `[l, h]` at precision `p ≥ 1`.
Returns `[0, 1]` on exceptional boxes (where some coordinate straddles zero). -/
noncomputable def boxInterval {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (p : ℕ) (hp : 1 ≤ p) (l h : Point F.dim) : ℚ × ℚ :=
  open Classical in
  if ∃ i, l i = 0 ∧ 0 < h i then
    (0, 1)
  else
    let mQ : ℚ := G.multiplicity (G.displacement j l)
    let rl := oracle ⟨j, l, p, hp⟩
    let rh := oracle ⟨j, h, p, hp⟩
    (rh.lo / mQ, rl.hi / mQ)

/-- Oracle step count charged for the box `[l, h]` at precision `p ≥ 1`. -/
noncomputable def boxSteps {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (p : ℕ) (hp : 1 ≤ p) (l h : Point F.dim) : ℕ :=
  open Classical in
  if ∃ i, l i = 0 ∧ 0 < h i then
    0
  else
    (oracle ⟨j, l, p, hp⟩).steps + (oracle ⟨j, h, p, hp⟩).steps

theorem boxInterval_contains {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (a : W.Address j)
    {k : Point F.dim} (hl : W.low j t p a ≤ k) (hh : k ≤ W.high j t p a) :
    let iq := boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)
    (iq.1 : ℝ) ≤ trueThreshold W w y j k ∧ trueThreshold W w y j k ≤ (iq.2 : ℝ) := by
  classical
  dsimp only [boxInterval]
  split_ifs with hex
  · exact ⟨by simpa using trueThreshold_nonneg W w y j k,
      by simpa using trueThreshold_le_one hW j k⟩
  · have hne : ¬ W.Exceptional j t p a := hex
    have hmul : G.multiplicity (G.displacement j k) =
        G.multiplicity (G.displacement j (W.low j t p a)) :=
      Widths.multiplicity_box hG hne hl hh
    have hmpos : (0 : ℝ) < G.multiplicity (G.displacement j (W.low j t p a)) := by
      exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j _)
    have hbox := Widths.height_box hy a hl hh
    have hspecL := hSpec ⟨j, W.low j t p a, p, hp⟩
    have hspecH := hSpec ⟨j, W.high j t p a, p, hp⟩
    have hLoH : ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.high j t p a) :=
      hspecH.2.1
    have hHiL : W.height w y j (W.low j t p a) ≤ ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) :=
      hspecL.2.2.1
    rw [trueThreshold, hmul]
    push_cast
    exact ⟨div_le_div_of_nonneg_right (hLoH.trans hbox.1) hmpos.le,
      div_le_div_of_nonneg_right (hbox.2.trans hHiL) hmpos.le⟩

theorem boxInterval_le {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (a : W.Address j) :
    let iq := boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)
    (iq.1 : ℝ) ≤ (iq.2 : ℝ) := by
  have hc := boxInterval_contains hy hW hG hSpec j t p hp a (Widths.low_le a) (Widths.le_high a)
  exact hc.1.trans hc.2

theorem boxInterval_width_le_one {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (a : W.Address j) :
    let iq := boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)
    ((iq.2 : ℝ) - (iq.1 : ℝ)) ≤ 1 := by
  classical
  dsimp only [boxInterval]
  split_ifs
  · norm_num
  · have hspecL := hSpec ⟨j, W.low j t p a, p, hp⟩
    have hspecH := hSpec ⟨j, W.high j t p a, p, hp⟩
    have hm1 : (1 : ℝ) ≤ G.multiplicity (G.displacement j (W.low j t p a)) := by
      exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j _)
    have h0 : (0 : ℝ) ≤ ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) := by exact_mod_cast hspecH.1
    have h1 : ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) ≤ 1 := by exact_mod_cast hspecL.2.2.2.1
    push_cast
    have hd1 : ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) /
        (G.multiplicity (G.displacement j (W.low j t p a)) : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).mpr (h1.trans hm1)
    have hd0 : (0 : ℝ) ≤ ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) /
        (G.multiplicity (G.displacement j (W.low j t p a)) : ℝ) :=
      div_nonneg h0 (by linarith)
    linarith

/-- Equation (12.2): on a non-exceptional box, `|I_Q| ≤ h_j(l) - h_j(h) + 2 δ_p`. -/
theorem boxInterval_width_nonexceptional {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (a : W.Address j)
    (hne : ¬ W.Exceptional j t p a) :
    let iq := boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)
    ((iq.2 : ℝ) - (iq.1 : ℝ)) ≤
      W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a) +
        2 * (1 / 2 : ℝ) ^ (p + 4) := by
  classical
  dsimp only [boxInterval]
  have hne' : ¬ ∃ i, W.low j t p a i = 0 ∧ 0 < W.high j t p a i := hne
  rw [ite_eq_right hne']
  have hspecL := hSpec ⟨j, W.low j t p a, p, hp⟩
  have hspecH := hSpec ⟨j, W.high j t p a, p, hp⟩
  have hm1 : (1 : ℝ) ≤ G.multiplicity (G.displacement j (W.low j t p a)) := by
    exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j _)
  have hmono : W.height w y j (W.high j t p a) ≤ W.height w y j (W.low j t p a) :=
    Widths.height_anti hy ((Widths.low_le a).trans (Widths.le_high a))
      ((Widths.block_low a).trans (Widths.block_high a).symm)
  have hLoH : ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.high j t p a) :=
    hspecH.2.1
  have hHiH : W.height w y j (W.high j t p a) ≤ ((oracle ⟨j, W.high j t p a, p, hp⟩).hi : ℝ) :=
    hspecH.2.2.1
  have hLoL : ((oracle ⟨j, W.low j t p a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.low j t p a) :=
    hspecL.2.1
  have hHiL : W.height w y j (W.low j t p a) ≤ ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) :=
    hspecL.2.2.1
  have hdiffL : ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.low j t p a, p, hp⟩).lo : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 4) := by
    have h := hspecL.2.2.2.2.1
    have h' : (((oracle ⟨j, W.low j t p a, p, hp⟩).hi -
        (oracle ⟨j, W.low j t p a, p, hp⟩).lo : ℚ) : ℝ) ≤
        ((1 / 2 ^ (p + 4) : ℚ) : ℝ) := by exact_mod_cast h
    simpa [one_div, inv_pow] using h'
  have hdiffH : ((oracle ⟨j, W.high j t p a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 4) := by
    have h := hspecH.2.2.2.2.1
    have h' : (((oracle ⟨j, W.high j t p a, p, hp⟩).hi -
        (oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℚ) : ℝ) ≤
        ((1 / 2 ^ (p + 4) : ℚ) : ℝ) := by exact_mod_cast h
    simpa [one_div, inv_pow] using h'
  have hnum_nonneg : 0 ≤ ((oracle ⟨j, W.low j t p a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.high j t p a, p, hp⟩).lo : ℝ) := by linarith
  push_cast
  rw [← sub_div]
  have hdiv := div_le_self hnum_nonneg hm1
  linarith

/-- Section 12.9: expected width of `I_Q` over a uniform address at depth `p ≥ 1`. -/
theorem boxInterval_mean_width {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) :
    𝔼 a : W.Address j,
      ((boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)).2 -
        (boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)).1 : ℝ) ≤
      2 * F.dim * (1 / 2 : ℝ) ^ p + 2 * (1 / 2 : ℝ) ^ (p + 4) :=
  Widths.mean_error hy hW j t p (by positivity)
    (fun a => boxInterval_width_le_one hSpec j t p hp a)
    (fun a hne => boxInterval_width_nonexceptional hy hSpec j t p hp a hne)

/-- Per-round oracle step bound from `CornerSpec` (Section 14.7). -/
theorem boxSteps_le {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (a : W.Address j) :
    let v := p + (∑ i, t i) + 2
    (boxSteps oracle j p hp (W.low j t p a) (W.high j t p a) : ℝ) ≤
      2 * (v : ℝ) ^ deg * B.soft (inputLength b + v) := by
  classical
  intro v
  dsimp only [boxSteps]
  have hsoft : 0 ≤ B.soft (inputLength b + v) := by
    unfold Budget.soft
    have hlog : 0 ≤ Real.log (2 + (inputLength b + v : ℕ)) :=
      Real.log_nonneg (by norm_cast; omega)
    have hfac := B.positive.le
    positivity
  split_ifs
  · simp only [Nat.cast_zero]
    positivity
  · have hL := (hSpec ⟨j, W.low j t p a, p, hp⟩).2.2.2.2.2.2
    have hH := (hSpec ⟨j, W.high j t p a, p, hp⟩).2.2.2.2.2.2
    have hKL : (⟨j, W.low j t p a, p, hp⟩ : Corner W).K = ∑ i, t i := Widths.block_low a
    have hKH : (⟨j, W.high j t p a, p, hp⟩ : Corner W).K = ∑ i, t i := Widths.block_high a
    simp only [hKL, hKH] at hL hH
    push_cast
    linarith

/-! ## Sequential decision and tail bound (Section 12.6, 12.10) -/

/-- Compare the depth-`p` closed dyadic interval `J_p` of `uNum` against the safe interval `iq`. -/
def stageDecision (uNum p : ℕ) (iq : ℚ × ℚ) : Option Bool :=
  if ((uNum + 1 : ℕ) : ℚ) / 2 ^ p < iq.1 then some true
  else if iq.2 < (uNum : ℚ) / 2 ^ p then some false
  else none

/-- Decision outcome at depth `p ≥ 1` on the multi-row configuration `ω`. -/
noncomputable def stageAt {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p)
    (ω : Row F.dim × ℕ → Bool) : Option Bool :=
  let a := fullAddress W j ω
  stageDecision (prefixNat (uStream ω) p) p
    (boxInterval oracle j p hp (W.low j t p a) (W.high j t p a))

/-- The sequential test terminates in finitely many rounds on `ω`. -/
def decides {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool) : Prop :=
  ∃ p, ∃ hp : 1 ≤ p, stageAt oracle j t p hp ω ≠ none

/-- Number of decision rounds `D ∈ ℕ∞` (`⊤` if never decided). -/
noncomputable def rounds {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool) : ℕ∞ :=
  open Classical in
  if h : ∃ p, ∃ hp : 1 ≤ p, stageAt oracle j t p hp ω ≠ none then (Nat.find h : ℕ∞) else ⊤

/-- Decision output at stopping round `D` (`none` if never decided). -/
noncomputable def seqOutcome {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool) : Option Bool :=
  open Classical in
  if h : ∃ p, ∃ hp : 1 ≤ p, stageAt oracle j t p hp ω ≠ none then
    stageAt oracle j t (Nat.find h) (Nat.find_spec h).1 ω
  else none

/-- The uniform tail constant `C_D = 2d + 3` from Section 12.10. -/
def tailConst (d : ℕ) : ℕ := 2 * d + 3

/-- Any finite-stage decision is sound for the entire box (in particular for the true address). -/
theorem stageAt_sound {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (ω : Row F.dim × ℕ → Bool) :
    (stageAt oracle j t p hp ω = some true → idealAccept W w y j t ω) ∧
    (stageAt oracle j t p hp ω = some false → ¬ idealAccept W w y j t ω) := by
  let a := fullAddress W j ω
  have hc := boxInterval_contains hy hW hG hSpec j t p hp a (Widths.low_le a) (Widths.le_high a)
  have hlo := uLo_le_realVal (uStream ω) p
  have hhi := realVal_le_uHi (uStream ω) p
  constructor <;> intro h
  · dsimp only [stageAt, stageDecision] at h
    split_ifs at h with h1 h2
    · have h1' : (uHi (uStream ω) p : ℝ) <
          ((boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)).1 : ℝ) := by
        unfold uHi; exact_mod_cast h1
      exact lt_of_le_of_lt hhi (lt_of_lt_of_le h1' hc.1)
    · cases h
  · dsimp only [stageAt, stageDecision] at h
    split_ifs at h with h1 h2
    · cases h
    · have h2' : ((boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)).2 : ℝ) <
          (uLo (uStream ω) p : ℝ) := by
        unfold uLo; exact_mod_cast h2
      intro hacc
      exact not_lt_of_ge (hc.2.trans (h2'.le.trans hlo)) hacc

/-- Away from the tie event `U = f_j(k)`, the sequential test terminates in finitely many rounds. -/
theorem decides_of_ne_tie {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) {ω : Row F.dim × ℕ → Bool}
    (hne : ω ∉ tieEvent W w y j t) : decides oracle j t ω := by
  let a := fullAddress W j ω
  let k := fullTuple W j t ω
  let f := trueThreshold W w y j k
  let U := realVal (uStream ω)
  have hdiff : U ≠ f := hne
  have hε : 0 < |U - f| := abs_pos.mpr (sub_ne_zero.mpr hdiff)
  have htend : Filter.Tendsto (fun p : ℕ => 2 * (1 / 2 : ℝ) ^ p) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend |U - f| hε
  let M : ℕ := Finset.univ.sup (W.exponent j)
  let p : ℕ := max 1 (max M N)
  have hp1 : 1 ≤ p := le_max_left _ _
  have hpM : ∀ i, W.exponent j i ≤ p := fun i =>
    (Finset.le_sup (f := W.exponent j) (Finset.mem_univ i)).trans
      ((le_max_left M N).trans (le_max_right 1 _))
  have hpN : N ≤ p := (le_max_right M N).trans (le_max_right 1 _)
  have hsmall : 2 * (1 / 2 : ℝ) ^ p < |U - f| := by
    have h := hN p hpN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hdone := Widths.box_done (t := t) hpM a
  have hnotex := Widths.not_exceptional_done (t := t) hpM a
  have hc := boxInterval_contains hy hW hG hSpec j t p hp1 a (Widths.low_le a) (Widths.le_high a)
  dsimp only at hc
  have hw := boxInterval_width_nonexceptional hy hSpec j t p hp1 a hnotex
  dsimp only at hw
  have hhh : W.height w y j (W.low j t p a) - W.height w y j (W.high j t p a) = 0 := by
    rw [hdone.1, hdone.2, sub_self]
  rw [hhh, zero_add] at hw
  have hpow4 : 2 * (1 / 2 : ℝ) ^ (p + 4) ≤ (1 / 2 : ℝ) ^ p := by
    rw [pow_add]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    norm_num
    linarith
  have hw' : ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).2 : ℝ) -
      ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 : ℝ) ≤ (1 / 2 : ℝ) ^ p :=
    hw.trans hpow4
  have hlo : (uLo (uStream ω) p : ℝ) ≤ U := uLo_le_realVal (uStream ω) p
  have hhi : U ≤ (uHi (uStream ω) p : ℝ) := realVal_le_uHi (uStream ω) p
  have hlen := uHi_sub_uLo (uStream ω) p
  have hc1 : ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 : ℝ) ≤ f := hc.1
  have hc2 : f ≤ ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).2 : ℝ) := hc.2
  refine ⟨p, hp1, ?_⟩
  dsimp only [stageAt, stageDecision]
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have habs : |U - f| = f - U := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    have hlt_q : (uHi (uStream ω) p : ℝ) <
        ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 : ℝ) := by
      linarith
    have hlt_rat : ((prefixNat (uStream ω) p + 1 : ℕ) : ℚ) / 2 ^ p <
        (boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 := by
      unfold uHi at hlt_q; exact_mod_cast hlt_q
    rw [ite_eq_left hlt_rat]; simp
  · have habs : |U - f| = U - f := abs_of_pos (sub_pos.mpr hgt)
    have hgt_q : ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).2 : ℝ) <
        (uLo (uStream ω) p : ℝ) := by
      linarith
    have hgt_rat : (boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).2 <
        (prefixNat (uStream ω) p : ℚ) / 2 ^ p := by
      unfold uLo at hgt_q; exact_mod_cast hgt_q
    have hnot1 : ¬ ((prefixNat (uStream ω) p + 1 : ℕ) : ℚ) / 2 ^ p <
        (boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 := by
      intro hbad
      have hbad' : (uHi (uStream ω) p : ℝ) <
          ((boxInterval oracle j p hp1 (W.low j t p a) (W.high j t p a)).1 : ℝ) := by
        unfold uHi; exact_mod_cast hbad
      linarith
    rw [ite_eq_right hnot1, ite_eq_left hgt_rat]; simp

/-- Away from the tie event, `seqOutcome` agrees with the ideal decision. -/
theorem seqOutcome_eq_ideal_of_ne_tie {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) {ω : Row F.dim × ℕ → Bool}
    (hne : ω ∉ tieEvent W w y j t) :
    open Classical in
    seqOutcome oracle j t ω = some (decide (idealAccept W w y j t ω)) := by
  classical
  have hd : ∃ p, ∃ hp : 1 ≤ p, stageAt oracle j t p hp ω ≠ none :=
    decides_of_ne_tie hy hW hG hSpec j t hne
  unfold seqOutcome
  rw [dite_eq_left hd]
  have hspec := Nat.find_spec hd
  cases hval : stageAt oracle j t (Nat.find hd) hspec.1 ω with
  | none => exact absurd hval hspec.2
  | some acc =>
    congr 1
    cases acc
    · have hna := (stageAt_sound hy hW hG hSpec j t _ _ ω).2 hval
      simp [hna]
    · have ha := (stageAt_sound hy hW hG hSpec j t _ _ ω).1 hval
      simp [ha]

/-- Almost sure termination of the sequential decision on the multi-row space. -/
theorem ae_decides {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    rows (Row F.dim) {ω | ¬ decides oracle j t ω} = 0 :=
  measure_mono_null (fun _ h => by_contra fun hne => h (decides_of_ne_tie hy hW hG hSpec j t hne))
    (rows_tieEvent_eq_zero W w y j t)

/-- Almost sure agreement between the sequential decision and the ideal decision. -/
theorem ae_agree_ideal {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    open Classical in
    rows (Row F.dim) {ω | seqOutcome oracle j t ω ≠ some (decide (idealAccept W w y j t ω))} = 0 :=
  measure_mono_null
    (fun _ h => by_contra fun hne => h (seqOutcome_eq_ideal_of_ne_tie hy hW hG hSpec j t hne))
    (rows_tieEvent_eq_zero W w y j t)

theorem stageAt_none_of_lt_rounds {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) {p : ℕ} (hp : 1 ≤ p) {ω : Row F.dim × ℕ → Bool}
    (h : (p : ℕ∞) < rounds oracle j t ω) : stageAt oracle j t p hp ω = none := by
  classical
  unfold rounds at h
  split_ifs at h with hd
  · have hlt : p < Nat.find hd := by exact_mod_cast h
    by_contra hne
    exact absurd hlt (not_lt.mpr (Nat.find_min' hd ⟨hp, hne⟩))
  · by_contra hne
    exact hd ⟨p, hp, hne⟩

/-- Section 12.10: uniform tail bound `Pr(D > p | j, t) ≤ (2d + 3) 2^(-p)` for all `p : ℕ`. -/
theorem rounds_tail {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    rows (Row F.dim) {ω | (p : ℕ∞) < rounds oracle j t ω} ≤
      (tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · calc rows (Row F.dim) {ω | (0 : ℕ∞) < rounds oracle j t ω}
        ≤ 1 := prob_le_one
      _ ≤ (tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ 0 := by
          simp only [pow_zero, mul_one, tailConst]
          exact_mod_cast (by omega : 1 ≤ 2 * F.dim + 3)
  · let iq (a : W.Address j) : ℚ × ℚ :=
      boxInterval oracle j p hp (W.low j t p a) (W.high j t p a)
    let E (a : W.Address j) : Set (ℕ → Bool) :=
      {s | ((iq a).1 : ℝ) ≤ (uHi s p : ℝ) ∧ (uLo s p : ℝ) ≤ ((iq a).2 : ℝ)}
    have hE : ∀ a, MeasurableSet (E a) := fun a => by
      let S₁ : Finset ℕ := (Finset.range (2 ^ p)).filter (fun k : ℕ =>
        ((iq a).1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 ^ p)
      let S₂ : Finset ℕ := (Finset.range (2 ^ p)).filter (fun k : ℕ =>
        (k : ℝ) / 2 ^ p ≤ ((iq a).2 : ℝ))
      have h1 : {s | ((iq a).1 : ℝ) ≤ (uHi s p : ℝ)} =
          ⋃ k ∈ S₁, {s | prefixNat s p = k} := by
        ext s
        simp only [S₁, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop,
          uHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
        exact ⟨fun h => ⟨prefixNat s p, ⟨prefixNat_lt s p, h⟩, rfl⟩,
          fun ⟨k, ⟨_, hk⟩, heq⟩ => heq ▸ hk⟩
      have h2 : {s | (uLo s p : ℝ) ≤ ((iq a).2 : ℝ)} =
          ⋃ k ∈ S₂, {s | prefixNat s p = k} := by
        ext s
        simp only [S₂, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop,
          uLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
        exact ⟨fun h => ⟨prefixNat s p, ⟨prefixNat_lt s p, h⟩, rfl⟩,
          fun ⟨k, ⟨_, hk⟩, heq⟩ => heq ▸ hk⟩
      have hm1 : MeasurableSet {s | ((iq a).1 : ℝ) ≤ (uHi s p : ℝ)} := by
        rw [h1]; exact MeasurableSet.biUnion (Finset.countable_toSet S₁) fun k _ =>
          measurableSet_prefixNat_eq p k
      have hm2 : MeasurableSet {s | (uLo s p : ℝ) ≤ ((iq a).2 : ℝ)} := by
        rw [h2]; exact MeasurableSet.biUnion (Finset.countable_toSet S₂) fun k _ =>
          measurableSet_prefixNat_eq p k
      exact hm1.inter hm2
    have hsub : {ω | (p : ℕ∞) < rounds oracle j t ω} ⊆
        {ω | uStream ω ∈ E (fullAddress W j ω)} := by
      intro ω hω
      have hnone := stageAt_none_of_lt_rounds oracle j t hp hω
      dsimp only [stageAt, stageDecision] at hnone
      split_ifs at hnone with h1 h2
      refine ⟨?_, ?_⟩
      · have : (iq (fullAddress W j ω)).1 ≤ ((prefixNat (uStream ω) p + 1 : ℕ) : ℚ) / 2 ^ p :=
          not_lt.mp h1
        unfold uHi; exact_mod_cast this
      · have : (prefixNat (uStream ω) p : ℚ) / 2 ^ p ≤ (iq (fullAddress W j ω)).2 :=
          not_lt.mp h2
        unfold uLo; exact_mod_cast this
    let g (a : W.Address j) : ℝ := ((iq a).2 : ℝ) - ((iq a).1 : ℝ) + 2 * (1 / 2 : ℝ) ^ p
    have hg : ∀ a, 0 ≤ g a := fun a => by
      have hle := boxInterval_le hy hW hG hSpec j t p hp a
      dsimp only [g, iq]
      linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ p by positivity]
    have hbound : ∀ a, bits (E a) ≤ ENNReal.ofReal (g a) := fun a =>
      bits_interval_meets_le (boxInterval_le hy hW hG hSpec j t p hp a) p
    have hmean : 𝔼 a : W.Address j, g a ≤ (tailConst F.dim : ℝ) * (1 / 2 : ℝ) ^ p := by
      have hmw := boxInterval_mean_width hy hW hSpec j t p hp
      have hpow4 : 2 * (1 / 2 : ℝ) ^ (p + 4) ≤ (1 / 2 : ℝ) ^ p := by
        rw [pow_add]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
        norm_num
        linarith
      dsimp only [g]
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      simp only [tailConst, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    calc rows (Row F.dim) {ω | (p : ℕ∞) < rounds oracle j t ω}
        ≤ rows (Row F.dim) {ω | uStream ω ∈ E (fullAddress W j ω)} := measure_mono hsub
      _ ≤ ENNReal.ofReal (𝔼 a : W.Address j, g a) :=
          rows_address_event_le_expect W j E hE g hg hbound
      _ ≤ ENNReal.ofReal ((tailConst F.dim : ℝ) * (1 / 2 : ℝ) ^ p) :=
          ENNReal.ofReal_le_ofReal hmean
      _ = (tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
            ENNReal.ofReal_ofNat]

/-- Tail bound capped at 1 (`min 1 (C_D 2^(-p))`). -/
theorem rounds_tail_min {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    rows (Row F.dim) {ω | (p : ℕ∞) < rounds oracle j t ω} ≤
      min 1 ((tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p) :=
  le_min prob_le_one (rounds_tail hy hW hG hSpec j t p)

/-- Section 14.7: probability of executing round `p ≥ 1`, `Pr(D ≥ p | j, t) ≤ min(1, C_D 2^{-(p-1)})`. -/
theorem rounds_ge_tail {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) {p : ℕ} (hp : 1 ≤ p) :
    rows (Row F.dim) {ω | (p : ℕ∞) ≤ rounds oracle j t ω} ≤
      min 1 ((tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (p - 1)) := by
  have heq : {ω | (p : ℕ∞) ≤ rounds oracle j t ω} =
      {ω | ((p - 1 : ℕ) : ℕ∞) < rounds oracle j t ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    cases rounds oracle j t ω with
    | top => exact ⟨fun _ => WithTop.coe_lt_top _, fun _ => le_top⟩
    | coe n =>
      norm_cast
      omega
  rw [heq]
  exact rounds_tail_min hy hW hG hSpec j t (p - 1)

/-! ## Adaptive single-stream `Run`, bit counts and completion on acceptance (Section 14.1, 14.4, 14.5) -/

/-- Rows read in 0-indexed round `r` (going from depth `r` to `r + 1`):
first the threshold bit, then one bit from each unfinished coordinate axis. -/
def roundRows (W : Widths G) (j : Fin G.count) (r : ℕ) : List (Row F.dim) :=
  none :: ((List.finRange F.dim).filter (fun i => decide (r < W.exponent j i))).map some

/-- Total sequence of row requests during the first `p` decision rounds. -/
def decisionSchedule (W : Widths G) (j : Fin G.count) (p : ℕ) : List (Row F.dim) :=
  (List.range p).flatMap (roundRows W j)

/-- Number of bits read during the first `p` decision rounds. -/
def bitsAt (W : Widths G) (j : Fin G.count) (p : ℕ) : ℕ :=
  (decisionSchedule W j p).length

/-- Remaining address bits read after accepting at round `D`. -/
def completionSchedule (W : Widths G) (j : Fin G.count) (D : ℕ) : List (Row F.dim) :=
  (List.finRange F.dim).flatMap fun i => List.replicate (W.exponent j i - D) (some i)

theorem roundRows_count_none (W : Widths G) (j : Fin G.count) (r : ℕ) :
    (roundRows W j r).count none = 1 := by
  unfold roundRows
  rw [List.count_cons]
  have h0 : (((List.finRange F.dim).filter (fun i => decide (r < W.exponent j i))).map some).count none = 0 := by
    rw [List.count_eq_zero]
    simp
  simp [h0]

theorem roundRows_count_some (W : Widths G) (j : Fin G.count) (r : ℕ) (i : Fin F.dim) :
    (roundRows W j r).count (some i) = if r < W.exponent j i then 1 else 0 := by
  unfold roundRows
  rw [List.count_cons]
  have hne : (none == some i) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hinj : Function.Injective (Option.some : Fin F.dim → Row F.dim) := Option.some_injective _
  rw [List.count_map_of_injective _ _ hinj]
  have hnd : ((List.finRange F.dim).filter (fun k => decide (r < W.exponent j k))).Nodup :=
    (List.nodup_finRange F.dim).filter _
  rw [List.Nodup.count hnd]
  by_cases h : r < W.exponent j i <;> simp [h]

theorem roundRows_length (W : Widths G) (j : Fin G.count) (r : ℕ) :
    (roundRows W j r).length = 1 + ∑ i : Fin F.dim, if r < W.exponent j i then 1 else 0 := by
  unfold roundRows
  simp only [List.length_cons, List.length_map]
  have hfilt : ((List.finRange F.dim).filter (fun i => decide (r < W.exponent j i))).length =
      ∑ i : Fin F.dim, if r < W.exponent j i then 1 else 0 := by
    rw [← List.countP_eq_length_filter, Fin.sum_univ_def]
    induction List.finRange F.dim with
    | nil => simp
    | cons a l ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases ha : r < W.exponent j a
      · simp [ha, ih]; omega
      · simp [ha, ih]
  omega

theorem roundRows_length_pos (W : Widths G) (j : Fin G.count) (r : ℕ) :
    1 ≤ (roundRows W j r).length := by
  simp [roundRows]

theorem decisionSchedule_zero (W : Widths G) (j : Fin G.count) :
    decisionSchedule W j 0 = [] := rfl

theorem decisionSchedule_succ (W : Widths G) (j : Fin G.count) (p : ℕ) :
    decisionSchedule W j (p + 1) = decisionSchedule W j p ++ roundRows W j p := by
  simp [decisionSchedule, List.range_succ, List.flatMap_append]

theorem decisionSchedule_count_none (W : Widths G) (j : Fin G.count) :
    ∀ p, (decisionSchedule W j p).count none = p
  | 0 => rfl
  | p + 1 => by
    rw [decisionSchedule_succ, List.count_append, decisionSchedule_count_none W j p,
      roundRows_count_none]

theorem decisionSchedule_count_some (W : Widths G) (j : Fin G.count) (i : Fin F.dim) :
    ∀ p, (decisionSchedule W j p).count (some i) = min (W.exponent j i) p
  | 0 => by simp [decisionSchedule]
  | p + 1 => by
    rw [decisionSchedule_succ, List.count_append, decisionSchedule_count_some W j i p,
      roundRows_count_some]
    split_ifs <;> omega

theorem bitsAt_zero (W : Widths G) (j : Fin G.count) : bitsAt W j 0 = 0 := rfl

theorem bitsAt_succ (W : Widths G) (j : Fin G.count) (p : ℕ) :
    bitsAt W j (p + 1) = bitsAt W j p + (roundRows W j p).length := by
  simp [bitsAt, decisionSchedule_succ]

theorem bitsAt_strictMono (W : Widths G) (j : Fin G.count) : StrictMono (bitsAt W j) :=
  strictMono_nat_of_lt_succ fun p => by
    rw [bitsAt_succ]
    have := roundRows_length_pos W j p
    omega

theorem le_bitsAt (W : Widths G) (j : Fin G.count) (p : ℕ) : p ≤ bitsAt W j p :=
  (bitsAt_strictMono W j).id_le p

/-- Exact number of bits read during the first `p` decision rounds. -/
theorem bitsAt_eq (W : Widths G) (j : Fin G.count) :
    ∀ p, bitsAt W j p = p + ∑ i : Fin F.dim, min (W.exponent j i) p
  | 0 => by simp [bitsAt, decisionSchedule]
  | p + 1 => by
    rw [bitsAt_succ, bitsAt_eq W j p, roundRows_length]
    have hstep : ∑ i : Fin F.dim, min (W.exponent j i) (p + 1) =
        (∑ i : Fin F.dim, min (W.exponent j i) p) +
          ∑ i : Fin F.dim, if p < W.exponent j i then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> omega
    omega

/-- Decision bit bound: after `D` rounds, at most `(d + 1) D` bits have been read. -/
theorem bitsAt_le (W : Widths G) (j : Fin G.count) (D : ℕ) :
    bitsAt W j D ≤ (F.dim + 1) * D := by
  rw [bitsAt_eq]
  have hsum : ∑ i : Fin F.dim, min (W.exponent j i) D ≤ F.dim * D := by
    calc ∑ i : Fin F.dim, min (W.exponent j i) D
        ≤ ∑ _i : Fin F.dim, D := Finset.sum_le_sum fun i _ => Nat.min_le_right _ _
      _ = F.dim * D := by simp
  nlinarith

theorem decisionSchedule_prefix {W : Widths G} {j : Fin G.count} {p q : ℕ} (h : p ≤ q) :
    decisionSchedule W j p <+: decisionSchedule W j q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, decisionSchedule_succ]
    exact ih.trans (List.prefix_append _ _)

theorem completionSchedule_count_none (W : Widths G) (j : Fin G.count) (D : ℕ) :
    (completionSchedule W j D).count none = 0 := by
  rw [List.count_eq_zero]
  simp [completionSchedule]

theorem completionSchedule_count_some (W : Widths G) (j : Fin G.count) (D : ℕ) (i : Fin F.dim) :
    (completionSchedule W j D).count (some i) = W.exponent j i - D := by
  unfold completionSchedule
  have hgen : ∀ l : List (Fin F.dim), l.Nodup →
      (l.flatMap fun k => List.replicate (W.exponent j k - D) (some k)).count (some i) =
        if i ∈ l then W.exponent j i - D else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.count_append, ih hl]
      by_cases hia : i = a
      · subst hia
        simp [ha]
      · have hne : (some a == some i) = false := by simp [Ne.symm hia]
        simp [hia, hne, List.count_replicate]
  simpa using hgen (List.finRange F.dim) (List.nodup_finRange F.dim)

theorem completionSchedule_length (W : Widths G) (j : Fin G.count) (D : ℕ) :
    (completionSchedule W j D).length = ∑ i : Fin F.dim, (W.exponent j i - D) := by
  unfold completionSchedule
  rw [List.length_flatMap, Fin.sum_univ_def]
  simp

/-- On acceptance at round `D`, the decision bits plus completion bits read every address bit once. -/
theorem total_bits_accepted (W : Widths G) (j : Fin G.count) (D : ℕ) :
    bitsAt W j D + (completionSchedule W j D).length = D + ∑ i : Fin F.dim, W.exponent j i := by
  rw [bitsAt_eq, completionSchedule_length]
  have hsum : (∑ i : Fin F.dim, min (W.exponent j i) D) + ∑ i : Fin F.dim, (W.exponent j i - D) =
      ∑ i : Fin F.dim, W.exponent j i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by omega
  omega

/-- Threshold prefix decoded from the first `bitsAt W j p` bits of a transcript `u`. -/
def decodeU (W : Widths G) (j : Fin G.count) (p : ℕ) (u : List Bool) : ℕ :=
  bitsToNat (extract (decisionSchedule W j p) (u.take (bitsAt W j p)) none)

/-- Address prefix on axis `i` decoded from the first `bitsAt W j p` bits of a transcript `u`. -/
def decodePref (W : Widths G) (j : Fin G.count) (p : ℕ) (u : List Bool) (i : Fin F.dim) : ℕ :=
  bitsToNat (extract (decisionSchedule W j p) (u.take (bitsAt W j p)) (some i))

theorem decodePref_lt (W : Widths G) (j : Fin G.count) (p : ℕ) (u : List Bool)
    (hu : bitsAt W j p ≤ u.length) (i : Fin F.dim) :
    decodePref W j p u i < 2 ^ min (W.exponent j i) p := by
  unfold decodePref
  have hlen : (extract (decisionSchedule W j p) (u.take (bitsAt W j p)) (some i)).length =
      min (W.exponent j i) p := by
    rw [extract_length, decisionSchedule_count_some]
    rw [List.length_take, Nat.min_eq_left hu]
    rfl
  exact hlen ▸ bitsToNat_lt _

/-- Stage decision at depth `p ≥ 1` computed purely from a finite bit transcript `u`. -/
def stageOfWord {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (u : List Bool) : Option Bool :=
  let pref := decodePref W j p u
  stageDecision (decodeU W j p u) p
    (boxInterval oracle j p hp (boxLow W j t p pref) (boxHigh W j t p pref))

/-- Oracle step count at depth `p ≥ 1` computed purely from a finite bit transcript `u`. -/
def stepsOfWord {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (u : List Bool) : ℕ :=
  let pref := decodePref W j p u
  boxSteps oracle j p hp (boxLow W j t p pref) (boxHigh W j t p pref)

/-- Total oracle steps accumulated across rounds `1, …, p`. -/
def totalStepsOfWord {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (u : List Bool) : ℕ :=
  ∑ r ∈ Finset.range p, stepsOfWord oracle j t (r + 1) (Nat.succ_pos r) u

theorem decodeU_take {W : Widths G} {j : Fin G.count} {p : ℕ} {u v : List Bool}
    (h : bitsAt W j p ≤ u.length) : decodeU W j p (u ++ v) = decodeU W j p u := by
  simp [decodeU, List.take_append_of_le_length h]

theorem decodePref_take {W : Widths G} {j : Fin G.count} {p : ℕ} {u v : List Bool}
    (h : bitsAt W j p ≤ u.length) : decodePref W j p (u ++ v) = decodePref W j p u := by
  funext i; simp [decodePref, List.take_append_of_le_length h]

theorem stageOfWord_append {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) {p : ℕ} (hp : 1 ≤ p) {u v : List Bool}
    (h : bitsAt W j p ≤ u.length) :
    stageOfWord oracle j t p hp (u ++ v) = stageOfWord oracle j t p hp u := by
  simp [stageOfWord, decodeU_take h, decodePref_take h]

/-- Output of the sequential decision phase: accept/reject flag, stopping depth `D`, and prefixes. -/
structure DecisionOut (d : ℕ) where
  accept : Bool
  depth : ℕ
  prefixVal : Fin d → ℕ

/-- `u` is a stopping transcript of the sequential decision at depth `p ≥ 1` with outcome `acc`. -/
def IsDecisionLeaf {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (u : List Bool) (p : ℕ) (hp : 1 ≤ p) (acc : Bool) : Prop :=
  u.length = bitsAt W j p ∧
  (∀ q (hq : 1 ≤ q), q < p → stageOfWord oracle j t q hq u = none) ∧
  stageOfWord oracle j t p hp u = some acc

theorem isDecisionLeaf_unique {W : Widths G} {oracle : Corner W → IntervalResult}
    {j : Fin G.count} {t : Point F.dim} {u : List Bool} {p p' : ℕ} {hp : 1 ≤ p} {hp' : 1 ≤ p'}
    {acc acc' : Bool} (h : IsDecisionLeaf oracle j t u p hp acc)
    (h' : IsDecisionLeaf oracle j t u p' hp' acc') : p = p' ∧ acc = acc' := by
  have hp_eq : p = p' := (bitsAt_strictMono W j).injective (h.1.symm.trans h'.1)
  subst hp_eq
  exact ⟨rfl, Option.some_injective _ (h.2.2.symm.trans h'.2.2)⟩

theorem isDecisionLeaf_no_proper_prefix {W : Widths G} {oracle : Corner W → IntervalResult}
    {j : Fin G.count} {t : Point F.dim} {u v : List Bool} {p p' : ℕ} {hp : 1 ≤ p} {hp' : 1 ≤ p'}
    {acc acc' : Bool} (h : IsDecisionLeaf oracle j t u p hp acc)
    (h' : IsDecisionLeaf oracle j t (u ++ v) p' hp' acc') : v = [] := by
  by_contra hv
  have hlt_len : bitsAt W j p < bitsAt W j p' := by
    rw [← h.1, ← h'.1, List.length_append]
    have := List.length_pos_iff.mpr hv
    omega
  have hlt : p < p' := (bitsAt_strictMono W j).lt_iff_lt.mp hlt_len
  have hnone := h'.2.1 p hp hlt
  rw [stageOfWord_append oracle j t hp h.1.ge, h.2.2] at hnone
  cases hnone

/-- Single-stream `Run` for the sequential decision phase (before completion). -/
def decisionRun {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) : Run (DecisionOut F.dim) where
  leaf u :=
    open Classical in
    if h : ∃ p hp acc, IsDecisionLeaf oracle j t u p hp acc then
      let p := h.choose
      let acc := h.choose_spec.choose_spec.choose
      some ⟨⟨acc, p, decodePref W j p u⟩, totalStepsOfWord oracle j t p u, 0⟩
    else none
  terminal u tr h v hv := by
    classical
    simp only at h
    split_ifs at h with h1
    · refine dite_eq_right ?_
      rintro ⟨p', hp', acc', h2⟩
      exact hv (isDecisionLeaf_no_proper_prefix h1.choose_spec.choose_spec.choose_spec h2)

theorem decisionRun_leaf_iff {W : Widths G} {oracle : Corner W → IntervalResult}
    {j : Fin G.count} {t : Point F.dim} {u : List Bool} {tr : Trace (DecisionOut F.dim)} :
    (decisionRun oracle j t).leaf u = some tr ↔
      ∃ hp : 1 ≤ tr.output.depth,
        IsDecisionLeaf oracle j t u tr.output.depth hp tr.output.accept ∧
        tr.output.prefixVal = decodePref W j tr.output.depth u ∧
        tr.steps = totalStepsOfWord oracle j t tr.output.depth u ∧
        tr.proposals = 0 := by
  classical
  constructor
  · intro h
    dsimp only [decisionRun] at h
    split_ifs at h with h1
    cases h
    exact ⟨h1.choose_spec.choose, h1.choose_spec.choose_spec.choose_spec, rfl, rfl, rfl⟩
  · rintro ⟨hp, hl, hpref, hsteps, hprop⟩
    have h1 : ∃ p hp acc, IsDecisionLeaf oracle j t u p hp acc :=
      ⟨tr.output.depth, hp, tr.output.accept, hl⟩
    dsimp only [decisionRun]
    rw [dite_eq_left h1]
    obtain ⟨hp_eq, hacc_eq⟩ := isDecisionLeaf_unique h1.choose_spec.choose_spec.choose_spec hl
    congr 1
    cases tr with
    | mk out st pr =>
      cases out with
      | mk acc dep pv =>
        simp only [Trace.mk.injEq, DecisionOut.mk.injEq] at hpref hsteps hprop ⊢
        subst hp_eq; subst hacc_eq
        exact ⟨⟨rfl, rfl, hpref.symm⟩, hsteps.symm, hprop.symm⟩

/-- Every leaf of `decisionRun` at depth `D` consumes `bitsAt W j D ≤ (d + 1) D` bits. -/
theorem decisionRun_bits_le {W : Widths G} {oracle : Corner W → IntervalResult}
    {j : Fin G.count} {t : Point F.dim} {u : List Bool} {tr : Trace (DecisionOut F.dim)}
    (h : (decisionRun oracle j t).leaf u = some tr) :
    u.length = bitsAt W j tr.output.depth ∧ u.length ≤ (F.dim + 1) * tr.output.depth := by
  obtain ⟨_, hl, _, _, _⟩ := decisionRun_leaf_iff.mp h
  exact ⟨hl.1, hl.1 ▸ bitsAt_le W j tr.output.depth⟩

/-- Assemble the full address from depth-`D` prefixes and completion suffix `v`. -/
def completeAddress (W : Widths G) (j : Fin G.count) (D : ℕ) (pref : Fin F.dim → ℕ)
    (v : List Bool) (hv : v.length = (completionSchedule W j D).length) : W.Address j :=
  fun i =>
    let suf := extract (completionSchedule W j D) v (some i)
    have hsuf : suf.length = W.exponent j i - D := by
      rw [extract_length _ hv.symm, completionSchedule_count_some]
    ⟨(pref i % 2 ^ min (W.exponent j i) D) * 2 ^ (W.exponent j i - D) + bitsToNat suf,
      by
        have h1 : pref i % 2 ^ min (W.exponent j i) D < 2 ^ min (W.exponent j i) D :=
          Nat.mod_lt _ (Nat.two_pow_pos _)
        have h2 : bitsToNat suf < 2 ^ (W.exponent j i - D) := hsuf ▸ bitsToNat_lt suf
        have hpow : 2 ^ W.exponent j i =
            2 ^ min (W.exponent j i) D * 2 ^ (W.exponent j i - D) :=
          Grid.split (W.exponent j i) D
        rw [Widths.n, hpow]
        nlinarith⟩

/-- Complete the remaining address bits only on acceptance; read zero bits on rejection. -/
def complete (W : Widths G) (j : Fin G.count) :
    DecisionOut F.dim → Run (Option (W.Address j))
  | ⟨false, _, _⟩ =>
      { leaf := fun v => if v = [] then some ⟨none, 0, 0⟩ else none
        terminal := fun v _ h w hw => by
          have hv : v = [] := by by_contra hv; simp [hv] at h
          simp [hv, hw] }
  | ⟨true, D, pref⟩ =>
      { leaf := fun v =>
          if hv : v.length = (completionSchedule W j D).length then
            some ⟨some (completeAddress W j D pref v hv), 0, 0⟩
          else none
        terminal := fun v _ h w hw => by
          have hv : v.length = (completionSchedule W j D).length := by
            by_contra hv; simp [hv] at h
          have hne : (v ++ w).length ≠ (completionSchedule W j D).length := by
            have := List.length_pos_iff.mpr hw
            simp [hv]; omega
          exact dite_eq_right hne }

/-- Single-stream `Run` combining sequential decision and acceptance-only address completion. -/
def trialRun {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) : Run (Option (W.Address j)) :=
  (decisionRun oracle j t).bind (complete W j)

/-! ## Connecting `decisionRun` and `trialRun` to the multi-row space -/

/-- The `n`-th row requested in the decision schedule. -/
def decisionRowAt (W : Widths G) (j : Fin G.count) (n : ℕ) : Row F.dim :=
  (decisionSchedule W j (n + 1)).getD n none

theorem decisionRowAt_eq_getElem {W : Widths G} {j : Fin G.count} {p n : ℕ}
    (hn : n < bitsAt W j p) :
    decisionRowAt W j n = (decisionSchedule W j p)[n] := by
  unfold decisionRowAt
  have hn1 : n < (decisionSchedule W j (n + 1)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_bitsAt W j (n + 1))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn1, Option.getD_some]
  rcases le_total p (n + 1) with hle | hle
  · obtain ⟨rest, hrest⟩ := decisionSchedule_prefix (W := W) (j := j) hle
    have hn_app : n < (decisionSchedule W j p ++ rest).length := hrest.symm ▸ hn1
    have h1 : (decisionSchedule W j (n + 1))[n] = (decisionSchedule W j p ++ rest)[n]'hn_app := by
      congr 1; exact hrest.symm
    rw [h1, List.getElem_append_left hn]
  · obtain ⟨rest, hrest⟩ := decisionSchedule_prefix (W := W) (j := j) hle
    have hn_app : n < (decisionSchedule W j (n + 1) ++ rest).length := hrest.symm ▸ hn
    have h1 : (decisionSchedule W j p)[n] = (decisionSchedule W j (n + 1) ++ rest)[n]'hn_app := by
      congr 1; exact hrest.symm
    rw [h1, List.getElem_append_left hn1]

/-- Adaptive strategy for `trialRun`: reads decision rows until a decision leaf is reached,
then on acceptance reads the remaining address rows of `completionSchedule`. -/
def trialAsk {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (u : List Bool) : Row F.dim :=
  open Classical in
  if h : ∃ p hp acc, ∃ u₁, u₁ <+: u ∧ IsDecisionLeaf oracle j t u₁ p hp acc then
    if h.choose_spec.choose_spec.choose then
      (completionSchedule W j h.choose).getD (u.length - bitsAt W j h.choose) none
    else none
  else decisionRowAt W j u.length

theorem requests_eq_ofFn {ρ : Type*} (ask : List Bool → ρ) (u : List Bool) :
    requests ask u = List.ofFn fun k : Fin u.length => ask (u.take k) := by
  induction u generalizing ask with
  | nil => rfl
  | cons b u ih =>
    rw [requests, ih (after ask b)]
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    cases k with
    | zero => simp
    | succ k => simp [after]

/-- Before any decision leaf is passed, `trialAsk` requests the exact `decisionSchedule`. -/
theorem requests_trialAsk_before_leaf {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) {u : List Bool} {p : ℕ}
    (hlen : u.length = bitsAt W j p)
    (hno : ∀ k < u.length, ¬ ∃ q hq acc u₁, u₁ <+: u.take k ∧ IsDecisionLeaf oracle j t u₁ q hq acc) :
    requests (trialAsk oracle j t) u = decisionSchedule W j p := by
  rw [requests_eq_ofFn]
  refine List.ext_getElem (by simpa [bitsAt] using hlen) fun k hk _ => ?_
  have hku : k < u.length := by simpa using hk
  have hkp : k < bitsAt W j p := hlen ▸ hku
  simp only [List.getElem_ofFn]
  classical
  dsimp only [trialAsk]
  rw [dite_eq_right (hno k hku), List.length_take, Nat.min_eq_left hku.le]
  exact decisionRowAt_eq_getElem hkp

/-- On a transcript `u₁ ++ v` after an accepting decision leaf `u₁`, `trialAsk` requests
`decisionSchedule W j D ++ completionSchedule W j D`. -/
theorem requests_trialAsk_accept {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) {u₁ v : List Bool} {D : ℕ} {hD : 1 ≤ D}
    (hl : IsDecisionLeaf oracle j t u₁ D hD true)
    (hv : v.length = (completionSchedule W j D).length) :
    requests (trialAsk oracle j t) (u₁ ++ v) =
      decisionSchedule W j D ++ completionSchedule W j D := by
  rw [requests_eq_ofFn]
  refine List.ext_getElem (by simp [bitsAt, hl.1, hv]) fun k hk _ => ?_
  have hku : k < (u₁ ++ v).length := by simpa using hk
  simp only [List.getElem_ofFn]
  classical
  by_cases hlt : k < u₁.length
  · have hno : ¬ ∃ q hq acc u₀, u₀ <+: (u₁ ++ v).take k ∧ IsDecisionLeaf oracle j t u₀ q hq acc := by
      rintro ⟨q, hq, acc, u₀, ⟨w, hw⟩, hl₀⟩
      have htake : (u₁ ++ v).take k = u₁.take k := List.take_append_of_le_length hlt.le
      rw [htake] at hw
      have hu₁ : u₀ ++ (w ++ u₁.drop k) = u₁ := by
        rw [← List.append_assoc, hw, List.take_append_drop]
      have hemp := isDecisionLeaf_no_proper_prefix hl₀ (hu₁ ▸ hl)
      have : (w ++ u₁.drop k).length = 0 := by simp [hemp]
      simp at this
      omega
    dsimp only [trialAsk]
    rw [dite_eq_right hno, List.length_take, Nat.min_eq_left hku.le,
      List.getElem_append_left (by simpa [bitsAt, hl.1] using hlt)]
    exact decisionRowAt_eq_getElem (hl.1 ▸ hlt)
  · have hge : u₁.length ≤ k := not_lt.mp hlt
    have hex : ∃ q hq acc u₀, u₀ <+: (u₁ ++ v).take k ∧ IsDecisionLeaf oracle j t u₀ q hq acc := by
      refine ⟨D, hD, true, u₁, ?_, hl⟩
      rw [List.take_append, List.take_of_length_le hge]
      exact List.prefix_append _ _
    dsimp only [trialAsk]
    rw [dite_eq_left hex]
    obtain ⟨u₀, hpref₀, hl₀⟩ := hex.choose_spec.choose_spec.choose_spec
    have hpref_u₁ : u₀ <+: u₁ ∨ u₁ <+: u₀ := by
      have h1 : u₀ <+: (u₁ ++ v).take k := hpref₀
      have h2 : u₁ <+: (u₁ ++ v).take k := by
        rw [List.take_append, List.take_of_length_le hge]
        exact List.prefix_append _ _
      rcases le_total u₀.length u₁.length with hle | hle
      · exact Or.inl (List.prefix_of_prefix_length_le h1 h2 hle)
      · exact Or.inr (List.prefix_of_prefix_length_le h2 h1 hle)
    have hu_eq : u₀ = u₁ := by
      rcases hpref_u₁ with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hemp := isDecisionLeaf_no_proper_prefix hl₀ (hw ▸ hl)
        simpa [hemp] using hw
      · have hemp := isDecisionLeaf_no_proper_prefix hl (hw ▸ hl₀)
        simpa [hemp] using hw.symm
    subst hu_eq
    obtain ⟨hD_eq, hacc_eq⟩ := isDecisionLeaf_unique hl₀ hl
    rw [ite_eq_left hacc_eq, hD_eq, List.length_take, Nat.min_eq_left hku.le]
    have hkv : k - bitsAt W j D < (completionSchedule W j D).length := by
      rw [List.length_append, hl.1, hv] at hku
      rw [hl.1] at hge
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv, Option.getD_some,
      List.getElem_append_right (by simpa [bitsAt, hl.1] using hge)]
    rfl

/-- Along any prefix `u` of `replies (trialAsk oracle j t) ω` of length `bitsAt W j p` with no
strictly earlier decision leaf, `stageOfWord` agrees with `stageAt`. -/
theorem stageOfWord_eq_stageAt_of_sees {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) {u : List Bool} {p : ℕ}
    (hlen : u.length = bitsAt W j p)
    (hno : ∀ k < u.length, ¬ ∃ q hq acc u₁, u₁ <+: u.take k ∧ IsDecisionLeaf oracle j t u₁ q hq acc)
    {ω : Row F.dim × ℕ → Bool} (hω : ω ∈ sees (trialAsk oracle j t) u)
    {q : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) :
    stageOfWord oracle j t q hq u = stageAt oracle j t q hq ω := by
  have hreq : requests (trialAsk oracle j t) u = decisionSchedule W j p :=
    requests_trialAsk_before_leaf oracle j t hlen hno
  have hle_bits : bitsAt W j q ≤ u.length := hlen ▸ (bitsAt_strictMono W j).monotone hqp
  have hu_split : u = u.take (bitsAt W j q) ++ u.drop (bitsAt W j q) :=
    (List.take_append_drop _ _).symm
  obtain ⟨rest, hsched⟩ := decisionSchedule_prefix (W := W) (j := j) hqp
  have htake_len : (u.take (bitsAt W j q)).length = bitsAt W j q := by
    rw [List.length_take, Nat.min_eq_left hle_bits]
  have hω_take : ω ∈ sees (trialAsk oracle j t) (u.take (bitsAt W j q)) := by
    rw [mem_sees] at hω ⊢
    rw [hu_split, mem_cyl_append] at hω
    exact hω.1
  have hno_take : ∀ k < (u.take (bitsAt W j q)).length,
      ¬ ∃ q' hq' acc u₁, u₁ <+: (u.take (bitsAt W j q)).take k ∧
        IsDecisionLeaf oracle j t u₁ q' hq' acc := by
    intro k hk
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact hno k (lt_of_lt_of_le hk (by rw [htake_len]; exact hle_bits))
  have hreq_q : requests (trialAsk oracle j t) (u.take (bitsAt W j q)) = decisionSchedule W j q :=
    requests_trialAsk_before_leaf oracle j t htake_len hno_take
  have hex_u : decodeU W j q u = prefixNat (uStream ω) q := by
    unfold decodeU
    rw [← hreq_q, extract_sees _ _ _ _ hω_take, hreq_q]
    have hfn : (List.ofFn fun k : Fin ((decisionSchedule W j q).count none) => ω (none, ↑k)) =
        List.ofFn fun k : Fin ((decisionSchedule W j q).count none) => uStream ω ↑k := rfl
    rw [hfn, bitsToNat_ofFn, decisionSchedule_count_none]
  have hex_pref : decodePref W j q u = fun i => prefixNat (aStream ω i) (min (W.exponent j i) q) := by
    funext i
    unfold decodePref
    rw [← hreq_q, extract_sees _ _ _ _ hω_take, hreq_q]
    have hfn : (List.ofFn fun k : Fin ((decisionSchedule W j q).count (some i)) => ω (some i, ↑k)) =
        List.ofFn fun k : Fin ((decisionSchedule W j q).count (some i)) => aStream ω i ↑k := rfl
    rw [hfn, bitsToNat_ofFn, decisionSchedule_count_some]
  dsimp only [stageOfWord, stageAt]
  rw [hex_u, hex_pref, boxLow_eq_low, boxHigh_eq_high]

/-- Pointwise correspondence between `decisionRun` under `replies (trialAsk ...)` and
the multi-row sequential decision. -/
theorem decisionRun_stops_iff {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool)
    (P : List Bool → Trace (DecisionOut F.dim) → Prop) :
    replies (trialAsk oracle j t) ω ∈ (decisionRun oracle j t).stops P ↔
      ∃ h : decides oracle j t ω,
        let D := Nat.find h
        let u := word (replies (trialAsk oracle j t) ω) (bitsAt W j D)
        let acc := (stageAt oracle j t D (Nat.find_spec h).1 ω).getD false
        P u ⟨⟨acc, D, decodePref W j D u⟩, totalStepsOfWord oracle j t D u, 0⟩ := by
  constructor
  · rintro ⟨u, tr, hleaf, hP, hcyl⟩
    obtain ⟨hD, hl, hpref, hsteps, hprop⟩ := decisionRun_leaf_iff.mp hleaf
    have hω : ω ∈ sees (trialAsk oracle j t) u := (mem_sees u).mpr hcyl
    have hno : ∀ k < u.length, ¬ ∃ q hq acc u₁, u₁ <+: u.take k ∧
        IsDecisionLeaf oracle j t u₁ q hq acc := by
      rintro k hk ⟨q, hq, acc, u₁, ⟨w, hw⟩, hl₁⟩
      have hu : u₁ ++ (w ++ u.drop k) = u := by
        rw [← List.append_assoc, hw, List.take_append_drop]
      have hemp := isDecisionLeaf_no_proper_prefix hl₁ (hu ▸ hl)
      have : (w ++ u.drop k).length = 0 := by simp [hemp]
      simp at this; omega
    have hstage : ∀ q (hq : 1 ≤ q), q ≤ tr.output.depth →
        stageOfWord oracle j t q hq u = stageAt oracle j t q hq ω :=
      fun q hq hqp => stageOfWord_eq_stageAt_of_sees oracle j t hl.1 hno hω hq hqp
    have hdec : decides oracle j t ω := by
      refine ⟨tr.output.depth, hD, ?_⟩
      rw [← hstage _ hD le_rfl, hl.2.2]
      simp
    have hfind : Nat.find hdec = tr.output.depth := by
      refine le_antisymm (Nat.find_min' hdec ⟨hD, by rw [← hstage _ hD le_rfl, hl.2.2]; simp⟩) ?_
      by_contra! hlt
      have hspec := Nat.find_spec hdec
      have hnone := hl.2.1 (Nat.find hdec) hspec.1 hlt
      rw [hstage _ hspec.1 hlt.le] at hnone
      exact hspec.2 hnone
    have hu_eq : u = word (replies (trialAsk oracle j t) ω) (bitsAt W j (Nat.find hdec)) := by
      rw [hfind]
      refine List.ext_getElem (by simp [hl.1]) fun i hi _ => ?_
      rw [word_get]
      exact (hcyl i hi).symm
    have hacc_eq : (stageAt oracle j t (Nat.find hdec) (Nat.find_spec hdec).1 ω).getD false =
        tr.output.accept := by
      have h1 : stageAt oracle j t (Nat.find hdec) (Nat.find_spec hdec).1 ω =
          stageAt oracle j t tr.output.depth hD ω := by
        congr 1
      rw [h1, ← hstage _ hD le_rfl, hl.2.2]
      rfl
    refine ⟨hdec, ?_⟩
    dsimp only
    rw [hacc_eq, ← hu_eq, hfind]
    have htr_eq : (⟨⟨tr.output.accept, tr.output.depth, decodePref W j tr.output.depth u⟩,
        totalStepsOfWord oracle j t tr.output.depth u, 0⟩ : Trace (DecisionOut F.dim)) = tr := by
      cases tr with
      | mk out st pr =>
        cases out with
        | mk acc dep pv =>
          simp only [Trace.mk.injEq, DecisionOut.mk.injEq] at hpref hsteps hprop ⊢
          exact ⟨⟨trivial, trivial, hpref.symm⟩, hsteps.symm, hprop.symm⟩
    rwa [htr_eq]
  · rintro ⟨hdec, hP⟩
    let D := Nat.find hdec
    have hD : 1 ≤ D := (Nat.find_spec hdec).1
    let u := word (replies (trialAsk oracle j t) ω) (bitsAt W j D)
    have hu_len : u.length = bitsAt W j D := word_length _ _
    have hω : ω ∈ sees (trialAsk oracle j t) u := (mem_sees u).mpr (mem_word _ _)
    have hno : ∀ k < u.length, ¬ ∃ q hq acc u₁, u₁ <+: u.take k ∧
        IsDecisionLeaf oracle j t u₁ q hq acc := by
      -- Prove by strong induction on k that no proper prefix of u is a decision leaf
      intro k hk
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rintro ⟨q, hq, acc, u₁, ⟨w, hw⟩, hl₁⟩
        have hu₁_lt : u₁.length < u.length := by
          have : u₁.length ≤ (u.take k).length := by rw [← hw, List.length_append]; omega
          have : (u.take k).length ≤ k := List.length_take_le k u
          omega
        have hq_lt : q < D := (bitsAt_strictMono W j).lt_iff_lt.mp (by rw [← hl₁.1, ← hu_len]; exact hu₁_lt)
        have hno₁ : ∀ k' < u₁.length, ¬ ∃ q' hq' acc' u₀, u₀ <+: u₁.take k' ∧
            IsDecisionLeaf oracle j t u₀ q' hq' acc' := by
          intro k' hk'
          have hk'_lt : k' < k := by
            have : u₁.length ≤ k := by
              have h1 : u₁.length ≤ (u.take k).length := by rw [← hw, List.length_append]; omega
              exact h1.trans (List.length_take_le k u)
            omega
          have htake_eq : u₁.take k' = u.take k' := by
            have h1 : (u.take k).take k' = u.take k' := by rw [List.take_take, Nat.min_eq_left hk'_lt.le]
            rw [← h1, ← hw, List.take_append_of_le_length hk'.le]
          rw [htake_eq]
          exact ih k' hk'_lt (lt_trans hk'_lt hk)
        have hω₁ : ω ∈ sees (trialAsk oracle j t) u₁ := by
          rw [mem_sees] at hω ⊢
          have hpref : u₁ <+: u := ⟨w ++ u.drop k, by rw [← List.append_assoc, hw, List.take_append_drop]⟩
          obtain ⟨r, hr⟩ := hpref
          rw [← hr, mem_cyl_append] at hω
          exact hω.1
        have hst := stageOfWord_eq_stageAt_of_sees oracle j t hl₁.1 hno₁ hω₁ hq le_rfl
        rw [hl₁.2.2] at hst
        have hmin := Nat.find_min hdec hq_lt
        exact hmin ⟨hq, by rw [← hst]; simp⟩
    have hstage : ∀ q (hq : 1 ≤ q), q ≤ D →
        stageOfWord oracle j t q hq u = stageAt oracle j t q hq ω :=
      fun q hq hqp => stageOfWord_eq_stageAt_of_sees oracle j t hu_len hno hω hq hqp
    have hspec := Nat.find_spec hdec
    cases hval : stageAt oracle j t D hD ω with
    | none => exact absurd hval hspec.2
    | some acc =>
      have hl : IsDecisionLeaf oracle j t u D hD acc := by
        refine ⟨hu_len, fun q hq hqD => ?_, by rw [hstage D hD le_rfl, hval]⟩
        rw [hstage q hq hqD.le]
        by_contra hne
        exact Nat.find_min hdec hqD ⟨hq, hne⟩
      refine ⟨u, ⟨⟨acc, D, decodePref W j D u⟩, totalStepsOfWord oracle j t D u, 0⟩,
        decisionRun_leaf_iff.mpr ⟨hD, hl, rfl, rfl, rfl⟩, ?_, mem_word _ _⟩
      simpa [D, u, hval] using hP

/-- Almost sure termination of `decisionRun`. -/
theorem decisionRun_halts {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (decisionRun oracle j t).mass (fun _ _ => True) = 1 := by
  rw [← (decisionRun oracle j t).rows_stops (trialAsk oracle j t)]
  have heq : {ω | replies (trialAsk oracle j t) ω ∈ (decisionRun oracle j t).stops fun _ _ => True} =
      {ω | decides oracle j t ω} := by
    ext ω
    simp [decisionRun_stops_iff]
  rw [heq]
  have hcompl : ({ω | decides oracle j t ω} : Set _)ᶜ = {ω | ¬ decides oracle j t ω} := rfl
  have hm : MeasurableSet {ω | decides oracle j t ω} := by
    rw [← heq]
    exact measurable_replies _ ((decisionRun oracle j t).measurableSet_stops _)
  exact (prob_compl_eq_zero_iff hm).mp (by rw [hcompl]; exact ae_decides hy hW hG hSpec j t)

theorem decisionRun_mean_one {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (decisionRun oracle j t).mean (fun _ _ => 1) 1 := by
  rw [Run.mean_one_iff, Run.diverges, decisionRun_halts hy hW hG hSpec j t, tsub_self]

/-- Tail bound on the single-stream `decisionRun`: `Pr(D > p | j, t) ≤ (2d + 3) 2^(-p)`. -/
theorem decisionRun_tail {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    (decisionRun oracle j t).mass (fun _ tr => p < tr.output.depth) ≤
      (tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
  rw [← (decisionRun oracle j t).rows_stops (trialAsk oracle j t)]
  have hsub : {ω | replies (trialAsk oracle j t) ω ∈
      (decisionRun oracle j t).stops fun _ tr => p < tr.output.depth} ⊆
      {ω | (p : ℕ∞) < rounds oracle j t ω} := by
    intro ω hω
    obtain ⟨hdec, hlt⟩ := (decisionRun_stops_iff oracle j t ω _).mp hω
    classical
    have hdec' : ∃ p, ∃ hp : 1 ≤ p, stageAt oracle j t p hp ω ≠ none := hdec
    simp only [mem_ofPred_eq, rounds]
    rw [dite_eq_left hdec']
    exact_mod_cast hlt
  exact (measure_mono hsub).trans (rounds_tail hy hW hG hSpec j t p)

/-- Tail bound capped at 1 on `decisionRun`. -/
theorem decisionRun_tail_min {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) :
    (decisionRun oracle j t).mass (fun _ tr => p < tr.output.depth) ≤
      min 1 ((tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p) :=
  le_min (Run.mass_le_one _ _) (decisionRun_tail hy hW hG hSpec j t p)

/-- Section 14.7 on `decisionRun`: probability of executing round `p ≥ 1`. -/
theorem decisionRun_ge_tail {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) {p : ℕ} (hp : 1 ≤ p) :
    (decisionRun oracle j t).mass (fun _ tr => p ≤ tr.output.depth) ≤
      min 1 ((tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (p - 1)) := by
  have heq : (fun (_ : List Bool) (tr : Trace (DecisionOut F.dim)) => p ≤ tr.output.depth) =
      fun _ tr => p - 1 < tr.output.depth := by
    funext _ tr; exact propext (by omega)
  rw [heq]
  exact decisionRun_tail_min hy hW hG hSpec j t (p - 1)

/-- Section 14.4: general moment identity `E[g(D)] = ∑_{p≥0} (g(p+1) - g(p)) Pr(D > p)`
for any monotone `g : ℕ → ℝ≥0∞` with `g 0 = 0`. -/
theorem decisionRun_moment {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (g : ℕ → ℝ≥0∞) (hg0 : g 0 = 0) (hg : Monotone g) :
    (decisionRun oracle j t).weight (fun _ tr => g tr.output.depth) =
      ∑' p : ℕ, (g (p + 1) - g p) * (decisionRun oracle j t).mass (fun _ tr => p < tr.output.depth) := by
  have htel : ∀ n : ℕ, g n = ∑' p : ℕ, if p < n then g (p + 1) - g p else 0 := by
    intro n
    rw [tsum_eq_sum (s := Finset.range n) fun p hp => ite_eq_right (by simpa using hp)]
    rw [Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_range.mp hp)]
    induction n with
    | zero => simpa using hg0
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, add_tsub_cancel_of_le (hg (Nat.le_succ n))]
  classical
  have hmass : ∀ p : ℕ, (g (p + 1) - g p) *
      (decisionRun oracle j t).mass (fun _ tr => p < tr.output.depth) =
      ∑' u, ((decisionRun oracle j t).leaf u).elim 0 fun tr =>
        (if p < tr.output.depth then g (p + 1) - g p else 0) * 2⁻¹ ^ u.length := by
    intro p
    rw [Run.mass, Run.weight, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    cases (decisionRun oracle j t).leaf u with
    | none => simp
    | some tr =>
      simp only [Option.elim_some]
      split_ifs <;> simp
  simp_rw [hmass]
  rw [tsum_comm]
  unfold Run.weight
  refine tsum_congr fun u => ?_
  cases (decisionRun oracle j t).leaf u with
  | none => simp
  | some tr =>
    simp only [Option.elim_some]
    rw [htel tr.output.depth, ENNReal.tsum_mul_right]

/-- Section 14.4: uniform bound on expected decision rounds `E[D | j, t] ≤ 2 C_D = 2(2d + 3)`. -/
theorem decisionRun_expected_rounds_le {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (decisionRun oracle j t).weight (fun _ tr => (tr.output.depth : ℝ≥0∞)) ≤
      2 * (tailConst F.dim : ℝ≥0∞) := by
  have hmom := decisionRun_moment oracle j t (fun n => (n : ℝ≥0∞)) Nat.cast_zero
    (fun _ _ h => Nat.cast_le.mpr h)
  have hsub : ∀ p : ℕ, ((p + 1 : ℕ) : ℝ≥0∞) - (p : ℝ≥0∞) = 1 := fun p => by
    rw [Nat.cast_add, Nat.cast_one, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top p)]
  simp_rw [hsub, one_mul] at hmom
  rw [hmom]
  calc ∑' p : ℕ, (decisionRun oracle j t).mass (fun _ tr => p < tr.output.depth)
      ≤ ∑' p : ℕ, (tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p :=
        tsum_le_tsum fun p => decisionRun_tail hy hW hG hSpec j t p
    _ = (tailConst F.dim : ℝ≥0∞) * ∑' p : ℕ, (2⁻¹ : ℝ≥0∞) ^ p := ENNReal.tsum_mul_left
    _ = (tailConst F.dim : ℝ≥0∞) * (1 - 2⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = 2 * (tailConst F.dim : ℝ≥0∞) := by
        rw [ENNReal.one_sub_inv_two, inv_inv, mul_comm]

/-- Section 14.4: uniform bound on expected decision bits `E[B_dec | j, t] ≤ 2(d + 1)(2d + 3)`. -/
theorem decisionRun_expected_bits_le {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      (F.dim + 1 : ℝ≥0∞) * (2 * (tailConst F.dim : ℝ≥0∞)) := by
  calc (decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞))
      ≤ (decisionRun oracle j t).weight (fun _ tr => (tr.output.depth : ℝ≥0∞) * (F.dim + 1 : ℝ≥0∞)) := by
        refine Run.weight_mono _ fun u tr h => ?_
        have hle := (decisionRun_bits_le h).2
        have hcast : (u.length : ℝ≥0∞) ≤ (((F.dim + 1) * tr.output.depth : ℕ) : ℝ≥0∞) :=
          Nat.cast_le.mpr hle
        simpa [Nat.cast_mul, Nat.cast_add, mul_comm] using hcast
    _ = (decisionRun oracle j t).weight (fun _ tr => (tr.output.depth : ℝ≥0∞)) * (F.dim + 1 : ℝ≥0∞) :=
        Run.weight_mul _ _ _
    _ ≤ (2 * (tailConst F.dim : ℝ≥0∞)) * (F.dim + 1 : ℝ≥0∞) :=
        mul_le_mul_left (decisionRun_expected_rounds_le hy hW hG hSpec j t) _
    _ = (F.dim + 1 : ℝ≥0∞) * (2 * (tailConst F.dim : ℝ≥0∞)) := mul_comm _ _

/-- Real-valued `Run.mean` form of the expected decision bits bound. -/
theorem decisionRun_expected_bits_mean {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    ∃ E : ℝ, (decisionRun oracle j t).mean (fun u _ => (u.length : ℝ)) E ∧
      E ≤ 2 * (F.dim + 1 : ℝ) * (tailConst F.dim : ℝ) := by
  have hle := decisionRun_expected_bits_le hy hW hG hSpec j t
  have hfin : (decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hle
  refine ⟨((decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞))).toReal, ?_, ?_⟩
  · rw [Run.mean_iff _ fun _ _ => Nat.cast_nonneg _]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    rw [ENNReal.ofReal_toReal hfin]
    refine Run.weight_congr _ fun u _ _ => by simp
  · have hbound_eq : (F.dim + 1 : ℝ≥0∞) * (2 * (tailConst F.dim : ℝ≥0∞)) =
        ENNReal.ofReal (2 * (F.dim + 1 : ℝ) * (tailConst F.dim : ℝ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      ring
    rw [hbound_eq] at hle
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle)

/-- Pointwise correspondence for `trialRun`: on any deciding `ω`, `trialRun` stops with
`some (fullAddress W j ω)` if accepted and `none` if rejected. -/
theorem trialRun_stops_iff {W : Widths G} (oracle : Corner W → IntervalResult)
    (j : Fin G.count) (t : Point F.dim) (ω : Row F.dim × ℕ → Bool)
    (P : List Bool → Trace (Option (W.Address j)) → Prop) :
    replies (trialAsk oracle j t) ω ∈ (trialRun oracle j t).stops P ↔
      ∃ h : decides oracle j t ω,
        let D := Nat.find h
        let u₁ := word (replies (trialAsk oracle j t) ω) (bitsAt W j D)
        let st := totalStepsOfWord oracle j t D u₁
        match stageAt oracle j t D (Nat.find_spec h).1 ω with
        | some true =>
            let w := word (replies (trialAsk oracle j t) ω)
              (bitsAt W j D + (completionSchedule W j D).length)
            P w ⟨some (fullAddress W j ω), st, 0⟩
        | _ => P u₁ ⟨none, st, 0⟩ := by
  let s := replies (trialAsk oracle j t) ω
  have hdec_iff := decisionRun_stops_iff oracle j t ω
  constructor
  · rintro ⟨w, tr, hleaf, hP, hcyl⟩
    obtain ⟨u₁, v, tr₁, tr₂, rfl, hl₁, hl₂, rfl⟩ := (decisionRun oracle j t).bind_leaf.mp hleaf
    have hcyl₁ : s ∈ cyl u₁ := (mem_cyl_append.mp hcyl).1
    have hst_dec : s ∈ (decisionRun oracle j t).stops (fun u tr => u = u₁ ∧ tr = tr₁) :=
      ⟨u₁, tr₁, hl₁, ⟨rfl, rfl⟩, hcyl₁⟩
    obtain ⟨hdec, hu₁_eq, htr₁_eq⟩ := (hdec_iff _).mp hst_dec
    let D := Nat.find hdec
    have hD : 1 ≤ D := (Nat.find_spec hdec).1
    have hspec := Nat.find_spec hdec
    obtain ⟨hD₁, hl_leaf, hpref₁, hsteps₁, hprop₁⟩ := decisionRun_leaf_iff.mp hl₁
    have hdep_eq : tr₁.output.depth = D := by
      have := congrArg (fun x : Trace (DecisionOut F.dim) => x.output.depth) htr₁_eq
      simpa [D] using this.symm
    cases hval : stageAt oracle j t D hD ω with
    | none => exact absurd hval hspec.2
    | some acc =>
      have hacc_eq : tr₁.output.accept = acc := by
        have := congrArg (fun x : Trace (DecisionOut F.dim) => x.output.accept) htr₁_eq
        simpa [D, hval] using this.symm
      have hst_eq : tr₁.steps = totalStepsOfWord oracle j t D (word s (bitsAt W j D)) := by
        have := congrArg Trace.steps htr₁_eq
        simpa [D, s] using this.symm
      have hpr_eq : tr₁.proposals = 0 := hprop₁
      refine ⟨hdec, ?_⟩
      dsimp only
      rw [hval]
      cases acc with
      | false =>
        cases hout : tr₁.output with
        | mk acc' dep' pv' =>
          simp only [hout] at hacc_eq hdep_eq
          subst hacc_eq; subst hdep_eq
          simp only [complete, hout] at hl₂
          split_ifs at hl₂ with hv
          cases hl₂
          subst hv
          simpa [s, D, hu₁_eq, hst_eq, hpr_eq] using hP
      | true =>
        cases hout : tr₁.output with
        | mk acc' dep' pv' =>
          simp only [hout] at hacc_eq hdep_eq
          subst hacc_eq; subst hdep_eq
          simp only [complete, hout] at hl₂
          split_ifs at hl₂ with hv
          cases hl₂
          have hl_true : IsDecisionLeaf oracle j t u₁ D hD true := by
            simpa [hout] using hl_leaf
          have hreq := requests_trialAsk_accept oracle j t hl_true hv
          have hω_w : ω ∈ sees (trialAsk oracle j t) (u₁ ++ v) := (mem_sees _).mpr hcyl
          have hw_eq : u₁ ++ v = word s (bitsAt W j D + (completionSchedule W j D).length) := by
            refine List.ext_getElem (by simp [hl_true.1, hv]) fun k hk _ => ?_
            rw [word_get]
            exact (hcyl k hk).symm
          have ha_eq : completeAddress W j D pv' v hv = fullAddress W j ω := by
            funext i
            apply Fin.ext
            dsimp only [completeAddress, fullAddress]
            have hpv_eq : pv' i = decodePref W j D u₁ i := by
              have := congrFun hpref₁ i; simpa [hout] using this
            have hmod : pv' i % 2 ^ min (W.exponent j i) D = pv' i :=
              Nat.mod_eq_of_lt (hpv_eq ▸ decodePref_lt W j D u₁ hl_true.1.ge i)
            rw [hmod, hpv_eq]
            unfold decodePref
            rw [List.take_of_length_le hl_true.1.le]
            have hsuf_len : (extract (completionSchedule W j D) v (some i)).length =
                W.exponent j i - D := by
              rw [extract_length _ hv.symm, completionSchedule_count_some]
            rw [← hsuf_len, ← bitsToNat_append,
              ← extract_append (some i) (by simp [bitsAt, hl_true.1]),
              ← hreq, extract_sees _ _ _ _ hω_w, hreq]
            have hfn : (List.ofFn fun k : Fin ((decisionSchedule W j D ++ completionSchedule W j D).count (some i)) =>
                ω (some i, ↑k)) =
                List.ofFn fun k : Fin ((decisionSchedule W j D ++ completionSchedule W j D).count (some i)) =>
                aStream ω i ↑k := rfl
            rw [hfn, bitsToNat_ofFn,
              List.count_append, decisionSchedule_count_some, completionSchedule_count_some]
            have hsum : min (W.exponent j i) D + (W.exponent j i - D) = W.exponent j i := by omega
            rw [hsum]
          simpa [s, D, hw_eq, hst_eq, hpr_eq, ha_eq] using hP
  · rintro ⟨hdec, hP⟩
    let D := Nat.find hdec
    have hD : 1 ≤ D := (Nat.find_spec hdec).1
    have hspec := Nat.find_spec hdec
    let u₁ := word s (bitsAt W j D)
    have hst_dec : s ∈ (decisionRun oracle j t).stops (fun u tr =>
        u = u₁ ∧ tr = ⟨⟨(stageAt oracle j t D hD ω).getD false, D, decodePref W j D u₁⟩,
          totalStepsOfWord oracle j t D u₁, 0⟩) :=
      (hdec_iff _).mpr ⟨hdec, rfl, rfl⟩
    obtain ⟨u, tr₁, hl₁, ⟨rfl, rfl⟩, hcyl₁⟩ := hst_dec
    cases hval : stageAt oracle j t D hD ω with
    | none => exact absurd hval hspec.2
    | some acc =>
      cases acc with
      | false =>
        have hl₂ : (complete W j ⟨(stageAt oracle j t D hD ω).getD false, D,
            decodePref W j D u₁⟩).leaf [] = some ⟨none, 0, 0⟩ := by
          simp [complete, hval]
        refine ⟨u₁ ++ [], ⟨none, totalStepsOfWord oracle j t D u₁ + 0, 0 + 0⟩,
          (decisionRun oracle j t).bind_leaf.mpr ⟨u₁, [], _, _, rfl, hl₁, hl₂, rfl⟩, ?_, ?_⟩
        · simpa [D, u₁, hval] using hP
        · simpa using hcyl₁
      | true =>
        let Lc := (completionSchedule W j D).length
        let v := word (shift (bitsAt W j D) s) Lc
        have hv : v.length = Lc := word_length _ _
        have hcyl_w : s ∈ cyl (u₁ ++ v) := by
          rw [mem_cyl_append]
          exact ⟨hcyl₁, by rw [word_length]; exact mem_word _ _⟩
        have hw_eq : u₁ ++ v = word s (bitsAt W j D + Lc) := by
          refine List.ext_getElem (by simp [u₁, v, Lc]) fun k hk _ => ?_
          rw [word_get]
          exact (hcyl_w k hk).symm
        obtain ⟨_, hl_leaf, _, _, _⟩ := decisionRun_leaf_iff.mp hl₁
        have hl_true : IsDecisionLeaf oracle j t u₁ D hD true := by
          simpa [hval] using hl_leaf
        have hreq := requests_trialAsk_accept oracle j t hl_true hv
        have hω_w : ω ∈ sees (trialAsk oracle j t) (u₁ ++ v) := (mem_sees _).mpr hcyl_w
        have ha_eq : completeAddress W j D (decodePref W j D u₁) v hv = fullAddress W j ω := by
          funext i
          apply Fin.ext
          dsimp only [completeAddress, fullAddress]
          have hmod : decodePref W j D u₁ i % 2 ^ min (W.exponent j i) D = decodePref W j D u₁ i :=
            Nat.mod_eq_of_lt (decodePref_lt W j D u₁ hl_true.1.ge i)
          rw [hmod]
          unfold decodePref
          rw [List.take_of_length_le hl_true.1.le]
          have hsuf_len : (extract (completionSchedule W j D) v (some i)).length =
              W.exponent j i - D := by
            rw [extract_length _ hv.symm, completionSchedule_count_some]
          rw [← hsuf_len, ← bitsToNat_append,
            ← extract_append (some i) (by simp [bitsAt, hl_true.1]),
            ← hreq, extract_sees _ _ _ _ hω_w, hreq]
          have hfn : (List.ofFn fun k : Fin ((decisionSchedule W j D ++ completionSchedule W j D).count (some i)) =>
              ω (some i, ↑k)) =
              List.ofFn fun k : Fin ((decisionSchedule W j D ++ completionSchedule W j D).count (some i)) =>
              aStream ω i ↑k := rfl
          rw [hfn, bitsToNat_ofFn,
            List.count_append, decisionSchedule_count_some, completionSchedule_count_some]
          have hsum : min (W.exponent j i) D + (W.exponent j i - D) = W.exponent j i := by omega
          rw [hsum]
        have hl₂ : (complete W j ⟨(stageAt oracle j t D hD ω).getD false, D,
            decodePref W j D u₁⟩).leaf v = some ⟨some (fullAddress W j ω), 0, 0⟩ := by
          simp only [complete, hval, Option.getD_some]
          rw [dite_eq_left hv, ha_eq]
        refine ⟨u₁ ++ v, ⟨some (fullAddress W j ω), totalStepsOfWord oracle j t D u₁ + 0, 0 + 0⟩,
          (decisionRun oracle j t).bind_leaf.mpr ⟨u₁, v, _, _, rfl, hl₁, hl₂, rfl⟩, ?_, hcyl_w⟩
        simpa [D, u₁, Lc, hw_eq, hval] using hP

/-- Almost sure termination of `trialRun`. -/
theorem trialRun_halts {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (trialRun oracle j t).mass (fun _ _ => True) = 1 := by
  rw [← (trialRun oracle j t).rows_stops (trialAsk oracle j t)]
  have heq : {ω | replies (trialAsk oracle j t) ω ∈ (trialRun oracle j t).stops fun _ _ => True} =
      {ω | decides oracle j t ω} := by
    ext ω
    constructor
    · intro h; obtain ⟨hdec, _⟩ := (trialRun_stops_iff oracle j t ω _).mp h; exact hdec
    · intro hdec
      refine (trialRun_stops_iff oracle j t ω _).mpr ⟨hdec, ?_⟩
      dsimp only
      cases stageAt oracle j t (Nat.find hdec) (Nat.find_spec hdec).1 ω with
      | none => trivial
      | some b => cases b <;> trivial
  rw [heq]
  have hm : MeasurableSet {ω | decides oracle j t ω} := by
    rw [← heq]
    exact measurable_replies _ ((trialRun oracle j t).measurableSet_stops _)
  exact (prob_compl_eq_zero_iff hm).mp (ae_decides hy hW hG hSpec j t)

theorem trialRun_mean_one {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (trialRun oracle j t).mean (fun _ _ => 1) 1 := by
  rw [Run.mean_one_iff, Run.diverges, trialRun_halts hy hW hG hSpec j t, tsub_self]

/-- Exact output law of `trialRun` at every address `a`, matching the ideal trial (Section 14.5). -/
theorem trialRun_law_some {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (a : W.Address j) :
    (trialRun oracle j t).mass (fun _ tr => tr.output = some a) =
      (W.volume j : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (trueThreshold W w y j (W.tuple j t fun i => a i)) := by
  rw [← (trialRun oracle j t).rows_stops (trialAsk oracle j t), ← rows_idealAccept_address hW j t a]
  let S₁ : Set (Row F.dim × ℕ → Bool) :=
    {ω | replies (trialAsk oracle j t) ω ∈ (trialRun oracle j t).stops fun _ tr => tr.output = some a}
  let S₂ : Set (Row F.dim × ℕ → Bool) :=
    {ω | fullAddress W j ω = a ∧ idealAccept W w y j t ω}
  have h12 : S₁ \ S₂ ⊆ tieEvent W w y j t := by
    rintro ω ⟨h₁, h₂⟩
    by_contra hne
    obtain ⟨hdec, hmatch⟩ := (trialRun_stops_iff oracle j t ω _).mp h₁
    dsimp only at hmatch
    have hD := (Nat.find_spec hdec).1
    cases hval : stageAt oracle j t (Nat.find hdec) hD ω with
    | none => exact absurd hval (Nat.find_spec hdec).2
    | some acc =>
      cases acc with
      | false => simp [hval] at hmatch
      | true =>
        simp only [hval, Option.some.injEq] at hmatch
        exact h₂ ⟨hmatch, (stageAt_sound hy hW hG hSpec j t _ _ ω).1 hval⟩
  have h21 : S₂ \ S₁ ⊆ tieEvent W w y j t := by
    rintro ω ⟨⟨ha, hacc⟩, h₁⟩
    by_contra hne
    have hdec := decides_of_ne_tie hy hW hG hSpec j t hne
    have hD := (Nat.find_spec hdec).1
    cases hval : stageAt oracle j t (Nat.find hdec) hD ω with
    | none => exact absurd hval (Nat.find_spec hdec).2
    | some acc =>
      cases acc with
      | false => exact (stageAt_sound hy hW hG hSpec j t _ _ ω).2 hval hacc
      | true =>
        exact h₁ ((trialRun_stops_iff oracle j t ω _).mpr ⟨hdec, by simpa [hval] using ha⟩)
  have hle1 : rows (Row F.dim) S₁ ≤ rows (Row F.dim) S₂ := by
    calc rows (Row F.dim) S₁
        ≤ rows (Row F.dim) (S₂ ∪ (S₁ \ S₂)) := measure_mono fun ω h => by
          by_cases h₂ : ω ∈ S₂
          · exact Or.inl h₂
          · exact Or.inr ⟨h, h₂⟩
      _ ≤ rows (Row F.dim) S₂ + rows (Row F.dim) (S₁ \ S₂) := measure_union_le _ _
      _ = rows (Row F.dim) S₂ := by
          rw [measure_mono_null h12 (rows_tieEvent_eq_zero W w y j t), add_zero]
  have hle2 : rows (Row F.dim) S₂ ≤ rows (Row F.dim) S₁ := by
    calc rows (Row F.dim) S₂
        ≤ rows (Row F.dim) (S₁ ∪ (S₂ \ S₁)) := measure_mono fun ω h => by
          by_cases h₁ : ω ∈ S₁
          · exact Or.inl h₁
          · exact Or.inr ⟨h, h₁⟩
      _ ≤ rows (Row F.dim) S₁ + rows (Row F.dim) (S₂ \ S₁) := measure_union_le _ _
      _ = rows (Row F.dim) S₁ := by
          rw [measure_mono_null h21 (rows_tieEvent_eq_zero W w y j t), add_zero]
  exact le_antisymm hle1 hle2

/-- Exact rejection probability of `trialRun` conditional on `(j, t)`. -/
theorem trialRun_law_none {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (trialRun oracle j t).mass (fun _ tr => tr.output = none) =
      1 - ENNReal.ofReal (𝔼 a : W.Address j, trueThreshold W w y j (W.tuple j t fun i => a i)) := by
  have haccept : (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) =
      ENNReal.ofReal (𝔼 a : W.Address j, trueThreshold W w y j (W.tuple j t fun i => a i)) := by
    classical
    have hsplit : (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) =
        ∑ a : W.Address j, (trialRun oracle j t).mass (fun _ tr => tr.output = some a) := by
      have hsum_tsum : ∀ (s : Finset (W.Address j)) (f : W.Address j → List Bool → ℝ≥0∞),
          ∑ a ∈ s, ∑' u, f a u = ∑' u, ∑ a ∈ s, f a u := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, ← tsum_add]
          refine tsum_congr fun u => (Finset.sum_insert (f := fun x => f x u) ha).symm
      simp only [Run.mass, Run.weight]
      rw [hsum_tsum]
      refine tsum_congr fun u => ?_
      cases (trialRun oracle j t).leaf u with
      | none => simp
      | some tr =>
        simp only [Option.elim_some]
        cases tr with
        | mk out st pr =>
          cases out with
          | none => simp
          | some a => simp
    rw [hsplit, Finset.sum_congr rfl fun a _ => trialRun_law_some hy hW hG hSpec j t a,
      ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, card_address]
    have hvol : (0 : ℝ) < W.volume j := by exact_mod_cast W.volume_pos j
    rw [ENNReal.ofReal_div_of_pos hvol, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm,
      ENNReal.ofReal_sum_of_nonneg fun a _ => trueThreshold_nonneg W w y j _]
  have hsum : (trialRun oracle j t).mass (fun _ tr => tr.output = none) +
      (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) = 1 := by
    classical
    rw [← trialRun_halts hy hW hG hSpec j t, Run.mass, Run.mass, Run.mass, ← Run.weight_add]
    refine Run.weight_congr _ fun u tr _ => ?_
    cases tr.output <;> simp
  rw [← haccept]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)) hsum

/-- Rejecting leaves of `trialRun` read zero completion bits; accepting leaves read
`D + ∑ i, W.exponent j i` total bits (at most `(d + 1) D + ∑ i, W.exponent j i`). -/
theorem trialRun_leaf_bits {W : Widths G} {oracle : Corner W → IntervalResult}
    {j : Fin G.count} {t : Point F.dim} {w : List Bool} {tr : Trace (Option (W.Address j))}
    (h : (trialRun oracle j t).leaf w = some tr) :
    ∃ u₁ v tr₁, w = u₁ ++ v ∧ (decisionRun oracle j t).leaf u₁ = some tr₁ ∧
      u₁.length ≤ (F.dim + 1) * tr₁.output.depth ∧
      (tr.output = none → v = [] ∧ w.length ≤ (F.dim + 1) * tr₁.output.depth) ∧
      (tr.output.isSome →
        v.length = ∑ i : Fin F.dim, (W.exponent j i - tr₁.output.depth) ∧
        v.length ≤ ∑ i : Fin F.dim, W.exponent j i ∧
        w.length = tr₁.output.depth + ∑ i : Fin F.dim, W.exponent j i) := by
  obtain ⟨u₁, v, tr₁, tr₂, rfl, hl₁, hl₂, rfl⟩ := (decisionRun oracle j t).bind_leaf.mp h
  have hbits := decisionRun_bits_le hl₁
  refine ⟨u₁, v, tr₁, rfl, hl₁, hbits.2, ?_, ?_⟩
  · intro hnone
    cases hout : tr₁.output with
    | mk acc D pref =>
      cases acc with
      | false =>
        simp only [complete, hout] at hl₂
        split_ifs at hl₂ with hv
        subst hv
        exact ⟨rfl, by rw [hout] at hbits; simpa using hbits.2⟩
      | true =>
        simp only [complete, hout] at hl₂
        split_ifs at hl₂ with hv
        cases hl₂
        simp at hnone
  · intro hsome
    cases hout : tr₁.output with
    | mk acc D pref =>
      cases acc with
      | false =>
        simp only [complete, hout] at hl₂
        split_ifs at hl₂ with hv
        cases hl₂
        simp at hsome
      | true =>
        simp only [complete, hout] at hl₂
        split_ifs at hl₂ with hv
        cases hl₂
        have hlen_v : v.length = ∑ i : Fin F.dim, (W.exponent j i - D) :=
          hv.trans (completionSchedule_length W j D)
        refine ⟨hlen_v, hlen_v ▸ Finset.sum_le_sum fun i _ => Nat.sub_le _ _, ?_⟩
        rw [List.length_append, hbits.1, hout, hv, total_bits_accepted]

/-- Expected bits of `trialRun` (decision + acceptance-only completion):
at most `2(d+1)(2d+3) + Pr(accept | j, t) * log₂ V_j` (Section 14.11). -/
theorem trialRun_expected_bits_le {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (trialRun oracle j t).weight (fun w _ => (w.length : ℝ≥0∞)) ≤
      (F.dim + 1 : ℝ≥0∞) * (2 * (tailConst F.dim : ℝ≥0∞)) +
        (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) *
          (∑ i : Fin F.dim, (W.exponent j i : ℝ≥0∞)) := by
  classical
  have hcomplete_mass : ∀ out : DecisionOut F.dim,
      (complete W j out).mass (fun _ _ => True) = 1 := by
    rintro ⟨acc, D, pref⟩
    rw [← Run.bits_stops]
    have huniv : (complete W j ⟨acc, D, pref⟩).stops (fun _ _ => True) = Set.univ := by
      ext s
      simp only [mem_univ, iff_true]
      cases acc with
      | false =>
        exact ⟨[], ⟨none, 0, 0⟩, by simp [complete], trivial, by simp⟩
      | true =>
        let L := (completionSchedule W j D).length
        have hlen : (word s L).length = L := word_length s L
        have hleaf : ∃ tr, (complete W j ⟨true, D, pref⟩).leaf (word s L) = some tr := by
          simp only [complete]
          rw [dite_eq_left hlen]
          exact ⟨_, rfl⟩
        obtain ⟨tr, htr⟩ := hleaf
        exact ⟨word s L, tr, htr, trivial, mem_word s L⟩
    rw [huniv, measure_univ]
  have hcomplete_some : ∀ out : DecisionOut F.dim,
      (complete W j out).mass (fun _ tr => tr.output.isSome) =
        if out.accept then 1 else 0 := by
    rintro ⟨acc, D, pref⟩
    cases acc with
    | false =>
      rw [Run.mass, Run.weight_of_nil _ (t := ⟨none, 0, 0⟩) (by simp [complete])]
      simp
    | true =>
      rw [ite_eq_left rfl, ← hcomplete_mass ⟨true, D, pref⟩, Run.mass, Run.mass]
      refine Run.weight_congr _ fun v tr hv => ?_
      simp only [complete] at hv
      split_ifs at hv
      cases hv
      simp
  have hacc_eq : (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) =
      (decisionRun oracle j t).mass (fun _ tr₁ => tr₁.output.accept) := by
    rw [trialRun, Run.mass, Run.weight_bind, Run.mass]
    refine Run.weight_congr _ fun u tr₁ _ => ?_
    have h := hcomplete_some tr₁.output
    rw [Run.mass] at h
    convert h
  let S : ℝ≥0∞ := ∑ i : Fin F.dim, (W.exponent j i : ℝ≥0∞)
  have hinner : ∀ u (tr₁ : Trace (DecisionOut F.dim)),
      (complete W j tr₁.output).weight (fun v _ => ((u ++ v).length : ℝ≥0∞)) ≤
        (u.length : ℝ≥0∞) + (if tr₁.output.accept then 1 else 0) * S := by
    intro u tr₁
    have hsplit : (complete W j tr₁.output).weight (fun v _ => ((u ++ v).length : ℝ≥0∞)) =
        (complete W j tr₁.output).weight (fun _ _ => (u.length : ℝ≥0∞)) +
          (complete W j tr₁.output).weight (fun v _ => (v.length : ℝ≥0∞)) := by
      rw [← Run.weight_add]
      refine Run.weight_congr _ fun v _ _ => ?_
      simp [List.length_append, Nat.cast_add]
    rw [hsplit]
    have h1 : (complete W j tr₁.output).weight (fun _ _ => (u.length : ℝ≥0∞)) = (u.length : ℝ≥0∞) := by
      have hmul := Run.weight_mul (complete W j tr₁.output) (u.length : ℝ≥0∞) (fun _ _ => (1 : ℝ≥0∞))
      simp only [one_mul] at hmul
      rw [hmul]
      have hm := hcomplete_mass tr₁.output
      simp only [Run.mass, ite_true] at hm
      rw [hm, one_mul]
    have h2 : (complete W j tr₁.output).weight (fun v _ => (v.length : ℝ≥0∞)) ≤
        (if tr₁.output.accept then 1 else 0) * S := by
      cases hout : tr₁.output with
      | mk acc D pref =>
        cases acc with
        | false =>
          rw [Run.weight_of_nil _ (t := ⟨none, 0, 0⟩) (by simp [complete])]
          simp
        | true =>
          simp only [ite_true, one_mul]
          calc (complete W j ⟨true, D, pref⟩).weight (fun v _ => (v.length : ℝ≥0∞))
              ≤ (complete W j ⟨true, D, pref⟩).weight (fun _ _ => 1 * S) := by
                refine Run.weight_mono _ fun v tr₂ hv => ?_
                simp only [complete] at hv
                split_ifs at hv with hlen
                rw [one_mul, hlen, completionSchedule_length, Nat.cast_sum]
                exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (Nat.sub_le _ _)
            _ = (complete W j ⟨true, D, pref⟩).weight (fun _ _ => 1) * S := Run.weight_mul _ _ _
            _ = S := by
                have hm := hcomplete_mass ⟨true, D, pref⟩
                simp only [Run.mass, ite_true] at hm
                rw [hm, one_mul]
    rw [h1]
    exact add_le_add le_rfl h2
  calc (trialRun oracle j t).weight (fun w _ => (w.length : ℝ≥0∞))
      = (decisionRun oracle j t).weight (fun u tr₁ =>
          (complete W j tr₁.output).weight fun v _ => ((u ++ v).length : ℝ≥0∞)) := by
        rw [trialRun, Run.weight_bind]
    _ ≤ (decisionRun oracle j t).weight (fun u tr₁ =>
          (u.length : ℝ≥0∞) + (if tr₁.output.accept then 1 else 0) * S) :=
        Run.weight_mono _ fun u tr₁ _ => hinner u tr₁
    _ = (decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞)) +
          (decisionRun oracle j t).mass (fun _ tr₁ => tr₁.output.accept) * S := by
        rw [Run.weight_add, Run.weight_mul, Run.mass]
        congr 2
        refine Run.weight_congr _ fun _ tr₁ _ => ?_
        by_cases h : tr₁.output.accept <;> simp [h]
    _ = (decisionRun oracle j t).weight (fun u _ => (u.length : ℝ≥0∞)) +
          (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) * S := by
        rw [hacc_eq]
    _ ≤ (F.dim + 1 : ℝ≥0∞) * (2 * (tailConst F.dim : ℝ≥0∞)) +
          (trialRun oracle j t).mass (fun _ tr => tr.output.isSome) * S :=
        add_le_add (decisionRun_expected_bits_le hy hW hG hSpec j t) le_rfl

end
end Experiment
end EntropyFiber.Decision
