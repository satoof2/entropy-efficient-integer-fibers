module

public import EntropyFiber.Streams
public import EntropyFiber.Division
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace EntropyFiber.Choice

/-! ## Section 14.2: binary digits of a uniform variable -/

/-- The integer a with `[a/2^p, (a+1)/2^p)` the depth-p interval of ω (first bit most significant). -/
def prefixVal (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => 2 * prefixVal ω p + (ω p).toNat

theorem prefixVal_lt (ω : ℕ → Bool) : ∀ p, prefixVal ω p < 2 ^ p
  | 0 => by simp [prefixVal]
  | p + 1 => by
    have := prefixVal_lt ω p
    have := Bool.toNat_le (ω p)
    simp only [prefixVal, pow_succ]
    omega

theorem prefixVal_congr {ω ω' : ℕ → Bool} : ∀ {p}, (∀ i < p, ω i = ω' i) →
    prefixVal ω p = prefixVal ω' p
  | 0, _ => rfl
  | p + 1, h => by
    simp only [prefixVal, prefixVal_congr (p := p) fun i hi => h i (by omega), h p (by omega)]

/-- The word of length p with value a. -/
def enc : ℕ → ℕ → List Bool
  | 0, _ => []
  | p + 1, a => enc p (a / 2) ++ [decide (a % 2 = 1)]

@[simp] theorem length_enc : ∀ p a, (enc p a).length = p
  | 0, _ => rfl
  | p + 1, a => by simp [enc, length_enc p]

theorem mem_cyl_enc : ∀ {p a : ℕ}, a < 2 ^ p → ∀ ω : ℕ → Bool,
    ω ∈ cyl (enc p a) ↔ prefixVal ω p = a
  | 0, a, h, ω => by simp at h; simp [enc, prefixVal, h]
  | p + 1, a, h, ω => by
    have ih := mem_cyl_enc (p := p) (a := a / 2) (by rw [pow_succ] at h; omega) ω
    rw [enc, mem_cyl_append, ih, length_enc]
    have e : shift p ω ∈ cyl [decide (a % 2 = 1)] ↔ ω p = decide (a % 2 = 1) := by
      simp [cyl, shift]
    rw [e, prefixVal]
    cases ω p <;> simp <;> omega

theorem measurableSet_prefixVal (p a : ℕ) : MeasurableSet {ω : ℕ → Bool | prefixVal ω p = a} := by
  by_cases h : a < 2 ^ p
  · have : {ω : ℕ → Bool | prefixVal ω p = a} = cyl (enc p a) := by
      ext ω; exact (mem_cyl_enc h ω).symm
    rw [this]; exact measurableSet_cyl _
  · have : {ω : ℕ → Bool | prefixVal ω p = a} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have := prefixVal_lt ω p; omega
    rw [this]; exact MeasurableSet.empty

theorem bits_prefixVal {p a : ℕ} (h : a < 2 ^ p) :
    bits {ω | prefixVal ω p = a} = 2⁻¹ ^ p := by
  have : {ω : ℕ → Bool | prefixVal ω p = a} = cyl (enc p a) := by
    ext ω; exact (mem_cyl_enc h ω).symm
  rw [this, bits_cyl, length_enc]

/-- A predicate of the depth-p digits has probability (number of values)/2^p. -/
theorem bits_digits (p : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    bits {ω | Q (prefixVal ω p)} = ((Finset.range (2 ^ p)).filter Q).card * 2⁻¹ ^ p := by
  have e : {ω | Q (prefixVal ω p)} =
      ⋃ a ∈ (Finset.range (2 ^ p)).filter Q, {ω | prefixVal ω p = a} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.mem_filter, Finset.mem_range, mem_iUnion, exists_prop]
    exact ⟨fun h => ⟨_, ⟨prefixVal_lt ω p, h⟩, rfl⟩, fun ⟨a, ⟨_, h⟩, e⟩ => e ▸ h⟩
  rw [e, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun a ha => bits_prefixVal
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)]
    simp
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hab ((show prefixVal ω p = a from h₁).symm.trans h₂)
  · intro a _; exact measurableSet_prefixVal p a

/-! ## Cumulative intervals -/

variable {J : ℕ} (W : Fin J → ℕ)

/-- Total weight W. -/
def total : ℕ := ∑ j, W j

/-- `s_k = ∑_{h<k} W_h`; label j has the interval `[s_j/W, s_{j+1}/W)`. -/
def cum (k : ℕ) : ℕ := ∑ j : Fin J, if j.val < k then W j else 0

theorem cum_zero : cum W 0 = 0 := by simp [cum]

theorem cum_of_le {k : ℕ} (h : J ≤ k) : cum W k = total W :=
  Finset.sum_congr rfl fun j _ => by simp [lt_of_lt_of_le j.isLt h]

theorem cum_succ (j : Fin J) : cum W (j.val + 1) = cum W j + W j := by
  unfold cum
  have : ∀ x : Fin J, (if x.val < j.val + 1 then W x else 0) =
      (if x.val < j.val then W x else 0) + (if j = x then W x else 0) := by
    intro x
    by_cases h : j = x
    · subst h; simp
    · have : x.val ≠ j.val := fun e => h (Fin.ext e).symm
      by_cases h' : x.val < j.val
      · simp [h', show x.val < j.val + 1 by omega, h]
      · simp [h', show ¬ x.val < j.val + 1 by omega, h]
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

theorem cum_mono {k l : ℕ} (h : k ≤ l) : cum W k ≤ cum W l :=
  Finset.sum_le_sum fun j _ => by
    by_cases h' : j.val < k
    · simp [h', show j.val < l by omega]
    · simp [h']

theorem cum_le_total (k : ℕ) : cum W k ≤ total W :=
  Finset.sum_le_sum fun j _ => by split <;> simp

/-- Both containment tests of depth p, as in Section 14.2. -/
def fits (p a : ℕ) (j : Fin J) : Bool :=
  decide (2 ^ p * cum W j ≤ a * total W) && decide ((a + 1) * total W ≤ 2 ^ p * cum W (j + 1))

theorem fits_iff {p a : ℕ} {j : Fin J} : fits W p a j = true ↔
    2 ^ p * cum W j ≤ a * total W ∧ (a + 1) * total W ≤ 2 ^ p * cum W (j + 1) := by
  simp [fits]

variable {W}

theorem fits_unique (hS : 0 < total W) {p a : ℕ} {j j' : Fin J} (h : fits W p a j = true)
    (h' : fits W p a j' = true) : j = j' := by
  rw [fits_iff] at h h'
  have key : ∀ {j j' : Fin J}, j.val < j'.val → (a + 1) * total W ≤ 2 ^ p * cum W (j + 1) →
      2 ^ p * cum W j' ≤ a * total W → False := by
    intro j j' hl h₁ h₂
    have := Nat.mul_le_mul_left (2 ^ p) (cum_mono W (show j.val + 1 ≤ j'.val by omega))
    nlinarith
  rcases lt_trichotomy j.val j'.val with l | e | l
  · exact (key l h.2 h'.1).elim
  · exact Fin.ext e
  · exact (key l h'.2 h.1).elim

/-- Deeper intervals stay inside a label interval. -/
theorem fits_succ {p a : ℕ} {j : Fin J} (h : fits W p a j = true) (b : Bool) :
    fits W (p + 1) (2 * a + b.toNat) j = true := by
  rw [fits_iff] at h ⊢
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  rw [pow_succ]
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

variable (W)

/-- The label decided at depth p, if any. -/
def pick (p a : ℕ) : Option (Fin J) := (List.finRange J).find? (fits W p a)

variable {W}

theorem fits_of_pick {p a : ℕ} {j : Fin J} (h : pick W p a = some j) : fits W p a j = true :=
  List.find?_some h

theorem pick_of_fits (hS : 0 < total W) {p a : ℕ} {j : Fin J} (h : fits W p a j = true) :
    pick W p a = some j := by
  cases e : pick W p a with
  | none =>
    have := List.find?_eq_none.mp e j (List.mem_finRange j)
    rw [h] at this; exact absurd rfl this
  | some j' => rw [fits_unique hS (fits_of_pick e) h]

theorem pick_eq_none {p a : ℕ} : pick W p a = none ↔ ∀ j, fits W p a j = false := by
  simp [pick, List.find?_eq_none]

theorem pick_succ (hS : 0 < total W) {p a : ℕ} {j : Fin J} (h : pick W p a = some j) (b : Bool) :
    pick W (p + 1) (2 * a + b.toNat) = some j :=
  pick_of_fits hS (fits_succ (fits_of_pick h) b)

theorem pick_along (hS : 0 < total W) (ω : ℕ → Bool) {p : ℕ} {j : Fin J}
    (h : pick W p (prefixVal ω p) = some j) : ∀ q, p ≤ q → pick W q (prefixVal ω q) = some j := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => exact h
  | succ q _ ih => exact pick_succ hS ih (ω q)

/-! ### Counting the depth-p values -/

/-- Values at depth p decided as label j: exactly the integers of `[⌈2^p s_j/W⌉, ⌊2^p s_{j+1}/W⌋)`. -/
theorem filter_pick (hS : 0 < total W) (p : ℕ) (j : Fin J) :
    (Finset.range (2 ^ p)).filter (fun a => pick W p a = some j) =
      Finset.Ico ((2 ^ p * cum W j + total W - 1) / total W)
        (2 ^ p * cum W (j + 1) / total W) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have e₁ : (2 ^ p * cum W j + total W - 1) / total W ≤ a ↔ 2 ^ p * cum W j ≤ a * total W := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hS]
    generalize 2 ^ p * cum W j = X
    rw [Nat.succ_mul]; omega
  have e₂ : a < 2 ^ p * cum W (j + 1) / total W ↔ (a + 1) * total W ≤ 2 ^ p * cum W (j + 1) := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hS]
  rw [e₁, e₂]
  constructor
  · rintro ⟨-, h⟩; exact (fits_iff W).mp (fits_of_pick h)
  · intro h
    refine ⟨?_, pick_of_fits hS ((fits_iff W).mpr h)⟩
    have h₁ := Nat.mul_le_mul_left (2 ^ p) (cum_le_total W (j.val + 1))
    have h₂ : (a + 1) * total W ≤ 2 ^ p * total W := h.2.trans h₁
    have := Nat.le_of_mul_le_mul_right h₂ hS
    omega

/-- The integers of `[⌈X/S⌉, ⌊(X+D)/S⌋)` number between `D/S - 2` and `D/S`. -/
theorem ico_bounds (X D S : ℕ) (hS : 0 < S) :
    ((X + D) / S - (X + S - 1) / S) * S ≤ D ∧ D ≤ ((X + D) / S - (X + S - 1) / S + 2) * S := by
  have h₁ : (X + D) / S * S ≤ X + D := Nat.div_mul_le_self _ _
  have h₂ : X + D < S * ((X + D) / S + 1) := Nat.lt_mul_div_succ _ hS
  have h₃ : (X + S - 1) / S * S ≤ X + S - 1 := Nat.div_mul_le_self _ _
  have h₄ : X + S - 1 < S * ((X + S - 1) / S + 1) := Nat.lt_mul_div_succ _ hS
  rw [Nat.mul_comm S, Nat.add_mul, Nat.one_mul] at h₂ h₄
  rw [Nat.add_mul, Nat.sub_mul]
  generalize (X + D) / S * S = A at *
  generalize (X + S - 1) / S * S = B at *
  omega

theorem card_pick_bounds (hS : 0 < total W) (p : ℕ) (j : Fin J) :
    ((Finset.range (2 ^ p)).filter (fun a => pick W p a = some j)).card * total W ≤
      2 ^ p * W j ∧
    2 ^ p * W j ≤
      (((Finset.range (2 ^ p)).filter (fun a => pick W p a = some j)).card + 2) * total W := by
  rw [filter_pick hS, Nat.card_Ico, cum_succ, Nat.mul_add]
  exact ico_bounds _ _ _ hS

/-- At most one value per boundary is undecided at depth p. -/
theorem card_none_le (hS : 0 < total W) (p : ℕ) :
    ((Finset.range (2 ^ p)).filter (fun a => pick W p a = none)).card ≤ J := by
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · simp [total] at hS
    · exact h
  have sub : (Finset.range (2 ^ p)).filter (fun a => pick W p a = none) ⊆
      Finset.univ.image fun j : Fin J => 2 ^ p * cum W (j.val + 1) / total W := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨ha, hn⟩ := ha
    rw [pick_eq_none] at hn
    let k := Nat.findGreatest (fun k => 2 ^ p * cum W k ≤ a * total W) (J - 1)
    have hk : k ≤ J - 1 := Nat.findGreatest_le _
    have hk₁ : 2 ^ p * cum W k ≤ a * total W :=
      Nat.findGreatest_spec (P := fun k => 2 ^ p * cum W k ≤ a * total W) (Nat.zero_le _)
        (by simp [cum_zero])
    have hk₂ : a * total W < 2 ^ p * cum W (k + 1) := by
      by_cases e : k + 1 ≤ J - 1
      · exact lt_of_not_ge (Nat.findGreatest_is_greatest
          (P := fun k => 2 ^ p * cum W k ≤ a * total W) (Nat.lt_succ_self k) e)
      · rw [cum_of_le W (by omega)]
        exact Nat.mul_lt_mul_of_pos_right ha hS
    have hf := hn ⟨k, by omega⟩
    simp only [fits, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hf
    have hk₃ : 2 ^ p * cum W (k + 1) < (a + 1) * total W := by
      rcases hf with h | h
      · exact absurd hk₁ (not_le.mpr h)
      · exact h
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨k, by omega⟩, ?_⟩
    exact Nat.div_eq_of_lt_le hk₂.le hk₃
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

/-! ## The selection run of Section 14.2 -/

/-- A finite word padded with zeros. -/
def pad (u : List Bool) : ℕ → Bool := fun i => u.getD i false

theorem prefixVal_pad {u : List Bool} {ω : ℕ → Bool} (h : ω ∈ cyl u) {q : ℕ}
    (hq : q ≤ u.length) : prefixVal (pad u) q = prefixVal ω q :=
  prefixVal_congr fun i hi => by
    simp [pad, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < u.length by omega),
      h i (by omega)]

theorem prefixVal_pad_append (u v : List Bool) {q : ℕ} (hq : q ≤ u.length) :
    prefixVal (pad (u ++ v)) q = prefixVal (pad u) q :=
  prefixVal_congr fun i hi => by
    simp [pad, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < u.length by omega)]

/-- Rounds `0, …, p` are each charged `cost`. -/
def steps (cost : ℕ → ℕ) (p : ℕ) : ℕ := ∑ q ∈ Finset.range (p + 1), cost q

variable (W)

/-- Reveal bits until the dyadic interval lies in one label interval. Rounds are charged by
`cost`, which Section 14.2 instantiates with the comparisons at depth p. -/
def run (cost : ℕ → ℕ) : Run (Fin J) where
  leaf u :=
    if (List.range u.length).all (fun q => (pick W q (prefixVal (pad u) q)).isNone) then
      (pick W u.length (prefixVal (pad u) u.length)).map fun j => ⟨j, steps cost u.length, 0⟩
    else none
  terminal := by
    intro u t h v hv
    split_ifs at h with hu
    obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.mp h
    have hl : u.length < (u ++ v).length := by
      have : v.length ≠ 0 := fun e => hv (List.eq_nil_of_length_eq_zero e)
      simp; omega
    rw [ite_eq_right]
    intro hall
    have := List.all_eq_true.mp hall u.length (List.mem_range.mpr hl)
    rw [prefixVal_pad_append u v le_rfl, hj] at this
    simp at this

variable {W} {cost : ℕ → ℕ}

theorem leaf_spec {u : List Bool} {t : Trace (Fin J)} (h : (run W cost).leaf u = some t) :
    pick W u.length (prefixVal (pad u) u.length) = some t.output ∧
    (∀ q < u.length, pick W q (prefixVal (pad u) q) = none) ∧
    t.steps = steps cost u.length ∧ t.proposals = 0 := by
  simp only [run] at h
  split_ifs at h with hu
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨hj, fun q hq => ?_, rfl, rfl⟩
  have := List.all_eq_true.mp hu q (List.mem_range.mpr hq)
  simpa using this

theorem leaf_word (ω : ℕ → Bool) {p : ℕ} {j : Fin J} (h : pick W p (prefixVal ω p) = some j)
    (h' : ∀ q < p, pick W q (prefixVal ω q) = none) :
    (run W cost).leaf (word ω p) = some ⟨j, steps cost p, 0⟩ := by
  have hm := mem_word ω p
  have hl : (word ω p).length = p := by simp [word]
  simp only [run, hl]
  rw [ite_eq_left, prefixVal_pad hm (by omega), h]
  · rfl
  · refine List.all_eq_true.mpr fun q hq => ?_
    have hq := List.mem_range.mp hq
    rw [prefixVal_pad hm (by omega), h' q hq]
    rfl

/-- The run stops by depth p with label j once the depth-p digits decide j. -/
theorem stops_of_pick (hS : 0 < total W) {ω : ℕ → Bool} {p : ℕ} {j : Fin J}
    (h : pick W p (prefixVal ω p) = some j) :
    ∃ u t, (run W cost).leaf u = some t ∧ t.output = j ∧ ω ∈ cyl u ∧ u.length ≤ p := by
  classical
  have ex : ∃ q, (pick W q (prefixVal ω q)).isSome := ⟨p, by simp [h]⟩
  let q := Nat.find ex
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (Nat.find_spec ex)
  have hq : q ≤ p := Nat.find_min' ex (by simp [h])
  have e : j' = j := by
    have := pick_along hS ω hj' p hq
    rw [h] at this; exact (Option.some_injective _ this).symm
  subst e
  refine ⟨word ω q, _, leaf_word ω hj' fun q' hq' => ?_, rfl, mem_word ω q, by simp [word, hq]⟩
  have := Nat.find_min ex hq'
  simpa using this

theorem stops_label (hS : 0 < total W) (j : Fin J) :
    (run W cost).stops (fun _ t => t.output = j) = ⋃ p, {ω | pick W p (prefixVal ω p) = some j} := by
  ext ω
  simp only [Run.stops, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨u, t, h, rfl, hω⟩
    exact ⟨u.length, by rw [← prefixVal_pad hω le_rfl]; exact (leaf_spec h).1⟩
  · rintro ⟨p, hp⟩
    obtain ⟨u, t, h, e, hω, -⟩ := stops_of_pick (cost := cost) hS hp
    exact ⟨u, t, h, e, hω⟩

theorem two_pow_mul_inv (p : ℕ) : (2 : ℝ≥0∞) ^ p * 2⁻¹ ^ p = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem scale_le {p x y : ℕ} (h : x ≤ 2 ^ p * y) : (x : ℝ≥0∞) * 2⁻¹ ^ p ≤ y := by
  calc (x : ℝ≥0∞) * 2⁻¹ ^ p ≤ ((2 ^ p * y : ℕ) : ℝ≥0∞) * 2⁻¹ ^ p := by
        gcongr
    _ = y := by
        push_cast
        rw [mul_comm, ← mul_assoc, mul_comm _ ((2 : ℝ≥0∞) ^ p), two_pow_mul_inv, one_mul]

theorem le_scale {p x y : ℕ} (h : 2 ^ p * x ≤ y) : (x : ℝ≥0∞) ≤ y * 2⁻¹ ^ p := by
  calc (x : ℝ≥0∞) = ((2 ^ p * x : ℕ) : ℝ≥0∞) * 2⁻¹ ^ p := by
        push_cast
        rw [mul_comm, ← mul_assoc, mul_comm _ ((2 : ℝ≥0∞) ^ p), two_pow_mul_inv, one_mul]
    _ ≤ y * 2⁻¹ ^ p := by gcongr

/-- Section 14.2: label j has probability `W_j / W`. -/
theorem mass_label (hS : 0 < total W) (j : Fin J) :
    (run W cost).mass (fun _ t => t.output = j) = (W j : ℝ≥0∞) / total W := by
  classical
  have hS' : (total W : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.ne'
  have hS'' : (total W : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let c : ℕ → ℕ := fun p => ((Finset.range (2 ^ p)).filter (fun a => pick W p a = some j)).card
  have mono : Monotone fun p => {ω : ℕ → Bool | pick W p (prefixVal ω p) = some j} :=
    fun p q hpq ω hω => pick_along hS ω hω q hpq
  rw [← Run.bits_stops, stops_label hS, mono.measure_iUnion]
  have hb : ∀ p, bits {ω | pick W p (prefixVal ω p) = some j} = c p * 2⁻¹ ^ p :=
    fun p => bits_digits p (fun a => pick W p a = some j)
  simp only [hb]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hS') (Or.inl hS''), mul_right_comm]
    have := scale_le (p := p) (x := c p * total W) (y := W j)
      (by rw [Nat.mul_comm (2 ^ p)]; exact (card_pick_bounds hS p j).1.trans (by rw [Nat.mul_comm]))
    push_cast at this
    exact this
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
    have key : (W j : ℝ≥0∞) / total W ≤ (c (n + 1) + 2 : ℕ) * 2⁻¹ ^ (n + 1) := by
      rw [ENNReal.div_le_iff hS' hS'']
      have := le_scale (p := n + 1) (x := W j) (y := (c (n + 1) + 2) * total W)
        (card_pick_bounds hS (n + 1) j).2
      push_cast at this ⊢
      rw [mul_right_comm]; exact this
    refine key.trans ?_
    push_cast
    rw [add_mul]
    gcongr
    · exact le_iSup (fun p => (c p : ℝ≥0∞) * 2⁻¹ ^ p) (n + 1)
    · rw [pow_succ, ← mul_assoc, mul_comm 2, mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
        (by norm_num), mul_one]
      exact hn.le

/-- The depth-p digits leave the label open with probability at most `J 2^(-p)`. -/
theorem bits_open (hS : 0 < total W) (p : ℕ) :
    bits {ω | pick W p (prefixVal ω p) = none} ≤ J * 2⁻¹ ^ p := by
  classical
  rw [bits_digits p (fun a => pick W p a = none)]
  gcongr
  exact_mod_cast card_none_le hS p

/-- Section 14.2: `Pr(D_J > p) ≤ J 2^(-p)`. -/
theorem tail (hS : 0 < total W) (p : ℕ) :
    (run W cost).mass (fun u _ => p < u.length) ≤ J * 2⁻¹ ^ p := by
  rw [← Run.bits_stops]
  refine (measure_mono fun ω hω => ?_).trans (bits_open hS p)
  obtain ⟨u, t, h, hp, hω⟩ := hω
  have := (leaf_spec h).2.1 p hp
  rw [prefixVal_pad hω hp.le] at this
  exact this

/-- The bound `Pr(D_J > p) ≤ min(1, 2J 2^(-p))` as stated in Section 14.2. -/
theorem tail_min (hS : 0 < total W) (p : ℕ) :
    (run W cost).mass (fun u _ => p < u.length) ≤ min 1 (2 * (J : ℝ≥0∞) * 2⁻¹ ^ p) := by
  refine le_min (Run.mass_le_one _ _) ((tail hS p).trans ?_)
  gcongr
  calc (J : ℝ≥0∞) = 1 * J := (one_mul _).symm
    _ ≤ 2 * J := by gcongr; norm_num

/-- The selection stops almost surely. -/
theorem halts (hS : 0 < total W) : bits ((run W cost).stops fun _ _ => True)ᶜ = 0 := by
  have h : ∀ p, bits ((run W cost).stops fun _ _ => True)ᶜ ≤ J * 2⁻¹ ^ p := by
    intro p
    refine (measure_mono fun ω hω => ?_).trans (bits_open hS p)
    simp only [mem_ofPred_eq]
    cases e : pick W p (prefixVal ω p) with
    | none => rfl
    | some j =>
      obtain ⟨u, t, h, -, hu, -⟩ := stops_of_pick (cost := cost) hS e
      exact absurd ⟨u, t, h, trivial, hu⟩ hω
  have lim : Tendsto (fun p : ℕ => (J : ℝ≥0∞) * 2⁻¹ ^ p) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num : (2⁻¹ : ℝ≥0∞) < 1))
      (Or.inr (ENNReal.natCast_ne_top J))
    simpa using this
  exact le_antisymm (ge_of_tendsto' lim h) bot_le

theorem mean_one (hS : 0 < total W) : (run W cost).mean (fun _ _ => 1) 1 :=
  (Run.mean_one_iff _).mpr (halts hS)

/-! ### Expected depth and expected time -/

theorem weight_tsum {α : Type} (r : Run α) (f : ℕ → List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => ∑' q, f q u t) = ∑' q, r.weight (f q) := by
  unfold Run.weight
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  cases r.leaf u with
  | none => simp
  | some t => simp [ENNReal.tsum_mul_right]

theorem nat_tsum (n : ℕ) : (n : ℝ≥0∞) = ∑' q : ℕ, if q < n then 1 else 0 := by
  rw [tsum_eq_sum (s := Finset.range n) fun q hq => by simp at hq; simp; omega]
  rw [Finset.sum_congr rfl fun q hq => ite_eq_left (Finset.mem_range.mp hq)]
  simp

theorem mass_eq_weight {α : Type} (r : Run α) (P : List Bool → Trace α → Prop)
    [∀ u t, Decidable (P u t)] : r.mass P = r.weight fun u t => if P u t then 1 else 0 := by
  unfold Run.mass
  exact Run.weight_congr _ fun u t _ => by split_ifs <;> rfl

/-- A natural-valued cost has mean `∑_p Pr(cost > p)`. -/
theorem weight_nat {α : Type} (r : Run α) (f : List Bool → Trace α → ℕ) :
    r.weight (fun u t => (f u t : ℝ≥0∞)) = ∑' p, r.mass fun u t => p < f u t := by
  simp only [mass_eq_weight]
  rw [← weight_tsum]
  exact Run.weight_congr _ fun u t _ => nat_tsum _

/-- Section 14.2: the expected number of bits is at most `2J`. -/
theorem expected_depth (hS : 0 < total W) :
    (run W cost).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * J := by
  rw [weight_nat (run W cost) fun u _ => u.length]
  calc ∑' p, (run W cost).mass (fun u _ => p < u.length) ≤ ∑' p : ℕ, (J : ℝ≥0∞) * 2⁻¹ ^ p :=
        tsum_le_tsum fun p => tail hS p
    _ = 2 * J := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

theorem steps_tsum (p : ℕ) :
    (steps cost p : ℝ≥0∞) = ∑' q : ℕ, (if q < p + 1 then 1 else 0) * (cost q : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := Finset.range (p + 1)) fun q hq => by simp at hq; simp; omega]
  rw [Finset.sum_congr rfl fun q hq => by rw [ite_eq_left (Finset.mem_range.mp hq), one_mul]]
  simp [steps]

/-- The expected time is `∑_q cost(q) Pr(D ≥ q)`, at most `cost 0 + J ∑_q cost(q+1) 2^(-q)`. -/
theorem expected_time (hS : 0 < total W) :
    (run W cost).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      cost 0 + J * ∑' q : ℕ, (cost (q + 1) : ℝ≥0∞) * 2⁻¹ ^ q := by
  have e : (run W cost).weight (fun _ t => (t.steps : ℝ≥0∞)) =
      ∑' q, (run W cost).mass (fun u _ => q < u.length + 1) * cost q := by
    rw [Run.weight_congr _ fun u t h => by rw [(leaf_spec h).2.2.1, steps_tsum], weight_tsum]
    refine tsum_congr fun q => ?_
    rw [Run.weight_mul, mass_eq_weight]
  rw [e, tsum_eq_zero_add' CompleteLattice.summable]
  gcongr
  · exact mul_le_of_le_one_left bot_le (Run.mass_le_one _ _)
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun q => ?_
    simp only [Nat.add_lt_add_iff_right]
    calc (run W cost).mass (fun u _ => q < u.length) * (cost (q + 1) : ℝ≥0∞)
        ≤ J * 2⁻¹ ^ q * cost (q + 1) := by gcongr; exact tail hS q
      _ = J * (cost (q + 1) * 2⁻¹ ^ q) := by ring

/-- `∑_q (q+2)^k 2^(-q)`. -/
noncomputable def series (k : ℕ) : ℝ≥0∞ := ∑' q : ℕ, ((q + 2 : ℕ) : ℝ≥0∞) ^ k * 2⁻¹ ^ q

theorem series_ne_top (k : ℕ) : series k ≠ ⊤ := by
  have hs : Summable fun q : ℕ => ((q + 2 : ℕ) : ℝ) ^ k * (2⁻¹ : ℝ) ^ q := by
    have h := (summable_nat_add_iff 2).mpr
      (summable_pow_mul_geometric_of_norm_lt_one k (r := (2⁻¹ : ℝ)) (by norm_num))
    convert h.mul_left 4 using 1
    funext q
    push_cast
    ring
  have e : series k = ∑' q : ℕ, ENNReal.ofReal (((q + 2 : ℕ) : ℝ) ^ k * (2⁻¹ : ℝ) ^ q) := by
    refine tsum_congr fun q => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-- The constant `1 + J ∑_q (q+2)^k 2^(-q)` of the selection time. -/
noncomputable def timeConst (J k : ℕ) : ℝ≥0∞ := 1 + J * series k

theorem timeConst_ne_top (J k : ℕ) : timeConst J k ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top J) (series_ne_top k)⟩

/-- Round costs polynomial in the depth give an expected time `M · timeConst J k`. -/
theorem expected_time_poly (hS : 0 < total W) {M : ℝ≥0∞} {k : ℕ}
    (h : ∀ q, (cost q : ℝ≥0∞) ≤ M * ((q + 1 : ℕ) : ℝ≥0∞) ^ k) :
    (run W cost).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤ M * timeConst J k := by
  refine (expected_time hS).trans ?_
  calc (cost 0 : ℝ≥0∞) + J * ∑' q : ℕ, (cost (q + 1) : ℝ≥0∞) * 2⁻¹ ^ q
      ≤ M + J * ∑' q : ℕ, M * ((q + 2 : ℕ) : ℝ≥0∞) ^ k * 2⁻¹ ^ q := by
        gcongr with q
        · simpa using h 0
        · exact h (q + 1)
    _ = M * timeConst J k := by
        simp_rw [mul_assoc M]
        rw [ENNReal.tsum_mul_left, timeConst, series]
        ring

/-! ## Section 14.2: the comparisons on the machine of 05, with EXT-08 -/

variable (W)

/-- The bit length of the total weight. -/
def len : ℕ := (total W).size

/-- Time of the EXT-08 multiplication at signed width n. -/
noncomputable def mulCharge (n : ℕ) : ℕ := ⌈Multiply.multiplyBudget.soft n⌉₊

/-- Time of the EXT-08 comparison at total unsigned length n. -/
def ltCharge (n : ℕ) : ℕ := 21 * n + 9

/-- Depth q costs `J + 3` products (`aW`, `(a+1)W` and `2^q s_k` for `k ≤ J`) and
`2J` comparisons. -/
noncomputable def roundCost (q : ℕ) : ℕ :=
  (J + 3) * mulCharge (q + len W + 4) + 2 * J * ltCharge (2 * (q + len W + 1))

variable {W}

/-- The EXT-08 product program on naturals x, y within the charge. -/
def MulWithin (n x y : ℕ) : Prop :=
  ∃ T ≤ mulCharge n, Cmd.Runs Multiply.program (Multiply.Stack.input ((x : ℤ), (y : ℤ))) T
    (Multiply.Stack.bank (intBits ((x : ℤ) * y), []))

theorem mulWithin {n x y : ℕ} (h : Multiply.Stack.width ((x : ℤ), (y : ℤ)) ≤ n) :
    MulWithin n x y := by
  obtain ⟨T, hT, hr⟩ := Multiply.program_soft (x : ℤ) (y : ℤ)
  refine ⟨T, ?_, hr⟩
  have := (hT.trans (Multiply.multiplyBudget.soft_mono h)).trans (Nat.le_ceil _)
  exact_mod_cast this

theorem width_le {x y : ℕ} : Multiply.Stack.width ((x : ℤ), (y : ℤ)) ≤ max 1 x.size + max 1 y.size + 2 := by
  simp only [Multiply.Stack.width, length_intBits, Int.natAbs_natCast]
  omega

theorem size_le_of {q x : ℕ} (h : x ≤ 2 ^ q * total W) : x.size ≤ q + len W := by
  rw [Nat.size_le, pow_add]
  exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity))

theorem ltRuns {q x y : ℕ} (hx : x ≤ 2 ^ q * total W)
    (hy : y ≤ 2 ^ q * total W) :
    Cmd.Runs Division.Subtract.ltCmd (Division.Subtract.input x y) (ltCharge (2 * (q + len W + 1)))
      (fun r => if r = 2 then [decide (x < y)] else []) := by
  refine (Division.Subtract.lt_runs x y).mono ?_
  have h₁ := size_le_of hx
  have h₂ := size_le_of hy
  rw [length_natBits, length_natBits, ltCharge]
  omega

/-- Section 14.2: each test of depth q is two comparisons of products of `O(L + q)` bits, run by
the EXT-08 programs within the charges of `roundCost`. -/
theorem round_machine (hS : 0 < total W) {q a : ℕ} (ha : a < 2 ^ q) (k : Fin J) :
    MulWithin (q + len W + 4) a (total W) ∧ MulWithin (q + len W + 4) (a + 1) (total W) ∧
    MulWithin (q + len W + 4) (2 ^ q) (cum W k) ∧
    MulWithin (q + len W + 4) (2 ^ q) (cum W (k + 1)) ∧
    Cmd.Runs Division.Subtract.ltCmd (Division.Subtract.input (a * total W) (2 ^ q * cum W k))
      (ltCharge (2 * (q + len W + 1)))
      (fun r => if r = 2 then [decide (a * total W < 2 ^ q * cum W k)] else []) ∧
    Cmd.Runs Division.Subtract.ltCmd
      (Division.Subtract.input (2 ^ q * cum W (k + 1)) ((a + 1) * total W))
      (ltCharge (2 * (q + len W + 1)))
      (fun r => if r = 2 then [decide (2 ^ q * cum W (k + 1) < (a + 1) * total W)] else []) ∧
    fits W q a k = (!decide (a * total W < 2 ^ q * cum W k) &&
      !decide (2 ^ q * cum W (k + 1) < (a + 1) * total W)) := by
  have hL : 1 ≤ len W := Nat.size_pos.mpr hS
  have ha₁ : a.size ≤ q := Nat.size_le.mpr ha
  have ha₂ : (a + 1).size ≤ q + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have hc : ∀ l, (cum W l).size ≤ len W := fun l => Nat.size_le_size (cum_le_total W l)
  have hp : (2 ^ q).size = q + 1 := Nat.size_pow
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hk : ∀ l, 2 ^ q * cum W l ≤ 2 ^ q * total W := fun l =>
    Nat.mul_le_mul_left _ (cum_le_total W l)
  have hb : (a + 1) * total W ≤ 2 ^ q * total W := Nat.mul_le_mul_right _ (by omega)
  refine ⟨mulWithin (width_le.trans ?_), mulWithin (width_le.trans ?_),
    mulWithin (width_le.trans ?_), mulWithin (width_le.trans ?_),
    ltRuns (hb.trans' (Nat.mul_le_mul_right _ (by omega))) (hk _), ltRuns (hk _) hb, ?_⟩
  · unfold len at *; omega
  · unfold len at *; omega
  · have := hc k; omega
  · have := hc (k + 1); omega
  · unfold fits
    simp only [← Nat.not_lt, decide_not]

theorem roundCost_le (q : ℕ) :
    (roundCost W q : ℝ) ≤
      ((J + 3) * (Multiply.multiplyBudget.soft (len W + 4) + 1) + 2 * J * (42 * len W + 51)) *
        (1 + q) ^ (Multiply.multiplyBudget.degree + 1) := by
  set B := Multiply.multiplyBudget
  have hp : (1 : ℝ) ≤ (1 + q) ^ (B.degree + 1) := one_le_pow₀ (by linarith [(q.cast_nonneg : (0:ℝ) ≤ q)])
  have hq : (1 + (q : ℝ)) ≤ (1 + q) ^ (B.degree + 1) :=
    le_self_pow₀ (by linarith [(q.cast_nonneg : (0:ℝ) ≤ q)]) (by omega)
  have h₁ : (mulCharge (q + len W + 4) : ℝ) ≤ B.soft (len W + 4) * (1 + q) ^ (B.degree + 1) + 1 := by
    have := Nat.ceil_lt_add_one (B.soft_nonneg (q + len W + 4))
    have h := B.soft_split (L := len W + 4) (by omega) q
    rw [show len W + 4 + q = q + len W + 4 by ring] at h
    unfold mulCharge
    linarith
  have h₂ : (ltCharge (2 * (q + len W + 1)) : ℝ) ≤ (42 * len W + 51) * (1 + q) := by
    unfold ltCharge
    push_cast
    nlinarith [(q.cast_nonneg : (0:ℝ) ≤ q), ((len W).cast_nonneg : (0:ℝ) ≤ len W)]
  have hs := B.soft_nonneg (len W + 4)
  have hL : (0 : ℝ) ≤ len W := Nat.cast_nonneg _
  unfold roundCost
  push_cast
  have e₁ : ((J : ℝ) + 3) * (mulCharge (q + len W + 4) : ℝ) ≤
      (J + 3) * ((B.soft (len W + 4) + 1) * (1 + q) ^ (B.degree + 1)) := by
    gcongr; nlinarith
  have e₂ : 2 * (J : ℝ) * (ltCharge (2 * (q + len W + 1)) : ℝ) ≤
      2 * J * ((42 * len W + 51) * (1 + q) ^ (B.degree + 1)) := by
    gcongr; exact h₂.trans (by gcongr)
  nlinarith

/-- The constant multiplying `timeConst` in the selection time. -/
noncomputable def timeFactor (W : Fin J → ℕ) : ℝ :=
  (J + 3) * (Multiply.multiplyBudget.soft (len W + 4) + 1) + 2 * J * (42 * len W + 51)

/-- Section 14.2: with the EXT-08 charges of `round_machine`, the expected selection time is at most
`timeFactor W · timeConst J (degree + 1)`, a constant depending on J times `soft(L)`. -/
theorem selection_time (hS : 0 < total W) :
    (run W (roundCost W)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (timeFactor W) * timeConst J (Multiply.multiplyBudget.degree + 1) := by
  refine expected_time_poly hS fun q => ?_
  have hf : 0 ≤ timeFactor W := by
    have := Multiply.multiplyBudget.soft_nonneg (len W + 4)
    unfold timeFactor; positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hf]
  refine ENNReal.ofReal_le_ofReal ((roundCost_le q).trans (le_of_eq ?_))
  unfold timeFactor
  push_cast
  ring

/-! ## Section 14.3: geometric block indices -/

/-- The bits `1^t 0` of one geometric index t. -/
def unary (n : ℕ) : List Bool := List.replicate n true ++ [false]

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by simp [unary]

theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

theorem unary_injective : Function.Injective unary := fun m n h => by
  simpa using congrArg List.length h

/-- Read ones until the first zero. -/
def geoParse : List Bool → Option ℕ
  | [] => none
  | [false] => some 0
  | false :: _ :: _ => none
  | true :: u => (geoParse u).map (· + 1)

theorem geoParse_unary : ∀ n, geoParse (unary n) = some n
  | 0 => rfl
  | n + 1 => by rw [unary_succ, geoParse, geoParse_unary n]; rfl

theorem eq_unary : ∀ {u : List Bool} {n : ℕ}, geoParse u = some n → u = unary n := by
  intro u
  induction u with
  | nil => intro n h; simp [geoParse] at h
  | cons b u ih =>
    intro n h
    cases b with
    | false =>
      cases u with
      | nil => simp only [geoParse, Option.some.injEq] at h; subst h; rfl
      | cons c w => simp [geoParse] at h
    | true =>
      simp only [geoParse, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      rw [ih hm, unary_succ]

theorem geoParse_append : ∀ (n : ℕ) {v : List Bool}, v ≠ [] → geoParse (unary n ++ v) = none
  | 0, v, hv => by
    obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil hv
    rfl
  | n + 1, v, hv => by
    rw [unary_succ, List.cons_append, geoParse, geoParse_append n hv]; rfl

/-- One geometric index: t ones and a zero, with probability `2^(-t-1)`; one step per bit. -/
def geo : Run ℕ where
  leaf u := (geoParse u).map fun n => ⟨n, n + 1, 0⟩
  terminal u t h v hv := by
    obtain ⟨n, hn, -⟩ := Option.map_eq_some_iff.mp h
    rw [eq_unary hn, geoParse_append n hv]
    rfl

theorem geo_leaf {u : List Bool} {t : Trace ℕ} (h : geo.leaf u = some t) :
    u = unary t.output ∧ t = ⟨t.output, t.output + 1, 0⟩ := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨eq_unary hn, rfl⟩

theorem geo_weight (g : List Bool → Trace ℕ → ℝ≥0∞) :
    geo.weight g = ∑' n, g (unary n) ⟨n, n + 1, 0⟩ * 2⁻¹ ^ (n + 1) := by
  unfold Run.weight
  rw [← unary_injective.tsum_eq]
  · refine tsum_congr fun n => ?_
    simp [geo, geoParse_unary]
  · intro u hu
    cases h : geo.leaf u with
    | none => simp [h] at hu
    | some t => exact ⟨t.output, (geo_leaf h).1.symm⟩

/-- Relabel the outputs. -/
def mapOut {α β : Type} (f : α → β) (r : Run α) : Run β where
  leaf u := (r.leaf u).map fun t => ⟨f t.output, t.steps, t.proposals⟩
  terminal u t h v hv := by
    obtain ⟨t', h', -⟩ := Option.map_eq_some_iff.mp h
    rw [r.terminal u t' h' v hv]; rfl

theorem weight_mapOut {α β : Type} (f : α → β) (r : Run α) (g : List Bool → Trace β → ℝ≥0∞) :
    (mapOut f r).weight g = r.weight fun u t => g u ⟨f t.output, t.steps, t.proposals⟩ := by
  refine tsum_congr fun u => ?_
  simp only [mapOut]
  cases r.leaf u <;> rfl

/-- The run that reads nothing. -/
def nilRun : Run (List ℕ) where
  leaf u := if u = [] then some ⟨[], 0, 0⟩ else none
  terminal u t h v hv := by
    split_ifs at h with hu
    subst hu
    simp [hv]

/-- The indices of d axes, read in order: t ones and a zero per axis. -/
noncomputable def blocks : ℕ → Run (List ℕ)
  | 0 => nilRun
  | d + 1 => geo.bind fun t => mapOut (t :: ·) (blocks d)

theorem blocks_weight_zero (g : List Bool → Trace (List ℕ) → ℝ≥0∞) :
    (blocks 0).weight g = g [] ⟨[], 0, 0⟩ :=
  Run.weight_of_nil _ (by simp [blocks, nilRun]) g

theorem blocks_weight_succ (d : ℕ) (g : List Bool → Trace (List ℕ) → ℝ≥0∞) :
    (blocks (d + 1)).weight g = ∑' n, (blocks d).weight (fun v t =>
      g (unary n ++ v) ⟨n :: t.output, n + 1 + t.steps, t.proposals⟩) * 2⁻¹ ^ (n + 1) := by
  rw [blocks, Run.weight_bind, geo_weight]
  refine tsum_congr fun n => ?_
  rw [weight_mapOut]
  simp

/-- Section 14.3: the block bits are `B_block = K + d`, with `K` the sum of the indices. -/
theorem blocks_leaf : ∀ (d : ℕ) {u : List Bool} {t : Trace (List ℕ)}, (blocks d).leaf u = some t →
    u.length = t.output.sum + d ∧ t.output.length = d ∧ t.steps = u.length ∧ t.proposals = 0
  | 0, u, t, h => by
    simp only [blocks, nilRun] at h
    split_ifs at h with hu
    subst hu; cases h; simp
  | d + 1, w, s, h => by
    obtain ⟨u, v, t, t', rfl, hu, hv, rfl⟩ := (Run.bind_leaf _).mp h
    obtain ⟨hu, ht⟩ := geo_leaf hu
    obtain ⟨t'', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨h₁, h₂, h₃, h₄⟩ := blocks_leaf d hv'
    subst hu
    rw [ht]
    simp only [List.length_append, length_unary, List.sum_cons, List.length_cons]
    refine ⟨by omega, by omega, by omega, by simp [h₄]⟩

/-- A tuple with sum k has probability `2^(-k-d)`. -/
theorem blocks_mass_leaf (d : ℕ) {u : List Bool} {t : Trace (List ℕ)}
    (h : (blocks d).leaf u = some t) :
    (blocks d).mass (fun v _ => v = u) = 2⁻¹ ^ (t.output.sum + d) := by
  rw [Run.mass_leaf _ h, (blocks_leaf d h).1]

theorem geo_total : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- The indices are produced almost surely. -/
theorem blocks_total : ∀ d, (blocks d).weight (fun _ _ => 1) = 1
  | 0 => by rw [blocks_weight_zero]
  | d + 1 => by
    rw [blocks_weight_succ]
    simp only [blocks_total d, one_mul]
    exact geo_total

theorem blocks_mean_one (d : ℕ) : (blocks d).mean (fun _ _ => 1) 1 := by
  rw [Run.mean_one_iff, Run.diverges, mass_eq_weight]
  simp only [ite_true]
  rw [blocks_total d, tsub_self]

theorem geo_mean : ∑' n : ℕ, (n : ℝ≥0∞) * 2⁻¹ ^ (n + 1) = 1 := by
  have hs : Summable fun n : ℕ => (n : ℝ) * (2⁻¹ : ℝ) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2⁻¹ : ℝ)) (by norm_num)
  have e : ∀ n : ℕ, (n : ℝ≥0∞) * 2⁻¹ ^ (n + 1) =
      ENNReal.ofReal (2⁻¹ * ((n : ℝ) * (2⁻¹ : ℝ) ^ n)) := by
    intro n
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat, pow_succ]
    ring
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left _),
    tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one (by norm_num)]
  norm_num

/-- Section 14.3: `E K = d`. -/
theorem blocks_mean : ∀ d, (blocks d).weight (fun _ t => (t.output.sum : ℝ≥0∞)) = d
  | 0 => by rw [blocks_weight_zero]; simp
  | d + 1 => by
    rw [blocks_weight_succ]
    have e : ∀ n : ℕ, (blocks d).weight (fun _ t => ((n :: t.output).sum : ℝ≥0∞)) = n + d := by
      intro n
      simp only [List.sum_cons, Nat.cast_add]
      rw [Run.weight_add, blocks_mean d]
      congr 1
      have := Run.weight_mul (blocks d) (n : ℝ≥0∞) fun _ _ => 1
      simp only [one_mul] at this
      rw [this, blocks_total, one_mul]
    simp only [e, add_mul]
    rw [tsum_add, geo_mean, ENNReal.tsum_mul_left, geo_total]
    push_cast
    ring

/-- The base `3/2` of the exponential moment. -/
noncomputable def base : ℝ≥0∞ := ENNReal.ofReal (3 / 2)

theorem geo_exp : ∑' n : ℕ, base ^ n * 2⁻¹ ^ (n + 1) = 2 := by
  have hs : Summable fun n : ℕ => 2⁻¹ * ((3 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have e : ∀ n : ℕ, base ^ n * 2⁻¹ ^ (n + 1) = ENNReal.ofReal (2⁻¹ * ((3 / 4 : ℝ) ^ n)) := by
    intro n
    have : (2⁻¹ : ℝ) * (3 / 4) ^ n = (3 / 2) ^ n * 2⁻¹ ^ (n + 1) := by
      rw [show (3 / 4 : ℝ) = 3 / 2 * 2⁻¹ by norm_num, mul_pow, pow_succ]; ring
    rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      base]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- `E (3/2)^K = 2^d`. -/
theorem blocks_exp : ∀ d, (blocks d).weight (fun _ t => base ^ t.output.sum) = 2 ^ d
  | 0 => by rw [blocks_weight_zero]; simp
  | d + 1 => by
    rw [blocks_weight_succ]
    have e : ∀ n : ℕ, (blocks d).weight (fun _ t => base ^ (n :: t.output).sum) = base ^ n * 2 ^ d := by
      intro n
      simp only [List.sum_cons, pow_add]
      rw [← blocks_exp d, mul_comm (base ^ n), ← Run.weight_mul]
      exact Run.weight_congr _ fun _ _ _ => mul_comm _ _
    simp only [e]
    simp_rw [mul_right_comm _ ((2 : ℝ≥0∞) ^ d)]
    rw [ENNReal.tsum_mul_right, geo_exp, pow_succ, mul_comm]

/-- Polynomials are dominated by `(3/2)^k`. -/
theorem poly_le_base (r : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) ^ r ≤ C * base ^ k := by
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt r (by norm_num : (1 : ℝ) < 3 / 2)).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC⟩ := lim.bddAbove_range
  refine ⟨ENNReal.ofReal (3 / 2 * C), ENNReal.ofReal_ne_top, fun k => ?_⟩
  have hk : ((k + 1 : ℕ) : ℝ) ^ r / (3 / 2) ^ (k + 1) ≤ C := hC ⟨k, rfl⟩
  have hp : (0 : ℝ) < (3 / 2) ^ (k + 1) := by positivity
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ r / (3 / 2) ^ (k + 1)).trans hk
  rw [div_le_iff₀ hp] at hk
  rw [base, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hk.trans (le_of_eq ?_))
  rw [pow_succ]; ring

/-- Section 14.3: every fixed moment of `K + 1` is bounded by a constant depending only on its
order, times `2^d`. Nothing depends on the margins. -/
theorem blocks_moment (r : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ d,
    (blocks d).weight (fun _ t => ((t.output.sum + 1 : ℕ) : ℝ≥0∞) ^ r) ≤ C * 2 ^ d := by
  obtain ⟨C, hC, h⟩ := poly_le_base r
  refine ⟨C, hC, fun d => ?_⟩
  calc (blocks d).weight (fun _ t => ((t.output.sum + 1 : ℕ) : ℝ≥0∞) ^ r)
      ≤ (blocks d).weight (fun _ t => base ^ t.output.sum * C) :=
        Run.weight_mono _ fun _ t _ => (h _).trans (le_of_eq (mul_comm _ _))
    _ = C * 2 ^ d := by rw [Run.weight_mul, blocks_exp, mul_comm]

theorem blocks_moment_K (r : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ d,
    (blocks d).weight (fun _ t => (t.output.sum : ℝ≥0∞) ^ r) ≤ C * 2 ^ d := by
  obtain ⟨C, hC, h⟩ := blocks_moment r
  refine ⟨C, hC, fun d => (Run.weight_mono _ fun _ t _ => ?_).trans (h d)⟩
  gcongr
  exact_mod_cast Nat.le_succ _

end EntropyFiber.Choice
