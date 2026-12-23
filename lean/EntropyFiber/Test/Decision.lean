module

public import EntropyFiber.Decision
public import EntropyFiber.Test.Oscillation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Finset Set
open scoped BigOperators ENNReal

namespace EntropyFiber.Test.Decision
open EntropyFiber.Decision
open EntropyFiber.Test.Oscillation

/-! ## Binary prefixes, closed dyadic intervals, and stage decisions -/

theorem prefix_roundtrip : bitsToNat [false, true, true, false] = 6 ∧
    natToBits 4 6 = [false, true, true, false] := by decide

/-- Section 12.11: at depth 9 with `J_9 = [64/512, 65/512]` and lower bound `23/148 - 2^(-13)`,
the box is accepted immediately. -/
theorem section_12_11_accept :
    stageDecision 64 9 (23 / 148 - 1 / 8192, 1) = some true := by
  norm_num [stageDecision]

/-- Section 12.12: an infeasible box gives `I_Q = [0, 0]`, so `J_2 = [1/2, 3/4]` rejects at depth 2. -/
theorem section_12_12_early_reject :
    stageDecision 2 2 (0, 0) = some false := by
  norm_num [stageDecision]

/-- An exceptional box returns the safe interval `[0, 1]` and never decides prematurely. -/
theorem exceptional_undecided (p : ℕ) (uNum : ℕ) (hu : uNum < 2 ^ p) :
    stageDecision uNum p (0, 1) = none := by
  unfold stageDecision
  have h1 : ¬ ((uNum + 1 : ℕ) : ℚ) / 2 ^ p < 0 := by
    refine not_lt.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have h2 : ¬ (1 : ℚ) < (uNum : ℚ) / 2 ^ p := by
    refine not_lt.mpr ((div_le_one (by positivity)).mpr ?_)
    exact_mod_cast hu.le
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Closed dyadic intervals prevent false decisions when endpoints touch. -/
theorem touching_endpoint_undecided :
    stageDecision 0 1 (1 / 2, 1) = none ∧ stageDecision 1 1 (0, 1 / 2) = none := by
  constructor <;> norm_num [stageDecision]

/-- Section 12.6: both binary expansions `1000...` and `0111...` of `1/2` evaluate to `1/2`,
while the tie event `{s | realVal s = 1/2}` still has probability zero. -/
theorem half_expansions :
    realVal (fun i => i == 0) = 1 / 2 ∧
    realVal (fun i => i != 0) = 1 / 2 ∧
    bits {s | realVal s = 1 / 2} = 0 := by
  refine ⟨?_, ?_, bits_realVal_eq_zero (1 / 2)⟩
  · rw [realVal, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  · rw [realVal_split _ 1]
    have hpref : prefixNat (fun i => i != 0) 1 = 0 := by decide
    have hshift : shift 1 (fun i => i != 0) = fun _ => true := by
      funext m; simp [shift]
    rw [hpref, hshift]
    have hone : realVal (fun _ => true) = 1 := by
      simpa [realVal] using tsum_half_pow_succ
    rw [hone]
    norm_num

/-! ## Concrete fan with a certified Corner oracle -/

noncomputable section

/-- The 2-cell fan `pairFan 2 two_pos` satisfies `PatternRule`: only the origin is shared. -/
theorem pairFan_patternRule : fan.PatternRule := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  let i₀ : Fin (pairFace 2 two_pos).dim := ⟨0, by rw [hd]; exact one_pos⟩
  intro j k k' hpat
  have hdis : ∀ l (x : Point (pairFace 2 two_pos).dim),
      fan.displacement l x = fun h => (x i₀ : ℤ) * pairRay l h := by
    intro l x; funext h
    simp only [Fan.displacement]
    rw [Fintype.sum_subsingleton _ i₀]; rfl
  have hmem : ∀ l l' (x : Point (pairFace 2 two_pos).dim),
      fan.contains l' (fan.displacement l x) ↔ l' = l ∨ x i₀ = 0 := by
    intro l l' x
    constructor
    · rintro ⟨m, hm⟩
      have h0 := congrFun hm 0
      rw [hdis l' m, hdis l x] at h0
      fin_cases l <;> fin_cases l'
      · exact Or.inl rfl
      · right; change (m i₀ : ℤ) * (-1) = (x i₀ : ℤ) * 1 at h0; omega
      · right; change (m i₀ : ℤ) * 1 = (x i₀ : ℤ) * (-1) at h0; omega
      · exact Or.inl rfl
    · rintro (rfl | hx0)
      · exact ⟨x, rfl⟩
      · refine ⟨0, ?_⟩
        funext h
        rw [hdis l' 0, hdis l x, hx0]
        simp
  have hxiff : k i₀ = 0 ↔ k' i₀ = 0 := hpat i₀
  intro l'
  rw [hmem, hmem, hxiff]

def i0 : Fin (pairFace 2 two_pos).dim := ⟨0, by rw [pair_dim]; exact one_pos⟩

/-- Exact rational oracle for `pairFan 2 two_pos` at mode `(1, 1)` with unit weights. -/
def pairOracle : Corner wide → IntervalResult := fun c =>
  if c.k i0 = 0 then ⟨1, 1, 0⟩
  else if c.k i0 = 1 then ⟨1 / 2, 1 / 2, 0⟩
  else ⟨0, 0, 0⟩

def dummyBudget : Budget := ⟨1, one_pos, 0⟩

theorem pair_rel_zero (j : Fin fan.count) (k : Point (pairFace 2 two_pos).dim)
    (hk : k i0 = 0) :
    fan.rel (one 2) ![1, 1] j k = 1 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have hk0 : k = 0 := funext fun i => by rw [Subsingleton.elim i i0]; exact hk
  rw [hk0, Fan.rel_zero]

theorem pair_rel_one (j : Fin fan.count) (k : Point (pairFace 2 two_pos).dim)
    (hk : k i0 = 1) :
    fan.rel (one 2) ![1, 1] j k = 1 / 2 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  fin_cases j
  · have hsh : shifted (G := fan) ![1, 1] (0 : Fin 2) k = ![2, 0] := by
      funext h
      simp only [shifted]
      rw [Fintype.sum_subsingleton _ i0, hk]
      fin_cases h <;> rfl
    change ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] (0 : Fin 2) k) = 1 / 2
    rw [hsh, ratio, ite_eq_left (by intro h; fin_cases h <;> simp)]
    norm_num [q, one, Fin.prod_univ_two, Nat.factorial]
  · have hsh : shifted (G := fan) ![1, 1] (1 : Fin 2) k = ![0, 2] := by
      funext h
      simp only [shifted]
      rw [Fintype.sum_subsingleton _ i0, hk]
      fin_cases h <;> rfl
    change ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] (1 : Fin 2) k) = 1 / 2
    rw [hsh, ratio, ite_eq_left (by intro h; fin_cases h <;> simp)]
    norm_num [q, one, Fin.prod_univ_two, Nat.factorial]

theorem pair_infeasible (j : Fin fan.count) (k : Point (pairFace 2 two_pos).dim)
    (hk : 2 ≤ k i0) :
    ∃ h, shifted (G := fan) ![1, 1] j k h < 0 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  fin_cases j
  · refine ⟨1, ?_⟩
    simp only [shifted]
    rw [Fintype.sum_subsingleton _ i0]
    change (1 : ℤ) + (k i0 : ℤ) * (-1) < 0
    omega
  · refine ⟨0, ?_⟩
    simp only [shifted]
    rw [Fintype.sum_subsingleton _ i0]
    change (1 : ℤ) + (k i0 : ℤ) * (-1) < 0
    omega

theorem pair_side (j : Fin fan.count) (i : Fin (pairFace 2 two_pos).dim) : wide.n j i = 64 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have h := (pair_total two_pos (y := ![1, 1]) rfl (by intro h; fin_cases h <;> simp)).1 j
  rwa [Widths.volume, Fintype.prod_subsingleton _ i] at h

/-- `pairOracle` satisfies `CornerSpec` for every corner of `wide`. -/
theorem pairOracle_spec (c : Corner wide) :
    CornerSpec (one 2) ![1, 1] dummyBudget 0 c (pairOracle c) := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have hsoft : 0 ≤ ((c.p + c.K + 2 : ℕ) : ℝ) ^ 0 * dummyBudget.soft (inputLength (tot 2) + (c.p + c.K + 2)) := by
    simp only [pow_zero, one_mul, dummyBudget, Budget.soft]
    have : 0 ≤ Real.log (2 + ((inputLength (tot 2) + (c.p + c.K + 2) : ℕ) : ℝ)) :=
      Real.log_nonneg (by norm_cast; omega)
    positivity
  have hK0 : c.k i0 < 64 → c.K = 0 := fun hlt => by
    unfold Corner.K
    rw [Fintype.sum_subsingleton _ i0, pair_side]
    exact Nat.div_eq_of_lt hlt
  unfold CornerSpec pairOracle
  by_cases h0 : c.k i0 = 0
  · rw [ite_eq_left h0]
    have hK : c.K = 0 := hK0 (by omega)
    have hr : ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] c.j c.k) = 1 :=
      pair_rel_zero c.j c.k h0
    have hfeas : ¬ ∃ h, shifted (G := fan) ![1, 1] c.j c.k h < 0 := by
      rintro ⟨h, hh⟩
      have hpos : 0 < ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] c.j c.k) := by linarith
      exact not_le_of_gt hh (ratio_pos_iff.mp hpos h)
    refine ⟨by norm_num, by simp [hK, hr], by simp [hK, hr], by norm_num, by norm_num,
      fun h => absurd h hfeas, by simpa using hsoft⟩
  · rw [ite_eq_right h0]
    by_cases h1 : c.k i0 = 1
    · rw [ite_eq_left h1]
      have hK : c.K = 0 := hK0 (by omega)
      have hr : ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] c.j c.k) = 1 / 2 :=
        pair_rel_one c.j c.k h1
      have hfeas : ¬ ∃ h, shifted (G := fan) ![1, 1] c.j c.k h < 0 := by
        rintro ⟨h, hh⟩
        have hpos : 0 < ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] c.j c.k) := by linarith
        exact not_le_of_gt hh (ratio_pos_iff.mp hpos h)
      refine ⟨by norm_num, by simp [hK, hr], by simp [hK, hr], by norm_num, by norm_num,
        fun h => absurd h hfeas, by simpa using hsoft⟩
    · rw [ite_eq_right h1]
      have h2 : 2 ≤ c.k i0 := by omega
      have hinf := pair_infeasible c.j c.k h2
      have hr : ratio (one 2) ![1, 1] (shifted (G := fan) ![1, 1] c.j c.k) = 0 := by
        rw [ratio, ite_eq_right (fun hall => by obtain ⟨h, hh⟩ := hinf; exact not_le_of_gt hh (hall h))]
      refine ⟨by norm_num, by simp [hr], by simp [hr], by norm_num, by norm_num,
        fun _ => ⟨rfl, rfl⟩, by simpa using hsoft⟩

/-- Concrete bit schedule on `pairFan 2 two_pos` (1 axis of width 64 = 2^6):
depth 2 uses 4 bits (`≤ 2 * 2`), depth 10 uses 16 bits (`= 10 + 6 ≤ 2 * 10`). -/
theorem pair_bitsAt :
    bitsAt wide lab 2 = 4 ∧ bitsAt wide lab 10 = 16 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have hexp : wide.exponent lab i0 = 6 :=
    Nat.pow_right_injective le_rfl (pair_side lab i0 : 2 ^ wide.exponent lab i0 = 2 ^ 6)
  rw [bitsAt_eq, bitsAt_eq, Fintype.sum_subsingleton _ i0, Fintype.sum_subsingleton _ i0, hexp]
  decide

/-- Tail bound, almost sure agreement, and expected bit bounds instantiated on `pairFan 2 two_pos`. -/
theorem pair_decision_guarantees (t : Point (pairFace 2 two_pos).dim) (p : ℕ) :
    rows (Row (pairFace 2 two_pos).dim) (tieEvent wide (one 2) ![1, 1] lab t) = 0 ∧
    (open Classical in
      rows (Row (pairFace 2 two_pos).dim)
        {ω | seqOutcome pairOracle lab t ω ≠
          some (decide (idealAccept wide (one 2) ![1, 1] lab t ω))} = 0) ∧
    rows (Row (pairFace 2 two_pos).dim)
      {ω | (p : ℕ∞) < rounds pairOracle lab t ω} ≤ 5 * (2⁻¹ : ℝ≥0∞) ^ p ∧
    (decisionRun pairOracle lab t).mass (fun _ _ => True) = 1 ∧
    (decisionRun pairOracle lab t).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 20 ∧
    (trialRun pairOracle lab t).mass (fun _ _ => True) = 1 := by
  have hc : tailConst (pairFace 2 two_pos).dim = 5 := by rw [tailConst, pair_dim]
  have hd : ((pairFace 2 two_pos).dim : ℝ≥0∞) + 1 = 2 := by rw [pair_dim]; norm_num
  refine ⟨rows_tieEvent_eq_zero wide (one 2) ![1, 1] lab t,
    ae_agree_ideal mode dominated pairFan_patternRule pairOracle_spec lab t,
    ?_,
    decisionRun_halts mode dominated pairFan_patternRule pairOracle_spec lab t,
    ?_,
    trialRun_halts mode dominated pairFan_patternRule pairOracle_spec lab t⟩
  · simpa [hc] using rounds_tail mode dominated pairFan_patternRule pairOracle_spec lab t p
  · have hb := decisionRun_expected_bits_le mode dominated pairFan_patternRule pairOracle_spec lab t
    rw [hc, hd] at hb
    norm_num at hb ⊢
    exact hb

/-- Exact output probabilities of `trialRun` in block `t = 0` on `pairFan 2 two_pos`:
address `0` (mode, multiplicity 2) has probability `1 / 128`,
address `1` (boundary, multiplicity 1, height `1/2`) has probability `1 / 128`,
and any infeasible address `a ≥ 2` has probability `0`. -/
theorem pair_trial_law_block0 :
    let a0 : wide.Address lab := fun _ => ⟨0, by rw [pair_side]; decide⟩
    let a1 : wide.Address lab := fun _ => ⟨1, by rw [pair_side]; decide⟩
    let a2 : wide.Address lab := fun _ => ⟨2, by rw [pair_side]; decide⟩
    (trialRun pairOracle lab 0).mass (fun _ tr => tr.output = some a0) = 128⁻¹ ∧
    (trialRun pairOracle lab 0).mass (fun _ tr => tr.output = some a1) = 128⁻¹ ∧
    (trialRun pairOracle lab 0).mass (fun _ tr => tr.output = some a2) = 0 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  have hvol : wide.volume lab = 64 := by
    rw [Widths.volume, Fintype.prod_subsingleton _ i0, pair_side]
  have hmul0 : fan.multiplicity (fan.displacement lab 0) = 2 := by
    have hdis0 : fan.displacement lab 0 = 0 := by funext h; simp [Fan.displacement]
    rw [hdis0, Fan.multiplicity]
    have hall : ∀ j : Fin fan.count, fan.contains j 0 := fun j => ⟨0, by funext h; simp [Fan.displacement]⟩
    simp [hall, pairFan]
  have hmul1 : fan.multiplicity (fan.displacement lab (fun _ => 1)) = 1 := by
    classical
    rw [Fan.multiplicity]
    have h0 : fan.contains lab (fan.displacement lab (fun _ => 1)) := ⟨fun _ => 1, rfl⟩
    let lab1 : Fin fan.count := (1 : Fin 2)
    have h1 : ¬ fan.contains lab1 (fan.displacement lab (fun _ => 1)) := by
      rintro ⟨k, hk⟩
      have := congrFun hk 0
      simp only [Fan.displacement] at this
      rw [Fintype.sum_subsingleton _ i0, Fintype.sum_subsingleton _ i0] at this
      change (k i0 : ℤ) * (-1) = (1 : ℤ) * 1 at this
      omega
    have hfilt : (Finset.univ.filter fun j : Fin fan.count =>
        fan.contains j (fan.displacement lab (fun _ => 1))) = {lab} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j
      · exact ⟨fun _ => rfl, fun _ => h0⟩
      · have hne : lab1 ≠ lab := fun h => by
          have := congrArg Fin.val h
          simp [lab1, lab, first] at this
        exact ⟨fun hc => absurd hc h1, fun he => absurd he hne⟩
    rw [hfilt, Finset.card_singleton]
  have h128 : (64 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 / 2) = 128⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [trialRun_law_some mode dominated pairFan_patternRule pairOracle_spec lab 0, hvol]
    have ht : wide.tuple lab 0 (fun _ => 0) = 0 := by funext i; simp [Widths.tuple]
    have hth : trueThreshold wide (one 2) ![1, 1] lab (wide.tuple lab 0 (fun _ => 0)) = 1 / 2 := by
      rw [trueThreshold, ht, Widths.height, hmul0, Fan.rel_zero]
      simp [Widths.block]
    simpa [hth] using h128
  · rw [trialRun_law_some mode dominated pairFan_patternRule pairOracle_spec lab 0, hvol]
    have ht : wide.tuple lab 0 (fun _ => 1) = fun _ => 1 := by funext i; simp [Widths.tuple]
    have hth : trueThreshold wide (one 2) ![1, 1] lab (wide.tuple lab 0 (fun _ => 1)) = 1 / 2 := by
      rw [trueThreshold, ht, Widths.height, hmul1, pair_rel_one lab _ rfl]
      have hbl : wide.block lab (fun _ => 1) = 0 := by
        rw [Widths.block, Fintype.sum_subsingleton _ i0, pair_side]
      rw [hbl]
      norm_num
    simpa [hth] using h128
  · rw [trialRun_law_some mode dominated pairFan_patternRule pairOracle_spec lab 0, hvol]
    have hth : trueThreshold wide (one 2) ![1, 1] lab (wide.tuple lab 0 (fun _ => 2)) = 0 := by
      rw [trueThreshold, Widths.height]
      have hfar := far (k := wide.tuple lab 0 (fun _ => 2)) i0 (by simp [Widths.tuple])
      rw [hfar]
      simp
    simp [hth]

/-- In block `t = 1` every tuple is infeasible, so `trialRun` rejects with probability `1`. -/
theorem pair_trial_reject_block1 :
    (trialRun pairOracle lab (fun _ => 1)).mass (fun _ tr => tr.output = none) = 1 := by
  have hd : (pairFace 2 two_pos).dim = 1 := pair_dim 2 two_pos
  have sub : Subsingleton (Fin (pairFace 2 two_pos).dim) := by rw [hd]; infer_instance
  rw [trialRun_law_none mode dominated pairFan_patternRule pairOracle_spec lab (fun _ => 1)]
  have hzero : ∀ a : wide.Address lab,
      trueThreshold wide (one 2) ![1, 1] lab (wide.tuple lab (fun _ => 1) fun i => a i) = 0 := by
    intro a
    rw [trueThreshold, Widths.height]
    have hge : 2 ≤ wide.tuple lab (fun _ => 1) (fun i => a i) i0 := by
      simp only [Widths.tuple, pair_side]; omega
    rw [far i0 hge]
    simp
  simp [hzero]

end
end EntropyFiber.Test.Decision
