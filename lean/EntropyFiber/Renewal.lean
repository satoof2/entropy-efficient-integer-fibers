module

public import EntropyFiber.Streams
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropyFiber

/-! # Renewal calculations and geometric-polynomial double sums (Chapter 14)

This module proves:
1. Geometric-polynomial series and the renewal series `∑ (n + 1) f^n = (1 - f)⁻²` in `ℝ≥0∞` and `ℝ`.
2. Expected total cost of `Cmd.loop` retries (`E[total] = E[trial] / α`) via nonnegative sums
   over iteration counts, without assuming independence between a trial's cost and its outcome
   (Sections 14.6, 14.10, 14.11).
3. Abstract renewal identity on an infinite sequence of independent trials (Section 14.10).
4. Executed-round accounting where round `p ≥ 1` contributes `{D ≥ p}` (Sections 14.4, 14.7).
5. Product geometric block-index distribution (Equation 14.1) and polynomial–geometric double sums
   separating input length `L` from `(p, K)` (Sections 14.3, 14.8).
-/

/-! ## 1. Geometric-polynomial series -/

section Series

theorem ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, g n = g 0 + ∑' n : ℕ, g (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun n => g 0 + ∑ i ∈ Finset.range n, g (i + 1)) N
  · refine iSup_le fun N => ?_
    rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun n => ∑ i ∈ Finset.range n, g i) (N + 1)

theorem ennreal_sum_add_tsum_nat_add (k : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range k, g i + ∑' i : ℕ, g (i + k) = ∑' i : ℕ, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hshift : g k + ∑' i : ℕ, g (i + (k + 1)) = ∑' i : ℕ, g (i + k) := by
      rw [ennreal_tsum_eq_zero_add (fun i => g (i + k)), zero_add]
      congr 1
      refine tsum_congr fun i => ?_
      congr 1; omega
    rw [hshift, ih]

/-- The renewal series `∑_{n ≥ 0} (n + 1) f^n = (1 - f)⁻¹ * (1 - f)⁻¹` in `ℝ≥0∞`,
valid for every `f : ℝ≥0∞` without finiteness assumptions. -/
theorem tsum_succ_mul_pow (f : ℝ≥0∞) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * f ^ n = (1 - f)⁻¹ * (1 - f)⁻¹ := by
  have lhs : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * f ^ n =
      ∑' n : ℕ, ∑' a : ℕ, if a ≤ n then f ^ n else 0 := by
    refine tsum_congr fun n => ?_
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [Finset.sum_congr rfl (fun a ha => ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro a ha
      have : ¬ a ≤ n := by simp only [Finset.mem_range, not_lt] at ha; omega
      simp [this]
  have rhs : ∑' a : ℕ, ∑' n : ℕ, (if a ≤ n then f ^ n else 0) = (1 - f)⁻¹ * (1 - f)⁻¹ := by
    rw [← ENNReal.tsum_geometric f, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    have hshift : (∑' n : ℕ, if a ≤ n then f ^ n else 0) = ∑' b : ℕ, f ^ (a + b) := by
      have h1 := ennreal_sum_add_tsum_nat_add a (fun n : ℕ => if a ≤ n then f ^ n else 0)
      have hzero : ∑ i ∈ Finset.range a, (if a ≤ i then f ^ i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have : ¬ a ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        simp [this]
      rw [hzero, zero_add] at h1
      rw [← h1]
      refine tsum_congr fun b => ?_
      simp [add_comm]
    rw [hshift]
    refine tsum_congr fun b => ?_
    rw [pow_add]
  rw [lhs, tsum_comm, rhs]

theorem summable_one_add_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ a * r ^ n) := by
  have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
  have hsum : ∀ j : ℕ, Summable (fun n : ℕ => (a.choose j : ℝ) * ((n : ℝ) ^ j * r ^ n)) := fun j =>
    (summable_pow_mul_geometric_of_norm_lt_one j hnorm).mul_left _
  have hfin : Summable (fun n : ℕ => ∑ j ∈ Finset.range (a + 1),
      (a.choose j : ℝ) * ((n : ℝ) ^ j * r ^ n)) :=
    summable_sum fun j _ => hsum j
  refine hfin.congr fun n => ?_
  push_cast
  rw [add_pow]
  simp only [one_pow, mul_one, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem summable_pow_mul_half_pow (a : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ a * (2⁻¹ : ℝ) ^ n) :=
  summable_one_add_pow_mul_geom (by norm_num) (by norm_num) a

/-- Finite real value of `∑_{n ≥ 0} (n + 1)^a * 2^(-n)`. -/
noncomputable def geomPolySum (a : ℕ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ a * (2⁻¹ : ℝ) ^ n

theorem geomPolySum_nonneg (a : ℕ) : 0 ≤ geomPolySum a :=
  tsum_nonneg fun n => by positivity

theorem geomPolySum_pos (a : ℕ) : 0 < geomPolySum a := by
  have h0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) ^ a * (2⁻¹ : ℝ) ^ 0 := by norm_num
  exact lt_of_lt_of_le h0 ((summable_pow_mul_half_pow a).le_tsum 0 fun _ _ => by positivity)

theorem tsum_one_add_pow_mul_half_pow_ennreal (a : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ n = ENNReal.ofReal (geomPolySum a) := by
  rw [geomPolySum, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_pow_mul_half_pow a)]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

theorem tsum_one_add_pow_mul_half_pow_ne_top (a : ℕ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ n) ≠ ⊤ := by
  rw [tsum_one_add_pow_mul_half_pow_ennreal]
  exact ENNReal.ofReal_ne_top

theorem geomPolySum_zero : geomPolySum 0 = 2 := by
  unfold geomPolySum
  simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

end Series

/-! ## 2. Renewal for `Cmd.loop` without cost–success independence (Sections 14.6, 14.10, 14.11) -/

namespace Cmd

/-- Executions of `loop r c` that run the body `c` exactly `n` times before the guard is empty. -/
noncomputable def iterTree (r : ℕ) (c : Cmd) : ℕ → Store → Run Store
  | 0, σ =>
      { leaf := fun u => if u = [] ∧ σ r = [] then some ⟨σ, 1, 0⟩ else none
        terminal := by
          intro u t h v hv
          have hu : u = [] := by by_contra hu; simp [hu] at h
          subst hu
          simp [hv] }
  | n + 1, σ =>
      if σ r = [] then
        { leaf := fun _ => none
          terminal := by intro _ _ h; cases h }
      else
        ((tree c σ).bind (iterTree r c n)).tick 1

theorem iterTree_zero_leaf {r : ℕ} {c : Cmd} {σ : Store} {u : List Bool} {t : Trace Store} :
    (iterTree r c 0 σ).leaf u = some t ↔ u = [] ∧ σ r = [] ∧ t = ⟨σ, 1, 0⟩ := by
  simp only [iterTree]
  split_ifs with h
  · simp [h, eq_comm]
  · simp only [false_iff]
    rintro ⟨rfl, hσ, -⟩
    exact h ⟨rfl, hσ⟩

theorem iterTree_succ_leaf {r : ℕ} {c : Cmd} {n : ℕ} {σ : Store} {u : List Bool} {t : Trace Store} :
    (iterTree r c (n + 1) σ).leaf u = some t ↔
      σ r ≠ [] ∧ ∃ u₁ u₂ t₁ t₂, u = u₁ ++ u₂ ∧ (tree c σ).leaf u₁ = some t₁ ∧
        (iterTree r c n t₁.output).leaf u₂ = some t₂ ∧
        t = ⟨t₂.output, t₁.steps + t₂.steps + 1, t₁.proposals + t₂.proposals⟩ := by
  simp only [iterTree]
  split_ifs with h
  · simp [h]
  · simp only [Run.tick, Option.map_eq_some_iff, Run.bind_leaf, Run.Joins]
    constructor
    · rintro ⟨s, ⟨u₁, u₂, t₁, t₂, rfl, h₁, h₂, rfl⟩, rfl⟩
      exact ⟨h, u₁, u₂, t₁, t₂, rfl, h₁, h₂, rfl⟩
    · rintro ⟨-, u₁, u₂, t₁, t₂, rfl, h₁, h₂, rfl⟩
      exact ⟨⟨t₂.output, t₁.steps + t₂.steps, t₁.proposals + t₂.proposals⟩,
        ⟨u₁, u₂, t₁, t₂, rfl, h₁, h₂, rfl⟩, rfl⟩

theorem iterTree_leaf_sound {r : ℕ} {c : Cmd} :
    ∀ {n : ℕ} {σ : Store} {u : List Bool} {t : Trace Store},
      (iterTree r c n σ).leaf u = some t → (tree (loop r c) σ).leaf u = some t
  | 0, σ, u, t, h => by
    obtain ⟨rfl, hσ, rfl⟩ := iterTree_zero_leaf.mp h
    exact tree_leaf.mpr (.done hσ)
  | n + 1, σ, u, t, h => by
    obtain ⟨hσ, u₁, u₂, t₁, t₂, rfl, h₁, h₂, rfl⟩ := iterTree_succ_leaf.mp h
    exact tree_leaf.mpr (.again hσ (tree_leaf.mp h₁) (tree_leaf.mp (iterTree_leaf_sound h₂)))

theorem iterTree_leaf_of_trials {r : ℕ} {c : Cmd} {σ τ : Store} {l : List Trial}
    (h : Trials r c σ l τ) :
    (iterTree r c l.length σ).leaf (l.map Trial.bits).flatten =
      some ⟨τ, (l.map Trial.steps).sum + l.length + 1, (l.map Trial.proposals).sum⟩ := by
  induction h with
  | nil hσ =>
    exact iterTree_zero_leaf.mpr ⟨rfl, hσ, rfl⟩
  | @cons σ τ ρ t l hσ a _ ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.sum_cons]
    refine iterTree_succ_leaf.mpr ⟨hσ, t.bits, (l.map Trial.bits).flatten,
      ⟨τ, t.steps, t.proposals⟩,
      ⟨ρ, (l.map Trial.steps).sum + l.length + 1, (l.map Trial.proposals).sum⟩,
      rfl, tree_leaf.mpr a, ih, ?_⟩
    congr 1
    simp only
    omega

theorem iterTree_leaf_complete {r : ℕ} {c : Cmd} {σ : Store} {u : List Bool} {t : Trace Store}
    (h : (tree (loop r c) σ).leaf u = some t) :
    ∃ n, (iterTree r c n σ).leaf u = some t := by
  obtain ⟨l, hl, hu, hn, hp⟩ := Exec.loop_iff.mp (tree_leaf.mp h)
  refine ⟨l.length, ?_⟩
  have := iterTree_leaf_of_trials hl
  rw [← hu] at this
  convert this using 2
  cases t
  simp_all

theorem iterTree_leaf_unique {r : ℕ} {c : Cmd} :
    ∀ {n m : ℕ} {σ : Store} {u : List Bool} {t t' : Trace Store},
      (iterTree r c n σ).leaf u = some t → (iterTree r c m σ).leaf u = some t' →
      n = m ∧ t = t'
  | 0, 0, σ, u, t, t', h₁, h₂ => by
    obtain ⟨rfl, -, rfl⟩ := iterTree_zero_leaf.mp h₁
    obtain ⟨-, -, rfl⟩ := iterTree_zero_leaf.mp h₂
    exact ⟨rfl, rfl⟩
  | 0, m + 1, σ, u, t, t', h₁, h₂ => by
    obtain ⟨-, hσ, -⟩ := iterTree_zero_leaf.mp h₁
    obtain ⟨hσ', -⟩ := iterTree_succ_leaf.mp h₂
    exact absurd hσ hσ'
  | n + 1, 0, σ, u, t, t', h₁, h₂ => by
    obtain ⟨hσ', -⟩ := iterTree_succ_leaf.mp h₁
    obtain ⟨-, hσ, -⟩ := iterTree_zero_leaf.mp h₂
    exact absurd hσ hσ'
  | n + 1, m + 1, σ, u, t, t', h₁, h₂ => by
    obtain ⟨-, u₁, v₁, t₁, s₁, rfl, hu₁, hv₁, rfl⟩ := iterTree_succ_leaf.mp h₁
    obtain ⟨-, u₂, v₂, t₂, s₂, heq, hu₂, hv₂, rfl⟩ := iterTree_succ_leaf.mp h₂
    obtain ⟨rfl, rfl⟩ := Run.split hu₁ hu₂ heq
    obtain rfl := Option.some_injective _ (hu₁.symm.trans hu₂)
    obtain ⟨rfl, rfl⟩ := iterTree_leaf_unique hv₁ hv₂
    exact ⟨rfl, rfl⟩

/-- Any nonnegative expectation over `loop r c` decomposes as a sum over the exact number of
body executions. No finiteness assumption is needed. -/
theorem weight_loop_eq_tsum_iterTree (r : ℕ) (c : Cmd) (σ : Store)
    (g : List Bool → Trace Store → ℝ≥0∞) :
    (tree (loop r c) σ).weight g = ∑' n : ℕ, (iterTree r c n σ).weight g := by
  unfold Run.weight
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  cases h : (tree (loop r c) σ).leaf u with
  | none =>
    symm
    refine tsum_eq_zero_iff.mpr fun n => ?_
    cases hn : (iterTree r c n σ).leaf u with
    | none => rfl
    | some t =>
      rw [iterTree_leaf_sound hn] at h
      cases h
  | some t =>
    obtain ⟨n, hn⟩ := iterTree_leaf_complete h
    rw [tsum_eq_single n]
    · simp [hn]
    · intro m hm
      cases hm' : (iterTree r c m σ).leaf u with
      | none => rfl
      | some t' => exact absurd (iterTree_leaf_unique hm' hn).1 hm

theorem iterTree_zero_weight_of_ne {r : ℕ} {c : Cmd} {σ : Store} (h : σ r ≠ [])
    (g : List Bool → Trace Store → ℝ≥0∞) :
    (iterTree r c 0 σ).weight g = 0 := by
  unfold Run.weight
  refine tsum_eq_zero_iff.mpr fun u => ?_
  simp [iterTree, h]

theorem iterTree_zero_weight_of_eq {r : ℕ} {c : Cmd} {σ : Store} (h : σ r = [])
    (g : List Bool → Trace Store → ℝ≥0∞) :
    (iterTree r c 0 σ).weight g = g [] ⟨σ, 1, 0⟩ :=
  Run.weight_of_nil _ (iterTree_zero_leaf.mpr ⟨rfl, h, rfl⟩) g

theorem iterTree_succ_weight_of_eq {r : ℕ} {c : Cmd} {n : ℕ} {σ : Store} (h : σ r = [])
    (g : List Bool → Trace Store → ℝ≥0∞) :
    (iterTree r c (n + 1) σ).weight g = 0 := by
  unfold Run.weight
  refine tsum_eq_zero_iff.mpr fun u => ?_
  simp [iterTree, h]

theorem iterTree_succ_weight_of_ne {r : ℕ} {c : Cmd} {n : ℕ} {σ : Store} (h : σ r ≠ [])
    (g : List Bool → Trace Store → ℝ≥0∞) :
    (iterTree r c (n + 1) σ).weight g = (tree c σ).weight fun u t =>
      (iterTree r c n t.output).weight fun v t' =>
        g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩ := by
  simp only [iterTree, ite_eq_right h, Run.weight_tick, Run.weight_bind]

theorem Run.weight_zero {α : Type} (r : Run α) : r.weight (fun _ _ => 0) = 0 := by
  unfold Run.weight
  refine tsum_eq_zero_iff.mpr fun u => ?_
  cases r.leaf u <;> simp

section RetryRenewal

open Classical
variable {r : ℕ} {c : Cmd} {σ : Store}

/-- Probability of terminating in exactly `n + 1` trials is `F^n * S`. -/
theorem iterTree_succ_mass (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = []) (n : ℕ) :
    (iterTree r c (n + 1) σ).mass (fun _ _ => True) =
      ((tree c σ).mass (fun _ t => t.output = σ)) ^ n *
        (tree c σ).mass (fun _ t => t.output r = []) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Run.mass, iterTree_succ_weight_of_ne h]
    rw [Run.mass]
    refine Run.weight_congr _ fun u t ht => ?_
    rcases body u t ht with e | e
    · rw [e, iterTree_zero_weight_of_ne h]
      simp [h]
    · rw [iterTree_zero_weight_of_eq e]
      simp [e]
  | succ n ih =>
    rw [Run.mass, iterTree_succ_weight_of_ne h]
    rw [pow_succ', mul_assoc, ← ih, Run.mass, ← Run.weight_mul]
    refine Run.weight_congr _ fun u t ht => ?_
    rcases body u t ht with e | e
    · rw [e]; simp [Run.mass]
    · have hne : t.output ≠ σ := fun h' => h (h' ▸ e)
      rw [iterTree_succ_weight_of_eq e]
      simp [hne]

/-- Exact expected cost on the event of stopping at trial `n + 1`, for any loop-additive cost `g`.
No independence between `cost` and the trial outcome (`t.output = σ` vs `t.output r = []`) is
assumed. -/
theorem iterTree_succ_weight_additive (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (g cost : List Bool → Trace Store → ℝ≥0∞)
    (hadd : ∀ u t v t',
      g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩ =
        cost u t + g v t') (n : ℕ) :
    (iterTree r c (n + 1) σ).weight g =
      (n : ℝ≥0∞) * ((tree c σ).mass (fun _ t => t.output = σ)) ^ (n - 1) *
          (tree c σ).mass (fun _ t => t.output r = []) *
          (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) +
        ((tree c σ).mass (fun _ t => t.output = σ)) ^ n *
          (tree c σ).weight (fun u t =>
            if t.output r = [] then cost u t + g [] ⟨t.output, 1, 0⟩ else 0) := by
  set F := (tree c σ).mass (fun _ t => t.output = σ)
  set S := (tree c σ).mass (fun _ t => t.output r = [])
  set C_fail := (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0)
  set C_succ := (tree c σ).weight (fun u t =>
    if t.output r = [] then cost u t + g [] ⟨t.output, 1, 0⟩ else 0)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
    rw [iterTree_succ_weight_of_ne h]
    refine Run.weight_congr _ fun u t ht => ?_
    rcases body u t ht with e | e
    · rw [e, iterTree_zero_weight_of_ne h]
      simp [h]
    · rw [iterTree_zero_weight_of_eq e, hadd]
      simp [e]
  | succ n ih =>
    have hstep : (iterTree r c (n + 2) σ).weight g =
        C_fail * (F ^ n * S) + F * (iterTree r c (n + 1) σ).weight g := by
      rw [iterTree_succ_weight_of_ne h]
      have hbody : (tree c σ).weight (fun u t => (iterTree r c (n + 1) t.output).weight fun v t' =>
            g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩) =
          (tree c σ).weight (fun u t =>
            (if t.output = σ then cost u t else 0) * (F ^ n * S) +
            (if t.output = σ then (1 : ℝ≥0∞) else 0) * (iterTree r c (n + 1) σ).weight g) := by
        refine Run.weight_congr _ fun u t ht => ?_
        rcases body u t ht with e | e
        · rw [e]
          simp only [ite_true, one_mul]
          calc (iterTree r c (n + 1) σ).weight (fun v t' =>
                g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩)
              = (iterTree r c (n + 1) σ).weight (fun v t' => cost u t + g v t') :=
                Run.weight_congr _ fun v t' _ => hadd u t v t'
            _ = (iterTree r c (n + 1) σ).weight (fun _ _ => cost u t) +
                (iterTree r c (n + 1) σ).weight g := Run.weight_add _ _ _
            _ = (iterTree r c (n + 1) σ).weight (fun _ _ => (1 : ℝ≥0∞) * cost u t) +
                (iterTree r c (n + 1) σ).weight g := by simp
            _ = (iterTree r c (n + 1) σ).mass (fun _ _ => True) * cost u t +
                (iterTree r c (n + 1) σ).weight g := by
                  rw [Run.weight_mul]; simp [Run.mass]
            _ = cost u t * (F ^ n * S) + (iterTree r c (n + 1) σ).weight g := by
                  rw [iterTree_succ_mass h body n, mul_comm]
        · have hne : t.output ≠ σ := fun h' => h (h' ▸ e)
          rw [iterTree_succ_weight_of_eq e]
          simp [hne]
      rw [hbody, Run.weight_add, Run.weight_mul, Run.weight_mul]
      rfl
    rw [hstep, ih]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, Nat.cast_one, pow_one]
      ring
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : F * F ^ k = F ^ (k + 1) := (pow_succ' F k).symm
      have hpow2 : F * F ^ (k + 1) = F ^ (k + 2) := (pow_succ' F (k + 1)).symm
      calc C_fail * (F ^ (k + 1) * S) +
            F * ((↑k + 1) * F ^ k * S * C_fail + F ^ (k + 1) * C_succ)
          = C_fail * (F ^ (k + 1) * S) +
            (↑k + 1) * (F * F ^ k) * S * C_fail + (F * F ^ (k + 1)) * C_succ := by ring
        _ = (↑k + 1 + 1) * F ^ (k + 1) * S * C_fail + F ^ (k + 2) * C_succ := by
            rw [hpow, hpow2]; ring

/-- General renewal formula for `loop r c` with any loop-additive cost `g`, before assuming
almost-sure termination of one trial. -/
theorem weight_loop_additive_general (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (g cost : List Bool → Trace Store → ℝ≥0∞)
    (hadd : ∀ u t v t',
      g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩ =
        cost u t + g v t') :
    (tree (loop r c) σ).weight g =
      (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) *
          (tree c σ).mass (fun _ t => t.output r = []) *
          (1 - (tree c σ).mass (fun _ t => t.output = σ))⁻¹ *
          (1 - (tree c σ).mass (fun _ t => t.output = σ))⁻¹ +
        (tree c σ).weight (fun u t =>
            if t.output r = [] then cost u t + g [] ⟨t.output, 1, 0⟩ else 0) *
          (1 - (tree c σ).mass (fun _ t => t.output = σ))⁻¹ := by
  set F := (tree c σ).mass (fun _ t => t.output = σ)
  set S := (tree c σ).mass (fun _ t => t.output r = [])
  set C_fail := (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0)
  set C_succ := (tree c σ).weight (fun u t =>
    if t.output r = [] then cost u t + g [] ⟨t.output, 1, 0⟩ else 0)
  rw [weight_loop_eq_tsum_iterTree, ennreal_tsum_eq_zero_add,
    iterTree_zero_weight_of_ne h, zero_add]
  have hcongr : (∑' n : ℕ, (iterTree r c (n + 1) σ).weight g) =
      (∑' n : ℕ, (n : ℝ≥0∞) * F ^ (n - 1) * S * C_fail) +
        (∑' n : ℕ, F ^ n * C_succ) := by
    rw [← tsum_add]
    exact tsum_congr fun n => iterTree_succ_weight_additive h body g cost hadd n
  rw [hcongr]
  have hfirst : (∑' n : ℕ, (n : ℝ≥0∞) * F ^ (n - 1) * S * C_fail) =
      C_fail * S * (1 - F)⁻¹ * (1 - F)⁻¹ := by
    rw [ennreal_tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    have hre : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * F ^ n * S * C_fail) =
        (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * F ^ n) * (S * C_fail) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_congr fun n => by ring
    rw [hre, tsum_succ_mul_pow]
    ring
  have hsecond : (∑' n : ℕ, F ^ n * C_succ) = C_succ * (1 - F)⁻¹ := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  rw [hfirst, hsecond]

/-- Partition of one-trial mass into success and failure when the body halts almost surely. -/
theorem retry_success_add_fail (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1) :
    (tree c σ).mass (fun _ t => t.output r = []) +
      (tree c σ).mass (fun _ t => t.output = σ) = 1 := by
  classical
  rw [← halts, Run.mass, Run.mass, Run.mass, ← Run.weight_add]
  refine Run.weight_congr _ fun u t ht => ?_
  rcases body u t ht with e | e
  · simp [e, h]
  · have hne : t.output ≠ σ := fun h' => h (h' ▸ e)
    simp [e, hne]

/-- **Section 14.10 (Renewal formula for `Cmd.loop`)**:
For any loop-additive nonnegative cost `g` (with per-trial cost `cost` and terminal cost on the
final `done` step), assuming one trial halts almost surely and fails with probability `< 1`,
the expected total cost is `(E[cost] + E[1_{succ} * term]) / α`, where `α` is the success
probability of one trial. No independence between `cost` and success/failure is assumed, and
`E[cost]` may be infinite. -/
theorem retry_weight_additive (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1)
    (g cost : List Bool → Trace Store → ℝ≥0∞)
    (hadd : ∀ u t v t',
      g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩ =
        cost u t + g v t') :
    (tree (loop r c) σ).weight g =
      ((tree c σ).weight cost +
        (tree c σ).weight (fun _ t => if t.output r = [] then g [] ⟨t.output, 1, 0⟩ else 0)) /
        (tree c σ).mass (fun _ t => t.output r = []) := by
  classical
  set F := (tree c σ).mass (fun _ t => t.output = σ)
  set S := (tree c σ).mass (fun _ t => t.output r = [])
  have hSF : S + F = 1 := retry_success_add_fail h body halts
  have hS : S = 1 - F := (ENNReal.sub_eq_of_eq_add fail.ne_top hSF.symm).symm
  have hS_ne_zero : S ≠ 0 := by rw [hS]; exact (tsub_pos_of_lt fail).ne'
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)
  rw [weight_loop_additive_general h body g cost hadd, ← hS]
  have hcancel : S * S⁻¹ = 1 := ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top
  have hsum :
      (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) +
        (tree c σ).weight (fun u t =>
          if t.output r = [] then cost u t + g [] ⟨t.output, 1, 0⟩ else 0) =
      (tree c σ).weight cost +
        (tree c σ).weight (fun u t => if t.output r = [] then g [] ⟨t.output, 1, 0⟩ else 0) := by
    rw [← Run.weight_add, ← Run.weight_add]
    refine Run.weight_congr _ fun u t ht => ?_
    rcases body u t ht with e | e
    · simp [e, h]
    · have hne : t.output ≠ σ := fun h' => h (h' ▸ e)
      simp [e, hne]
  rw [div_eq_mul_inv, ← hsum, add_mul]
  congr 1
  calc (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) * S * S⁻¹ * S⁻¹
      = (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) * (S * S⁻¹) * S⁻¹ := by
          ring
    _ = (tree c σ).weight (fun u t => if t.output = σ then cost u t else 0) * S⁻¹ := by
          rw [hcancel, mul_one]

/-- Expected total random bits consumed by `loop r c` equals `E[bits per trial] / α`. -/
theorem retry_weight_bits (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1) :
    (tree (loop r c) σ).weight (fun u _ => (u.length : ℝ≥0∞)) =
      (tree c σ).weight (fun u _ => (u.length : ℝ≥0∞)) /
        (tree c σ).mass (fun _ t => t.output r = []) := by
  have h0 := retry_weight_additive h body halts fail
    (fun u _ => (u.length : ℝ≥0∞)) (fun u _ => (u.length : ℝ≥0∞))
    (fun u _ v _ => by simp [List.length_append])
  simpa [Run.weight_zero] using h0

/-- Expected total proposals of `loop r c` equals `E[proposals per trial] / α`. -/
theorem retry_weight_proposals (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1) :
    (tree (loop r c) σ).weight (fun _ t => (t.proposals : ℝ≥0∞)) =
      (tree c σ).weight (fun _ t => (t.proposals : ℝ≥0∞)) /
        (tree c σ).mass (fun _ t => t.output r = []) := by
  have h0 := retry_weight_additive h body halts fail
    (fun _ t => (t.proposals : ℝ≥0∞)) (fun _ t => (t.proposals : ℝ≥0∞))
    (fun _ t _ t' => by simp)
  simpa [Run.weight_zero] using h0

/-- Expected total steps of `loop r c` equals `(E[steps per trial] + 1) / α + 1`. -/
theorem retry_weight_steps (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1) :
    (tree (loop r c) σ).weight (fun _ t => (t.steps : ℝ≥0∞)) =
      ((tree c σ).weight (fun _ t => (t.steps : ℝ≥0∞)) + 1) /
        (tree c σ).mass (fun _ t => t.output r = []) + 1 := by
  classical
  set S := (tree c σ).mass (fun _ t => t.output r = [])
  have hSF : S + (tree c σ).mass (fun _ t => t.output = σ) = 1 :=
    retry_success_add_fail h body halts
  have hS : S = 1 - (tree c σ).mass (fun _ t => t.output = σ) :=
    (ENNReal.sub_eq_of_eq_add fail.ne_top hSF.symm).symm
  have hS_ne_zero : S ≠ 0 := by rw [hS]; exact (tsub_pos_of_lt fail).ne'
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)
  have h0 := retry_weight_additive h body halts fail
    (fun _ t => (t.steps : ℝ≥0∞)) (fun _ t => (t.steps : ℝ≥0∞) + 1)
    (fun _ t _ t' => by push_cast; ring)
  have h1 : (tree c σ).weight (fun _ t => (t.steps : ℝ≥0∞) + 1) =
      (tree c σ).weight (fun _ t => (t.steps : ℝ≥0∞)) + 1 := by
    rw [Run.weight_add]
    have : (tree c σ).weight (fun _ _ => (1 : ℝ≥0∞)) = 1 := by
      simpa [Run.mass] using halts
    rw [this]
  have h2 : (tree c σ).weight (fun _ t => if t.output r = [] then (1 : ℝ≥0∞) else 0) = S := by
    unfold S Run.mass
    refine Run.weight_congr _ fun _ t _ => by split_ifs <;> rfl
  rw [h0, h1]
  simp only [Nat.cast_one]
  rw [h2, ENNReal.add_div, ENNReal.div_self hS_ne_zero hS_ne_top]

/-- **Section 14.11 (Additive bit bound)**:
If each trial reads at most `pre u t` decision bits plus a pointwise bound `B` charged only on
accepting leaves, then the expected total bits across all retries is at most `E[pre] / α + B`. -/
theorem retry_weight_bits_split (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1)
    (pre : List Bool → Trace Store → ℝ≥0∞) (B : ℝ≥0∞)
    (hle : ∀ u t, (tree c σ).leaf u = some t →
      (u.length : ℝ≥0∞) ≤ pre u t + if t.output r = [] then B else 0) :
    (tree (loop r c) σ).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      (tree c σ).weight pre / (tree c σ).mass (fun _ t => t.output r = []) + B := by
  classical
  set S := (tree c σ).mass (fun _ t => t.output r = [])
  have hSF : S + (tree c σ).mass (fun _ t => t.output = σ) = 1 :=
    retry_success_add_fail h body halts
  have hS : S = 1 - (tree c σ).mass (fun _ t => t.output = σ) :=
    (ENNReal.sub_eq_of_eq_add fail.ne_top hSF.symm).symm
  have hS_ne_zero : S ≠ 0 := by rw [hS]; exact (tsub_pos_of_lt fail).ne'
  have hS_ne_top : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)
  rw [retry_weight_bits h body halts fail]
  have hle' : (tree c σ).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      (tree c σ).weight pre + S * B := by
    calc (tree c σ).weight (fun u _ => (u.length : ℝ≥0∞))
        ≤ (tree c σ).weight (fun u t => pre u t + if t.output r = [] then B else 0) :=
          Run.weight_mono _ hle
      _ = (tree c σ).weight pre +
            (tree c σ).weight (fun u t => if t.output r = [] then B else 0) :=
          Run.weight_add _ _ _
      _ = (tree c σ).weight pre + S * B := by
          congr 1
          have : (fun (u : List Bool) (t : Trace Store) => if t.output r = [] then B else 0) =
              (fun _ t => (if t.output r = [] then (1 : ℝ≥0∞) else 0) * B) := by
            funext _ t; split_ifs <;> simp
          rw [this, Run.weight_mul]
          congr 1
          unfold S Run.mass
          refine Run.weight_congr _ fun _ t _ => by split_ifs <;> rfl
  calc (tree c σ).weight (fun u _ => (u.length : ℝ≥0∞)) / S
      ≤ ((tree c σ).weight pre + S * B) / S := ENNReal.div_le_div_right hle' S
    _ = (tree c σ).weight pre / S + (S * B) / S := ENNReal.add_div
    _ = (tree c σ).weight pre / S + B := by
        congr 1
        rw [div_eq_mul_inv, mul_comm S B, mul_assoc, ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top,
          mul_one]

/-! ### Real-valued `Run.mean` versions connecting to `Contracts.lean` -/

theorem retry_mean_bits (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    {α μ : ℝ} (hα : 0 < α)
    (hsucc : (tree c σ).event (fun t => t.output r = []) α)
    (hmean : (tree c σ).mean (fun u _ => (u.length : ℝ)) μ) :
    (tree (loop r c) σ).mean (fun u _ => (u.length : ℝ)) (μ / α) := by
  have hS : (tree c σ).mass (fun _ t => t.output r = []) = ENNReal.ofReal α :=
    (Run.event_iff _).mp hsucc |>.2
  have hfail : (tree c σ).mass (fun _ t => t.output = σ) < 1 := by
    have hSF := retry_success_add_fail h body halts
    rw [hS] at hSF
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr hα
    by_contra hge
    push Not at hge
    have : 1 < ENNReal.ofReal α + (tree c σ).mass (fun _ t => t.output = σ) :=
      lt_of_lt_of_le (by simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos)
        (add_le_add_right hge _)
    exact this.ne hSF.symm
  obtain ⟨hμ, hW⟩ := (Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)).mp hmean
  rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
  refine ⟨div_nonneg hμ hα.le, ?_⟩
  have hcast : (fun (u : List Bool) (_ : Trace Store) => ENNReal.ofReal (u.length : ℝ)) =
      fun u _ => (u.length : ℝ≥0∞) := by
    funext u _; exact ENNReal.ofReal_natCast u.length
  rw [hcast, retry_weight_bits h body halts hfail, ← hcast, hW, hS,
    ENNReal.ofReal_div_of_pos hα]

theorem retry_mean_proposals (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    {α μ : ℝ} (hα : 0 < α)
    (hsucc : (tree c σ).event (fun t => t.output r = []) α)
    (hmean : (tree c σ).mean (fun _ t => (t.proposals : ℝ)) μ) :
    (tree (loop r c) σ).mean (fun _ t => (t.proposals : ℝ)) (μ / α) := by
  have hS : (tree c σ).mass (fun _ t => t.output r = []) = ENNReal.ofReal α :=
    (Run.event_iff _).mp hsucc |>.2
  have hfail : (tree c σ).mass (fun _ t => t.output = σ) < 1 := by
    have hSF := retry_success_add_fail h body halts
    rw [hS] at hSF
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr hα
    by_contra hge
    push Not at hge
    have : 1 < ENNReal.ofReal α + (tree c σ).mass (fun _ t => t.output = σ) :=
      lt_of_lt_of_le (by simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos)
        (add_le_add_right hge _)
    exact this.ne hSF.symm
  obtain ⟨hμ, hW⟩ := (Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)).mp hmean
  rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
  refine ⟨div_nonneg hμ hα.le, ?_⟩
  have hcast : (fun (_ : List Bool) (t : Trace Store) => ENNReal.ofReal (t.proposals : ℝ)) =
      fun _ t => (t.proposals : ℝ≥0∞) := by
    funext _ t; exact ENNReal.ofReal_natCast t.proposals
  rw [hcast, retry_weight_proposals h body halts hfail, ← hcast, hW, hS,
    ENNReal.ofReal_div_of_pos hα]

theorem retry_mean_steps (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    {α μ : ℝ} (hα : 0 < α)
    (hsucc : (tree c σ).event (fun t => t.output r = []) α)
    (hmean : (tree c σ).mean (fun _ t => (t.steps : ℝ)) μ) :
    (tree (loop r c) σ).mean (fun _ t => (t.steps : ℝ)) ((μ + 1) / α + 1) := by
  have hS : (tree c σ).mass (fun _ t => t.output r = []) = ENNReal.ofReal α :=
    (Run.event_iff _).mp hsucc |>.2
  have hfail : (tree c σ).mass (fun _ t => t.output = σ) < 1 := by
    have hSF := retry_success_add_fail h body halts
    rw [hS] at hSF
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal α := ENNReal.ofReal_pos.mpr hα
    by_contra hge
    push Not at hge
    have : 1 < ENNReal.ofReal α + (tree c σ).mass (fun _ t => t.output = σ) :=
      lt_of_lt_of_le (by simpa using ENNReal.add_lt_add_right ENNReal.one_ne_top hpos)
        (add_le_add_right hge _)
    exact this.ne hSF.symm
  obtain ⟨hμ, hW⟩ := (Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)).mp hmean
  rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
  refine ⟨by positivity, ?_⟩
  have hcast : (fun (_ : List Bool) (t : Trace Store) => ENNReal.ofReal (t.steps : ℝ)) =
      fun _ t => (t.steps : ℝ≥0∞) := by
    funext _ t; exact ENNReal.ofReal_natCast t.steps
  rw [hcast, retry_weight_steps h body halts hfail, ← hcast, hW, hS,
    ENNReal.ofReal_add (div_nonneg (by linarith) hα.le) zero_le_one,
    ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_add hμ zero_le_one, ENNReal.ofReal_one]

/-- Transferring resource expectations from `tree c σ` to `toRun c σ E` when every halting store
decodes via `E`. -/
theorem toRun_weight_of_decodes {α : Type} (c : Cmd) (σ : Store) (E : Code α)
    (hdec : ∀ u t, (tree c σ).leaf u = some t → ∃ x, t.output 0 = E.enc x)
    (g : List Bool → ℕ → ℕ → ℝ≥0∞) :
    (toRun c σ E).weight (fun u t => g u t.steps t.proposals) =
      (tree c σ).weight (fun u t => g u t.steps t.proposals) := by
  unfold Run.weight
  refine tsum_congr fun u => ?_
  cases h : (tree c σ).leaf u with
  | none =>
    have hnone : (toRun c σ E).leaf u = none := by
      cases h' : (toRun c σ E).leaf u with
      | none => rfl
      | some t =>
        obtain ⟨τ, hτ, -⟩ := toRun_leaf.mp h'
        rw [h] at hτ; cases hτ
    simp [hnone]
  | some t =>
    obtain ⟨x, hx⟩ := hdec u t h
    have hsome : (toRun c σ E).leaf u = some ⟨x, t.steps, t.proposals⟩ :=
      toRun_leaf.mpr ⟨t.output, h, hx⟩
    simp [hsome]

end RetryRenewal

end Cmd

/-! ## 3. Abstract renewal on an infinite sequence of independent trials (Section 14.10) -/

section AbstractRenewal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total nonnegative cost of an infinite sequence of trials up to and including the first trial
in `acc` (0-indexed: trial `i` is executed iff all earlier trials `j < i` failed). -/
noncomputable def trialTotalCost (acc : Set Ω) (T : Ω → ℝ≥0∞) (ω : ℕ → Ω) : ℝ≥0∞ :=
  ∑' i : ℕ, ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω

/-- **Section 14.10 (Abstract renewal identity)**:
On an infinite product of independent identical trials with probability measure `ν`,
acceptance event `acc` of positive probability, and arbitrary measurable nonnegative cost `T`
(with no independence assumed between `T` and `acc`), `E[∑_{i=1}^τ T_i] = E[T_1] / ν(acc)`. -/
theorem lintegral_trialTotalCost (ν : Measure Ω) [IsProbabilityMeasure ν]
    {acc : Set Ω} (hacc : MeasurableSet acc)
    {T : Ω → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ ω, trialTotalCost acc T ω ∂(Measure.infinitePi fun _ : ℕ => ν) =
      (∫⁻ x, T x ∂ν) / ν acc := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hprefix_meas : ∀ i : ℕ, MeasurableSet {ω : ℕ → Ω | ∀ j < i, ω j ∉ acc} := fun i => by
    have : {ω : ℕ → Ω | ∀ j < i, ω j ∉ acc} =
        ⋂ j : Fin i, (fun ω : ℕ → Ω => ω j) ⁻¹' accᶜ := by
      ext ω; simp [Fin.forall_iff]
    rw [this]
    exact MeasurableSet.iInter fun j => measurable_pi_apply _ hacc.compl
  have hterm : ∀ i : ℕ,
      ∫⁻ ω, ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω ∂μ =
        (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν := by
    intro i
    let A : Set (ℕ → Ω) := {ω | ∀ j < i, ω j ∉ acc}
    have hA_eq : A = Set.pi (Finset.range i) (fun _ => accᶜ) := by
      ext ω; simp [A, Set.mem_pi]
    have hind : ProbabilityTheory.IndepFun (A.indicator (fun _ => (1 : ℝ≥0∞)))
        (fun ω : ℕ → Ω => T (ω i)) μ := by
      let S₁ : Finset ℕ := Finset.range i
      let S₂ : Finset ℕ := {i}
      have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
      have hiIndep : ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → Ω) => ω k) μ :=
        ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : Ω) => x) (fun _ => measurable_id)
      have hIndepSets := hiIndep.indepFun_finset S₁ S₂ hdisj (fun k => measurable_pi_apply k)
      have hf1 : Measurable (fun f : S₁ → Ω =>
          (Set.pi Set.univ (fun _ : S₁ => accᶜ)).indicator (fun _ => (1 : ℝ≥0∞)) f) :=
        measurable_const.indicator
          (MeasurableSet.univ_pi fun _ => hacc.compl)
      have hf2 : Measurable (fun f : S₂ → Ω => T (f ⟨i, Finset.mem_singleton_self i⟩)) :=
        hT.comp (measurable_pi_apply _)
      have hcomp := hIndepSets.comp hf1 hf2
      have hfun1 : (fun ω : ℕ → Ω =>
            (Set.pi Set.univ (fun _ : S₁ => accᶜ)).indicator (fun _ => (1 : ℝ≥0∞))
              (fun j : S₁ => ω j.1)) = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω
        by_cases hω : ω ∈ A
        · have hω' : (fun j : S₁ => ω j.1) ∈ Set.pi Set.univ (fun _ : S₁ => accᶜ) := by
            intro j _; exact hω j.1 (Finset.mem_range.mp j.2)
          rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω]
        · have hω' : (fun j : S₁ => ω j.1) ∉ Set.pi Set.univ (fun _ : S₁ => accᶜ) := by
            intro hm; apply hω; intro j hj; exact hm ⟨j, Finset.mem_range.mpr hj⟩ (Set.mem_univ _)
          rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω]
      have hfun2 : (fun ω : ℕ → Ω => T (ω i)) =
          (fun f : S₂ → Ω => T (f ⟨i, Finset.mem_singleton_self i⟩)) ∘ (fun ω j => ω j.1) := rfl
      rw [← hfun1, hfun2]
      exact hcomp
    have hmul : ∀ ω, A.indicator (fun ω' => T (ω' i)) ω =
        A.indicator (fun _ => (1 : ℝ≥0∞)) ω * T (ω i) := fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    change ∫⁻ ω, A.indicator (fun ω' => T (ω' i)) ω ∂μ = (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν
    simp_rw [hmul]
    have hfact := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (f := A.indicator (fun _ => (1 : ℝ≥0∞))) (g := fun ω : ℕ → Ω => T (ω i))
      (measurable_const.indicator (hprefix_meas i))
      (hT.comp (measurable_pi_apply i)) hind
    change ∫⁻ ω, ((A.indicator (fun _ => (1 : ℝ≥0∞))) * (fun ω' : ℕ → Ω => T (ω' i))) ω ∂μ =
      (ν accᶜ) ^ i * ∫⁻ x, T x ∂ν
    rw [hfact, lintegral_indicator_const (hprefix_meas i), one_mul]
    have hμA : μ A = (ν accᶜ) ^ i := by
      rw [hA_eq, Measure.infinitePi_pi _ (fun _ _ => hacc.compl), Finset.prod_const, Finset.card_range]
    have hμT : ∫⁻ ω, T (ω i) ∂μ = ∫⁻ x, T x ∂ν := by
      have hmap : μ.map (fun ω : ℕ → Ω => ω i) = ν :=
        Measure.infinitePi_map_eval (fun _ : ℕ => ν) i
      rw [← hmap, lintegral_map hT (measurable_pi_apply i)]
    rw [hμA, hμT]
  change ∫⁻ ω, trialTotalCost acc T ω ∂μ = (∫⁻ x, T x ∂ν) / ν acc
  unfold trialTotalCost
  rw [lintegral_tsum (f := fun i ω =>
      ({ω' : ℕ → Ω | ∀ j < i, ω' j ∉ acc}).indicator (fun ω' => T (ω' i)) ω)
    (fun i => ((hT.comp (measurable_pi_apply i)).indicator (hprefix_meas i)).aemeasurable)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm, div_eq_mul_inv]
  congr 2
  rw [prob_compl_eq_one_sub hacc, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

end AbstractRenewal

/-! ## 4. Executed rounds `{D ≥ p}` and tail-to-expectation lemmas (Sections 14.4, 14.7) -/

section ExecutedRounds

/-- Pointwise sum over executed rounds `1 ≤ p ≤ D` written as an indicator `tsum` over `{D ≥ p}`. -/
theorem finset_Icc_sum_eq_tsum (D : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ p ∈ Finset.Icc 1 D, f p = ∑' p : ℕ, if 1 ≤ p ∧ p ≤ D then f p else 0 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 D)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_Icc] at hp
    simp [hp]
  · intro p hp
    rw [Finset.mem_Icc] at hp
    simp [hp]

/-- Pointwise sum over executed rounds `q + 1` for `q < D` (i.e. `q + 1 ≤ D`). -/
theorem finset_range_sum_eq_tsum (D : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ q ∈ Finset.range D, f (q + 1) = ∑' q : ℕ, if q + 1 ≤ D then f (q + 1) else 0 := by
  rw [tsum_eq_sum (s := Finset.range D)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have : q + 1 ≤ D := Finset.mem_range.mp hq
    simp [this]
  · intro q hq
    have : ¬ q + 1 ≤ D := by simp only [Finset.mem_range] at hq; omega
    simp [this]

/-- **Section 14.7**: For a `Run`, the expected sum of per-round costs `f p` over executed rounds
`1 ≤ p ≤ D` weights round `p` by `Pr(D ≥ p)` (not `Pr(D > p)`). -/
theorem Run.weight_round_sum {α : Type} (r : Run α) (D : List Bool → Trace α → ℕ)
    (f : ℕ → ℝ≥0∞) :
    r.weight (fun u t => ∑ p ∈ Finset.Icc 1 (D u t), f p) =
      ∑' p : ℕ, if 1 ≤ p then f p * r.mass (fun u t => p ≤ D u t) else 0 := by
  classical
  have hpoint : r.weight (fun u t => ∑ p ∈ Finset.Icc 1 (D u t), f p) =
      ∑' u : List Bool, ∑' p : ℕ,
        (r.leaf u).elim 0 fun t => (if 1 ≤ p ∧ p ≤ D u t then f p else 0) * 2⁻¹ ^ u.length := by
    unfold Run.weight
    refine tsum_congr fun u => ?_
    cases r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some, finset_Icc_sum_eq_tsum, ENNReal.tsum_mul_right]
  rw [hpoint, tsum_comm]
  refine tsum_congr fun p => ?_
  by_cases hp : 1 ≤ p
  · simp only [ite_eq_left hp, Run.mass, Run.weight, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    cases r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      by_cases hD : p ≤ D u t <;> simp [hp, hD]
  · simp only [ite_eq_right hp]
    refine tsum_eq_zero_iff.mpr fun u => ?_
    cases r.leaf u <;> simp [hp]

/-- 0-indexed form of `Run.weight_round_sum`: round `q + 1` is weighted by `Pr(D ≥ q + 1)`. -/
theorem Run.weight_round_sum_range {α : Type} (r : Run α) (D : List Bool → Trace α → ℕ)
    (f : ℕ → ℝ≥0∞) :
    r.weight (fun u t => ∑ q ∈ Finset.range (D u t), f (q + 1)) =
      ∑' q : ℕ, f (q + 1) * r.mass (fun u t => q + 1 ≤ D u t) := by
  classical
  have hpoint : r.weight (fun u t => ∑ q ∈ Finset.range (D u t), f (q + 1)) =
      ∑' u : List Bool, ∑' q : ℕ,
        (r.leaf u).elim 0 fun t => (if q + 1 ≤ D u t then f (q + 1) else 0) * 2⁻¹ ^ u.length := by
    unfold Run.weight
    refine tsum_congr fun u => ?_
    cases r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some, finset_range_sum_eq_tsum, ENNReal.tsum_mul_right]
  rw [hpoint, tsum_comm]
  refine tsum_congr fun q => ?_
  rw [Run.mass, Run.weight, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  cases r.leaf u with
  | none => simp
  | some t =>
    simp only [Option.elim_some]
    by_cases hD : q + 1 ≤ D u t <;> simp [hD]

/-- Measure-space version of `Run.weight_round_sum` (Section 14.7). -/
theorem lintegral_round_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D : Ω → ℕ} (hD : Measurable D) (f : ℕ → ℝ≥0∞) :
    ∫⁻ ω, (∑ p ∈ Finset.Icc 1 (D ω), f p) ∂μ =
      ∑' p : ℕ, if 1 ≤ p then f p * μ {ω | p ≤ D ω} else 0 := by
  have hcongr : (fun ω => ∑ p ∈ Finset.Icc 1 (D ω), f p) =
      fun ω => ∑' p : ℕ, ({ω' | 1 ≤ p ∧ p ≤ D ω'}).indicator (fun _ => f p) ω := by
    funext ω
    rw [finset_Icc_sum_eq_tsum]
    refine tsum_congr fun p => ?_
    by_cases h : 1 ≤ p ∧ p ≤ D ω <;> simp [h]
  rw [hcongr, lintegral_tsum]
  · refine tsum_congr fun p => ?_
    by_cases hp : 1 ≤ p
    · have hset : {ω' | 1 ≤ p ∧ p ≤ D ω'} = {ω' | p ≤ D ω'} := by ext ω'; simp [hp]
      rw [ite_eq_left hp, hset, lintegral_indicator_const (measurableSet_le (measurable_const (a := p)) hD)]
    · have hset : {ω' | 1 ≤ p ∧ p ≤ D ω'} = ∅ := by ext ω'; simp [hp]
      rw [ite_eq_right hp, hset, Set.indicator_empty, lintegral_zero]
  · intro p
    have hm : MeasurableSet {ω' | 1 ≤ p ∧ p ≤ D ω'} := by
      by_cases hp : 1 ≤ p
      · convert measurableSet_le (measurable_const (a := p)) hD using 1; ext ω'; simp [hp]
      · convert MeasurableSet.empty using 1; ext ω'; simp [hp]
    exact (measurable_const.indicator hm).aemeasurable

/-- Converting a strict tail bound `Pr(D > q) ≤ C_D * 2^(-q)` into the executed-round bound
`Pr(D ≥ q + 1) ≤ min 1 (C_D * 2^(-q))` (Section 14.7). -/
theorem Run.mass_ge_le_of_gt_tail {α : Type} (r : Run α) (D : List Bool → Trace α → ℕ)
    {C_D : ℝ≥0∞} (htail : ∀ q : ℕ, r.mass (fun u t => q < D u t) ≤ C_D * (2⁻¹ : ℝ≥0∞) ^ q)
    (q : ℕ) :
    r.mass (fun u t => q + 1 ≤ D u t) ≤ min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q) :=
  le_min (r.mass_le_one _) (by simpa [Nat.succ_le_iff] using htail q)

theorem sum_Icc_one_eq_sum_range (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ p ∈ Finset.Icc 1 n, f p = ∑ q ∈ Finset.range n, f (q + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Expected total cost of executed rounds bounded using the previous round's ambiguity tail
`Pr(D ≥ q + 1) ≤ min 1 (C_D * 2^(-q))` (Section 14.7). -/
theorem Run.weight_round_sum_le {α : Type} (r : Run α) (D : List Bool → Trace α → ℕ)
    (f : ℕ → ℝ≥0∞) {C_D : ℝ≥0∞}
    (htail : ∀ q : ℕ, r.mass (fun u t => q < D u t) ≤ C_D * (2⁻¹ : ℝ≥0∞) ^ q) :
    r.weight (fun u t => ∑ p ∈ Finset.Icc 1 (D u t), f p) ≤
      ∑' q : ℕ, f (q + 1) * min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q) := by
  have heq : (fun u t => ∑ p ∈ Finset.Icc 1 (D u t), f p) =
      fun u t => ∑ q ∈ Finset.range (D u t), f (q + 1) := by
    funext u t
    exact sum_Icc_one_eq_sum_range (D u t) f
  rw [heq, r.weight_round_sum_range]
  exact tsum_le_tsum fun q => mul_le_mul_right (r.mass_ge_le_of_gt_tail D htail q) _

/-- Telescoping identity `D^a = ∑_{p=0}^{D-1} ((p+1)^a - p^a)` for `a ≥ 1` (Section 14.4). -/
theorem nat_pow_eq_sum_diff (D : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    D ^ a = ∑ p ∈ Finset.range D, ((p + 1) ^ a - p ^ a) := by
  induction D with
  | zero =>
    simp [Nat.zero_pow (by omega : 0 < a)]
  | succ D ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hle : D ^ a ≤ (D + 1) ^ a := Nat.pow_le_pow_left (Nat.le_succ D) a
    omega

/-- Uniform moment bound from a geometric tail `Pr(D > q) ≤ C_D * 2^(-q)` (Section 14.4). -/
theorem Run.weight_pow_le_of_tail {α : Type} (r : Run α) (D : List Bool → Trace α → ℕ)
    {C_D : ℝ≥0∞} (htail : ∀ q : ℕ, r.mass (fun u t => q < D u t) ≤ C_D * (2⁻¹ : ℝ≥0∞) ^ q)
    {a : ℕ} (ha : 1 ≤ a) :
    r.weight (fun u t => ((D u t : ℕ) : ℝ≥0∞) ^ a) ≤
      C_D * ENNReal.ofReal (geomPolySum a) := by
  have hpoint : r.weight (fun u t => ((D u t : ℕ) : ℝ≥0∞) ^ a) ≤
      r.weight (fun u t => ∑ q ∈ Finset.range (D u t), ((q + 1 : ℕ) : ℝ≥0∞) ^ a) := by
    refine r.weight_mono fun u t _ => ?_
    have h1 : (D u t) ^ a ≤ ∑ q ∈ Finset.range (D u t), (q + 1) ^ a := by
      rw [nat_pow_eq_sum_diff (D u t) ha]
      exact Finset.sum_le_sum fun q _ => Nat.sub_le _ _
    exact_mod_cast h1
  calc r.weight (fun u t => ((D u t : ℕ) : ℝ≥0∞) ^ a)
      ≤ r.weight (fun u t => ∑ q ∈ Finset.range (D u t), ((q + 1 : ℕ) : ℝ≥0∞) ^ a) := hpoint
    _ = ∑' q : ℕ, ((q + 1 : ℕ) : ℝ≥0∞) ^ a * r.mass (fun u t => q + 1 ≤ D u t) :=
        r.weight_round_sum_range D (fun p => (p : ℝ≥0∞) ^ a)
    _ ≤ ∑' q : ℕ, ((q + 1 : ℕ) : ℝ≥0∞) ^ a * (C_D * (2⁻¹ : ℝ≥0∞) ^ q) :=
        tsum_le_tsum fun q =>
          mul_le_mul_right ((r.mass_ge_le_of_gt_tail D htail q).trans (min_le_right _ _)) _
    _ = C_D * ∑' q : ℕ, ((q + 1 : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ q := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => by ring
    _ = C_D * ENNReal.ofReal (geomPolySum a) := by
        rw [tsum_one_add_pow_mul_half_pow_ennreal]

end ExecutedRounds

/-! ## 5. Product geometric block indices and double sums (Sections 14.3, 14.8) -/

section DoubleSums

/-- Probability `∏_{i} 2^{-(t_i + 1)}` of a tuple `t : Fin d → ℕ` of independent geometric(1/2)
block indices (Section 14.3). -/
noncomputable def blockProb (d : ℕ) (t : Fin d → ℕ) : ℝ≥0∞ :=
  ∏ i : Fin d, (2⁻¹ : ℝ≥0∞) ^ (t i + 1)

theorem blockProb_eq (d : ℕ) (t : Fin d → ℕ) :
    blockProb d t = (2⁻¹ : ℝ≥0∞) ^ ((∑ i : Fin d, t i) + d) := by
  unfold blockProb
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Factoring a `tsum` over `Fin d → ℕ` of a product of coordinate functions. -/
theorem tsum_pi_prod_ennreal : ∀ (d : ℕ) (f : Fin d → ℕ → ℝ≥0∞),
    (∑' t : Fin d → ℕ, ∏ i : Fin d, f i (t i)) = ∏ i : Fin d, ∑' m : ℕ, f i m
  | 0, f => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  | d + 1, f => by
    let e : (ℕ × (Fin d → ℕ)) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun t => (t 0, fun i => t i.succ)
        left_inv := fun ⟨m, g⟩ => by ext <;> simp
        right_inv := fun t => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.tsum_eq]
    have hsplit : (∑' p : ℕ × (Fin d → ℕ), ∏ i : Fin (d + 1), f i (e p i)) =
        ∑' p : ℕ × (Fin d → ℕ), f 0 p.1 * ∏ i : Fin d, f i.succ (p.2 i) := by
      refine tsum_congr fun p => ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hsplit, tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, Fin.prod_univ_succ, tsum_pi_prod_ennreal d (fun i => f i.succ)]

theorem tsum_geom_half : ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1) = 1 := by
  simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem tsum_blockProb (d : ℕ) : ∑' t : Fin d → ℕ, blockProb d t = 1 := by
  unfold blockProb
  rw [tsum_pi_prod_ennreal d (fun _ m => (2⁻¹ : ℝ≥0∞) ^ (m + 1))]
  simp [tsum_geom_half]

/-- Pointwise bound `1 + ∑ t_i ≤ ∏ (1 + t_i)` for any nonnegative integer tuple. -/
theorem one_add_sum_le_prod : ∀ (d : ℕ) (t : Fin d → ℕ),
    1 + ∑ i : Fin d, t i ≤ ∏ i : Fin d, (1 + t i)
  | 0, _ => by simp
  | d + 1, t => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ih := one_add_sum_le_prod d (fun i => t i.succ)
    set S := ∑ i : Fin d, t i.succ
    set P := ∏ i : Fin d, (1 + t i.succ)
    calc 1 + (t 0 + S) ≤ (1 + t 0) * (1 + S) := by nlinarith
      _ ≤ (1 + t 0) * P := Nat.mul_le_mul_left _ ih

/-- Every integer moment of `1 + K` under the product geometric distribution is finite,
bounded explicitly by `(2⁻¹ * geomPolySum a)^d` (Section 14.3). -/
theorem tsum_block_moment_le (d a : ℕ) :
    ∑' t : Fin d → ℕ, ((1 + ∑ i : Fin d, t i : ℕ) : ℝ≥0∞) ^ a * blockProb d t ≤
      (2⁻¹ * ENNReal.ofReal (geomPolySum a)) ^ d := by
  calc ∑' t : Fin d → ℕ, ((1 + ∑ i : Fin d, t i : ℕ) : ℝ≥0∞) ^ a * blockProb d t
      ≤ ∑' t : Fin d → ℕ, ((∏ i : Fin d, (1 + t i) : ℕ) : ℝ≥0∞) ^ a * blockProb d t := by
        refine tsum_le_tsum fun t => ?_
        gcongr
        exact_mod_cast one_add_sum_le_prod d t
    _ = ∑' t : Fin d → ℕ, ∏ i : Fin d, (((1 + t i : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ (t i + 1)) := by
        refine tsum_congr fun t => ?_
        unfold blockProb
        rw [Nat.cast_prod, ← Finset.prod_pow, Finset.prod_mul_distrib]
    _ = ∏ _i : Fin d, ∑' m : ℕ, ((1 + m : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ (m + 1) :=
        tsum_pi_prod_ennreal d (fun _ m => ((1 + m : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ (m + 1))
    _ = (∑' m : ℕ, ((1 + m : ℕ) : ℝ≥0∞) ^ a * (2⁻¹ : ℝ≥0∞) ^ (m + 1)) ^ d := by
        simp [Finset.prod_const]
    _ = (2⁻¹ * ENNReal.ofReal (geomPolySum a)) ^ d := by
        congr 1
        rw [← tsum_one_add_pow_mul_half_pow_ennreal, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [pow_succ', add_comm 1 m]
        ring

theorem tsum_block_moment_ne_top (d a : ℕ) :
    (∑' t : Fin d → ℕ, ((1 + ∑ i : Fin d, t i : ℕ) : ℝ≥0∞) ^ a * blockProb d t) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
    (tsum_block_moment_le d a)

/-- Expected value of a single geometric(1/2) block index is `1`. -/
theorem tsum_geom_half_mean : ∑' m : ℕ, (m : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 1) = 1 := by
  rw [ennreal_tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have h1 : (∑' m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (m + 2)) =
      2⁻¹ * 2⁻¹ * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ m := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [pow_succ', pow_succ']
    ring
  rw [h1, tsum_succ_mul_pow, ENNReal.one_sub_inv_two, inv_inv]
  have hc : (2⁻¹ : ℝ≥0∞) * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  calc (2⁻¹ : ℝ≥0∞) * 2⁻¹ * (2 * 2) = (2⁻¹ * 2) * (2⁻¹ * 2) := by ring
    _ = 1 := by rw [hc, one_mul]

/-- Section 14.3: `E[K] = d` for `K = ∑_{i : Fin d} t_i`. -/
theorem tsum_blockSum_eq (d : ℕ) :
    ∑' t : Fin d → ℕ, ((∑ i : Fin d, t i : ℕ) : ℝ≥0∞) * blockProb d t = d := by
  have hsum : (∑' t : Fin d → ℕ, ((∑ i : Fin d, t i : ℕ) : ℝ≥0∞) * blockProb d t) =
      ∑ i : Fin d, ∑' t : Fin d → ℕ, (t i : ℝ≥0∞) * blockProb d t := by
    simp_rw [Nat.cast_sum, Finset.sum_mul]
    exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
  rw [hsum]
  have hcoord : ∀ i : Fin d, ∑' t : Fin d → ℕ, (t i : ℝ≥0∞) * blockProb d t = 1 := by
    intro i
    have hprod : ∀ t : Fin d → ℕ, (t i : ℝ≥0∞) * blockProb d t =
        ∏ j : Fin d, (if j = i then (t j : ℝ≥0∞) else 1) * (2⁻¹ : ℝ≥0∞) ^ (t j + 1) := by
      intro t
      unfold blockProb
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    simp_rw [hprod]
    rw [tsum_pi_prod_ennreal d (fun j m => (if j = i then (m : ℝ≥0∞) else 1) * (2⁻¹ : ℝ≥0∞) ^ (m + 1))]
    have h1 : ∀ j : Fin d, (∑' m : ℕ, (if j = i then (m : ℝ≥0∞) else 1) * (2⁻¹ : ℝ≥0∞) ^ (m + 1)) = 1 := by
      intro j
      by_cases hji : j = i
      · simp [hji, tsum_geom_half_mean]
      · simp [hji, tsum_geom_half]
    exact Finset.prod_eq_one fun j _ => h1 j
  simp [hcoord]

/-- Counting weak compositions of `k` into `d + 1` nonnegative parts: `C(k + d, d)` (Equation 14.1). -/
theorem weakComp_card : ∀ (d k : ℕ),
    ((Finset.univ : Finset (Fin (d + 1) → Fin (k + 1))).filter
      (fun t => ∑ i : Fin (d + 1), (t i : ℕ) = k)).card = Nat.choose (k + d) d
  | 0, k => by
    have hsingle : ((Finset.univ : Finset (Fin 1 → Fin (k + 1))).filter
        (fun t => ∑ i : Fin 1, (t i : ℕ) = k)) = {fun _ => ⟨k, Nat.lt_succ_self k⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
        Finset.mem_singleton]
      constructor
      · intro h
        funext i
        rw [Fin.eq_zero i]
        exact Fin.ext h
      · intro h; simp [h]
    rw [hsingle, Finset.card_singleton, Nat.choose_zero_right]
  | d + 1, k => by
    let S (d' k' : ℕ) : Finset (Fin (d' + 1) → Fin (k' + 1)) :=
      Finset.univ.filter fun t => ∑ i, (t i : ℕ) = k'
    let consFun (m : Fin (k + 1)) (f : Fin (d + 1) → Fin (k - m.1 + 1)) :
        Fin (d + 2) → Fin (k + 1) :=
      Fin.cons m fun j => ⟨(f j : ℕ), by have := (f j).2; omega⟩
    let consEmb (m : Fin (k + 1)) :
        (Fin (d + 1) → Fin (k - m.1 + 1)) ↪ (Fin (d + 2) → Fin (k + 1)) :=
      ⟨consFun m, by
        intro f g hfg
        funext j
        have h := congrFun hfg j.succ
        simp only [consFun, Fin.cons_succ, Fin.mk.injEq] at h
        exact Fin.ext h⟩
    have hbiUnion : S (d + 1) k =
        (Finset.univ : Finset (Fin (k + 1))).biUnion fun m =>
          (S d (k - m.1)).map (consEmb m) := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro ht
        rw [Fin.sum_univ_succ] at ht
        refine ⟨t 0,
          fun j => ⟨(t j.succ : ℕ), by
            have hle : (t j.succ : ℕ) ≤ ∑ i : Fin (d + 1), (t i.succ : ℕ) :=
              Finset.single_le_sum (f := fun i : Fin (d + 1) => (t i.succ : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega⟩,
          ?_, ?_⟩
        · simp only; omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · exact Fin.ext rfl
          · intro j
            exact Fin.ext rfl
      · rintro ⟨m, f, hf, rfl⟩
        rw [Fin.sum_univ_succ]
        have h0 : (consEmb m f 0 : ℕ) = m.1 := by
          change (consFun m f 0 : ℕ) = m.1; simp [consFun]
        have hs : ∀ j : Fin (d + 1), (consEmb m f j.succ : ℕ) = (f j : ℕ) := fun j => by
          change (consFun m f j.succ : ℕ) = (f j : ℕ); simp [consFun]
        simp_rw [h0, hs]
        have hm : m.1 ≤ k := Nat.lt_succ_iff.mp m.2
        omega
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (k + 1))) : Set (Fin (k + 1)))
        (fun m : Fin (k + 1) => (S d (k - m.1)).map (consEmb m)) := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_map] at ht₁ ht₂
      obtain ⟨f₁, -, rfl⟩ := ht₁
      obtain ⟨f₂, -, hf₂⟩ := ht₂
      have h0 : consEmb m₂ f₂ 0 = consEmb m₁ f₁ 0 := congrFun hf₂ 0
      change consFun m₂ f₂ 0 = consFun m₁ f₁ 0 at h0
      simp only [consFun, Fin.cons_zero] at h0
      exact hne h0.symm
    change (S (d + 1) k).card = Nat.choose (k + (d + 1)) (d + 1)
    rw [hbiUnion, Finset.card_biUnion hdisj]
    simp only [Finset.card_map]
    have hsum : ∑ m : Fin (k + 1), (S d (k - m.1)).card =
        ∑ r ∈ Finset.range (k + 1), Nat.choose (r + d) d := by
      rw [Fin.sum_univ_eq_sum_range (fun m => (S d (k - m)).card) (k + 1)]
      have hcard : ∀ m ∈ Finset.range (k + 1), (S d (k - m)).card = Nat.choose (k - m + d) d :=
        fun m _ => weakComp_card d (k - m)
      rw [Finset.sum_congr rfl hcard]
      exact Finset.sum_range_reflect (fun r => Nat.choose (r + d) d) (k + 1)
    rw [hsum]
    clear hbiUnion hdisj hsum S consEmb consFun
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : k + (d + 1) = k + d + 1 := by omega
      have h2 : k + 1 + (d + 1) = (k + d + 1) + 1 := by omega
      have h3 : k + 1 + d = k + d + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (k + d + 1) d, add_comm]

/-- **Equation (14.1)**: For `d ≥ 1`, `Pr(K = k) = C(k + d - 1, d - 1) * 2^{-(k + d)}`. -/
theorem blockSum_law (d k : ℕ) (hd : 1 ≤ d) :
    (∑' t : Fin d → ℕ, if ∑ i : Fin d, t i = k then blockProb d t else 0) =
      (Nat.choose (k + d - 1) (d - 1) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (k + d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hkd : k + (d' + 1) - 1 = k + d' := by omega
  have hd' : d' + 1 - 1 = d' := by omega
  rw [hkd, hd']
  let S : Finset (Fin (d' + 1) → Fin (k + 1)) :=
    Finset.univ.filter fun t => ∑ i, (t i : ℕ) = k
  let emb : (Fin (d' + 1) → Fin (k + 1)) ↪ (Fin (d' + 1) → ℕ) :=
    ⟨fun t i => (t i : ℕ), fun t₁ t₂ h => by
      funext i; exact Fin.ext (congrFun h i)⟩
  rw [tsum_eq_sum (s := S.map emb)]
  · rw [Finset.sum_map]
    have hconst : ∀ t ∈ S, (if ∑ i, (emb t i) = k then blockProb (d' + 1) (emb t) else 0) =
        (2⁻¹ : ℝ≥0∞) ^ (k + (d' + 1)) := by
      intro t ht
      have hsum : ∑ i, (t i : ℕ) = k := (Finset.mem_filter.mp ht).2
      have hemb : ∑ i, emb t i = k := hsum
      rw [ite_eq_left hemb, blockProb_eq, hemb]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, weakComp_card d' k]
  · intro t ht
    by_cases hsum : ∑ i : Fin (d' + 1), t i = k
    · exfalso
      apply ht
      rw [Finset.mem_map]
      refine ⟨fun i => ⟨t i, by
        have hle : t i ≤ ∑ j : Fin (d' + 1), t j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩, ?_, ?_⟩
      · simp [S, hsum]
      · funext i; rfl
    · simp [hsum]

/-! ### Separating `L` and `(p, K)` and bounding the double sum (Section 14.8) -/

/-- Section 14.8 pointwise separation: for `L ≥ 1` and `v = p + K + 2`,
`v^a * B.soft (L + v)` factors into `B.soft L` times a product of powers of `1 + K` and `1 + p`. -/
theorem poly_soft_split_bound (B : Budget) {L : ℕ} (hL : 1 ≤ L) (a p K : ℕ) :
    ((p + K + 2 : ℕ) : ℝ) ^ a * B.soft (L + (p + K + 2)) ≤
      B.soft L * (3 : ℝ) ^ (a + B.degree + 1) *
        ((1 + K : ℕ) : ℝ) ^ (a + B.degree + 1) *
        ((1 + p : ℕ) : ℝ) ^ (a + B.degree + 1) := by
  have hsplit := B.soft_split hL (p + K + 2)
  have h1 : (p + K + 2 : ℕ) ≤ 3 * (1 + K) * (1 + p) := by nlinarith
  have h2 : 1 + ((p + K + 2 : ℕ) : ℝ) ≤ 3 * ((1 + K : ℕ) : ℝ) * ((1 + p : ℕ) : ℝ) := by
    have : 1 + (p + K + 2) ≤ 3 * (1 + K) * (1 + p) := by nlinarith
    exact_mod_cast this
  have h1r : ((p + K + 2 : ℕ) : ℝ) ≤ 3 * ((1 + K : ℕ) : ℝ) * ((1 + p : ℕ) : ℝ) := by
    exact_mod_cast h1
  have hBnonneg : 0 ≤ B.soft L := B.soft_nonneg L
  calc ((p + K + 2 : ℕ) : ℝ) ^ a * B.soft (L + (p + K + 2))
      ≤ ((p + K + 2 : ℕ) : ℝ) ^ a * (B.soft L * (1 + ((p + K + 2 : ℕ) : ℝ)) ^ (B.degree + 1)) := by
        gcongr
    _ ≤ (3 * ((1 + K : ℕ) : ℝ) * ((1 + p : ℕ) : ℝ)) ^ a *
          (B.soft L * (3 * ((1 + K : ℕ) : ℝ) * ((1 + p : ℕ) : ℝ)) ^ (B.degree + 1)) := by
        gcongr
    _ = B.soft L * (3 * ((1 + K : ℕ) : ℝ) * ((1 + p : ℕ) : ℝ)) ^ (a + (B.degree + 1)) := by
        rw [pow_add]; ring
    _ = B.soft L * (3 : ℝ) ^ (a + B.degree + 1) *
          ((1 + K : ℕ) : ℝ) ^ (a + B.degree + 1) *
          ((1 + p : ℕ) : ℝ) ^ (a + B.degree + 1) := by
        rw [mul_pow, mul_pow, add_assoc]; ring

/-- Inner sum over executed depths `p = q + 1 ≥ 1` with geometric tail `min 1 (C_D * 2^(-q))`
(Section 14.8). -/
theorem inner_depth_sum_le (B : Budget) {L : ℕ} (hL : 1 ≤ L) (a K : ℕ) (C_D : ℝ≥0∞) :
    (∑' q : ℕ, ((q + 1 + K + 2 : ℕ) : ℝ≥0∞) ^ a *
        ENNReal.ofReal (B.soft (L + (q + 1 + K + 2))) *
        min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q)) ≤
      ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ (a + B.degree + 1) * C_D *
        ENNReal.ofReal (geomPolySum (a + B.degree + 1)) *
        ((1 + K : ℕ) : ℝ≥0∞) ^ (a + B.degree + 1) := by
  set e := a + B.degree + 1
  have hterm : ∀ q : ℕ,
      ((q + 1 + K + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + K + 2))) *
          min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q) ≤
        ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
          (((q + 1 : ℕ) : ℝ≥0∞) ^ e * (2⁻¹ : ℝ≥0∞) ^ q) := by
    intro q
    have hreal := poly_soft_split_bound B hL a (q + 1) K
    have hq2 : (1 + (q + 1) : ℕ) ≤ 2 * (q + 1) := by omega
    have hB0 : 0 ≤ B.soft L := B.soft_nonneg L
    have hreal2 : ((q + 1 + K + 2 : ℕ) : ℝ) ^ a * B.soft (L + (q + 1 + K + 2)) ≤
        B.soft L * (6 : ℝ) ^ e * ((1 + K : ℕ) : ℝ) ^ e * ((q + 1 : ℕ) : ℝ) ^ e := by
      have hq2r : ((1 + (q + 1) : ℕ) : ℝ) ^ e ≤ (2 : ℝ) ^ e * ((q + 1 : ℕ) : ℝ) ^ e := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq2) e
      calc ((q + 1 + K + 2 : ℕ) : ℝ) ^ a * B.soft (L + (q + 1 + K + 2))
          ≤ B.soft L * (3 : ℝ) ^ e * ((1 + K : ℕ) : ℝ) ^ e * ((1 + (q + 1) : ℕ) : ℝ) ^ e := hreal
        _ ≤ B.soft L * (3 : ℝ) ^ e * ((1 + K : ℕ) : ℝ) ^ e *
              ((2 : ℝ) ^ e * ((q + 1 : ℕ) : ℝ) ^ e) := by gcongr
        _ = B.soft L * (3 * 2 : ℝ) ^ e * ((1 + K : ℕ) : ℝ) ^ e * ((q + 1 : ℕ) : ℝ) ^ e := by
              rw [mul_pow]; ring
        _ = B.soft L * (6 : ℝ) ^ e * ((1 + K : ℕ) : ℝ) ^ e * ((q + 1 : ℕ) : ℝ) ^ e := by norm_num
    have henn : ((q + 1 + K + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + K + 2))) ≤
        ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
          ((q + 1 : ℕ) : ℝ≥0∞) ^ e := by
      have hle := ENNReal.ofReal_le_ofReal hreal2
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast] at hle
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hB0, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast] at hle
      exact hle
    calc ((q + 1 + K + 2 : ℕ) : ℝ≥0∞) ^ a *
            ENNReal.ofReal (B.soft (L + (q + 1 + K + 2))) *
            min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q)
        ≤ (ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
            ((q + 1 : ℕ) : ℝ≥0∞) ^ e) * (C_D * (2⁻¹ : ℝ≥0∞) ^ q) :=
          mul_le_mul' henn (min_le_right _ _)
      _ = ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
            (((q + 1 : ℕ) : ℝ≥0∞) ^ e * (2⁻¹ : ℝ≥0∞) ^ q) := by ring
  calc (∑' q : ℕ, ((q + 1 + K + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + K + 2))) *
          min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q))
      ≤ ∑' q : ℕ, ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
          (((q + 1 : ℕ) : ℝ≥0∞) ^ e * (2⁻¹ : ℝ≥0∞) ^ q) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ((1 + K : ℕ) : ℝ≥0∞) ^ e *
          ∑' q : ℕ, ((q + 1 : ℕ) : ℝ≥0∞) ^ e * (2⁻¹ : ℝ≥0∞) ^ q := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ENNReal.ofReal (geomPolySum e) *
          ((1 + K : ℕ) : ℝ≥0∞) ^ e := by
        rw [tsum_one_add_pow_mul_half_pow_ennreal]; ring

/-- **Section 14.8 (Double sum over block tuples `t` and depths `p = q + 1`)**:
Explicit `ℝ≥0∞` upper bound factoring `B.soft L` out of the double sum over both `t : Fin d → ℕ`
and `q : ℕ`. -/
theorem double_sum_block_depth_le (B : Budget) {L : ℕ} (hL : 1 ≤ L) (d a : ℕ) (C_D : ℝ≥0∞) :
    (∑' t : Fin d → ℕ, blockProb d t *
      (∑' q : ℕ, ((q + 1 + (∑ i : Fin d, t i) + 2 : ℕ) : ℝ≥0∞) ^ a *
        ENNReal.ofReal (B.soft (L + (q + 1 + (∑ i : Fin d, t i) + 2))) *
        min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q))) ≤
      ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ (a + B.degree + 1) * C_D *
        ENNReal.ofReal (geomPolySum (a + B.degree + 1)) *
        (2⁻¹ * ENNReal.ofReal (geomPolySum (a + B.degree + 1))) ^ d := by
  set e := a + B.degree + 1
  set M := ENNReal.ofReal (B.soft L) * (6 : ℝ≥0∞) ^ e * C_D * ENNReal.ofReal (geomPolySum e)
  calc (∑' t : Fin d → ℕ, blockProb d t *
        (∑' q : ℕ, ((q + 1 + (∑ i : Fin d, t i) + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + (∑ i : Fin d, t i) + 2))) *
          min 1 (C_D * (2⁻¹ : ℝ≥0∞) ^ q)))
      ≤ ∑' t : Fin d → ℕ, blockProb d t * (M * ((1 + ∑ i : Fin d, t i : ℕ) : ℝ≥0∞) ^ e) :=
        tsum_le_tsum fun t =>
          mul_le_mul_right (inner_depth_sum_le B hL a (∑ i, t i) C_D) _
    _ = M * ∑' t : Fin d → ℕ, ((1 + ∑ i : Fin d, t i : ℕ) : ℝ≥0∞) ^ e * blockProb d t := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun t => by ring
    _ ≤ M * (2⁻¹ * ENNReal.ofReal (geomPolySum e)) ^ d :=
        mul_le_mul_right (tsum_block_moment_le d e) _

/-- **Section 14.8 (Uniform `Budget` for the double sum)**:
The multiplicative constant depends only on `(B, d, a, C_D)`, never on `L`, so the expected
per-trial decision time is `Õ(L)` uniformly over all inputs `b`. -/
theorem double_sum_budget (B : Budget) (d a : ℕ) {C_D : ℝ} (hC : 0 < C_D) :
    ∃ B' : Budget, ∀ L : ℕ, 1 ≤ L →
      (∑' t : Fin d → ℕ, blockProb d t *
        (∑' q : ℕ, ((q + 1 + (∑ i : Fin d, t i) + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + (∑ i : Fin d, t i) + 2))) *
          min 1 (ENNReal.ofReal C_D * (2⁻¹ : ℝ≥0∞) ^ q))) ≤
        ENNReal.ofReal (B'.soft L) := by
  set e := a + B.degree + 1
  set κ : ℝ := (6 : ℝ) ^ e * C_D * geomPolySum e * (2⁻¹ * geomPolySum e) ^ d
  have hg := geomPolySum_pos e
  have hκ : 0 < κ := by positivity
  refine ⟨B.scale κ hκ, fun L hL => ?_⟩
  refine (double_sum_block_depth_le B hL d a (ENNReal.ofReal C_D)).trans ?_
  rw [Budget.soft_scale, mul_comm κ (B.soft L), ENNReal.ofReal_mul (B.soft_nonneg L)]
  have hκ_eq : ENNReal.ofReal κ =
      (6 : ℝ≥0∞) ^ e * ENNReal.ofReal C_D * ENNReal.ofReal (geomPolySum e) *
        (2⁻¹ * ENNReal.ofReal (geomPolySum e)) ^ d := by
    dsimp only [κ]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  rw [hκ_eq]
  exact le_of_eq (by ring)

/-- Single-index `Budget` bound for label selection (Section 14.8, `K = 0`). -/
theorem single_sum_budget (B : Budget) (a : ℕ) {C_J : ℝ} (hC : 0 < C_J) :
    ∃ B' : Budget, ∀ L : ℕ, 1 ≤ L →
      (∑' q : ℕ, ((q + 1 + 2 : ℕ) : ℝ≥0∞) ^ a *
          ENNReal.ofReal (B.soft (L + (q + 1 + 2))) *
          min 1 (ENNReal.ofReal C_J * (2⁻¹ : ℝ≥0∞) ^ q)) ≤
        ENNReal.ofReal (B'.soft L) := by
  obtain ⟨B', hB'⟩ := double_sum_budget B 0 a hC
  refine ⟨B', fun L hL => ?_⟩
  have h := hB' L hL
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton] at h
  simpa [blockProb] using h

end DoubleSums

end EntropyFiber
