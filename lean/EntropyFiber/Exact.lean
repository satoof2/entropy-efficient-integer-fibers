module

public import EntropyFiber.Renewal
public import EntropyFiber.Trial
public import EntropyFiber.Sampler
public import EntropyFiber.Modes
public import EntropyFiber.Prepare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Ticket 35: assembling Theorem A (Chapters 3 and 14)

The sampler prepares the input, branches on the empty and zero-dimensional cases, and otherwise
repeats one trial until it accepts. This module proves the parts that do not depend on the
implementation of the trial (34) or of the mode list (18):

1. Retries (Sections 14.6, 14.10). If one trial halts almost surely, either restores the whole store or
   empties the guard, and on success writes `some x` with mass `α · π x`, then the loop halts
   almost surely, every halting store carries `some x`, and the law of `x` is exactly `π`.
   A rejection inside a trial is not an output: the empty symbol is reserved for the empty fiber.
2. Costs. The loop takes `(μ + 1) / α + 1` steps, `ν / α` proposals and `β / α` bits in
   expectation, where `μ`, `ν`, `β` are the means of one trial.
3. Deterministic preparation and branching are prefixes that shift steps and proposals only.
4. The empty and zero-dimensional branches are deterministic runs without proposals.
5. The constant `1 / T.loss` of 24 bounds the retries; budgets combine into one budget.
6. `theoremA_of_cases` gives Theorem A for one program from a certificate for every input.

7. Connection to 34 and 18. A compiled trial with `Sampler.Restart.Implements` gives the
   contract for the restart body, one proposal per trial and a time budget fixed before the
   input (`case_of_implements`, `case_of_trial`). A zero-dimensional face gives a one-point
   fiber by `Modes.zeroModes_eq`.

The remaining obligations of 34 (the probe and arrangement programs of `trialCmd` and their
costs) and of 18 (the executed enumeration) enter as explicit hypotheses. The final theorem is
conditional on them until the implementations are connected.
-/

@[expose] public section

open scoped ENNReal

namespace EntropyFiber.Exact

open Cmd

variable {s m : ℕ}

/-- The output code of the public sampler. -/
abbrev out (m : ℕ) : Code (Outcome m) := (Code.point m).option

/-! ## 1. The public record of a program -/

section Record

variable {α : Type} {c : Cmd} {σ : Store} {E : Code α}

open Classical in
/-- The public record keeps exactly the halting stores whose register 0 decodes. -/
theorem toRun_weight (c : Cmd) (σ : Store) (E : Code α)
    (g : List Bool → Trace α → ℝ≥0∞) :
    (toRun c σ E).weight g = (tree c σ).weight fun u t =>
      if h : ∃ x, t.output 0 = E.enc x then g u ⟨h.choose, t.steps, t.proposals⟩ else 0 := by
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
    by_cases hx : ∃ x, t.output 0 = E.enc x
    · have hsome : (toRun c σ E).leaf u = some ⟨hx.choose, t.steps, t.proposals⟩ :=
        toRun_leaf.mpr ⟨t.output, by cases t; exact h, hx.choose_spec⟩
      simp [hsome, hx]
    · have hnone : (toRun c σ E).leaf u = none := by
        cases h' : (toRun c σ E).leaf u with
        | none => rfl
        | some t' =>
          obtain ⟨τ, hτ, he⟩ := toRun_leaf.mp h'
          rw [h] at hτ
          cases hτ
          exact absurd ⟨_, he⟩ hx
      simp [hnone, hx]

/-- Event masses of the public record are masses of decoding stores. -/
theorem toRun_mass (c : Cmd) (σ : Store) (E : Code α) (P : α → Prop) :
    (toRun c σ E).mass (fun _ t => P t.output) =
      (tree c σ).mass fun _ t => ∃ x, t.output 0 = E.enc x ∧ P x := by
  classical
  rw [Run.mass, toRun_weight, Run.mass]
  refine Run.weight_congr _ fun u t _ => ?_
  by_cases hx : ∃ x, t.output 0 = E.enc x
  · have hiff : P hx.choose ↔ ∃ x, t.output 0 = E.enc x ∧ P x := by
      constructor
      · exact fun h => ⟨_, hx.choose_spec, h⟩
      · rintro ⟨x, hx', hP⟩
        rwa [E.injective (hx.choose_spec.symm.trans hx')]
    simp only [hx, ↓reduceDIte]
    exact if_congr hiff rfl rfl
  · have : ¬ ∃ x, t.output 0 = E.enc x ∧ P x := fun ⟨x, h, _⟩ => hx ⟨x, h⟩
    simp [hx, this]

/-- When every halting store decodes, a nonnegative mean of the resources is the same on the
public record and on the store tree. -/
theorem toRun_mean_iff (hdec : ∀ u t, (tree c σ).leaf u = some t → ∃ x, t.output 0 = E.enc x)
    {f : List Bool → ℕ → ℕ → ℝ} (hf : ∀ u n p, 0 ≤ f u n p) {a : ℝ} :
    (toRun c σ E).mean (fun u t => f u t.steps t.proposals) a ↔
      (tree c σ).mean (fun u t => f u t.steps t.proposals) a := by
  rw [Run.mean_iff _ fun u t => hf _ _ _, Run.mean_iff _ fun u t => hf _ _ _,
    toRun_weight_of_decodes c σ E hdec fun u n p => ENNReal.ofReal (f u n p)]

end Record

/-! ## 2. Retries of one trial (Sections 14.6, 14.10) -/

/-- The execution contract of one trial body `c` with guard `r` from the store `σ`.
A trial halts almost surely; it either restores the whole store (an internal rejection) or
empties the guard and writes `some x` in register 0. The success probability is `α > 0` and the
success mass with output `x` is `α · π x`. -/
structure Contract (r : ℕ) (c : Cmd) (σ : Store) (α : ℝ) (π : Point m → ℝ) : Prop where
  guard : σ r ≠ []
  halts : (tree c σ).mass (fun _ _ => True) = 1
  shape : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = []
  emits : ∀ u t, (tree c σ).leaf u = some t → t.output r = [] →
    ∃ x, t.output 0 = (out m).enc (some x)
  pos : 0 < α
  success : (tree c σ).event (fun t => t.output r = []) α
  law : ∀ x, (tree c σ).mass (fun _ t => t.output r = [] ∧ t.output 0 = (out m).enc (some x)) =
    ENNReal.ofReal (α * π x)
  nonneg : ∀ x, 0 ≤ π x

namespace Contract

variable {r : ℕ} {c : Cmd} {σ : Store} {α : ℝ} {π : Point m → ℝ}

theorem success_mass (h : Contract r c σ α π) :
    (tree c σ).mass (fun _ t => t.output r = []) = ENNReal.ofReal α :=
  ((Run.event_iff _).mp h.success).2

/-- The rejection mass is `1 - α`. -/
theorem fail_mass (h : Contract r c σ α π) :
    1 - (tree c σ).mass (fun _ t => t.output = σ) = ENNReal.ofReal α := by
  have hSF := retry_success_add_fail h.guard h.shape h.halts
  rw [h.success_mass] at hSF
  exact ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _))
    hSF.symm

theorem fail_lt (h : Contract r c σ α π) : (tree c σ).mass (fun _ t => t.output = σ) < 1 := by
  refine lt_of_le_of_ne (Run.mass_le_one _ _) fun hF => ?_
  have := h.fail_mass
  rw [hF, tsub_self] at this
  exact (ENNReal.ofReal_pos.mpr h.pos).ne this

/-- **Almost sure termination** of the retries. -/
theorem loop_halts (h : Contract r c σ α π) :
    (tree (loop r c) σ).mass (fun _ _ => True) = 1 :=
  retry_halts h.guard h.shape h.halts h.fail_lt

/-- Every halting store of the retries is the store of one successful trial. -/
theorem loop_leaf (h : Contract r c σ α π) {u : List Bool} {t : Trace Store}
    (ht : (tree (loop r c) σ).leaf u = some t) :
    ∃ u' t', (tree c σ).leaf u' = some t' ∧ t'.output r = [] ∧ t.output = t'.output := by
  obtain ⟨n, hn⟩ := iterTree_leaf_complete ht
  clear ht
  induction n generalizing u t with
  | zero =>
    obtain ⟨-, hσ, -⟩ := iterTree_zero_leaf.mp hn
    exact absurd hσ h.guard
  | succ n ih =>
    obtain ⟨-, u₁, u₂, t₁, t₂, -, h₁, h₂, rfl⟩ := iterTree_succ_leaf.mp hn
    rcases h.shape u₁ t₁ h₁ with e | e
    · rw [e] at h₂
      obtain ⟨u', t', h', e', he⟩ := ih h₂
      exact ⟨u', t', h', e', he⟩
    · refine ⟨u₁, t₁, h₁, e, ?_⟩
      cases n with
      | zero =>
        obtain ⟨-, -, rfl⟩ := iterTree_zero_leaf.mp h₂
        rfl
      | succ n =>
        obtain ⟨hne, -⟩ := iterTree_succ_leaf.mp h₂
        exact absurd e hne

/-- Every halting store of the retries carries an encoded point; the empty symbol never
appears. -/
theorem loop_emits (h : Contract r c σ α π) {u : List Bool} {t : Trace Store}
    (ht : (tree (loop r c) σ).leaf u = some t) :
    t.output r = [] ∧ ∃ x, t.output 0 = (out m).enc (some x) := by
  obtain ⟨u', t', h', e, he⟩ := h.loop_leaf ht
  rw [he]
  exact ⟨e, h.emits u' t' h' e⟩

/-- **The law of the retries** is exactly `π`. -/
theorem loop_law (h : Contract r c σ α π) (x : Point m) :
    (tree (loop r c) σ).mass (fun _ t => t.output 0 = (out m).enc (some x)) =
      ENNReal.ofReal (π x) := by
  rw [retry (fun τ => τ 0 = (out m).enc (some x)) h.guard h.shape h.fail_lt, h.fail_mass,
    h.law x, ENNReal.ofReal_mul h.pos.le]
  rw [mul_comm]
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr h.pos).ne' ENNReal.ofReal_ne_top

/-! ### The public record of the retries -/

/-- The public record of the retries started from `σ`. -/
noncomputable abbrev record (r : ℕ) (c : Cmd) (σ : Store) : Run (Outcome m) :=
  toRun (loop r c) σ (out m)

theorem decodes (h : Contract r c σ α π) :
    ∀ u t, (tree (loop r c) σ).leaf u = some t → ∃ o, t.output 0 = (out m).enc o :=
  fun _ _ ht => let ⟨_, x, hx⟩ := h.loop_emits ht; ⟨some x, hx⟩

theorem record_total (h : Contract r c σ α π) :
    (record (m := m) r c σ).mean (fun _ _ => 1) 1 := by
  refine (toRun_mean_iff (E := out m) h.decodes (f := fun _ _ _ => (1 : ℝ))
    (fun _ _ _ => zero_le_one) (a := 1)).mpr
    ((Run.mean_iff _ fun _ _ => zero_le_one).mpr ⟨zero_le_one, ?_⟩)
  simpa [Run.mass] using h.loop_halts

theorem record_some (h : Contract r c σ α π) {u : List Bool} {t : Trace (Outcome m)}
    (ht : (record (m := m) r c σ).leaf u = some t) : ∃ x, t.output = some x := by
  obtain ⟨τ, hτ, he⟩ := toRun_leaf.mp ht
  obtain ⟨-, x, hx⟩ := h.loop_emits hτ
  exact ⟨x, (out m).injective (he.symm.trans hx)⟩

theorem record_law (h : Contract r c σ α π) (x : Point m) :
    (record (m := m) r c σ).event (fun t => t.output = some x) (π x) := by
  refine (Run.event_iff _).mpr ⟨h.nonneg x, ?_⟩
  rw [toRun_mass (loop r c) σ (out m) (fun o => o = some x), ← h.loop_law x]
  congr 1
  funext u t
  exact propext ⟨fun ⟨_, e, he⟩ => he ▸ e, fun e => ⟨_, e, rfl⟩⟩

/-! ### Costs of the retries (Sections 14.10, 14.11) -/

theorem record_steps (h : Contract r c σ α π) {μ : ℝ}
    (hμ : (tree c σ).mean (fun _ t => (t.steps : ℝ)) μ) :
    (record (m := m) r c σ).mean (fun _ t => (t.steps : ℝ)) ((μ + 1) / α + 1) :=
  (toRun_mean_iff (E := out m) h.decodes (f := fun _ n _ => (n : ℝ))
    (fun _ _ _ => Nat.cast_nonneg _)).mpr
    (retry_mean_steps h.guard h.shape h.halts h.pos h.success hμ)

theorem record_proposals (h : Contract r c σ α π) {ν : ℝ}
    (hν : (tree c σ).mean (fun _ t => (t.proposals : ℝ)) ν) :
    (record (m := m) r c σ).mean (fun _ t => (t.proposals : ℝ)) (ν / α) :=
  (toRun_mean_iff (E := out m) h.decodes (f := fun _ _ p => (p : ℝ))
    (fun _ _ _ => Nat.cast_nonneg _)).mpr
    (retry_mean_proposals h.guard h.shape h.halts h.pos h.success hν)

/-- For 36: the same trial and store give the expected number of bits. -/
theorem record_bits (h : Contract r c σ α π) {β : ℝ}
    (hβ : (tree c σ).mean (fun u _ => (u.length : ℝ)) β) :
    (record (m := m) r c σ).mean (fun u _ => (u.length : ℝ)) (β / α) :=
  (toRun_mean_iff (E := out m) h.decodes (f := fun u _ _ => (u.length : ℝ))
    (fun _ _ _ => Nat.cast_nonneg _)).mpr
    (retry_mean_bits h.guard h.shape h.halts h.pos h.success hβ)

end Contract

/-- A trial that halts almost surely and proposes exactly once on every leaf has mean one
proposal; the retries then propose `1 / α` times in expectation. -/
theorem proposals_one {c : Cmd} {σ : Store} (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (one : ∀ u t, (tree c σ).leaf u = some t → t.proposals = 1) :
    (tree c σ).mean (fun _ t => (t.proposals : ℝ)) 1 := by
  refine (Run.mean_iff _ fun _ _ => Nat.cast_nonneg _).mpr ⟨zero_le_one, ?_⟩
  rw [ENNReal.ofReal_one, ← halts, Run.mass]
  refine Run.weight_congr _ fun u t ht => ?_
  simp [one u t ht]

/-! ## 3. Deterministic prefixes: preparation and branching -/

section Prefix

variable {α : Type}

/-- `R'` runs a deterministic prefix of `k` steps and `q` proposals and then behaves as `R`.
No bit is read before `R` starts. -/
def Prefixed (R R' : Run α) (k q : ℕ) : Prop :=
  ∀ u, R'.leaf u = (R.leaf u).map fun t => ⟨t.output, k + t.steps, q + t.proposals⟩

namespace Prefixed

variable {R R' R'' : Run α} {k q k' q' : ℕ}

theorem refl (R : Run α) : Prefixed R R 0 0 := by
  intro u
  cases R.leaf u with
  | none => rfl
  | some t => simp

theorem trans (h : Prefixed R R' k q) (h' : Prefixed R' R'' k' q') :
    Prefixed R R'' (k' + k) (q' + q) := by
  intro u
  rw [h' u, h u]
  cases R.leaf u with
  | none => rfl
  | some t => simp [add_assoc]

theorem weight (h : Prefixed R R' k q) (g : List Bool → Trace α → ℝ≥0∞) :
    R'.weight g = R.weight fun u t => g u ⟨t.output, k + t.steps, q + t.proposals⟩ := by
  unfold Run.weight
  refine tsum_congr fun u => ?_
  rw [h u]
  cases R.leaf u <;> rfl

theorem mean_iff (h : Prefixed R R' k q) {f : List Bool → Trace α → ℝ} {a : ℝ} :
    R'.mean f a ↔ R.mean (fun u t => f u ⟨t.output, k + t.steps, q + t.proposals⟩) a := by
  unfold Run.mean
  apply Iff.of_eq
  congr 1
  funext u
  rw [h u]
  cases R.leaf u <;> rfl

theorem total (h : Prefixed R R' k q) (one : R.mean (fun _ _ => 1) 1) :
    R'.mean (fun _ _ => 1) 1 :=
  h.mean_iff.mpr one

theorem event (h : Prefixed R R' k q) {P : α → Prop} {a : ℝ}
    (he : R.event (fun t => P t.output) a) : R'.event (fun t => P t.output) a := by
  obtain ⟨ha, hm⟩ := (Run.event_iff _).mp he
  refine (Run.event_iff _).mpr ⟨ha, ?_⟩
  rw [Run.mass, h.weight]
  exact hm

theorem leaf_output (h : Prefixed R R' k q) {u : List Bool} {t : Trace α}
    (ht : R'.leaf u = some t) : ∃ t₀, R.leaf u = some t₀ ∧ t.output = t₀.output := by
  rw [h u, Option.map_eq_some_iff] at ht
  obtain ⟨t₀, h₀, rfl⟩ := ht
  exact ⟨t₀, h₀, rfl⟩

theorem steps (h : Prefixed R R' k q) (one : R.mean (fun _ _ => 1) 1) {T : ℝ}
    (hT : R.mean (fun _ t => (t.steps : ℝ)) T) :
    R'.mean (fun _ t => (t.steps : ℝ)) (k + T) := by
  rw [h.mean_iff]
  have := (one.mul_left (k : ℝ)).add hT
  rw [mul_one] at this
  refine this.congr_fun ?_
  intro u
  cases R.leaf u with
  | none => simp
  | some t => simp; ring

theorem proposals (h : Prefixed R R' k q) (one : R.mean (fun _ _ => 1) 1) {N : ℝ}
    (hN : R.mean (fun _ t => (t.proposals : ℝ)) N) :
    R'.mean (fun _ t => (t.proposals : ℝ)) (q + N) := by
  rw [h.mean_iff]
  have := (one.mul_left (q : ℝ)).add hN
  rw [mul_one] at this
  refine this.congr_fun ?_
  intro u
  cases R.leaf u with
  | none => simp
  | some t => simp; ring

theorem bits (h : Prefixed R R' k q) {β : ℝ}
    (hβ : R.mean (fun u _ => (u.length : ℝ)) β) : R'.mean (fun u _ => (u.length : ℝ)) β :=
  h.mean_iff.mpr hβ

end Prefixed

variable {c d e z o : Cmd} {σ τ : Store} {E : Code α} {r k q : ℕ}

/-- A preparation that reads no bits is a prefix. -/
theorem prefixed_seq (h : Exec c σ [] k q τ) : Prefixed (toRun d τ E) (toRun (c ;; d) σ E) k q :=
  leaf_after_prep h

/-- A branch on a register costs one step and reads no bits. -/
theorem prefixed_branch :
    Prefixed (toRun (select (σ r) e z o) σ E) (toRun (branch r e z o) σ E) 1 0 := by
  intro u
  refine Option.ext fun t => ?_
  rw [Option.map_eq_some_iff, leaf_iff]
  constructor
  · rintro ⟨τ, hb, ho⟩
    obtain ⟨n, hn, hb⟩ := Exec.branch_iff.mp hb
    exact ⟨⟨t.output, n, t.proposals⟩, leaf_iff.mpr ⟨τ, hb, ho⟩, by cases t; simp_all; omega⟩
  · rintro ⟨t', h', rfl⟩
    obtain ⟨τ, hb, ho⟩ := leaf_iff.mp h'
    exact ⟨τ, Exec.branch_iff.mpr ⟨t'.steps, by simp only; omega, by simpa using hb⟩, ho⟩

end Prefix

/-! ## 4. The deterministic branches (Sections 9.1, 14.13) -/

section Deterministic

variable {A : Model s m} {b : RHS s}

/-- On a one-point fiber the target law is the point mass. -/
theorem prob_singleton (w : Weights m) {x₀ : Point m} (hF : A.fiber b = {x₀})
    (hne : (A.fiber b).Nonempty) (x : Point m) :
    A.prob w b hne x = if x = x₀ then 1 else 0 := by
  unfold Model.prob Model.mass
  rw [hF, Finset.sum_singleton]
  by_cases hx : x = x₀
  · subst hx
    simp [div_self (q_pos w _).ne']
  · simp [hx]

/-- **Empty and zero-dimensional inputs.** A run with the single leaf `[]`, no proposal, the
empty symbol exactly on the empty fiber and the unique point on a one-point fiber satisfies
Theorem A as soon as its step count is within the budget. -/
theorem theoremA_of_det {w : RatWeights m} {B : Limits} {R : Run (Outcome m)}
    {o : Outcome m} {n : ℕ} (hR : R.leaf [] = some ⟨o, n, 0⟩)
    (ho : (o = none ∧ A.fiber b = ∅) ∨ ∃ x, o = some x ∧ A.fiber b = {x})
    (hn : (n : ℝ) ≤ B.time.soft (inputLength b)) (hN : 0 ≤ B.trials) :
    TheoremA A w B b R := by
  classical
  have hleaf : ∀ u t, R.leaf u = some t → u = [] ∧ t = ⟨o, n, 0⟩ := by
    intro u t ht
    by_cases hu : u = []
    · subst hu
      rw [hR] at ht
      exact ⟨rfl, (Option.some_injective _ ht).symm⟩
    · have := R.terminal [] _ hR u hu
      simp only [List.nil_append] at this
      rw [this] at ht
      cases ht
  refine ⟨Run.mean_of_nil hR _, ?_, ?_, ⟨n, Run.mean_of_nil hR _, hn⟩,
    ⟨0, by simpa using Run.mean_of_nil hR (fun _ t => (t.proposals : ℝ)), hN⟩⟩
  · intro u t ht
    obtain ⟨-, rfl⟩ := hleaf u t ht
    rcases ho with ⟨rfl, hF⟩ | ⟨x, rfl, hF⟩
    · simp [hF]
    · simp [hF]
  · intro hne x
    rcases ho with ⟨-, hF⟩ | ⟨x₀, rfl, hF⟩
    · rw [hF] at hne
      exact absurd hne Finset.not_nonempty_empty
    · refine (Run.event_iff _).mpr ⟨?_, ?_⟩
      · rw [prob_singleton _ hF]
        split_ifs <;> norm_num
      · rw [Run.mass, Run.weight_of_nil _ hR, prob_singleton _ hF]
        by_cases hx : x = x₀
        · subst hx; simp
        · have : (some x₀ : Outcome m) ≠ some x := fun h => hx (Option.some_injective _ h).symm
          simp [hx, this]

end Deterministic

/-! ## 5. The nondegenerate branch: Theorem A from the retries -/

section Retry

variable {A : Model s m} {b : RHS s} {w : RatWeights m} {B : Limits}
variable {R : Run (Outcome m)} {r : ℕ} {c : Cmd} {σ : Store} {k q : ℕ} {α μ ν : ℝ}

/-- **Nonempty fiber of positive dimension.** A deterministic prefix followed by retries of a
trial with the exact law `π` satisfies Theorem A when the renewal costs are within the limits. -/
theorem theoremA_of_retry (hne : (A.fiber b).Nonempty)
    (hpre : Prefixed (Contract.record (m := m) r c σ) R k q)
    (h : Contract r c σ α (A.prob w.toReal b hne))
    (hμ : (tree c σ).mean (fun _ t => (t.steps : ℝ)) μ)
    (hν : (tree c σ).mean (fun _ t => (t.proposals : ℝ)) ν)
    (hT : k + ((μ + 1) / α + 1) ≤ B.time.soft (inputLength b))
    (hN : q + ν / α ≤ B.trials) :
    TheoremA A w B b R := by
  have one := h.record_total
  refine ⟨hpre.total one, ?_, ?_, ⟨_, hpre.steps one (h.record_steps hμ), hT⟩,
    ⟨_, hpre.proposals one (h.record_proposals hν), hN⟩⟩
  · intro u t ht
    obtain ⟨t₀, h₀, he⟩ := hpre.leaf_output ht
    obtain ⟨x, hx⟩ := h.record_some h₀
    rw [he, hx]
    simp only [reduceCtorEq, false_iff]
    exact hne.ne_empty
  · intro hne' x
    exact hpre.event (P := fun o => o = some x) (h.record_law x)

/-- For 36: the expected number of bits of the same record. -/
theorem bits_of_retry (hpre : Prefixed (Contract.record (m := m) r c σ) R k q)
    {π : Point m → ℝ} (h : Contract r c σ α π) {β : ℝ}
    (hβ : (tree c σ).mean (fun u _ => (u.length : ℝ)) β) :
    R.mean (fun u _ => (u.length : ℝ)) (β / α) :=
  hpre.bits (h.record_bits hβ)

end Retry

/-! ## 6. The constants of 24 and the budget -/

section Constants

/-- A normalised success mass as produced by 34 (`Sampler.retry_law`) gives the mass of the
contract. -/
theorem law_of_div {S M : ℝ≥0∞} {α p : ℝ} (hα : 0 < α) (hS : S = ENNReal.ofReal α)
    (h : M / S = ENNReal.ofReal p) : M = ENNReal.ofReal (α * p) := by
  have hS0 : S ≠ 0 := by rw [hS]; exact (ENNReal.ofReal_pos.mpr hα).ne'
  have hST : S ≠ ⊤ := by rw [hS]; exact ENNReal.ofReal_ne_top
  calc M = M / S * S := (ENNReal.div_mul_cancel hS0 hST).symm
    _ = ENNReal.ofReal (α * p) := by rw [h, hS, ← ENNReal.ofReal_mul' hα.le, mul_comm]

/-- The lower bound `1 / T.loss` of 24 on the success probability. -/
theorem alpha_ge {α loss : ℝ} (hα : 0 < α)
    (h : ENNReal.ofReal (1 / loss) ≤ ENNReal.ofReal α) : 1 / loss ≤ α :=
  (ENNReal.ofReal_le_ofReal_iff hα.le).mp h

/-- **From the ideal trial of 24.** If the success and output masses of the implemented trial
equal those of the ideal trial `Trial.law`, then the trial meets the contract with the target
law and the success probability `α = Z / W` is at least `1 / T.loss`, a constant of the model. -/
theorem contract_of_ideal {A : Model s m} {b : RHS s} (T : FanFamily A) (F : Face A b)
    {w : Weights m} {y : Point m} (hy : IsMode A w b y) (hne : (A.fiber b).Nonempty)
    {r : ℕ} {c : Cmd} {σ : Store} (guard : σ r ≠ [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (shape : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (emits : ∀ u t, (tree c σ).leaf u = some t → t.output r = [] →
      ∃ x, t.output 0 = (out m).enc (some x))
    (hsucc : (tree c σ).mass (fun _ t => t.output r = []) =
      Trial.law (T.widths w F y) (Trial.accept (T.widths w F y) w y))
    (hlaw : ∀ x, (tree c σ).mass (fun _ t => t.output r = [] ∧
      t.output 0 = (out m).enc (some x)) =
      Trial.law (T.widths w F y) {ω | Trial.outcome (T.widths w F y) w y ω = some x}) :
    Contract r c σ (relMass A w b y / (T.widths w F y).total) (A.prob w b hne) ∧
      1 / T.loss ≤ relMass A w b y / (T.widths w F y).total := by
  obtain ⟨-, hbound, hmass, hcond⟩ := Trial.family T F hy
  set W := T.widths w F y
  have hZ : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  have hT : (0 : ℝ) < W.total := by exact_mod_cast Trial.total_pos W
  have hα : 0 < relMass A w b y / W.total := div_pos hZ hT
  refine ⟨⟨guard, halts, shape, emits, hα, (Run.event_iff _).mpr ⟨hα.le, hsucc.trans hmass⟩,
    fun x => ?_, fun x => ?_⟩, alpha_ge hα (hmass ▸ hbound)⟩
  · have hsub : Trial.accept W w y ∩ {ω | Trial.outcome W w y ω = some x} =
        {ω | Trial.outcome W w y ω = some x} :=
      Set.inter_eq_right.mpr fun ω h => by
        change Trial.outcome W w y ω = some x at h
        simp [Trial.accept, h]
    have he := hcond hne x
    rw [ProbabilityTheory.cond_apply Trial.measurable_accept, hsub, hmass] at he
    have h0 : ENNReal.ofReal (relMass A w b y / W.total) ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    rw [hlaw x, ENNReal.ofReal_mul hα.le, ← he, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
  · unfold Model.prob
    split_ifs
    · exact div_nonneg (q_pos w x).le (A.mass_pos w b hne).le
    · exact le_rfl

/-- Renewal costs with success probability at least `1 / loss`. -/
theorem retry_costs_le {α loss μ ν : ℝ} (hloss : 0 < loss) (hα : 1 / loss ≤ α)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (μ + 1) / α + 1 ≤ (μ + 1) * loss + 1 ∧ ν / α ≤ ν * loss := by
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have key : ∀ x : ℝ, 0 ≤ x → x / α ≤ x * loss := fun x hx => by
    rw [div_le_iff₀ hα0]
    calc x = x * loss * (1 / loss) := by field_simp
      _ ≤ x * loss * α := by gcongr
  exact ⟨by linarith [key (μ + 1) (by linarith)], key ν hν⟩

/-- One budget dominating `Bp + a · Bt + c` for all lengths `L ≥ 1`: the preparation, the
renewal factor `a` of the trial budget and a constant. -/
theorem budget_affine (Bp Bt : Budget) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ B : Budget, ∀ L : ℕ, 1 ≤ L → Bp.soft L + a * Bt.soft L + c ≤ B.soft L := by
  refine ⟨(Bp.join (Bt.scale (a + 1) (by linarith))).join (Budget.unit.scale (c + 1) (by linarith)),
    fun L hL => ?_⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : a * Bt.soft L ≤ (Bt.scale (a + 1) (by linarith)).soft L := by
    rw [Budget.soft_scale]
    nlinarith [Bt.soft_nonneg L]
  have h₂ : c ≤ (Budget.unit.scale (c + 1) (by linarith)).soft L := by
    rw [Budget.soft_scale, Budget.soft_unit]
    nlinarith
  calc Bp.soft L + a * Bt.soft L + c
      ≤ Bp.soft L + (Bt.scale (a + 1) (by linarith)).soft L +
          (Budget.unit.scale (c + 1) (by linarith)).soft L := by linarith
    _ ≤ (Bp.join (Bt.scale (a + 1) (by linarith))).soft L +
          (Budget.unit.scale (c + 1) (by linarith)).soft L := by
        gcongr; exact Budget.soft_add_le _ _ L
    _ ≤ _ := Budget.soft_add_le _ _ L

/-- **Finitely many faces.** Budgets indexed by a finite set are dominated by one budget. -/
theorem budget_finset {ι : Type*} (S : Finset ι) (B : ι → Budget) :
    ∃ D : Budget, ∀ i ∈ S, ∀ L : ℕ, (B i).soft L ≤ D.soft L := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Budget.unit, by simp⟩
  | insert i S _ ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨(B i).join D, fun j hj L => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Budget.soft_le_join_left _ _ L
    · exact (hD j hj L).trans (Budget.soft_le_join_right _ _ L)

/-- Real constants indexed by a finite set have a common nonnegative upper bound. -/
theorem const_finset {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i ∈ S, f i ≤ C :=
  ⟨∑ i ∈ S, |f i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |f i|)
      (fun _ _ => abs_nonneg _) hi)⟩

end Constants

/-! ## 7. Theorem A for one program -/

section Main

/-- What one input must certify for the program: either a deterministic run (empty or
zero-dimensional fiber), or a deterministic prefix followed by retries of a trial with the
exact law, with renewal costs within `Bt` and `N`. -/
def Case (A : Model s m) (w : RatWeights m) (Bt : Budget) (N : ℝ) (b : RHS s)
    (R : Run (Outcome m)) : Prop :=
  (∃ (o : Outcome m) (n : ℕ), R.leaf [] = some ⟨o, n, 0⟩ ∧
    ((o = none ∧ A.fiber b = ∅) ∨ ∃ x, o = some x ∧ A.fiber b = {x}) ∧
    (n : ℝ) ≤ Bt.soft (inputLength b)) ∨
  (∃ (hne : (A.fiber b).Nonempty) (r : ℕ) (c : Cmd) (σ : Store) (k q : ℕ) (α μ ν : ℝ),
    Prefixed (Contract.record (m := m) r c σ) R k q ∧
    Contract r c σ α (A.prob w.toReal b hne) ∧
    (tree c σ).mean (fun _ t => (t.steps : ℝ)) μ ∧
    (tree c σ).mean (fun _ t => (t.proposals : ℝ)) ν ∧
    k + ((μ + 1) / α + 1) ≤ Bt.soft (inputLength b) ∧ q + ν / α ≤ N)

theorem theoremA_of_case {A : Model s m} {w : RatWeights m} {B : Limits} {b : RHS s}
    {R : Run (Outcome m)} (hN : 0 ≤ B.trials) (h : Case A w B.time B.trials b R) :
    TheoremA A w B b R := by
  rcases h with ⟨o, n, hR, ho, hn⟩ | ⟨hne, r, c, σ, k, q, α, μ, ν, hpre, hc, hμ, hν, hT, hq⟩
  · exact theoremA_of_det hR ho hn hN
  · exact theoremA_of_retry hne hpre hc hμ hν hT hq

/-- **Theorem A (conditional assembly).** One program, fixed before the input, satisfies
Theorem A on every right-hand side as soon as every input carries a `Case` certificate with the
same budget `Bt` and proposal bound `N`. -/
theorem theoremA_of_cases (A : Model s m) (w : RatWeights m) (prog : Cmd) (Bt : Budget) {N : ℝ}
    (hN : 0 ≤ N) (h : ∀ b, Case A w Bt N b ((bitMachine s m).sample prog b)) :
    ∃ B : Limits, ∀ b, TheoremA A w B b ((bitMachine s m).sample prog b) :=
  ⟨⟨Bt, N, 0⟩, fun b => theoremA_of_case (B := ⟨Bt, N, 0⟩) hN (h b)⟩

/-- The nondegenerate certificate from the constants of 24: success probability at least
`1 / loss`, trial time within `Bm`, preparation within `Bp`, and at most `ν₀` proposals per
trial. The budget `Bt` is fixed before the input. -/
theorem case_of_loss {A : Model s m} {w : RatWeights m} {b : RHS s} {R : Run (Outcome m)}
    {r : ℕ} {c : Cmd} {σ : Store} {k q : ℕ} {α μ ν loss ν₀ q₀ : ℝ} (Bp Bm Bt : Budget)
    (hBt : ∀ L : ℕ, 1 ≤ L → Bp.soft L + loss * Bm.soft L + (loss + 1) ≤ Bt.soft L)
    (hL : 1 ≤ inputLength b) (hloss : 0 < loss)
    (hne : (A.fiber b).Nonempty) (hpre : Prefixed (Contract.record (m := m) r c σ) R k q)
    (hc : Contract r c σ α (A.prob w.toReal b hne)) (hα : 1 / loss ≤ α)
    (hμ : (tree c σ).mean (fun _ t => (t.steps : ℝ)) μ)
    (hν : (tree c σ).mean (fun _ t => (t.proposals : ℝ)) ν)
    (hk : (k : ℝ) ≤ Bp.soft (inputLength b)) (hμB : μ ≤ Bm.soft (inputLength b))
    (hν₀ : ν ≤ ν₀) (hq : (q : ℝ) ≤ q₀) :
    Case A w Bt (q₀ + ν₀ * loss) b R := by
  have hμ0 : 0 ≤ μ := ((Run.mean_iff _ fun _ _ => Nat.cast_nonneg _).mp hμ).1
  have hν0 : 0 ≤ ν := ((Run.mean_iff _ fun _ _ => Nat.cast_nonneg _).mp hν).1
  obtain ⟨hT, hN⟩ := retry_costs_le hloss hα hμ0 hν0
  refine Or.inr ⟨hne, r, c, σ, k, q, α, μ, ν, hpre, hc, hμ, hν, ?_, ?_⟩
  · have := hBt _ hL
    nlinarith
  · nlinarith

end Main

/-! ## 8. Connection to the implemented trial (34) and the mode list (18) -/

section Connect

variable {A : Model s m} {b : RHS s}

/-- A run whose resource weight is at most `X ≥ 0` has a finite mean at most `X`. -/
theorem mean_of_weight_le {α : Type} {R : Run α} {f : List Bool → Trace α → ℕ} {X : ℝ}
    (hX : 0 ≤ X) (h : R.weight (fun u t => (f u t : ℝ≥0∞)) ≤ ENNReal.ofReal X) :
    ∃ μ, R.mean (fun u t => (f u t : ℝ)) μ ∧ μ ≤ X := by
  have hne : R.weight (fun u t => (f u t : ℝ≥0∞)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨(R.weight fun u t => (f u t : ℝ≥0∞)).toReal,
    (Run.mean_iff _ fun _ _ => Nat.cast_nonneg _).mpr ⟨ENNReal.toReal_nonneg, ?_⟩,
    ENNReal.toReal_le_of_le_ofReal hX h⟩
  simp only [ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_toReal hne).symm

/-- A deterministic program without proposals is a prefix. -/
theorem prefixed_runs {α : Type} {c d : Cmd} {σ τ : Store} {E : Code α} {T : ℕ}
    (h : Runs c σ T τ) : ∃ k ≤ T, Prefixed (toRun d τ E) (toRun (c ;; d) σ E) k 0 :=
  let ⟨k, hk, he⟩ := h
  ⟨k, hk, prefixed_seq he⟩

/-- The success probability `Z / W` of every face and mode is at least `1 / T.loss`, a constant
of the model (Proposition 12.1). -/
theorem loss_bound (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) :
    0 < T.loss ∧ 1 / T.loss ≤ relMass A w b y / (T.widths w F y).total := by
  obtain ⟨hl, hbound, hmass, -⟩ := Trial.family T F hy
  have hZ : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  have hT : (0 : ℝ) < (T.widths w F y).total := by exact_mod_cast Trial.total_pos _
  exact ⟨hl, alpha_ge (div_pos hZ hT) (hmass ▸ hbound)⟩

open Sampler in
/-- **The restart body of 34 meets the contract** on the trial `trial oracle y rc`. -/
theorem contract_of_restart (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Store} {K L : ℕ}
    (he : Restart.Implements c σ K L (trial oracle y rc)) (hne : (A.fiber b).Nonempty) :
    Contract 1 (Restart.body K c) (Restart.layout K σ σ)
      (relMass A w b y / (T.widths w F y).total) (A.prob w b hne) := by
  obtain ⟨hg, ht, hb, ho, ha, hs, hl, hp⟩ := restart_contract T F hy hSpec he hne
  exact ⟨hg, ht, hb, ho, ha, hs, hl, hp⟩

open Sampler in
/-- The same for the run with transfer and branch fees, as produced by `trialCmd`. -/
theorem contract_of_billed (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Store} {K L : ℕ}
    {extra : ℕ} {fee : Pre (T.fan F).count F.dim → ℕ}
    (he : Restart.Implements c σ K L
      (billed (preRun oracle) (postRun (T.widths w F y) y rc) fee extra))
    (hne : (A.fiber b).Nonempty) :
    Contract 1 (Restart.body K c) (Restart.layout K σ σ)
      (relMass A w b y / (T.widths w F y).total) (A.prob w b hne) := by
  obtain ⟨hg, ht, hb, ho, ha, hs, hl, hp⟩ := billed_contract T F hy hSpec he hne
  exact ⟨hg, ht, hb, ho, ha, hs, hl, hp⟩

open Sampler in
/-- **Nondegenerate certificate from a compiled trial.** The restart body proposes once per
trial; its expected time is within `Restart.budget K I Bm` when the unmarked trial is within
`Bm` and the saved input fits `I`. With the preparation budget `Bp` and the constant `loss` of 24
this is a `Case` for the single budget `Bt`. -/
theorem case_of_implements {w : RatWeights m} {R : Run (Outcome m)} {c : Cmd} {σ : Store}
    {K L k q : ℕ} {r : Run (Outcome m)} {α loss q₀ : ℝ} (hne : (A.fiber b).Nonempty)
    (hc : Contract 1 (Restart.body K c) (Restart.layout K σ σ) α (A.prob w.toReal b hne))
    (he : Restart.Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1)
    (hloss : 0 < loss) (hα : 1 / loss ≤ α)
    (hpre : Prefixed (Contract.record (m := m) 1 (Restart.body K c) (Restart.layout K σ σ)) R k q)
    (I Bm Bp Bt : Budget)
    (hBt : ∀ L : ℕ, 1 ≤ L →
      Bp.soft L + loss * (Restart.budget K I Bm).soft L + (loss + 1) ≤ Bt.soft L)
    (hL : 1 ≤ inputLength b) (hi : (L : ℝ) + 1 ≤ I.soft (inputLength b))
    (ht : r.weight (fun _ t => (t.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (Bm.soft (inputLength b)))
    (hk : (k : ℝ) ≤ Bp.soft (inputLength b)) (hq : (q : ℝ) ≤ q₀) :
    Case A w Bt (q₀ + 1 * loss) b R := by
  obtain ⟨μ, hμ, hμB⟩ := mean_of_weight_le (f := fun _ t => t.steps) (Budget.soft_nonneg _ _)
    (he.time full I Bm _ hi ht)
  exact case_of_loss Bp _ Bt hBt hL hloss hne hpre hc hα hμ (he.proposals full) hk hμB le_rfl hq

open Sampler in
/-- **The trial of 34 as a certificate.** For `trial oracle y rc` the contract, the success
bound and the total mass come from 24 and 34; what remains is the compilation `he`, the
preparation prefix and the budgets. -/
theorem case_of_trial (T : FanFamily A) (F : Face A b) {w : RatWeights m} {y : Point m}
    (hy : IsMode A w.toReal b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w.toReal F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w.toReal y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Store} {K L k q : ℕ}
    {R : Run (Outcome m)} {q₀ : ℝ}
    (he : Restart.Implements c σ K L (trial oracle y rc)) (hne : (A.fiber b).Nonempty)
    (hpre : Prefixed (Contract.record (m := m) 1 (Restart.body K c) (Restart.layout K σ σ)) R k q)
    (I Bm Bp Bt : Budget)
    (hBt : ∀ L : ℕ, 1 ≤ L →
      Bp.soft L + T.loss * (Restart.budget K I Bm).soft L + (T.loss + 1) ≤ Bt.soft L)
    (hL : 1 ≤ inputLength b) (hi : (L : ℝ) + 1 ≤ I.soft (inputLength b))
    (ht : (trial oracle y rc).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (Bm.soft (inputLength b)))
    (hk : (k : ℝ) ≤ Bp.soft (inputLength b)) (hq : (q : ℝ) ≤ q₀) :
    Case A w Bt (q₀ + 1 * T.loss) b R := by
  obtain ⟨hl, hα⟩ := loss_bound T F hy
  exact case_of_implements hne (contract_of_restart T F hy hSpec he hne) he
    (retry_law T F hy hSpec rc).1 hl hα hpre I Bm Bp Bt hBt hL hi ht hk hq

/-- **Zero-dimensional faces (18).** A nonempty fiber on a face of dimension zero is the single
integer point `Modes.zeroModes`. -/
theorem fiber_singleton_of_dim_zero (F : Face A b) (h : F.dim = 0)
    (hne : (A.fiber b).Nonempty) : ∃ x, A.fiber b = {x} := by
  rw [← Modes.zeroModes_eq F h] at hne ⊢
  unfold Modes.zeroModes at hne ⊢
  split_ifs at hne ⊢
  · exact ⟨_, rfl⟩
  · exact absurd hne Finset.not_nonempty_empty

/-- The deterministic certificate on a zero-dimensional face: write the point of the fiber. -/
theorem case_of_dim_zero {w : RatWeights m} {Bt : Budget} {N : ℝ} {R : Run (Outcome m)}
    (F : Face A b) (h : F.dim = 0) {x : Point m} {n : ℕ} (hx : x ∈ A.fiber b)
    (hR : R.leaf [] = some ⟨some x, n, 0⟩) (hn : (n : ℝ) ≤ Bt.soft (inputLength b)) :
    Case A w Bt N b R := by
  obtain ⟨x₀, hF⟩ := fiber_singleton_of_dim_zero F h ⟨x, hx⟩
  have : x = x₀ := by rw [hF] at hx; exact Finset.mem_singleton.mp hx
  subst this
  exact Or.inl ⟨some x, n, hR, Or.inr ⟨x, rfl, hF⟩, hn⟩

/-- The deterministic certificate on an empty fiber: write the empty symbol. -/
theorem case_of_empty {w : RatWeights m} {Bt : Budget} {N : ℝ} {R : Run (Outcome m)} {n : ℕ}
    (hF : A.fiber b = ∅) (hR : R.leaf [] = some ⟨none, n, 0⟩)
    (hn : (n : ℝ) ≤ Bt.soft (inputLength b)) : Case A w Bt N b R :=
  Or.inl ⟨none, n, hR, Or.inl ⟨rfl, hF⟩, hn⟩

end Connect

/-! ## 9. The preparation frame from the enumerator of 18 (Section 9.1) -/

section Frame

/-- Replace each proposal marker by `skip`: same bits and stores, no more steps. -/
def unmark : Cmd → Cmd
  | skip => skip
  | push r a => push r a
  | pop r => pop r
  | readBit r => readBit r
  | propose => skip
  | seq c d => seq (unmark c) (unmark d)
  | branch r e z o => branch r (unmark e) (unmark z) (unmark o)
  | loop r c => loop r (unmark c)

theorem select_unmark (l : List Bool) (e z o : Cmd) :
    unmark (select l e z o) = select l (unmark e) (unmark z) (unmark o) := by
  unfold select
  split <;> rfl

theorem exec_unmark {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ}
    (h : Exec c σ u n p τ) : ∃ n' ≤ n, Exec (unmark c) σ u n' 0 τ := by
  induction h with
  | skip => exact ⟨0, le_rfl, .skip⟩
  | push => exact ⟨1, le_rfl, .push⟩
  | pop => exact ⟨1, le_rfl, .pop⟩
  | readBit a => exact ⟨1, le_rfl, .readBit a⟩
  | propose => exact ⟨0, Nat.zero_le _, .skip⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁, e₁⟩ := ih₁
    obtain ⟨n₂, h₂, e₂⟩ := ih₂
    exact ⟨n₁ + n₂, by omega, Exec.seq e₁ e₂⟩
  | branch _ ih =>
    obtain ⟨n', h', e'⟩ := ih
    rw [select_unmark] at e'
    exact ⟨n' + 1, by omega, .branch e'⟩
  | done h => exact ⟨1, le_rfl, .done h⟩
  | again hσ _ _ ih₁ ih₂ =>
    obtain ⟨n₁, h₁, e₁⟩ := ih₁
    obtain ⟨n₂, h₂, e₂⟩ := ih₂
    exact ⟨n₁ + n₂ + 1, by omega, Exec.again hσ e₁ e₂⟩

theorem load_length_le (b : RHS s) (r : ℕ) : (load b r).length ≤ inputLength b := by
  cases r with
  | zero => simp
  | succ r =>
    by_cases h : r < s
    · have e : load b (r + 1) = intBits (b ⟨r, h⟩) := by simp [load, h]
      rw [e, length_intBits]
      unfold inputLength
      exact Finset.single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨r, h⟩ : Fin s))
    · simp [load, h]

/-- Copy the inputs `1..k` to `D+1..D+k` through the empty scratch register `s+1`. -/
def saveCmd (s D : ℕ) : ℕ → Cmd
  | 0 => skip
  | k + 1 => saveCmd s D k ;; copy (k + 1) (D + (k + 1)) (s + 1)

def savedStore (b : RHS s) (D k : ℕ) : Store :=
  fun r => if D < r ∧ r ≤ D + k then load b (r - D) else load b r

theorem saveCmd_runs (b : RHS s) {D : ℕ} (hD : s + 1 < D) :
    ∀ k ≤ s, Runs (saveCmd s D k) (load b) (k * (9 * inputLength b + 2)) (savedStore b D k)
  | 0, _ => by
    have : savedStore b D 0 = load b := by
      funext r; simp only [savedStore]; split_ifs with h
      · omega
      · rfl
    rw [this]; exact Runs.skip.mono (Nat.zero_le _)
  | k + 1, hk => by
    have ih := saveCmd_runs b hD k (by omega)
    have ht : savedStore b D k (s + 1) = [] := by
      simp only [savedStore]; split_ifs with h
      · omega
      · exact load_beyond b (by omega)
    have hc := copy_runs (a := k + 1) (b := D + (k + 1)) (t := s + 1) (by omega) (by omega)
      (by omega) (savedStore b D k) ht
    have h1 : savedStore b D k (k + 1) = load b (k + 1) := by
      simp only [savedStore]; split_ifs with h
      · omega
      · rfl
    have h2 : savedStore b D k (D + (k + 1)) = [] := by
      simp only [savedStore]; split_ifs with h
      · omega
      · exact load_beyond b (by omega)
    rw [h1, h2, List.append_nil] at hc
    refine (ih.seq hc).mono ?_ |>.congr ?_
    · have := load_length_le b (k + 1)
      nlinarith
    · funext r
      simp only [savedStore, Function.update_apply]
      by_cases hr : r = D + (k + 1)
      · subst hr; simp
      · simp only [hr, ↓reduceIte]
        split_ifs with h₁ h₂ h₂
        · rfl
        · omega
        · omega
        · rfl

/-- Clear the registers `D+1..D+k`. -/
def clearCmd (D : ℕ) : ℕ → Cmd
  | 0 => skip
  | k + 1 => clearCmd D k ;; clear (D + (k + 1))

def clearedStore (ρ : Store) (D k : ℕ) : Store :=
  fun r => if D < r ∧ r ≤ D + k then [] else ρ r

theorem clearCmd_runs (D : ℕ) {ρ : Store} {ℓ : ℕ} (hρ : ∀ r, (ρ r).length ≤ ℓ) :
    ∀ k, Runs (clearCmd D k) ρ (k * (2 * ℓ + 1)) (clearedStore ρ D k)
  | 0 => by
    have : clearedStore ρ D 0 = ρ := by
      funext r; simp only [clearedStore]; split_ifs with h
      · omega
      · rfl
    rw [this]; exact Runs.skip.mono (Nat.zero_le _)
  | k + 1 => by
    have ih := clearCmd_runs D hρ k
    have hc := clear_runs (D + (k + 1)) (clearedStore ρ D k)
    have h1 : clearedStore ρ D k (D + (k + 1)) = ρ (D + (k + 1)) := by
      simp only [clearedStore]; split_ifs with h
      · omega
      · rfl
    rw [h1] at hc
    refine (ih.seq hc).mono ?_ |>.congr ?_
    · have := hρ (D + (k + 1))
      nlinarith
    · funext r
      simp only [clearedStore, Function.update_apply]
      by_cases hr : r = D + (k + 1)
      · subst hr; simp
      · simp only [hr, ↓reduceIte]
        split_ifs with h₁ h₂ h₂
        · rfl
        · omega
        · omega
        · rfl

theorem graft_shift (D : ℕ) (σ κ : Store) (r : ℕ) :
    graft (· + D) σ κ r = if D ≤ r then σ (r - D) else κ r := by
  have hf : Function.Injective (· + D) := fun _ _ h => Nat.add_right_cancel h
  split_ifs with h
  · have e : r = (r - D) + D := by omega
    conv_lhs => rw [e]
    exact graft_apply hf σ κ (r - D)
  · simp only [graft]
    exact Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; have : j + D = r := e; omega)

/-- **The preparation frame.** One program, fixed before the input, runs without proposals and
leaves exactly the input with the list of all modes, without repetition, in register `s+2`.
The list is empty exactly on an empty fiber (18, `Modes.allModes_empty`). -/
theorem frame_exists (A : Model s m) (w : RatWeights m) :
    ∃ (pre : Cmd) (Bp : Budget), ∀ b : RHS s, ∃ (l : List (Point m)) (n : ℕ),
      Exec pre (load b) [] n 0 (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) ∧
      (n : ℝ) ≤ Bp.soft (inputLength b) ∧ l.Nodup ∧ (∀ y, y ∈ l ↔ IsMode A w.toReal b y) ∧
      (l = [] ↔ A.fiber b = ∅) := by
  obtain ⟨p, Be, hp⟩ := Modes.allModes_empty A w
  set D := s + 2
  set M := s + (unmark p).regs.sup id
  have hf : Function.Injective (· + D) := fun _ _ h => Nat.add_right_cancel h
  obtain ⟨Bp, hBp⟩ := budget_affine (Budget.unit.scale (9 * s + 2 * M + 1) (by positivity)) Be
    (a := 1 + 2 * M) (c := 2 * s + M) (by positivity) (by positivity)
  refine ⟨saveCmd s D s ;; (rename (· + D) (unmark p) ;; clearCmd D M), Bp, fun b => ?_⟩
  obtain ⟨t, ht, hsteps, hnd, hmem, hempty⟩ := hp b
  obtain ⟨τ, hτ, hτ0⟩ := toRun_leaf.mp ht
  obtain ⟨T, hT, hu⟩ := exec_unmark (tree_leaf.mp hτ)
  have hrun : Runs (unmark p) (load b) T τ := ⟨T, le_rfl, hu⟩
  set L := inputLength b
  have hsave := saveCmd_runs b (D := D) (by omega) s le_rfl
  have hsaved : savedStore b D s = graft (· + D) (load b) (load b) := by
    funext r
    rw [graft_shift]
    simp only [savedStore]
    split_ifs with h₁ h₂ h₂
    · rfl
    · omega
    · rcases Nat.eq_or_lt_of_le h₂ with e | e
      · subst e; simp [load_beyond b (show s < D by omega)]
      · rw [load_beyond b (show s < r by omega), load_beyond b (show s < r - D by omega)]
    · rfl
  rw [hsaved] at hsave
  have hren := hrun.rename hf (load b)
  have hlen : ∀ r, (graft (· + D) τ (load b) r).length ≤ L + T := by
    intro r
    rw [graft_shift]
    split_ifs
    · exact (hrun.length_le _).trans (by have := load_length_le b (r - D); omega)
    · exact (load_length_le b r).trans (Nat.le_add_right _ _)
  have hclr := clearCmd_runs D hlen M
  have hfinal : clearedStore (graft (· + D) τ (load b)) D M =
      Function.update (load b) D ((Code.point m).list.enc t.output) := by
    funext r
    simp only [clearedStore, Function.update_apply]
    rw [graft_shift]
    by_cases hrD : r = D
    · subst hrD; simp [hτ0]
    · simp only [hrD, ↓reduceIte]
      split_ifs with h₁ h₂
      · exact (load_beyond b (by omega)).symm
      · have hj : r - D ∉ (unmark p).regs := fun hj => by
          have := Finset.le_sup (f := id) hj
          simp only [id] at this
          omega
        obtain ⟨_, _, hx⟩ := hrun
        rw [hx.frame _ hj, load_beyond b (by omega), load_beyond b (by omega)]
      · rfl
  rw [hfinal] at hclr
  obtain ⟨n, hn, hx⟩ := hsave.seq (hren.seq hclr)
  refine ⟨t.output, n, hx, ?_, hnd, hmem, hempty⟩
  have hL : 1 ≤ L := by have := A.two_le_inputLength b; omega
  have hTB : (T : ℝ) ≤ Be.soft L := le_trans (by exact_mod_cast hT) hsteps
  have hn' : (n : ℝ) ≤ s * (9 * L + 2) + (T + M * (2 * (L + T) + 1)) := by exact_mod_cast hn
  have key := hBp L hL
  rw [Budget.soft_scale, Budget.soft_unit] at key
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMT : (M : ℝ) * T ≤ M * Be.soft L := mul_le_mul_of_nonneg_left hTB hM
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith

/-- A certificate survives a deterministic prefix without proposals. -/
theorem Case.prefix {w : RatWeights m} {Bt Bt' : Budget} {N : ℝ} {R₀ R : Run (Outcome m)}
    {k : ℕ} (h : Case A w Bt N b R₀) (hp : Prefixed R₀ R k 0)
    (hB : (k : ℝ) + Bt.soft (inputLength b) ≤ Bt'.soft (inputLength b)) :
    Case A w Bt' N b R := by
  rcases h with ⟨o, n, hR, ho, hn⟩ | ⟨hne, r, c, σ, k₀, q₀, α, μ, ν, hpre, hc, hμ, hν, hT, hq⟩
  · refine Or.inl ⟨o, k + n, ?_, ho, ?_⟩
    · rw [hp [], hR]; rfl
    · push_cast; linarith
  · refine Or.inr ⟨hne, r, c, σ, k + k₀, 0 + q₀, α, μ, ν, hpre.trans hp, hc, hμ, hν, ?_, ?_⟩
    · push_cast; linarith
    · simpa using hq

/-- The sampler: the preparation frame, then the empty symbol on an empty list, otherwise
`rest` from the store holding the input and the nonempty list of modes. -/
def sampler (pre rest : Cmd) (s : ℕ) : Cmd :=
  pre ;; branch (s + 2) (push 0 false) (push 0 false) rest

/-- What the frame `pre` does on every input, whatever `rest` is: on an empty fiber the
sampler writes the empty symbol without bits or proposals; otherwise it runs a deterministic
prefix and then `rest` from the input with the nonempty list of all modes in register `s+2`.
Both prefixes take at most `Bp.soft L + 2` steps. -/
def Frame (A : Model s m) (w : RatWeights m) (pre : Cmd) (Bp : Budget) : Prop :=
  ∀ (rest : Cmd) (b : RHS s), ∃ n : ℕ, (n : ℝ) ≤ Bp.soft (inputLength b) + 2 ∧
    ((A.fiber b = ∅ ∧
      ((bitMachine s m).sample (sampler pre rest s) b).leaf [] = some ⟨none, n, 0⟩) ∨
    (∃ l : List (Point m), l ≠ [] ∧ l.Nodup ∧ (∀ y, y ∈ l ↔ IsMode A w.toReal b y) ∧
      Prefixed (toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m))
        ((bitMachine s m).sample (sampler pre rest s) b) n 0))

theorem frame_of {A : Model s m} {w : RatWeights m} {pre : Cmd} {Bp : Budget}
    (hpre : ∀ b : RHS s, ∃ (l : List (Point m)) (n : ℕ),
      Exec pre (load b) [] n 0 (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) ∧
      (n : ℝ) ≤ Bp.soft (inputLength b) ∧ l.Nodup ∧ (∀ y, y ∈ l ↔ IsMode A w.toReal b y) ∧
      (l = [] ↔ A.fiber b = ∅)) : Frame A w pre Bp := by
  intro rest b
  obtain ⟨l, n, hx, hn, hnd, hmem, hempty⟩ := hpre b
  set ρ := Function.update (load b) (s + 2) ((Code.point m).list.enc l)
  rcases l with _ | ⟨y, l⟩
  · have hρ : ρ (s + 2) = [false] := by simp [ρ]; rfl
    have hz : Exec (select (ρ (s + 2)) (push 0 false) (push 0 false) rest) ρ [] 1 0
        (Function.update ρ 0 (false :: ρ 0)) := by
      rw [hρ]; exact Exec.push
    have hb : Exec (branch (s + 2) (push 0 false) (push 0 false) rest) ρ [] 2 0
        (Function.update ρ 0 (false :: ρ 0)) := Exec.branch_iff.mpr ⟨1, rfl, hz⟩
    have he : Exec (sampler pre rest s) (load b) [] (n + 2) 0
        (Function.update ρ 0 (false :: ρ 0)) := Exec.seq hx hb
    refine ⟨n + 2, by push_cast; linarith, Or.inl ⟨hempty.mp rfl, ?_⟩⟩
    exact leaf_iff.mpr ⟨_, he, by simp [ρ]; rfl⟩
  · have hρ : ρ (s + 2) = true :: ((Code.point m).enc y ++ (Code.point m).list.enc l) := by
      simp [ρ]; rfl
    have h1 : Prefixed (toRun rest ρ (out m))
        (toRun (branch (s + 2) (push 0 false) (push 0 false) rest) ρ (out m)) 1 0 := by
      have := prefixed_branch (E := out m) (σ := ρ) (r := s + 2) (e := push 0 false)
        (z := push 0 false) (o := rest)
      rwa [hρ] at this
    refine ⟨n + 1, by push_cast; linarith, Or.inr ⟨y :: l, List.cons_ne_nil _ _, hnd, hmem,
      h1.trans (prefixed_seq (d := branch (s + 2) (push 0 false) (push 0 false) rest)
        (E := out m) hx)⟩⟩

theorem frame_cases (A : Model s m) (w : RatWeights m) : ∃ pre Bp, Frame A w pre Bp :=
  let ⟨pre, Bp, hpre⟩ := frame_exists A w
  ⟨pre, Bp, frame_of hpre⟩

/-- Two lists of all modes without repetition have the same code length. -/
theorem enc_length_eq {A : Model s m} {w : RatWeights m} {b : RHS s} {l l' : List (Point m)}
    (hnd : l.Nodup) (hmem : ∀ y, y ∈ l ↔ IsMode A w.toReal b y)
    (hnd' : l'.Nodup) (hmem' : ∀ y, y ∈ l' ↔ IsMode A w.toReal b y) :
    ((Code.point m).list.enc l).length = ((Code.point m).list.enc l').length := by
  have hp : l.Perm l' := (List.perm_ext_iff_of_nodup hnd hnd').mpr fun y => by rw [hmem, hmem']
  rw [Code.length_list, Code.length_list, (hp.map _).sum_eq]

/-- The frame together with a bound, fixed before the input, on the code length of the list. -/
theorem frame_bound (A : Model s m) (w : RatWeights m) :
    ∃ pre Bp, Frame A w pre Bp ∧ ∀ (b : RHS s) (l : List (Point m)), l.Nodup →
      (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
      ((((Code.point m).list.enc l).length : ℕ) : ℝ) ≤ Bp.soft (inputLength b) := by
  obtain ⟨pre, Bp, hpre⟩ := frame_exists A w
  refine ⟨pre, Bp, frame_of hpre, fun b l hnd hmem => ?_⟩
  obtain ⟨l₀, n, hx, hn, hnd₀, hmem₀, -⟩ := hpre b
  have hlen := Runs.length_le ⟨n, le_rfl, hx⟩ (s + 2)
  rw [Function.update_self, load_beyond b (by omega)] at hlen
  have hlen' : ((Code.point m).list.enc l₀).length ≤ n := by simpa using hlen
  rw [enc_length_eq hnd hmem hnd₀ hmem₀]
  exact le_trans (by exact_mod_cast hlen') hn

/-- Certificates for Theorem A through a frame: one budget `Bt'`, fixed before the input. -/
theorem case_of_frame {A : Model s m} {w : RatWeights m} {pre : Cmd} {Bp : Budget}
    (hF : Frame A w pre Bp) (rest : Cmd) (Bt : Budget) {N : ℝ}
    (hrest : ∀ (b : RHS s) (l : List (Point m)), l ≠ [] → l.Nodup →
      (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
      Case A w Bt N b
        (toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m))) :
    ∃ Bt' : Budget, ∀ b, Case A w Bt' N b ((bitMachine s m).sample (sampler pre rest s) b) := by
  obtain ⟨Bt', hBt'⟩ := budget_affine Bp Bt (a := 1) (c := 2) zero_le_one zero_le_two
  refine ⟨Bt', fun b => ?_⟩
  obtain ⟨n, hn, h⟩ := hF rest b
  have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
  have key := hBt' _ hL
  have hBt0 := Bt.soft_nonneg (inputLength b)
  rcases h with ⟨hF0, hR⟩ | ⟨l, hl, hnd, hmem, hp⟩
  · exact case_of_empty hF0 hR (by linarith)
  · exact Case.prefix (hrest b l hl hnd hmem) hp (by linarith)

/-- **Theorem A from the frame.** With the enumerator of 18 the empty branch needs no
hypothesis. It remains to certify `rest` on every input with a nonempty list of modes. -/
theorem theoremA_of_frame (A : Model s m) (w : RatWeights m) :
    ∃ pre : Cmd, ∀ (rest : Cmd) (Bt : Budget) {N : ℝ}, 0 ≤ N →
      (∀ (b : RHS s) (l : List (Point m)), l ≠ [] → l.Nodup →
        (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
        Case A w Bt N b
          (toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m))) →
      ∃ B : Limits, ∀ b, TheoremA A w B b ((bitMachine s m).sample (sampler pre rest s) b) := by
  obtain ⟨pre, Bp, hF⟩ := frame_cases A w
  refine ⟨pre, fun rest Bt N hN hrest => ?_⟩
  obtain ⟨Bt', h⟩ := case_of_frame hF rest Bt hrest
  exact theoremA_of_cases A w _ Bt' hN h

end Frame

/-! ## 10. The compiled trial of 34 by support (Chapters 12–14) -/

section Machine

variable {A : Model s m}

open Sampler

/-- The compiled trial of 34 for the support `I`. It depends on the support only
(`Link.same_support`), so it is fixed before the input. -/
noncomputable def trialOf (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m)) : Cmd := by
  classical
  exact if h : ∃ (b : RHS s) (F : Face A b), F.I = I then
    Link.trialCmd T w h.choose_spec.choose else skip

theorem trialOf_eq (T : FanFamily A) (w : RatWeights m) {b : RHS s} (F : Face A b) :
    trialOf T w F.I = Link.trialCmd T w F := by
  classical
  have h : ∃ (b' : RHS s) (F' : Face A b'), F'.I = F.I := ⟨b, F, rfl⟩
  simp only [trialOf, h, ↓reduceDIte]
  exact (Link.same_support T w _ F h.choose_spec.choose_spec Budget.unit).1

/-- The register bound `K` of the restart layout for the support `I`. -/
noncomputable def kOf (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m)) : ℕ :=
  (trialOf T w I).regs.sup id + 1

/-- The retries of the compiled trial for the support `I`. -/
noncomputable def retryOf (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m)) : Cmd :=
  loop 1 (Restart.body (kOf T w I) (trialOf T w I))

/-- The start store of 34 for the face `F` and the mode `y`: the width table, the mode and the
label bank, with a saved copy for the restarts. -/
noncomputable def startOf (T : FanFamily A) (w : RatWeights m) {b : RHS s} (F : Face A b)
    (y : Point m) : Store :=
  Restart.layout (kOf T w F.I)
    (Setup.place (T.widths w.toReal F y) y
      (paired (Choice.raw (labelW (T.widths w.toReal F y))) (Choice.bank [] [])))
    (Setup.place (T.widths w.toReal F y) y
      (paired (Choice.raw (labelW (T.widths w.toReal F y))) (Choice.bank [] [])))

theorem loss_nonneg (T : FanFamily A) : 0 ≤ T.loss := by
  unfold FanFamily.loss FanFamily.cone
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => coneLoss_nonneg _ _ _)

/-- **The retries of 34 as a certificate.** One time budget `Bm`, fixed before the input,
covers the trial on every face; after a deterministic prefix without proposals of at most
`Bp.soft L` steps the retries from `startOf T w F y` are a `Case` with `N = loss`. -/
theorem case_of_start (T : FanFamily A) (w : RatWeights m) :
    ∃ Bm : Budget, ∀ (Bp Bt : Budget),
      (∀ L : ℕ, 1 ≤ L → Bp.soft L + T.loss * Bm.soft L + (T.loss + 1) ≤ Bt.soft L) →
      ∀ {b : RHS s} (F : Face A b) {y : Point m}, IsMode A w.toReal b y →
      ∀ {R : Run (Outcome m)} {k : ℕ},
        Prefixed (toRun (retryOf T w F.I) (startOf T w F y) (out m)) R k 0 →
        (k : ℝ) ≤ Bp.soft (inputLength b) →
        Case A w Bt (0 + 1 * T.loss) b R := by
  obtain ⟨D, hs⟩ := Link.machine_trial T w
  obtain ⟨E, hE⟩ := Link.uniform_time T w D
  refine ⟨E, fun Bp Bt hBt b F y hy R k hpre hk => ?_⟩
  have hne : (A.fiber b).Nonempty := ⟨y, hy.1⟩
  obtain ⟨⟨hg, hh, hsh, hem, hpos, hsu, hlaw, hnn⟩, ht, hp, -, -⟩ := hs F hy hne
  have hc : Contract 1 (Restart.body (kOf T w F.I) (trialOf T w F.I)) (startOf T w F y)
      (relMass A w.toReal b y / (T.widths w.toReal F y).total) (A.prob w.toReal b hne) := by
    unfold startOf kOf
    rw [trialOf_eq]
    exact ⟨hg, hh, hsh, hem, hpos, hsu, hlaw, hnn⟩
  obtain ⟨hl, hα⟩ := loss_bound T F hy
  have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
  obtain ⟨μ, hμ, hμB⟩ := mean_of_weight_le (f := fun _ t => t.steps) (Budget.soft_nonneg E _)
    (R := tree (Restart.body (kOf T w F.I) (trialOf T w F.I)) (startOf T w F y))
    (by
      unfold startOf kOf
      rw [trialOf_eq]
      exact ht.trans (ENNReal.ofReal_le_ofReal (hE F _)))
  have hν : (tree (Restart.body (kOf T w F.I) (trialOf T w F.I)) (startOf T w F y)).mean
      (fun _ t => (t.proposals : ℝ)) 1 := by
    unfold startOf kOf
    rw [trialOf_eq]
    exact hp
  exact case_of_loss Bp E Bt hBt hL hl hne hpre hc hα hμ hν hk hμB le_rfl (by simp)

/-- What remains of `rest`: on every input with a nonempty list `l` of all modes, whose code is at
most `Bl.soft L` long, from the frame store `rest` either writes the point of a singleton fiber
deterministically, or reaches the start store of 34 for some face and mode by a deterministic
prefix without proposals and then runs the retries for that support. Both prefixes take at most
`Bq.soft L` steps. -/
def Prepares (A : Model s m) (w : RatWeights m) (T : FanFamily A) (Bl : Budget) (rest : Cmd)
    (Bq : Budget) : Prop :=
  ∀ (b : RHS s) (l : List (Point m)), l ≠ [] → l.Nodup → (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
    ((((Code.point m).list.enc l).length : ℕ) : ℝ) ≤ Bl.soft (inputLength b) →
    let R := toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m)
    (∃ (x : Point m) (n : ℕ), A.fiber b = {x} ∧ R.leaf [] = some ⟨some x, n, 0⟩ ∧
      (n : ℝ) ≤ Bq.soft (inputLength b)) ∨
    (∃ (F : Face A b) (y : Point m) (k : ℕ), IsMode A w.toReal b y ∧
      Prefixed (toRun (retryOf T w F.I) (startOf T w F y) (out m)) R k 0 ∧
      (k : ℝ) ≤ Bq.soft (inputLength b))

/-- **Theorem A from a preparation.** The probabilistic part is closed: with the frame of 18
and the retries of 34, a deterministic `rest` meeting `Prepares` gives Theorem A. The frame
`pre` and the bound `Bl` on the code of the list of modes are fixed before `rest`. -/
theorem theoremA_of_prepares (A : Model s m) (w : RatWeights m) (T : FanFamily A) :
    ∃ (pre : Cmd) (Bl : Budget), Frame A w pre Bl ∧
      ∀ (rest : Cmd) (Bq : Budget), Prepares A w T Bl rest Bq →
      ∃ B : Limits, ∀ b, TheoremA A w B b ((bitMachine s m).sample (sampler pre rest s) b) := by
  obtain ⟨pre, Bl, hF, hlen⟩ := frame_bound A w
  obtain ⟨Bm, hBm⟩ := case_of_start T w
  refine ⟨pre, Bl, hF, fun rest Bq hrest => ?_⟩
  have hl0 := loss_nonneg T
  obtain ⟨Bt, hBt⟩ := budget_affine Bq Bm (a := T.loss) (c := T.loss + 1) hl0 (by linarith)
  obtain ⟨Bt', hcase⟩ := case_of_frame hF rest Bt (N := 0 + 1 * T.loss)
    fun b l hl hnd hmem => by
      have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
      rcases hrest b l hl hnd hmem (hlen b l hnd hmem) with ⟨x, n, hF, hR, hn⟩ | ⟨F, y, k, hy, hp, hk⟩
      · refine Or.inl ⟨some x, n, hR, Or.inr ⟨x, rfl, hF⟩, ?_⟩
        have := hBt _ hL
        have := Budget.soft_nonneg Bm (inputLength b)
        nlinarith
      · exact hBm Bq Bt hBt F hy hp hk
  exact theoremA_of_cases A w _ Bt' (by linarith) hcase

end Machine

/-! ## 11. Choosing the support and the zero-dimensional branch (Section 9.1) -/

noncomputable section Dispatch

open Matrix

/-- A run that never touches register `r` carries any content of `r` along. -/
theorem exec_update_out {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ}
    (h : Exec c σ u n p τ) {r : ℕ} (v : List Bool) :
    r ∉ c.regs → Exec c (Function.update σ r v) u n p (Function.update τ r v) := by
  induction h with
  | skip => intro _; exact .skip
  | @push σ r' a =>
    intro hr
    have hne : r ≠ r' := by simpa [regs] using hr
    have := Exec.push (σ := Function.update σ r v) (r := r') (a := a)
    rwa [Function.update_of_ne hne.symm, Function.update_comm hne] at this
  | @pop σ r' =>
    intro hr
    have hne : r ≠ r' := by simpa [regs] using hr
    have := Exec.pop (σ := Function.update σ r v) (r := r')
    rwa [Function.update_of_ne hne.symm, Function.update_comm hne] at this
  | @readBit σ r' a =>
    intro hr
    have hne : r ≠ r' := by simpa [regs] using hr
    have := Exec.readBit (σ := Function.update σ r v) (r := r') a
    rwa [Function.update_of_ne hne.symm, Function.update_comm hne] at this
  | propose => intro _; exact .propose
  | seq _ _ ih₁ ih₂ =>
    intro hr
    simp only [regs, Finset.mem_union, not_or] at hr
    exact .seq (ih₁ hr.1) (ih₂ hr.2)
  | @branch r' e z o σ τ u n p _ ih =>
    intro hr
    simp only [regs, Finset.mem_union, Finset.mem_singleton, not_or] at hr
    have hs : r ∉ (select (σ r') e z o).regs := fun h' => by
      have := select_regs _ _ _ _ h'
      simp only [Finset.mem_union] at this
      tauto
    have := ih hs
    refine .branch ?_
    rwa [Function.update_of_ne (Ne.symm hr.1)]
  | @done r' c σ h =>
    intro hr
    have hne : r ≠ r' := by simp only [regs, Finset.mem_union, Finset.mem_singleton, not_or] at hr; exact hr.1
    exact .done (by rwa [Function.update_of_ne hne.symm])
  | @again r' c σ τ ρ u v n m p q h _ _ ih₁ ih₂ =>
    intro hr
    have hr' := hr
    simp only [regs, Finset.mem_union, Finset.mem_singleton, not_or] at hr'
    exact .again (by rwa [Function.update_of_ne (Ne.symm hr'.1)]) (ih₁ hr'.2) (ih₂ hr)

theorem runs_update_out {c : Cmd} {σ τ : Store} {T r : ℕ} (h : Runs c σ T τ) (v : List Bool)
    (hr : r ∉ c.regs) : Runs c (Function.update σ r v) T (Function.update τ r v) :=
  let ⟨n, hn, h⟩ := h
  ⟨n, hn, exec_update_out h v hr⟩

/-- The sign bit of a register: `true` exactly for a negative `intBits`. -/
def headBit (l : List Bool) : Bool := l.headD false

/-- Branch on the sign bits of the registers `rs`, then run `k` on the bits read. -/
def signTree : List ℕ → (List Bool → Cmd) → Cmd
  | [], k => k []
  | r :: rs, k => branch r (signTree rs fun p => k (false :: p))
      (signTree rs fun p => k (false :: p)) (signTree rs fun p => k (true :: p))

theorem prefixed_signTree {α : Type} {E : Code α} (σ : Store) :
    ∀ (rs : List ℕ) (k : List Bool → Cmd),
      Prefixed (toRun (k (rs.map fun r => headBit (σ r))) σ E) (toRun (signTree rs k) σ E)
        rs.length 0
  | [], k => Prefixed.refl _
  | r :: rs, k => by
    have hb := prefixed_branch (σ := σ) (r := r) (E := E)
      (e := signTree rs fun p => k (false :: p)) (z := signTree rs fun p => k (false :: p))
      (o := signTree rs fun p => k (true :: p))
    have key : ∀ a : Bool, headBit (σ r) = a →
        select (σ r) (signTree rs fun p => k (false :: p)) (signTree rs fun p => k (false :: p))
          (signTree rs fun p => k (true :: p)) = signTree rs fun p => k (a :: p) := by
      intro a ha
      unfold headBit at ha
      cases hσ : σ r with
      | nil => rw [hσ] at ha; subst ha; rfl
      | cons x l => rw [hσ] at ha; simp at ha; subst ha; cases x <;> rfl
    rw [key _ rfl] at hb
    have := (prefixed_signTree σ rs fun p => k (headBit (σ r) :: p)).trans hb
    simpa [signTree, Nat.add_comm] using this

theorem headBit_intBits (z : ℤ) : headBit (intBits z) = decide (z < 0) := rfl



open WidthCost in
/-- The sum of a list of expressions. -/
def sumE : List WidthCost.Expr → WidthCost.Expr
  | [] => .const 0
  | e :: es => .add e (sumE es)

theorem sumE_val (vs : List ℤ) :
    ∀ es : List WidthCost.Expr, (sumE es).val vs = (es.map (·.val vs)).sum
  | [] => rfl
  | e :: es => by simp [sumE, WidthCost.Expr.val, sumE_val vs es]

theorem sumE_vars (n : ℕ) :
    ∀ es : List WidthCost.Expr, (∀ e ∈ es, e.Vars n) → (sumE es).Vars n
  | [] => fun _ => trivial
  | e :: es => fun h => ⟨h e (by simp), sumE_vars n es fun e' he' => h e' (by simp [he'])⟩

/-- `∑ j, c j · b j` for the input vector in registers `0..s-1`. -/
def linE (c : Fin s → ℤ) : WidthCost.Expr :=
  sumE ((Finset.univ : Finset (Fin s)).toList.map fun j => .mul (.const (c j)) (.var j))

/-- The input as a list of integers. -/
def bvec (b : RHS s) : List ℤ := List.ofFn b

theorem get_bvec (b : RHS s) (j : Fin s) : WidthCost.get (bvec b) j = b j := by
  simp [WidthCost.get, bvec]

theorem linE_val (c : Fin s → ℤ) (b : RHS s) : (linE c).val (bvec b) = ∑ j, c j * b j := by
  rw [linE, sumE_val, List.map_map, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [WidthCost.Expr.val, get_bvec]

theorem linE_vars (c : Fin s → ℤ) : (linE c).Vars s :=
  sumE_vars s _ fun e he => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    exact ⟨trivial, j.isLt⟩

def negE (e : WidthCost.Expr) : WidthCost.Expr := .sub (.const 0) e

section Signs

/-- The fixed matrix with `num b S = numMat S *ᵥ b`. -/
def numMat (A : Model s m) (S : Finset (Fin m)) : Matrix S (Fin s) ℤ :=
  ((A.cols S)ᵀ * A.cols S).adjugate * (A.cols S)ᵀ

def numE (A : Model s m) (S : Finset (Fin m)) (i : S) : WidthCost.Expr := linE fun j => numMat A S i j

/-- Row `k` of `cols S *ᵥ num b S - gram S • b`. -/
def resE (A : Model s m) (S : Finset (Fin m)) (k : Fin s) : WidthCost.Expr :=
  .sub (sumE ((Finset.univ : Finset S).toList.map fun i => .mul (.const (A.cols S k i)) (numE A S i)))
    (.mul (.const (A.gram S)) (.var k))

theorem numE_val (A : Model s m) (S : Finset (Fin m)) (i : S) (b : RHS s) :
    (numE A S i).val (bvec b) = A.num b S i := by
  rw [numE, linE_val]
  simp [Model.num, numMat, Matrix.mulVec, dotProduct]

theorem resE_val (A : Model s m) (S : Finset (Fin m)) (k : Fin s) (b : RHS s) :
    (resE A S k).val (bvec b) = (A.cols S *ᵥ A.num b S) k - A.gram S * b k := by
  simp only [resE, WidthCost.Expr.val, sumE_val, List.map_map, Function.comp_def, numE_val,
    Finset.sum_map_toList, get_bvec]
  simp [Matrix.mulVec, dotProduct]

/-- The column sets with a positive Gram determinant: the only ones that can be accepted. -/
noncomputable def gramPos (A : Model s m) : List (Finset (Fin m)) := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin m))).filter fun S => 0 < A.gram S).toList

/-- For every such `S`: `±num_i` and `±res_k`. -/
noncomputable def signExprs (A : Model s m) : List WidthCost.Expr :=
  (gramPos A).flatMap fun (S : Finset (Fin m)) =>
    ((Finset.univ : Finset S).toList.flatMap fun i => [numE A S i, negE (numE A S i)]) ++
      ((Finset.univ : Finset (Fin s)).toList.flatMap fun k => [resE A S k, negE (resE A S k)])

theorem signExprs_vars (A : Model s m) : ∀ e ∈ signExprs A, e.Vars s := by
  intro e he
  simp only [signExprs, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at he
  obtain ⟨S, -, (⟨i, -, rfl | rfl⟩ | ⟨k, -, rfl | rfl⟩)⟩ := he
  · exact linE_vars _
  · exact ⟨trivial, linE_vars _⟩
  · exact ⟨sumE_vars s _ fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      exact ⟨trivial, linE_vars _⟩, trivial, k.isLt⟩
  · exact ⟨trivial, sumE_vars s _ fun e he => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
      exact ⟨trivial, linE_vars _⟩, trivial, k.isLt⟩

/-- The sign pattern of the input. -/
noncomputable def pattern (A : Model s m) (b : RHS s) : List Bool :=
  (signExprs A).map fun e => decide (e.val (bvec b) < 0)

theorem sign_iff {x y : ℤ} (h₁ : decide (x < 0) = decide (y < 0))
    (h₂ : decide (0 - x < 0) = decide (0 - y < 0)) :
    (0 ≤ x ↔ 0 ≤ y) ∧ (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) := by
  simp only [decide_eq_decide] at h₁ h₂
  refine ⟨by constructor <;> intro h <;> by_contra h' <;> push Not at h' <;> [exact absurd (h₁.mpr h') (not_lt.mpr h); exact absurd (h₁.mp h') (not_lt.mpr h)], ?_, ?_⟩
  · constructor <;> intro h
    · by_contra h'; push Not at h'
      have := h₂.mp (by omega); omega
    · by_contra h'; push Not at h'
      have := h₂.mpr (by omega); omega
  · constructor <;> intro h
    · by_contra h'
      rcases lt_or_gt_of_ne h' with h' | h'
      · have := h₁.mpr h'; omega
      · have := h₂.mpr (by omega); omega
    · by_contra h'
      rcases lt_or_gt_of_ne h' with h' | h'
      · have := h₁.mp h'; omega
      · have := h₂.mp (by omega); omega

/-- **The support is a function of the sign pattern.** -/
theorem active_eq_of_pattern (A : Model s m) {b b' : RHS s} (h : pattern A b = pattern A b') :
    A.active b = A.active b' := by
  classical
  have hp : ∀ e ∈ signExprs A, decide (e.val (bvec b) < 0) = decide (e.val (bvec b') < 0) :=
    List.map_eq_map_iff.mp h
  have mem : ∀ S, 0 < A.gram S → S ∈ gramPos A := fun S hS => by
    simp [gramPos, hS]
  have hnum : ∀ S, 0 < A.gram S → ∀ i : S,
      (0 ≤ A.num b S i ↔ 0 ≤ A.num b' S i) ∧ (0 < A.num b S i ↔ 0 < A.num b' S i) := by
    intro S hS i
    have h₁ := hp (numE A S i) (by
      simp only [signExprs, List.mem_flatMap]
      exact ⟨S, mem S hS, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)⟩)
    have h₂ := hp (negE (numE A S i)) (by
      simp only [signExprs, List.mem_flatMap]
      exact ⟨S, mem S hS, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, by simp, by simp⟩)⟩)
    simp only [negE, WidthCost.Expr.val, numE_val] at h₁ h₂
    exact ⟨(sign_iff h₁ h₂).1, (sign_iff h₁ h₂).2.1⟩
  have hres : ∀ S, 0 < A.gram S → ∀ k : Fin s,
      ((A.cols S *ᵥ A.num b S) k - A.gram S * b k = 0 ↔
        (A.cols S *ᵥ A.num b' S) k - A.gram S * b' k = 0) := by
    intro S hS k
    have h₁ := hp (resE A S k) (by
      simp only [signExprs, List.mem_flatMap]
      exact ⟨S, mem S hS, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, by simp, by simp⟩)⟩)
    have h₂ := hp (negE (resE A S k)) (by
      simp only [signExprs, List.mem_flatMap]
      exact ⟨S, mem S hS, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, by simp, by simp⟩)⟩)
    simp only [negE, WidthCost.Expr.val, resE_val] at h₁ h₂
    exact (sign_iff h₁ h₂).2.2
  have hacc : ∀ S, A.Accept b S ↔ A.Accept b' S := by
    intro S
    unfold Model.Accept
    by_cases hS : 0 < A.gram S
    · have he : ∀ c : RHS s, (A.cols S *ᵥ A.num c S = A.gram S • c ↔
          ∀ k, (A.cols S *ᵥ A.num c S) k - A.gram S * c k = 0) := fun c => by
        rw [funext_iff]
        simp [sub_eq_zero]
      rw [he, he]
      exact and_congr Iff.rfl (and_congr (forall_congr' fun i => (hnum S hS i).1)
        (forall_congr' fun k => hres S hS k))
    · simp [hS]
  have hvert : ∀ (c : RHS s) S i, A.Accept c S → (0 < A.vertex c S i ↔ ∃ h : i ∈ S, 0 < A.num c S ⟨i, h⟩) := by
    intro c S i hA
    have hg : (0 : ℚ) < A.gram S := by exact_mod_cast hA.1
    unfold Model.vertex
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte, exists_true_left]
      rw [div_pos_iff_of_pos_right hg]
      exact_mod_cast Iff.rfl
    · simp [hi]
  ext i
  simp only [Model.active, Model.vertices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨S, hS, hv⟩
    have hS' := (hacc S).mp hS
    refine ⟨S, hS', (hvert b' S i hS').mpr ?_⟩
    obtain ⟨hi, hpos⟩ := (hvert b S i hS).mp hv
    exact ⟨hi, (hnum S hS.1 ⟨i, hi⟩).2.mp hpos⟩
  · rintro ⟨S, hS, hv⟩
    have hS' := (hacc S).mpr hS
    refine ⟨S, hS', (hvert b S i hS').mpr ?_⟩
    obtain ⟨hi, hpos⟩ := (hvert b' S i hS).mp hv
    exact ⟨hi, (hnum S hS.1 ⟨i, hi⟩).2.mpr hpos⟩

end Signs

section Pick

theorem frame_bvec (b : RHS s) (j : ℕ) : WidthCost.frame (bvec b) j = load b (j + 1) := by
  unfold WidthCost.frame
  by_cases h : j < s
  · have hl : j < (bvec b).length := by simp [bvec, h]
    simp only [hl, ↓reduceIte]
    simp [load, h, WidthCost.get, bvec]
  · have hl : ¬ j < (bvec b).length := by simp [bvec]; omega
    simp only [hl, ↓reduceIte]
    simp [load, h]

theorem headBit_frame (vs : List ℤ) (o : ℕ) :
    headBit (WidthCost.frame vs o) = decide (WidthCost.get vs o < 0) := by
  unfold WidthCost.frame
  split_ifs with h
  · rfl
  · simp [headBit, WidthCost.get, List.getElem?_eq_none (not_lt.mp h)]

theorem mem_regs_rename (f : ℕ → ℕ) : ∀ (c : Cmd) {r : ℕ}, r ∈ (c.rename f).regs → ∃ j, f j = r
  | skip, _, h => by simp [rename, regs] at h
  | push _ _, _, h | pop _, _, h | readBit _, _, h => by
    simp [rename, regs] at h; exact ⟨_, h.symm⟩
  | propose, _, h => by simp [rename, regs] at h
  | seq c d, _, h => by
    simp only [rename, regs, Finset.mem_union] at h
    exact h.elim (mem_regs_rename f c) (mem_regs_rename f d)
  | branch r e z o, _, h => by
    simp only [rename, regs, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact ⟨r, h.symm⟩
    · exact mem_regs_rename f e h
    · exact mem_regs_rename f z h
    · exact mem_regs_rename f o h
  | loop r c, _, h => by
    simp only [rename, regs, Finset.mem_union, Finset.mem_singleton] at h
    rcases h with h | h
    · exact ⟨r, h.symm⟩
    · exact mem_regs_rename f c h

theorem regs_saveCmd {D : ℕ} : ∀ k ≤ s, ∀ r ∈ (saveCmd s D k).regs, r ≤ s + 1 ∨ D < r
  | 0, _, r, h => by simp [saveCmd, regs] at h
  | k + 1, hk, r, h => by
    simp only [saveCmd, regs, Finset.mem_union] at h
    rcases h with h | h
    · exact regs_saveCmd k (by omega) r h
    · simp [copy, drain, regs] at h
      omega

theorem regs_clearCmd (D : ℕ) : ∀ k, ∀ r ∈ (clearCmd D k).regs, D < r
  | 0, r, h => by simp [clearCmd, regs] at h
  | k + 1, r, h => by
    simp only [clearCmd, regs, Finset.mem_union] at h
    rcases h with h | h
    · exact regs_clearCmd D k r h
    · simp [clear, regs] at h; omega

/-- The program of 23 evaluating the sign expressions. -/
noncomputable def signProg (A : Model s m) : Cmd := WidthCost.program (signExprs A) s

/-- The cleared span above `s + 2`: the saved inputs and every register of the program. -/
noncomputable def pickSpan (A : Model s m) : ℕ := s + 1 + (signProg A).regs.sup id

/-- The support read off a sign pattern. -/
noncomputable def supportOf (A : Model s m) (p : List Bool) : Finset (Fin m) := by
  classical
  exact if h : ∃ b : RHS s, pattern A b = p then A.active h.choose else ∅

theorem supportOf_pattern (A : Model s m) (b : RHS s) : supportOf A (pattern A b) = A.active b := by
  classical
  have h : ∃ b' : RHS s, pattern A b' = pattern A b := ⟨b, rfl⟩
  simp only [supportOf, h, ↓reduceDIte]
  exact active_eq_of_pattern A h.choose_spec

/-- **Choosing the support (Section 9.1).** Save the input above `s + 2`, evaluate the fixed
sign expressions with 23's program there, branch on their signs, clear the work area and run
`go` on the support. -/
noncomputable def pick (A : Model s m) (go : Finset (Fin m) → Cmd) : Cmd :=
  saveCmd s (s + 2) s ;; (rename (· + (s + 3)) (signProg A) ;;
    signTree ((WidthCost.outputs (signExprs A) s).map (· + (s + 3)))
      fun p => clearCmd (s + 2) (pickSpan A) ;; go (supportOf A p))

theorem pick_exists (A : Model s m) :
    ∃ Bd : Budget, ∀ (go : Finset (Fin m) → Cmd) (b : RHS s) (v : List Bool) {α : Type}
      (E : Code α), ∃ n : ℕ, (n : ℝ) ≤ Bd.soft (inputLength b) ∧
        Prefixed (toRun (go (A.active b)) (Function.update (load b) (s + 2) v) E)
          (toRun (pick A go) (Function.update (load b) (s + 2) v) E) n 0 := by
  obtain ⟨Bw, hBw⟩ := WidthCost.program_spec (signExprs A) s (signExprs_vars A)
  set D := s + 2
  set M := pickSpan A
  set R := ((WidthCost.outputs (signExprs A) s).map (· + (s + 3))).length
  obtain ⟨Bd, hBd⟩ := budget_affine (Budget.unit.scale (9 * s + 2 * M + 1 + R) (by positivity)) Bw
    (a := 1 + 2 * M) (c := 2 * s + M + R) (by positivity) (by positivity)
  refine ⟨Bd, fun go b v α E => ?_⟩
  set L := inputLength b
  have hL : 1 ≤ L := by have := A.two_le_inputLength b; omega
  have hf : Function.Injective (· + (s + 3)) := fun _ _ h => Nat.add_right_cancel h
  -- 23's program on the input vector
  obtain ⟨T, out, hT, hprog, hout, -⟩ := hBw (bvec b) L (by simp [bvec]) hL (fun i hi => by
    have e : WidthCost.get (bvec b) i = b ⟨i, hi⟩ := get_bvec b ⟨i, hi⟩
    rw [e]
    have := load_length_le b (i + 1)
    have e' : load b (i + 1) = intBits (b ⟨i, hi⟩) := by simp [load, hi]
    rw [e', length_intBits] at this
    unfold WidthCost.len
    omega)
  -- save
  have hsave := saveCmd_runs b (D := D) (by omega) s le_rfl
  have hsaved : savedStore b D s = graft (· + (s + 3)) (WidthCost.frame (bvec b)) (load b) := by
    funext r
    rw [graft_shift, frame_bvec]
    simp only [savedStore]
    split_ifs with h₁ h₂ h₂
    · congr 1; omega
    · omega
    · rw [load_beyond b (show s < r - (s + 3) + 1 by omega), load_beyond b (by omega)]
    · rfl
  rw [hsaved] at hsave
  -- the program, shifted
  have hren := hprog.rename hf (load b)
  set X₂ := graft (· + (s + 3)) (WidthCost.frame (bvec b ++ out)) (load b)
  -- clearing
  have hlen : ∀ r, (X₂ r).length ≤ L + T := by
    intro r
    simp only [X₂]
    rw [graft_shift]
    split_ifs
    · refine (hprog.length_le _).trans ?_
      rw [frame_bvec]
      have := load_length_le b (r - (s + 3) + 1)
      omega
    · exact (load_length_le b r).trans (Nat.le_add_right _ _)
  have hclr := clearCmd_runs D hlen M
  have hfinal : clearedStore X₂ D M = load b := by
    funext r
    have hM : M = s + 1 + (signProg A).regs.sup id := rfl
    simp only [clearedStore, X₂]
    rw [graft_shift]
    by_cases h₁ : D < r ∧ r ≤ D + M
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁)]; exact (load_beyond b (by omega)).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁)]
      by_cases h₂ : s + 3 ≤ r
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h₂)]
        have hj : r - (s + 3) ∉ (signProg A).regs := fun hj => by
          have := Finset.le_sup (f := id) hj
          simp only [id] at this
          omega
        obtain ⟨_, _, hx⟩ := hprog
        rw [show WidthCost.program (signExprs A) s = signProg A from rfl] at hx
        rw [hx.frame _ hj, frame_bvec, load_beyond b (by omega), load_beyond b (by omega)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂)]
  rw [hfinal] at hclr
  -- carry register `s + 2`
  have hsave' := runs_update_out hsave v (r := s + 2) fun h => by
    have := regs_saveCmd (D := D) s le_rfl _ h; omega
  have hren' := runs_update_out hren v (r := s + 2) fun h => by
    obtain ⟨j, hj⟩ := mem_regs_rename _ _ h; omega
  have hclr' := runs_update_out hclr v (r := s + 2) fun h => by
    have := regs_clearCmd D M _ h; omega
  -- the sign pattern read by the tree is the pattern of `b`
  set rs := (WidthCost.outputs (signExprs A) s).map (· + (s + 3))
  have hpat : rs.map (fun r => headBit (Function.update X₂ (s + 2) v r)) = pattern A b := by
    have e : (signExprs A).map (fun e => decide (e.val (bvec b) < 0)) =
        ((signExprs A).map (WidthCost.Expr.val (bvec b))).map (fun z => decide (z < 0)) := by
      rw [List.map_map]; rfl
    simp only [rs, List.map_map, pattern]
    rw [e, ← hout, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    simp only [Function.comp_apply]
    rw [Function.update_of_ne (by omega)]
    have := graft_apply hf (WidthCost.frame (bvec b ++ out)) (load b) o
    simp only [X₂] at this ⊢
    rw [this, headBit_frame]
  obtain ⟨ks, hks, es⟩ := hsave'
  obtain ⟨kr, hkr, er⟩ := hren'
  obtain ⟨kc, hkc, ec⟩ := hclr'
  have h₁ := prefixed_seq (d := go (supportOf A (pattern A b))) (E := E) ec
  have h₂ := prefixed_signTree (E := E) (Function.update X₂ (s + 2) v) rs
    fun p => clearCmd D M ;; go (supportOf A p)
  rw [hpat] at h₂
  have h₃ := prefixed_seq (d := signTree rs fun p => clearCmd D M ;; go (supportOf A p)) (E := E) er
  have h₄ := prefixed_seq (d := rename (· + (s + 3)) (signProg A) ;;
    signTree rs fun p => clearCmd D M ;; go (supportOf A p)) (E := E) es
  rw [supportOf_pattern] at h₁ h₂
  have hall := h₁.trans (h₂.trans (h₃.trans h₄))
  refine ⟨ks + kr + rs.length + kc, ?_, hall⟩
  have hR : rs.length = R := rfl
  have hks' : ks ≤ s * (9 * L + 2) := hks
  have hTB : (T : ℝ) ≤ Bw.soft L := hT
  have hn : ((ks + kr + rs.length + kc : ℕ) : ℝ) ≤ s * (9 * L + 2) + (T + (R + M * (2 * (L + T) + 1))) := by
    have : ks + kr + rs.length + kc ≤ s * (9 * L + 2) + (T + (R + M * (2 * (L + T) + 1))) := by
      rw [hR]; omega
    exact_mod_cast this
  have key := hBd L hL
  rw [Budget.soft_scale, Budget.soft_unit] at key
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hMT : (M : ℝ) * T ≤ M * Bw.soft L := mul_le_mul_of_nonneg_left hTB hM
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast at hn ⊢
  nlinarith

end Pick

/-! ### The zero-dimensional branch (Sections 9.1, 14.13) -/

section Zero

/-- Write the single point of the list in register `s + 2` to register 0 as `some x`: reverse the
list code into `s + 3`, drop the end marker, reverse it back into register 0. -/
def zeroCmd (s : ℕ) : Cmd := drain (s + 2) (s + 3) ;; (pop (s + 3) ;; drain (s + 3) 0)

theorem zeroCmd_runs (b : RHS s) (x : Point m) :
    ∃ τ, Runs (zeroCmd s) (Function.update (load b) (s + 2) ((Code.point m).list.enc [x]))
      (8 * ((Code.point m).list.enc [x]).length + 3) τ ∧ τ 0 = (out m).enc (some x) := by
  set v := (Code.point m).list.enc [x]
  set ρ := Function.update (load b) (s + 2) v
  have h₁ := drain_runs (a := s + 2) (b := s + 3) (by omega) ρ
  set τ₁ := Function.update (Function.update ρ (s + 2) []) (s + 3) ((ρ (s + 2)).reverse ++ ρ (s + 3))
  have h₂ := Runs.pop (σ := τ₁) (r := s + 3)
  set τ₂ := Function.update τ₁ (s + 3) (τ₁ (s + 3)).tail
  have h₃ := drain_runs (a := s + 3) (b := 0) (by omega) τ₂
  have hv : v = true :: ((Code.point m).enc x ++ [false]) := rfl
  have hρ2 : ρ (s + 2) = v := by simp [ρ]
  have hρ3 : ρ (s + 3) = [] := by
    simp only [ρ]; rw [Function.update_of_ne (by omega), load_beyond b (by omega)]
  have hτ3 : τ₂ (s + 3) = ((Code.point m).enc x).reverse ++ [true] := by
    simp only [τ₂, τ₁, Function.update_self, hρ2, hρ3, hv]
    simp
  have hτ0 : τ₂ 0 = [] := by
    simp only [τ₂, τ₁, ρ]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), load_zero]
  refine ⟨_, (h₁.seq (h₂.seq h₃)).mono ?_, ?_⟩
  · have : (τ₂ (s + 3)).length + 1 = v.length := by
      rw [hτ3, hv]; simp
    rw [hρ2]
    omega
  · rw [Function.update_self, hτ3, hτ0]
    simp [Code.option]

/-- On a singleton fiber the list of all modes is that point. -/
theorem list_eq_singleton {A : Model s m} {w : RatWeights m} {b : RHS s} {x : Point m}
    {l : List (Point m)} (hF : A.fiber b = {x}) (hl : l ≠ []) (hnd : l.Nodup)
    (hmem : ∀ y, y ∈ l ↔ IsMode A w.toReal b y) : l = [x] := by
  have hx : ∀ y ∈ l, y = x := fun y hy => by
    have := ((hmem y).mp hy).1
    rw [hF] at this
    exact Finset.mem_singleton.mp this
  rcases l with _ | ⟨y, l⟩
  · exact absurd rfl hl
  · rw [hx y (by simp)]
    cases l with
    | nil => rfl
    | cons z l =>
      have h1 := hx z (by simp)
      have h2 := hx y (by simp)
      have := List.nodup_cons.mp hnd
      exact absurd (by rw [h1, ← h2]; simp) this.1

end Zero

/-! ### The rest of the sampler -/

section Rest

open Sampler

/-- The rest of the sampler: choose the support; on a zero-dimensional support write the point,
otherwise prepare the start store of 34 with `P I` and run the retries. -/
def restCmd (A : Model s m) (w : RatWeights m) (T : FanFamily A)
    (P : Finset (Fin m) → Cmd) : Cmd :=
  pick A fun I => if Modes.dimOf A I = 0 then zeroCmd s else P I ;; retryOf T w I

/-- **The specification of the positive-dimensional preparation** (subtask 35-Prepare): one
command per support, fixed before the input, that reaches the start store of 34 from the frame
store without proposals within `B.soft L` steps. -/
def PrepSpec (A : Model s m) (w : RatWeights m) (T : FanFamily A) (Bl : Budget)
    (P : Finset (Fin m) → Cmd) (B : Budget) : Prop :=
  ∀ {b : RHS s} (F : Face A b) {y : Point m} (l : List (Point m)), IsMode A w.toReal b y →
    ((((Code.point m).list.enc (y :: l)).length : ℕ) : ℝ) ≤ Bl.soft (inputLength b) →
    ∃ n : ℕ, (n : ℝ) ≤ B.soft (inputLength b) ∧
      Runs (P F.I) (Function.update (load b) (s + 2) ((Code.point m).list.enc (y :: l))) n
        (startOf T w F y)

/-- `PrepSpec` makes `restCmd` meet `Prepares`. -/
theorem prepares_of_spec (A : Model s m) (w : RatWeights m) (T : FanFamily A) (Bl : Budget)
    (P : Finset (Fin m) → Cmd) (B : Budget) (hP : PrepSpec A w T Bl P B) :
    ∃ Bq : Budget, Prepares A w T Bl (restCmd A w T P) Bq := by
  obtain ⟨Bd, hBd⟩ := pick_exists A
  obtain ⟨B₁, hB₁⟩ := budget_affine Bd Bl (a := 8) (c := 3) (by norm_num) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := budget_affine Bd B (a := 1) (c := 0) (by norm_num) le_rfl
  refine ⟨B₁.join B₂, fun b l hl hnd hmem hlen => ?_⟩
  set L := inputLength b
  have hL : 1 ≤ L := by have := A.two_le_inputLength b; omega
  have j₁ := Budget.soft_le_join_left B₁ B₂ L
  have j₂ := Budget.soft_le_join_right B₁ B₂ L
  have k₁ := hB₁ L hL
  have k₂ := hB₂ L hL
  set go : Finset (Fin m) → Cmd := fun I => if Modes.dimOf A I = 0 then zeroCmd s else P I ;; retryOf T w I
  obtain ⟨n, hn, hpick⟩ := hBd go b ((Code.point m).list.enc l) (out m)
  change Prefixed _ (toRun (restCmd A w T P) _ (out m)) n 0 at hpick
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hy : IsMode A w.toReal b y := (hmem y).mp (by simp)
  have hv : (A.vertices b).Nonempty := by
    by_contra h
    have := Model.fiber_empty_of_infeasible (Finset.not_nonempty_iff_eq_empty.mp h)
    have h1 := hy.1
    rw [this] at h1
    exact Finset.notMem_empty _ h1
  let F := A.face b hv
  have hFI : F.I = A.active b := Model.face_unique F
  by_cases hd : Modes.dimOf A (A.active b) = 0
  · have hdim : F.dim = 0 := by rw [Modes.dim_eq, hFI]; exact hd
    obtain ⟨x, hF⟩ := fiber_singleton_of_dim_zero F hdim ⟨y, hy.1⟩
    have hlx := list_eq_singleton hF hl hnd hmem
    have hgo : go (A.active b) = zeroCmd s := by simp only [go, hd, ↓reduceIte]
    rw [hgo] at hpick
    rw [hlx] at hpick hlen ⊢
    obtain ⟨τ, hz, hτ⟩ := zeroCmd_runs b x
    obtain ⟨n₀, hn₀, hleaf⟩ := hz.leaf (E := out m) hτ
    refine Or.inl ⟨x, n + n₀, hF, by rw [hpick [], hleaf]; rfl, ?_⟩
    have : (n₀ : ℝ) ≤ 8 * (((Code.point m).list.enc [x]).length : ℝ) + 3 := by exact_mod_cast hn₀
    push_cast
    nlinarith
  · have hgo : go (A.active b) = P (A.active b) ;; retryOf T w (A.active b) := by
      simp only [go, hd, ↓reduceIte]
    rw [hgo] at hpick
    obtain ⟨n₁, hn₁, hrun⟩ := hP F l' hy hlen
    rw [hFI] at hrun
    obtain ⟨k, hk, hpre⟩ := prefixed_runs (d := retryOf T w (A.active b)) (E := out m) hrun
    refine Or.inr ⟨F, y, n + k, hy, ?_, ?_⟩
    · rw [hFI]
      exact hpre.trans hpick
    · have : (k : ℝ) ≤ n₁ := by exact_mod_cast hk
      push_cast
      nlinarith

/-- **Theorem A with the 35 parts built.** The frame (18), the choice of the support, the
zero-dimensional branch and the retries of 34 are constructed; the only hypothesis left is the
positive-dimensional preparation `PrepSpec` of subtask 35-Prepare. -/
theorem theoremA_of_prepSpec (A : Model s m) (w : RatWeights m) (T : FanFamily A) :
    ∃ (pre : Cmd) (Bl : Budget), Frame A w pre Bl ∧
      ∀ (P : Finset (Fin m) → Cmd) (B : Budget), PrepSpec A w T Bl P B →
      ∃ Bs : Limits, ∀ b,
        TheoremA A w Bs b ((bitMachine s m).sample (sampler pre (restCmd A w T P) s) b) := by
  obtain ⟨pre, Bl, hF, h⟩ := theoremA_of_prepares A w T
  refine ⟨pre, Bl, hF, fun P B hP => ?_⟩
  obtain ⟨Bq, hq⟩ := prepares_of_spec A w T Bl P B hP
  exact h _ Bq hq

/-- On a zero-dimensional face `restCmd` writes the point at the empty bit string, without
proposals. -/
theorem rest_zero (A : Model s m) (w : RatWeights m) (T : FanFamily A) (P : Finset (Fin m) → Cmd)
    {b : RHS s} {l : List (Point m)} (hl : l ≠ []) (hnd : l.Nodup)
    (hmem : ∀ y, y ∈ l ↔ IsMode A w.toReal b y) (F : Face A b) (hF0 : F.dim = 0) :
    ∃ t, (toRun (restCmd A w T P) (Function.update (load b) (s + 2) ((Code.point m).list.enc l))
      (out m)).leaf [] = some t ∧ t.proposals = 0 := by
  obtain ⟨Bd, hBd⟩ := pick_exists A
  set go : Finset (Fin m) → Cmd := fun I => if Modes.dimOf A I = 0 then zeroCmd s else P I ;; retryOf T w I
  obtain ⟨n, -, hpick⟩ := hBd go b ((Code.point m).list.enc l) (out m)
  change Prefixed _ (toRun (restCmd A w T P) _ (out m)) n 0 at hpick
  obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hy : IsMode A w.toReal b y := (hmem y).mp (by simp)
  have hd : Modes.dimOf A (A.active b) = 0 := by rw [← Model.face_unique F, ← Modes.dim_eq]; exact hF0
  obtain ⟨x, hF⟩ := fiber_singleton_of_dim_zero F hF0 ⟨y, hy.1⟩
  have hlx := list_eq_singleton hF hl hnd hmem
  have hgo : go (A.active b) = zeroCmd s := by simp only [go, hd, ↓reduceIte]
  rw [hgo] at hpick
  rw [hlx] at hpick ⊢
  obtain ⟨τ, hz, hτ⟩ := zeroCmd_runs b x
  obtain ⟨n₀, -, hleaf⟩ := hz.leaf (E := out m) hτ
  exact ⟨_, by rw [hpick [], hleaf]; rfl, rfl⟩

/-- **Degenerate inputs are deterministic.** On an empty fiber or a zero-dimensional face the
sampler halts on the empty bit string without proposals. -/
theorem degenerate_of_frame {A : Model s m} {w : RatWeights m} {pre : Cmd} {Bp : Budget}
    (hF : Frame A w pre Bp) (T : FanFamily A) (P : Finset (Fin m) → Cmd) (b : RHS s)
    (hd : A.fiber b = ∅ ∨ ∃ F : Face A b, F.dim = 0) :
    ∃ t, ((bitMachine s m).sample (sampler pre (restCmd A w T P) s) b).leaf [] = some t ∧
      t.proposals = 0 := by
  obtain ⟨n, -, h⟩ := hF (restCmd A w T P) b
  rcases h with ⟨-, hR⟩ | ⟨l, hl, hnd, hmem, hp⟩
  · exact ⟨_, hR, rfl⟩
  · obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    have hy := ((hmem y).mp (by simp)).1
    rcases hd with hF0 | ⟨F, hF0⟩
    · rw [hF0] at hy; exact absurd hy (Finset.notMem_empty _)
    · obtain ⟨t, ht, ht0⟩ := rest_zero A w T P hl hnd hmem F hF0
      refine ⟨_, by rw [hp [], ht]; rfl, ?_⟩
      simp [ht0]

/-- The preparation of subtask 35-Prepare meets `PrepSpec`. -/
theorem prepSpec_exists (A : Model s m) (w : RatWeights m) (T : FanFamily A) (Bl : Budget) :
    ∃ (P : Finset (Fin m) → Cmd) (B : Budget), PrepSpec A w T Bl P B := by
  obtain ⟨P, B, hP⟩ := Prepare.prepare_exists T w Bl
  refine ⟨P, B, fun F y l hy hl => ?_⟩
  obtain ⟨n, hn, hr⟩ := hP F l hy hl
  refine ⟨n, hn, ?_⟩
  unfold startOf kOf
  rw [trialOf_eq]
  exact hr

/-- **Theorem A (Chapters 3 and 14).** For a model with a total row and a positive rational weight,
one program of the bit machine and one set of limits, both fixed before the right-hand side,
meet Theorem A on every integer right-hand side: the empty symbol exactly on an empty fiber, the
exact law otherwise, halting with probability one, expected proposals at most a constant and
expected time at most `soft(L)`. On an empty fiber or a zero-dimensional face the program halts
on the empty bit string without proposals. -/
theorem theoremA (A : Model s m) (w : RatWeights m) :
    ∃ (p : Cmd) (B : Limits), ∀ b, TheoremA A w B b ((bitMachine s m).sample p b) ∧
      ((A.fiber b = ∅ ∨ ∃ F : Face A b, F.dim = 0) →
        ∃ t, ((bitMachine s m).sample p b).leaf [] = some t ∧ t.proposals = 0) := by
  obtain ⟨T⟩ := fanFamily_exists A
  obtain ⟨pre, Bl, hF, h⟩ := theoremA_of_prepSpec A w T
  obtain ⟨P, B, hP⟩ := prepSpec_exists A w T Bl
  obtain ⟨Bs, hB⟩ := h P B hP
  exact ⟨_, Bs, fun b => ⟨hB b, degenerate_of_frame hF T P b⟩⟩

end Rest

end Dispatch

end EntropyFiber.Exact
