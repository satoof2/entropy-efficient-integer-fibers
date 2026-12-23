module

public import EntropyFiber.Corner
public import EntropyFiber.Decision
public import EntropyFiber.Trial
public import EntropyFiber.ChoiceInit
public import EntropyFiber.Renewal
public import EntropyFiber.WidthCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Ticket 34: one implemented trial

The trial of Chapter 14 is assembled on the single bit stream of 06 with `Run.bind`:
label selection (31), geometric blocks (31), the sequential decision (26), completion of the
address on acceptance (26) and recovery of the coordinates. The certified corner routine of 30
is connected via `CornerSpec` in `one_trial_rat`.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped BigOperators ENNReal

namespace EntropyFiber.Sampler

/-! ## Generic facts on runs -/

section Generic
variable {α β : Type}

/-- Expectations commute with countable sums. -/
theorem weight_tsum' {ι : Type*} [Countable ι] (r : Run α) (f : ι → List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => ∑' q, f q u t) = ∑' q, r.weight (f q) := by
  unfold Run.weight
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  cases r.leaf u with
  | none => simp
  | some t => simp [ENNReal.tsum_mul_right]

/-- The countable version. -/
theorem weight_out_countable [Countable α] (r : Run α) (g : α → ℝ≥0∞) :
    r.weight (fun _ t => g t.output) = ∑' a, r.mass (fun _ t => t.output = a) * g a := by
  classical
  have h : (fun (_ : List Bool) (t : Trace α) => g t.output) =
      fun u t => ∑' a : α, (fun a (_ : List Bool) (t : Trace α) =>
        if t.output = a then g a else 0) a u t := by
    funext u t
    rw [tsum_eq_single t.output (fun a ha => by simp [Ne.symm ha])]
    simp
  rw [h, weight_tsum']
  refine tsum_congr fun a => ?_
  rw [Run.mass, ← Run.weight_mul]
  refine Run.weight_congr _ fun u t _ => ?_
  split_ifs <;> simp

/-- An expectation of a function of a finite output splits along the outputs. -/
theorem weight_out_fintype [Fintype α] (r : Run α) (g : α → ℝ≥0∞) :
    r.weight (fun _ t => g t.output) = ∑ a, r.mass (fun _ t => t.output = a) * g a := by
  rw [weight_out_countable, tsum_fintype]

/-- An event of the output of a composition is averaged over the first output. -/
theorem mass_bind_out (r : Run α) (k : α → Run β) (P : β → Prop) :
    (r.bind k).mass (fun _ t => P t.output) =
      r.weight (fun _ t => (k t.output).mass (fun _ t' => P t'.output)) := by
  classical
  rw [Run.mass, Run.weight_bind]
  rfl

/-- Steps of a composition: those of the first run plus the averaged steps of the second. -/
theorem steps_bind_le (r : Run α) (k : α → Run β) :
    (r.bind k).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      r.weight (fun _ t => (t.steps : ℝ≥0∞)) +
        r.weight (fun _ t => (k t.output).weight (fun _ t' => (t'.steps : ℝ≥0∞))) := by
  classical
  rw [Run.weight_bind, ← Run.weight_add]
  refine Run.weight_mono _ fun u t _ => ?_
  have e : (k t.output).weight (fun v t' => ((t.steps + t'.steps : ℕ) : ℝ≥0∞)) =
      (k t.output).mass (fun _ _ => True) * (t.steps : ℝ≥0∞) +
        (k t.output).weight (fun _ t' => (t'.steps : ℝ≥0∞)) := by
    rw [Run.mass, ← Run.weight_mul, ← Run.weight_add]
    exact Run.weight_congr _ fun _ _ _ => by simp
  simp only
  rw [e]
  gcongr
  exact mul_le_of_le_one_left bot_le (Run.mass_le_one _ _)

/-- Bits of a composition, split at the end of the first run. -/
theorem bits_bind (r : Run α) (k : α → Run β) :
    (r.bind k).weight (fun u _ => (u.length : ℝ≥0∞)) =
      r.weight (fun u t => (k t.output).mass (fun _ _ => True) * (u.length : ℝ≥0∞) +
        (k t.output).weight (fun v _ => (v.length : ℝ≥0∞))) := by
  classical
  rw [Run.weight_bind]
  refine Run.weight_congr _ fun u t _ => ?_
  rw [Run.mass, ← Run.weight_mul, ← Run.weight_add]
  exact Run.weight_congr _ fun _ _ _ => by simp

theorem bits_bind_le (r : Run α) (k : α → Run β) :
    (r.bind k).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      r.weight (fun u _ => (u.length : ℝ≥0∞)) +
        r.weight (fun _ t => (k t.output).weight (fun v _ => (v.length : ℝ≥0∞))) := by
  rw [bits_bind, ← Run.weight_add]
  refine Run.weight_mono _ fun u t _ => ?_
  gcongr
  exact mul_le_of_le_one_left bot_le (Run.mass_le_one _ _)

/-- Total mass of a composition. -/
theorem total_bind (r : Run α) (k : α → Run β) :
    (r.bind k).mass (fun _ _ => True) =
      r.weight (fun _ t => (k t.output).mass (fun _ _ => True)) := by
  classical
  rw [Run.mass, Run.weight_bind]
  rfl

theorem mapOut_leaf {f : α → β} {r : Run α} {u : List Bool} {t : Trace β} :
    (Choice.mapOut f r).leaf u = some t ↔
      ∃ t', r.leaf u = some t' ∧ t = ⟨f t'.output, t'.steps, t'.proposals⟩ := by
  simp only [Choice.mapOut, Option.map_eq_some_iff]
  exact ⟨fun ⟨t', h, e⟩ => ⟨t', h, e.symm⟩, fun ⟨t', h, e⟩ => ⟨t', h, e.symm⟩⟩

/-- A pointwise bound by a constant bounds the expectation. -/
theorem weight_le_const (r : Run α) {g : List Bool → Trace α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ u t, r.leaf u = some t → g u t ≤ c) : r.weight g ≤ c := by
  classical
  have h1 := r.mass_le_one fun _ _ => True
  simp only [Run.mass, ite_true] at h1
  calc r.weight g ≤ r.weight (fun _ _ => 1 * c) :=
        Run.weight_mono _ fun u t e => by simpa using h u t e
    _ = r.weight (fun _ _ => 1) * c := Run.weight_mul _ _ _
    _ ≤ c := mul_le_of_le_one_left bot_le h1

/-- Charge `c` further steps, depending on the output. -/
def charge (c : α → ℕ) (r : Run α) : Run α where
  leaf u := (r.leaf u).map fun t => ⟨t.output, t.steps + c t.output, t.proposals⟩
  terminal u t h v hv := by
    obtain ⟨t', h', -⟩ := Option.map_eq_some_iff.mp h
    rw [r.terminal u t' h' v hv]; rfl

theorem weight_charge (c : α → ℕ) (r : Run α) (g : List Bool → Trace α → ℝ≥0∞) :
    (charge c r).weight g = r.weight fun u t => g u ⟨t.output, t.steps + c t.output, t.proposals⟩ := by
  refine tsum_congr fun u => ?_
  simp only [charge]
  cases r.leaf u <;> rfl

/-- Charge the unique completed prefix of the same transcript. -/
noncomputable def prefixFee (r : Run α) (fee : α → ℕ) (u : List Bool) : ℕ := by
  classical
  exact if h : ∃ t, ∃ l v, u = l ++ v ∧ r.leaf l = some t then fee h.choose.output else 0

theorem prefixFee_eq {r : Run α} (fee : α → ℕ) {l : List Bool} {t : Trace α}
    (h : r.leaf l = some t) (v : List Bool) :
    prefixFee r fee (l ++ v) = fee t.output := by
  have he : ∃ z, ∃ a b, l ++ v = a ++ b ∧ r.leaf a = some z := ⟨t,l,v,rfl,h⟩
  rw [prefixFee, dite_eq_left he]
  obtain ⟨a,b,hab,ha⟩ := he.choose_spec
  obtain ⟨rfl,rfl⟩ := Run.split h ha hab
  rw [Option.some.inj (ha.symm.trans h)]

noncomputable def billed (r : Run α) (k : α → Run β) (fee : α → ℕ) (extra : ℕ := 0) : Run β where
  leaf u := ((r.bind k).leaf u).map fun t =>
    ⟨t.output, (extra+3)*t.steps + prefixFee r fee u, t.proposals⟩
  terminal u t h v hv := by
    obtain ⟨z,hz,-⟩ := Option.map_eq_some_iff.mp h
    rw [(r.bind k).terminal u z hz v hv]; rfl

theorem billed_weight {extra : ℕ} (r : Run α) (k : α → Run β) (fee : α → ℕ)
    (g : List Bool → Trace β → ℝ≥0∞) :
    (billed r k fee extra).weight g = (r.bind k).weight fun u t =>
      g u ⟨t.output, (extra+3)*t.steps + prefixFee r fee u, t.proposals⟩ := by
  refine tsum_congr fun u => ?_
  simp only [billed]
  cases (r.bind k).leaf u <;> rfl

theorem billed_mass {extra : ℕ} (r : Run α) (k : α → Run β) (fee : α → ℕ)
    (P : List Bool → β → Prop) :
    (billed r k fee extra).mass (fun u t => P u t.output) =
      (r.bind k).mass (fun u t => P u t.output) := by
  rw [Run.mass, billed_weight]; rfl

theorem billed_steps {extra : ℕ} (r : Run α) (k : α → Run β) (fee : α → ℕ) :
    (billed r k fee extra).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      (r.bind k).weight (fun _ t => (t.steps : ℝ≥0∞)) * ((extra+3 : ℕ) : ℝ≥0∞) +
        r.weight (fun _ t => (fee t.output : ℝ≥0∞)) := by
  rw [billed_weight]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_comm (↑extra + 3 : ℝ≥0∞)]
  rw [Run.weight_add, Run.weight_mul]
  apply add_le_add_right
  rw [Run.weight_bind]
  refine Run.weight_mono _ fun u t hu => weight_le_const _ fun v _ _ => ?_
  simp [prefixFee_eq fee hu]

end Generic

/-! ## A proposal marker and exact restoration on rejection (ticket 35 interface) -/

namespace Restart
open Cmd Function

/-- Register 0 is the output, 1 the guard, 2 through K+1 the saved input.
The trial works in registers K+2 and above. -/
def work (K i : ℕ) := i + (K+2)

theorem inj (K : ℕ) : Function.Injective (work K) := by
  intro i j h
  exact Nat.add_right_cancel h

def saved (σ : Store) (r : ℕ) : List Bool :=
  if r = 0 then [] else if r = 1 then [true] else σ (r-2)

noncomputable def layout (K : ℕ) (σ τ : Store) := graft (work K) τ (saved σ)

theorem low {K i : ℕ} (σ τ : Store) (h : i < K+2) :
    layout K σ τ i = saved σ i := by
  unfold layout graft
  exact Function.extend_apply' _ _ _ (by rintro ⟨j, e⟩; unfold work at e; omega)

theorem high (K : ℕ) (σ τ : Store) (i : ℕ) : layout K σ τ (work K i) = τ i :=
  graft_apply (inj K) _ _ _

theorem guard (K : ℕ) (σ τ : Store) : layout K σ τ 1 = [true] :=
  low σ τ (by omega)

theorem empty (K : ℕ) (σ τ : Store) : layout K σ τ 0 = [] :=
  low σ τ (by omega)

def restoreOne (K i : ℕ) : Cmd := clear (work K i) ;; copy (i+2) (work K i) 0

theorem restoreOne_runs {K i : ℕ} (hi : i < K) (σ τ : Store) :
    Runs (restoreOne K i) (layout K σ τ) (2*(τ i).length + 9*(σ i).length + 3)
      (layout K σ (update τ i (σ i))) := by
  have hx : i+2 ≠ work K i := by unfold work; omega
  have hy : 0 ≠ work K i := by unfold work; omega
  have h := clear_runs (work K i) (layout K σ τ)
  rw [high] at h
  have hc := copy_runs (a := i+2) (b := work K i) (t := 0) hx (by omega) hy.symm
    (update (layout K σ τ) (work K i) []) (by rw [update_of_ne hy, empty])
  have hs : layout K σ τ (i+2) = σ i := by
    rw [low σ τ (by omega)]
    simp [saved]
  rw [update_of_ne hx, hs, update_self, List.append_nil, update_idem] at hc
  refine ((h.seq hc).mono (by omega)).congr ?_
  exact (graft_update (inj K) τ (saved σ) i (σ i)).symm

def restore (K : ℕ) : ℕ → Cmd
  | 0 => .skip
  | n+1 => restoreOne K n ;; restore K n

/-- Restore the entire initial store. The untouched tail need not be empty. -/
theorem restore_runs {K n L N : ℕ} {σ τ : Store} (hn : n ≤ K)
    (hl : ∀ i < n, (σ i).length ≤ L)
    (ht : ∀ i < n, (τ i).length ≤ (σ i).length + N)
    (he : ∀ i, n ≤ i → τ i = σ i) :
    Runs (restore K n) (layout K σ τ) (n * (11*L + 2*N + 3)) (layout K σ σ) := by
  induction n generalizing τ with
  | zero =>
    have e : τ = σ := funext fun i => he i (Nat.zero_le i)
    subst τ
    rw [Nat.zero_mul]
    exact Runs.skip
  | succ n ih =>
    have h := ih (τ := update τ n (σ n)) (by omega) (fun i hi => hl i (by omega))
      (by intro i hi; rw [update_of_ne (by omega : i ≠ n)]; exact ht i (by omega))
      (by
        intro i hi
        by_cases e : i = n
        · subst i; simp
        · rw [update_of_ne e]; exact he i (by omega))
    refine ((restoreOne_runs (K := K) (i := n) hn σ τ).seq h).mono ?_
    rw [Nat.succ_mul n]
    have := hl n (by omega)
    have := ht n (by omega)
    omega

/-- Each execution marks exactly one proposal when the trial itself is unmarked. -/
def body (K : ℕ) (c : Cmd) : Cmd :=
  .propose ;; c.rename (work K) ;;
    .branch (work K 0) .skip (restore K K) (.pop 1 ;; copy (work K 0) 0 1)

def limit (K L N : ℕ) := 1 + N + (K * (11*L + 2*N + 3) + 9*(L+N) + 4)

def Result {m : ℕ} (initial final : Store) (o : Outcome m) : Prop :=
  match o with
  | none => final = initial
  | some x => final 1 = [] ∧ final 0 = (Code.option (Code.point m)).enc (some x)

theorem body_exec {K L N m : ℕ} {c : Cmd} {σ τ : Store} {u : List Bool} {o : Outcome m}
    (hk : ∀ i ∈ c.regs, i < K) (hl : ∀ i < K, (σ i).length ≤ L) (hK : 0 < K)
    (he : Exec c σ u N 0 τ) (ho : τ 0 = (Code.option (Code.point m)).enc o) :
    ∃ ρ n, Exec (body K c) (layout K σ σ) u n 1 ρ ∧ n ≤ limit K L N ∧
      Result (layout K σ σ) ρ o := by
  have hrun : Exec (c.rename (work K)) (layout K σ σ) u N 0 (layout K σ τ) :=
    he.rename (inj K) (saved σ)
  let tailCmd := Cmd.branch (work K 0) .skip (restore K K) (.pop 1 ;; copy (work K 0) 0 1)
  have finish : ∃ ρ, Runs tailCmd (layout K σ τ)
      (K * (11*L + 2*N + 3) + 9*(L+N) + 4) ρ ∧
      Result (layout K σ σ) ρ o := by
    cases o with
    | none =>
      have h := restore_runs (K := K) (N := N) (τ := τ) le_rfl hl (fun i _ => he.length_le i)
        (fun i hi => he.frame i fun h => (Nat.not_lt_of_ge hi) (hk i h))
      refine ⟨_, Runs.branch (T := K * (11*L + 2*N + 3) + 9*(L+N) + 3) ?_, rfl⟩
      rw [high, ho]
      exact h.mono (by omega)
    | some x =>
      let s := update (layout K σ τ) 1 []
      have hw : work K 0 ≠ 1 := by unfold work; omega
      have hx : work K 0 ≠ 0 := by unfold work; omega
      have hc := copy_runs hx hw (by decide : (0 : ℕ) ≠ 1) s (by simp [s])
      have h0 : s 0 = [] := by simp [s, empty]
      have hs : s (work K 0) = τ 0 := by unfold s; rw [update_of_ne hw, high]
      rw [hs, h0, List.append_nil] at hc
      have hp : Runs (.pop 1) (layout K σ τ) 1 s := by
        have h := Runs.pop (σ := layout K σ τ) (r := 1)
        rw [guard] at h
        exact h
      refine ⟨update s 0 (τ 0), Runs.branch (T := K * (11*L + 2*N + 3) + 9*(L+N) + 3) ?_, ?_⟩
      · rw [high]
        have hsel : select (τ 0) .skip (restore K K) (.pop 1 ;; copy (work K 0) 0 1) =
            (.pop 1 ;; copy (work K 0) 0 1) := by rw [ho]; rfl
        rw [hsel]
        have := he.length_le 0
        have := hl 0 hK
        refine (hp.seq hc).mono ?_
        omega
      · simp [Result, s, ho]
  obtain ⟨ρ, ⟨n, hn, hx⟩, hf⟩ := finish
  refine ⟨ρ, 1+(N+n), ?_, by unfold limit; omega, hf⟩
  have h := hrun.seq hx
  rw [List.append_nil] at h
  exact .seq .propose h


/-- One-time preparation from the saved input and an empty trial workspace. -/
theorem prepare_runs {K L : ℕ} {σ : Store} (hl : ∀ i < K, (σ i).length ≤ L)
    (he : ∀ i, K ≤ i → σ i = []) :
    Runs (restore K K) (layout K σ (fun _ => [])) (K * (11*L + 3)) (layout K σ σ) := by
  simpa using restore_runs (K := K) (N := 0) (τ := fun _ => []) le_rfl hl
    (fun _ _ => Nat.zero_le _) (fun i hi => (he i hi).symm)

variable {m K L : ℕ} {σ : Store} {c : Cmd} {r : Run (Outcome m)}

/-- The remaining obligation for a compiled trial, before adding the marker and restart.
The bound concerns only registers of the fixed finite program. -/
structure Implements (c : Cmd) (σ : Store) (K L : ℕ) (r : Run (Outcome m)) : Prop where
  positive : 0 < K
  touched : ∀ i ∈ c.regs, i < K
  width : ∀ i < K, (σ i).length ≤ L
  run : ∀ u t, r.leaf u = some t → ∃ τ n, Exec c σ u n 0 τ ∧
    τ 0 = (Code.option (Code.point m)).enc t.output ∧ n ≤ t.steps

theorem Implements.leaf (h : Implements c σ K L r) {u t} (ht : r.leaf u = some t) :
    ∃ z, (tree (body K c) (layout K σ σ)).leaf u = some z ∧
      z.proposals = 1 ∧ z.steps ≤ limit K L t.steps ∧ Result (layout K σ σ) z.output t.output := by
  obtain ⟨τ, n, he, ho, hn⟩ := h.run u t ht
  obtain ⟨ρ, k, hρ, hk, hout⟩ := body_exec h.touched h.width h.positive he ho
  refine ⟨⟨ρ,k,1⟩, tree_leaf.mpr hρ, rfl, hk.trans ?_, ?_⟩
  · change limit K L n ≤ limit K L t.steps
    unfold limit; gcongr
  · exact hout

/-- The wrapper cannot add any halting transcripts to an almost surely terminating trial. -/
theorem Implements.no_extra (h : Implements c σ K L r)
    (full : r.mass (fun _ _ => True) = 1) {u} (hu : r.leaf u = none) :
    (tree (body K c) (layout K σ σ)).leaf u = none := by
  cases e : (tree (body K c) (layout K σ σ)).leaf u with
  | none => rfl
  | some v =>
    have sub : cyl u ⊆ (r.stops fun _ _ => True)ᶜ := by
      rintro ω hω ⟨w, t, ht, _, hw⟩
      obtain ⟨z, hz, _⟩ := h.leaf ht
      obtain ⟨rfl, _⟩ := Run.leaf_unique e hz hω hw
      rw [hu] at ht
      contradiction
    have le := measure_mono (μ := bits) sub
    rw [bits_cyl, r.diverges, full, tsub_self] at le
    exact absurd (le_antisymm le bot_le) (pow_ne_zero _ (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0))

/-- The exact failure-store equality required by Cmd.retry and the proposal count. -/
theorem Implements.restart (h : Implements c σ K L r)
    (full : r.mass (fun _ _ => True) = 1) {u z}
    (hz : (tree (body K c) (layout K σ σ)).leaf u = some z) :
    z.proposals = 1 ∧ (z.output = layout K σ σ ∨ z.output 1 = []) := by
  cases e : r.leaf u with
  | none => rw [h.no_extra full e] at hz; contradiction
  | some t =>
    obtain ⟨v, hv, hp, _, ho⟩ := h.leaf e
    obtain rfl := Option.some.inj (hv.symm.trans hz)
    refine ⟨hp, ?_⟩
    unfold Result at ho
    cases et : t.output with
    | none => rw [et] at ho; exact Or.inl ho
    | some x => rw [et] at ho; exact Or.inr ho.1

/-- Preserve the joint distribution of transcripts and encoded outcomes. On a rejected
leaf the active guard, rather than the contents of register 0, denotes failure. -/
theorem Implements.mass (h : Implements c σ K L r)
    (full : r.mass (fun _ _ => True) = 1)
    (P : List Bool → Store → Prop) (Q : List Bool → Outcome m → Prop)
    (agree : ∀ u τ x, Result (layout K σ σ) τ x → (P u τ ↔ Q u x)) :
    (tree (body K c) (layout K σ σ)).mass (fun u t => P u t.output) =
      r.mass (fun u t => Q u t.output) := by
  classical
  unfold Run.mass Run.weight
  apply tsum_congr
  intro u
  cases e : r.leaf u with
  | none => simp [h.no_extra full e]
  | some t =>
    obtain ⟨v, hv, _, _, hv'⟩ := h.leaf e
    simp [hv, agree u _ _ hv']

theorem Implements.total (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) :
    (tree (body K c) (layout K σ σ)).mass (fun _ _ => True) = 1 :=
  (h.mass full (fun _ _ => True) (fun _ _ => True) (by intros; rfl)).trans full

theorem Implements.success (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) :
    (tree (body K c) (layout K σ σ)).mass (fun _ t => t.output 1 = []) =
      r.mass (fun _ t => t.output.isSome) := by
  refine h.mass full (fun _ τ => τ 1 = []) (fun _ x => x.isSome) ?_
  intro _ τ x hx
  cases x with
  | none =>
    change τ = _ at hx
    simp [hx, guard]
  | some x => simp [show τ 1 = [] from hx.1]

theorem Implements.output (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1)
    (x : Point m) :
    (tree (body K c) (layout K σ σ)).mass (fun _ t =>
      t.output 1 = [] ∧ t.output 0 = (Code.option (Code.point m)).enc (some x)) =
      r.mass (fun _ t => t.output = some x) := by
  refine h.mass full (fun _ τ => τ 1 = [] ∧ τ 0 = (Code.option (Code.point m)).enc (some x))
    (fun _ y => y = some x) ?_
  intro _ τ y hy
  cases y with
  | none =>
    change τ = _ at hy
    simp [hy, guard]
  | some y =>
    obtain ⟨hg, ho⟩ := hy
    rw [hg, ho, (Code.option (Code.point m)).injective.eq_iff, eq_self, true_and]

theorem Implements.proposals (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) :
    (tree (body K c) (layout K σ σ)).mean (fun _ t => (t.proposals : ℝ)) 1 := by
  rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _), ENNReal.ofReal_one]
  refine ⟨zero_le_one, Eq.trans ?_ (h.total full)⟩
  rw [Run.mass]
  exact Run.weight_congr _ fun _ _ ht => by simp [(h.restart full ht).1]

theorem Implements.transcript_weight (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) (f : List Bool → ℝ≥0∞) :
    (tree (body K c) (layout K σ σ)).weight (fun u _ => f u) =
      r.weight (fun u _ => f u) := by
  unfold Run.weight
  refine tsum_congr fun u => ?_
  cases e : r.leaf u with
  | none => simp [h.no_extra full e]
  | some t =>
    obtain ⟨v, hv, _⟩ := h.leaf e
    rw [hv]
    rfl

theorem Implements.bits (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) :
    (tree (body K c) (layout K σ σ)).weight (fun u _ => (u.length : ℝ≥0∞)) =
      r.weight (fun u _ => (u.length : ℝ≥0∞)) := h.transcript_weight full _

theorem Implements.steps (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1) :
    (tree (body K c) (layout K σ σ)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      r.weight (fun _ t => (t.steps : ℝ≥0∞)) * (2*K + 10 : ℝ≥0∞) + limit K L 0 := by
  have hx : r.weight (fun _ _ => (1 : ℝ≥0∞)) = 1 := by simpa [Run.mass] using full
  calc
    _ ≤ r.weight (fun _ t => (limit K L t.steps : ℝ≥0∞)) := by
      unfold Run.weight
      refine tsum_le_tsum fun u => ?_
      cases e : r.leaf u with
      | none => simp [h.no_extra full e]
      | some t =>
        obtain ⟨v, hv, _, hn, _⟩ := h.leaf e
        simp only [hv, Option.elim_some]
        gcongr
    _ = r.weight (fun _ t => (t.steps : ℝ≥0∞) * (2*K+10 : ℝ≥0∞) +
          1 * (limit K L 0 : ℝ≥0∞)) := by
      refine Run.weight_congr _ fun _ t _ => ?_
      unfold limit
      push_cast
      ring
    _ = _ := by rw [Run.weight_add, Run.weight_mul, Run.weight_mul, hx, one_mul]

theorem Implements.emits (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1)
    {u t} (ht : (tree (body K c) (layout K σ σ)).leaf u = some t) (hg : t.output 1 = []) :
    ∃ x, t.output 0 = (Code.option (Code.point m)).enc (some x) := by
  cases e : r.leaf u with
  | none => rw [h.no_extra full e] at ht; contradiction
  | some v =>
    obtain ⟨z, hz, _, _, ho⟩ := h.leaf e
    obtain rfl := Option.some.inj (hz.symm.trans ht)
    cases ex : v.output with
    | none =>
      rw [ex] at ho
      change z.output = layout K σ σ at ho
      simp [ho, guard] at hg
    | some x =>
      rw [ex] at ho
      exact ⟨x, ho.2⟩

/-- The fields of the retry contract of ticket 35, without importing its module. -/
theorem Implements.contract (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1)
    {α : ℝ} {π : Point m → ℝ} (ha : 0 < α)
    (hs : r.mass (fun _ t => t.output.isSome) = ENNReal.ofReal α)
    (hl : ∀ x, r.mass (fun _ t => t.output = some x) /
      r.mass (fun _ t => t.output.isSome) = ENNReal.ofReal (π x)) (hp : ∀ x, 0 ≤ π x) :
    let s := layout K σ σ
    let b := tree (body K c) s
    s 1 ≠ [] ∧ b.mass (fun _ _ => True) = 1 ∧
    (∀ u t, b.leaf u = some t → t.output = s ∨ t.output 1 = []) ∧
    (∀ u t, b.leaf u = some t → t.output 1 = [] →
      ∃ x, t.output 0 = (Code.option (Code.point m)).enc (some x)) ∧
    0 < α ∧ b.event (fun t => t.output 1 = []) α ∧
    (∀ x, b.mass (fun _ t => t.output 1 = [] ∧
      t.output 0 = (Code.option (Code.point m)).enc (some x)) = ENNReal.ofReal (α * π x)) ∧
    ∀ x, 0 ≤ π x := by
  refine ⟨by simp [guard], h.total full, fun _ _ ht => (h.restart full ht).2,
    fun _ _ ht hg => h.emits full ht hg, ha,
    (Run.event_iff _).mpr ⟨ha.le, (h.success full).trans hs⟩, fun x => ?_, hp⟩
  rw [h.output full, ENNReal.ofReal_mul ha.le, ← hl x, hs, div_eq_mul_inv,
    mul_comm (ENNReal.ofReal α), mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Fixed before the input. I bounds the initial register width plus one and B the
expected time of the unmarked trial. -/
noncomputable def budget (K : ℕ) (I B : Budget) : Budget :=
  (B.scale (2*K+10) (by positivity)).join (I.scale (11*K+9) (by positivity))

theorem limit_zero_le (K L : ℕ) :
    (limit K L 0 : ℝ) ≤ (11*(K : ℝ)+9) * (L+1 : ℝ) := by
  unfold limit
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) K]

theorem Implements.time (h : Implements c σ K L r) (full : r.mass (fun _ _ => True) = 1)
    (I B : Budget) (n : ℕ) (hi : (L : ℝ) + 1 ≤ I.soft n)
    (ht : r.weight (fun _ t => (t.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (B.soft n)) :
    (tree (body K c) (layout K σ σ)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal ((budget K I B).soft n) := by
  refine (h.steps full).trans ?_
  unfold budget
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Budget.soft_add_le _ _ n))
  rw [ENNReal.ofReal_add (Budget.soft_nonneg _ _) (Budget.soft_nonneg _ _),
    Budget.soft_scale, Budget.soft_scale]
  refine add_le_add ?_ ?_
  · rw [ENNReal.ofReal_mul (by positivity), mul_comm]
    have hh : ENNReal.ofReal (2 * (K : ℝ) + 10) = 2 * (K : ℝ≥0∞) + 10 := by
      rw [← show ((2*K+10 : ℕ) : ℝ) = 2 * (K : ℝ) + 10 by push_cast; rfl,
        ENNReal.ofReal_natCast]
      push_cast
      rfl
    rw [hh]
    gcongr
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((limit_zero_le K L).trans
      (mul_le_mul_of_nonneg_left hi (by positivity)))

end Restart

/-! ## Geometric blocks as a tuple (Section 14.3) -/

section Blocks

/-- The list of block indices as a tuple. -/
def toPoint (d : ℕ) (l : List ℕ) : Point d := fun i => l.getD i 0

theorem toPoint_ofFn {d : ℕ} (t : Point d) : toPoint d (List.ofFn t) = t := by
  funext i
  simp [toPoint]

/-- The block indices t_1, …, t_d, read as `1^t 0` on each axis. -/
noncomputable def blockRun (d : ℕ) : Run (Point d) :=
  Choice.mapOut (toPoint d) (charge (fun l => 2 * l.sum + 5 * d) (Choice.blocks d))

theorem tsum_cons {d : ℕ} (F : (Fin (d + 1) → ℕ) → ℝ≥0∞) :
    ∑' t, F t = ∑' n : ℕ, ∑' t : Fin d → ℕ, F (Fin.cons n t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)).tsum_eq]
  exact tsum_prod (f := fun n t => F (Fin.cons n t))

/-- Expectations of the block list are sums against the product of geometric laws. -/
theorem blocks_weight_out : ∀ (d : ℕ) (g : List ℕ → ℝ≥0∞),
    (Choice.blocks d).weight (fun _ t => g t.output) =
      ∑' t : Fin d → ℕ, blockProb d t * g (List.ofFn t)
  | 0, g => by
    rw [Choice.blocks_weight_zero, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    simp [blockProb]
  | d + 1, g => by
    rw [Choice.blocks_weight_succ]
    simp only
    rw [tsum_cons (fun t => blockProb (d + 1) t * g (List.ofFn t))]
    refine tsum_congr fun n => ?_
    rw [blocks_weight_out d (fun l => g (n :: l)), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun t => ?_
    simp only [blockProb, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ]
    ring

theorem blockRun_weight_out (d : ℕ) (g : Point d → ℝ≥0∞) :
    (blockRun d).weight (fun _ t => g t.output) = ∑' t : Point d, blockProb d t * g t := by
  rw [blockRun, Choice.weight_mapOut, weight_charge]
  simp only
  rw [blocks_weight_out d (fun l => g (toPoint d l))]
  simp only [toPoint_ofFn]

theorem blockRun_total (d : ℕ) : (blockRun d).mass (fun _ _ => True) = 1 := by
  rw [Run.mass, blockRun, Choice.weight_mapOut, weight_charge]
  simpa using Choice.blocks_total d

theorem sum_toPoint {d : ℕ} {l : List ℕ} (h : l.length = d) : ∑ i, toPoint d l i = l.sum := by
  subst h
  conv_rhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [toPoint]

theorem blockRun_leaf {d : ℕ} {u : List Bool} {t : Trace (Point d)} (h : (blockRun d).leaf u = some t) :
    u.length = (∑ i, t.output i) + d ∧ t.steps = 3 * (∑ i, t.output i) + 6 * d ∧
      t.proposals = 0 := by
  obtain ⟨v, hv, rfl⟩ := mapOut_leaf.mp h
  obtain ⟨t', h', rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Choice.blocks_leaf d h'
  refine ⟨?_, ?_, h₄⟩
  · rw [h₁, sum_toPoint h₂]
  · change t'.steps + (2 * t'.output.sum + 5 * d) = 3 * (∑ i, toPoint d t'.output i) + 6 * d
    rw [sum_toPoint h₂, h₃, h₁]
    omega

/-- Exact execution on the consumed bits, preserving the earlier stack below the blocks. -/
theorem blockRun_exec {d : ℕ} {u : List Bool} {t : Trace (Point d)}
    (h : (blockRun d).leaf u = some t) (w : List Bool) :
    u = (List.ofFn t.output).flatMap Choice.unary ∧
    Cmd.Exec (Choice.blocksCmd d) (Choice.bank w []) u t.steps t.proposals
      (Choice.bank (u.reverse ++ w) []) := by
  rw [(blockRun_leaf h).2.1, (blockRun_leaf h).2.2]
  obtain ⟨v, hv, rfl⟩ := mapOut_leaf.mp h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hv
  have e := (Choice.blocks_leaf d hl).2.1
  have el : List.ofFn (toPoint d l.output) = l.output := by
    apply List.ext_getElem
    · simp [e]
    · intro i hi hj
      simp [toPoint, hj]
  change u = (List.ofFn (toPoint d l.output)).flatMap Choice.unary ∧
    Cmd.Exec _ _ u (3 * (∑ i, toPoint d l.output i) + 6 * d) 0 _
  rw [el, sum_toPoint e]
  exact Choice.blocks_exec d hl w

theorem blockRun_steps (d : ℕ) :
    (blockRun d).weight (fun _ t => (t.steps : ℝ≥0∞)) = 9 * d := by
  rw [blockRun, Choice.weight_mapOut, weight_charge, ← Choice.blocks_cmd_mean]
  refine Run.weight_congr _ fun u t h => ?_
  obtain ⟨h₁, _, h₃, _⟩ := Choice.blocks_leaf d h
  change ((t.steps + (2 * t.output.sum + 5 * d) : ℕ) : ℝ≥0∞) = _
  rw [h₃, h₁, show t.output.sum + d + (2 * t.output.sum + 5 * d) =
    3 * t.output.sum + 6 * d by omega]

end Blocks

/-! ## The implemented trial -/

section Output
open Cmd Function

/-- Store the reversed digits of a single cell on stack 2 and emit their self-delimiting code. -/
def writeDigit (a : Bool) : Cmd := .pop 2 ;; .push 0 a ;; .push 0 true

def writeDigits : Cmd := .loop 2 (.branch 2 .skip (writeDigit false) (writeDigit true))

theorem writeDigits_runs (σ : Store) (h₂ : σ 2 = []) (xs ys : List Bool) :
    Runs writeDigits (update (update σ 2 xs) 0 (Code.wrap ys ++ σ 0)) (5*xs.length+1)
      (update σ 0 (Code.wrap (xs.reverse ++ ys) ++ σ 0)) := by
  induction xs generalizing ys with
  | nil =>
    have e : update σ 2 [] = σ := by rw [← h₂, update_eq_self]
    simp only [e, List.reverse_nil, List.nil_append, List.length_nil, Nat.mul_zero, Nat.zero_add]
    exact Runs.done (by simp [h₂])
  | cons a l ih =>
    let s := update (update σ 2 (a::l)) 0 (Code.wrap ys ++ σ 0)
    have hb : Runs (.branch 2 .skip (writeDigit false) (writeDigit true)) s 4
        (update (update σ 2 l) 0 (Code.wrap (a::ys) ++ σ 0)) := by
      refine Runs.branch (T := 3) ?_
      have e := (Runs.pop (σ := s) (r := 2)).seq
        ((Runs.push (r := 0) (a := a)).seq (Runs.push (r := 0) (a := true)))
      have he : s 2 = a::l := by simp [s]
      rw [he, List.tail_cons, update_of_ne (by decide : (0 : ℕ) ≠ 2), update_self, update_idem] at e
      rw [he]
      have hs : update (update s 2 l) 0 (true :: a :: s 0) =
          update (update σ 2 l) 0 (Code.wrap (a::ys) ++ σ 0) := by
        funext r
        by_cases hr : r = 0
        · subst r; simp [s, Code.wrap]
        · by_cases ht : r = 2
          · subst r; simp [s]
          · simp [s, hr, ht]
      cases a <;> exact e.congr hs
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Runs.again (by simp [s]) hb (ih (a::ys))).mono (by simp; omega)

/-- Copy out the magnitude. An absent register is zero, as in WidthCost.get. -/
def readCell (r : ℕ) : Cmd :=
  let body := Cmd.copy r 1 2 ;; .pop 1
  .branch r (.push 1 false) body body

theorem readCell_runs (σ : Store) (r : ℕ) (hr : 3 ≤ r) (h₁ : σ 1 = []) (h₂ : σ 2 = [])
    (x : ℕ) (h : σ r = intBits (x : ℤ) ∨ (σ r = [] ∧ x = 0)) :
    Runs (readCell r) σ (9*(natBits x).length+13) (update σ 1 (natBits x)) := by
  refine Runs.branch (T := 9*(natBits x).length+12) ?_
  rcases h with h | ⟨h, rfl⟩
  · have hx : σ r = false :: natBits x := by simp [h, intBits]
    have hc := (copy_runs (a := r) (b := 1) (t := 2) (by omega) (by omega)
      (by omega) σ h₂).seq (Runs.pop (r := 1))
    rw [hx, h₁, List.append_nil, update_self, update_idem, List.tail_cons, List.length_cons] at hc
    rw [hx]
    exact hc.mono (by omega)
  · rw [h]
    have e := Runs.push (σ := σ) (r := 1) (a := false)
    rw [h₁] at e
    exact e.mono (by omega)

def writeCell (r : ℕ) : Cmd := readCell r ;; drain 1 2 ;; .push 0 false ;; writeDigits

theorem writeCell_runs (σ : Store) (r : ℕ) (hr : 3 ≤ r) (h₁ : σ 1 = []) (h₂ : σ 2 = [])
    (x : ℕ) (h : σ r = intBits (x : ℤ) ∨ (σ r = [] ∧ x = 0)) :
    Runs (writeCell r) σ (18*(natBits x).length+16) (update σ 0 (Code.nat.enc x ++ σ 0)) := by
  have hd := drain_runs (a := 1) (b := 2) (by decide) (update σ 1 (natBits x))
  have hz : update σ 1 [] = σ := by rw [← h₁, update_eq_self]
  rw [update_self, update_idem, hz, update_of_ne (by decide : (2 : ℕ) ≠ 1), h₂, List.append_nil] at hd
  have hp := Runs.push (σ := update σ 2 (natBits x).reverse) (r := 0) (a := false)
  rw [update_of_ne (by decide : (0 : ℕ) ≠ 2)] at hp
  have hw := writeDigits_runs σ h₂ (natBits x).reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hw
  exact ((readCell_runs σ r hr h₁ h₂ x h).seq (hd.seq (hp.seq hw))).mono (by omega)


/-- Emit coordinates in reverse program order so coordinate zero ends up on top. -/
def writePoint : List ℕ → Cmd
  | [] => .skip
  | r :: rs => writePoint rs ;; writeCell (r+3)

theorem writePoint_runs (vs : List ℤ) (S : ℕ) (σ : Store) (h₁ : σ 1 = []) (h₂ : σ 2 = [])
    (hs : ∀ r, σ (r+3) = WidthCost.frame vs r)
    {m : ℕ} (x : Point m) (rs : List ℕ)
    (hv : rs.map (WidthCost.get vs) = List.ofFn fun i => (x i : ℤ))
    (hl : ∀ i, (natBits (x i)).length ≤ S) :
    Runs (writePoint rs) σ (m*(18*S+16)) (update σ 0 ((Code.point m).enc x ++ σ 0)) := by
  induction m generalizing rs with
  | zero =>
    simp at hv
    subst rs
    change Runs Cmd.skip σ (0 * _) (update σ 0 (σ 0))
    rw [update_eq_self, Nat.zero_mul]
    exact Runs.skip
  | succ m ih =>
    rw [List.ofFn_succ] at hv
    cases rs with
    | nil => cases hv
    | cons r rs =>
      obtain ⟨he, hv⟩ := List.cons.inj hv
      let y := fun i : Fin m => x i.succ
      have ht := ih y rs hv (fun i => hl i.succ)
      let τ := update σ 0 ((Code.point m).enc y ++ σ 0)
      have hh : τ (r+3) = intBits (x 0 : ℤ) ∨ τ (r+3) = [] ∧ x 0 = 0 := by
        have hτ : τ (r+3) = WidthCost.frame vs r := by simp [τ, hs]
        rw [hτ]
        by_cases hr : r < vs.length
        · exact Or.inl (by rw [WidthCost.frame_lt hr, he])
        · have hz : WidthCost.get vs r = 0 := by
            simp [WidthCost.get, List.getD, List.getElem?_eq_none (by omega : vs.length ≤ r)]
          exact Or.inr ⟨WidthCost.frame_ge (by omega), by omega⟩
      have hh' := writeCell_runs τ _ (by omega) (by simp [τ,h₁]) (by simp [τ,h₂]) _ hh
      have hτ : τ 0 = (Code.point m).enc y ++ σ 0 := update_self _ _ _
      rw [hτ] at hh'
      refine (ht.seq hh').mono ?_ |>.congr ?_
      · nlinarith [hl 0]
      · unfold τ
        rw [update_idem]
        simp [Code.point, Code.pointBits, y]

/-- Reserve registers 0,1,2 for the output and the two temporary stacks. -/
def emitProgram (rs : List ℕ) : Cmd := writePoint rs ;; .push 0 true

theorem emitProgram_runs (vs : List ℤ) (S : ℕ) {m : ℕ} (x : Point m) (rs : List ℕ)
    (hv : rs.map (WidthCost.get vs) = List.ofFn fun i => (x i : ℤ))
    (hl : ∀ i, (natBits (x i)).length ≤ S) :
    let σ := graft (fun i => i+3) (WidthCost.frame vs) (fun _ => [])
    Runs (emitProgram rs) σ (m*(18*S+16)+1)
      (update σ 0 ((Code.option (Code.point m)).enc (some x))) := by
  intro σ
  have hz (r : ℕ) (hr : r < 3) : σ r = [] := by
    exact Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; omega)
  have he := writePoint_runs vs S σ (hz 1 (by decide)) (hz 2 (by decide))
    (fun r => graft_apply (f := fun i => i+3) (by intro i j e; exact Nat.add_right_cancel e) _ _ r)
    x rs hv hl
  rw [hz 0 (by decide), List.append_nil] at he
  have hp := he.seq (Runs.push (r := 0) (a := true))
  rw [update_self, update_idem] at hp
  exact hp

end Output

def emitCost (m L : ℕ) := m * (18*L+16) + 1

section Compare
open WidthCost

/-- Flag 1 accepts, -1 rejects, 0 requests another round. -/
def stageFlag : Option Bool → ℤ
  | some true => 1
  | some false => -1
  | none => 0

/-- Inputs are the threshold prefix, multiplicity and two grid numerators. -/
def stageExpr : WidthCost.Expr :=
  let scale := WidthCost.Expr.mul (.const 128) (.var 1)
  .sel (.sub (.mul (.add (.var 0) (.const 1)) scale) (.var 2)) (.const 1)
    (.sel (.sub (.var 3) (.mul (.var 0) scale)) (.const (-1)) (.const 0))

theorem stageExpr_val (u p μ : ℕ) (hμ : 0 < μ) (lo hi : ℤ) :
    stageExpr.val [u, μ, lo, hi] =
      stageFlag (Decision.stageDecision u p
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ)) := by
  let den : ℚ := 2 ^ Exp.gridPrec p * μ
  have hd : 0 < den := by unfold den; positivity
  have scale (a : ℕ) : (a : ℚ) / 2 ^ p = ((a : ℤ) * (128 * (μ : ℤ)) : ℤ) / den := by
    rw [div_eq_div_iff (by positivity) hd.ne']
    unfold den Exp.gridPrec
    push_cast
    rw [pow_add]
    ring
  have h₁ : (((u+1 : ℕ) : ℚ) / 2^p < lo / (2 ^ Exp.gridPrec p * (μ : ℚ))) ↔
      ((u : ℤ)+1) * (128 * (μ : ℤ)) < lo := by
    rw [scale, div_lt_div_iff_of_pos_right hd]
    norm_cast
  have h₂ : ((hi : ℚ) / (2 ^ Exp.gridPrec p * μ) < u / (2^p : ℚ)) ↔
      hi < (u : ℤ) * (128 * (μ : ℤ)) := by
    rw [scale, div_lt_div_iff_of_pos_right hd]
    norm_cast
  simp only [Decision.stageDecision, div_div, h₁, h₂]
  change (if ((u : ℤ)+1) * (128 * (μ : ℤ)) - lo < 0 then (1 : ℤ) else
    if hi - (u : ℤ) * (128 * (μ : ℤ)) < 0 then -1 else 0) = _
  simp only [sub_neg]
  split_ifs <;> rfl

/-- Fixed comparison program. Its integer products avoid rounding the quotient by μ. -/
theorem stage_exec :
    ∃ B : Budget, ∀ (u p μ : ℕ) (_ : 0 < μ) (lo hi : ℤ) (S : ℕ), 1 ≤ S →
      (∀ x ∈ ([u, μ, lo, hi] : List ℤ), len x ≤ S) →
      let vs : List ℤ := [u, μ, lo, hi]
      ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft S ∧
        Cmd.Runs (program [stageExpr] 4) (frame vs) T (frame (vs ++ out)) ∧
        (outputs [stageExpr] 4).map (get (vs ++ out)) =
          [stageFlag (Decision.stageDecision u p
            ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ))] := by
  obtain ⟨B, hB⟩ := program_spec [stageExpr] 4 (by
    simp [stageExpr, WidthCost.Expr.Vars])
  refine ⟨B, fun u p μ hμ lo hi S hS hlen => ?_⟩
  intro vs
  obtain ⟨T, out, ht, he, hv, _⟩ := hB vs S rfl hS (by
    intro i hi
    apply hlen
    change get vs i ∈ vs
    have h : i < vs.length := hi
    simp [WidthCost.get, List.getD, List.getElem?_eq_getElem h])
  exact ⟨T, out, ht, he, hv.trans (by simp [vs, stageExpr_val u p μ hμ])⟩

noncomputable def cmpBudget : Budget := stage_exec.choose

noncomputable def cmpCost (J p : ℕ) := ⌈cmpBudget.soft (p + J + 9)⌉₊

theorem grid_len (p : ℕ) (z : ℤ) (hz : 0 ≤ (z : ℚ) / 2 ^ Exp.gridPrec p)
    (h1 : (z : ℚ) / 2 ^ Exp.gridPrec p ≤ 1) : len z ≤ p + 8 := by
  have ha : (0 : ℚ) ≤ z := (le_div_iff₀ (by positivity)).mp hz |>.trans' (by simp)
  have hb : (z : ℚ) ≤ 2 ^ Exp.gridPrec p := by
    simpa using (div_le_iff₀ (by positivity)).mp h1
  have h0 : 0 ≤ z := by exact_mod_cast ha
  have h2 : z.natAbs ≤ 2 ^ Exp.gridPrec p := by
    have h3 : (z : ℤ) ≤ 2 ^ Exp.gridPrec p := by exact_mod_cast hb
    exact_mod_cast (show (z.natAbs : ℤ) ≤ 2 ^ Exp.gridPrec p by
      rw [Int.natCast_natAbs, abs_of_nonneg h0]; exact h3)
  unfold len
  have hsize := Nat.size_le.mpr (lt_of_le_of_lt h2 (show 2 ^ Exp.gridPrec p <
    2 ^ (p + 8) by apply Nat.pow_lt_pow_right (by decide); unfold Exp.gridPrec; omega))
  omega

theorem cmp_exec (J p u μ : ℕ) (lo hi : ℤ) (hu : u < 2^p)
    (hm : 0 < μ) (hj : μ ≤ J) (hl : len lo ≤ p + 8) (hh : len hi ≤ p + 8) :
    let vs : List ℤ := [u, μ, lo, hi]
    ∃ out, Cmd.Runs (program [stageExpr] 4) (frame vs) (cmpCost J p) (frame (vs ++ out)) ∧
      (outputs [stageExpr] 4).map (get (vs ++ out)) =
        [stageFlag (Decision.stageDecision u p
          ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ))] := by
  intro vs
  obtain ⟨T, out, ht, he, hv⟩ := stage_exec.choose_spec u p μ hm lo hi (p + J + 9) (by omega) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have := Nat.size_le.mpr hu
      simp only [len, Int.natAbs_natCast]; omega
    · have : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [len, Int.natAbs_natCast]; omega
    · omega
    · omega)
  refine ⟨out, he.mono ?_, hv⟩
  have h : (T : ℝ) ≤ (cmpCost J p : ℝ) := ht.trans (Nat.le_ceil _)
  exact_mod_cast h

theorem box_data {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {W : Widths G} {oracle : Corner W → IntervalResult} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ}
    (hs : ∀ c : Corner W, let a := oracle c
      CornerSpec w y B deg c a ∧
      (∃ z : ℤ, a.lo = (z : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
      (∃ z : ℤ, a.hi = (z : ℚ) / 2 ^ Exp.gridPrec c.p))
    (j : Fin G.count) (p : ℕ) (hp : 1 ≤ p) (l h : Point F.dim) :
    ∃ (μ : ℕ) (lo hi : ℤ), 0 < μ ∧ μ ≤ G.count ∧ len lo ≤ p + 8 ∧ len hi ≤ p + 8 ∧
      Decision.boxInterval oracle j p hp l h =
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) := by
  classical
  have hb (c : Corner W) : 0 ≤ (oracle c).hi ∧ (oracle c).lo ≤ 1 := by
    have hh := (hs c).1
    have hle : (oracle c).lo ≤ (oracle c).hi := by exact_mod_cast hh.2.1.trans hh.2.2.1
    exact ⟨hh.1.trans hle, hle.trans hh.2.2.2.1⟩
  unfold Decision.boxInterval
  split
  · refine ⟨1, 0, 2 ^ Exp.gridPrec p, by decide, Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j.isLt), ?_, ?_, ?_⟩
    · simp [len]
    · rw [WidthCost.Expr.len_pow, Exp.gridPrec]
    · simp
  · let cl : Corner W := ⟨j, l, p, hp⟩
    let ch : Corner W := ⟨j, h, p, hp⟩
    obtain ⟨lo, hlo⟩ := (hs ch).2.1
    obtain ⟨hi, hhi⟩ := (hs cl).2.2
    change (oracle ch).lo = (lo : ℚ) / 2 ^ Exp.gridPrec p at hlo
    change (oracle cl).hi = (hi : ℚ) / 2 ^ Exp.gridPrec p at hhi
    refine ⟨G.multiplicity (G.displacement j l), lo, hi,
      G.multiplicity_pos _ (G.displacement_kernel j l), ?_, ?_, ?_, ?_⟩
    · unfold Fan.multiplicity
      exact (Finset.card_filter_le _ _).trans (by simp)
    · apply grid_len <;> rw [← hlo]
      · exact (hs ch).1.1
      · exact (hb ch).2
    · apply grid_len <;> rw [← hhi]
      · exact (hb cl).1
      · exact (hs cl).1.2.2.2.1
    · rw [← hlo, ← hhi]

/-- The box comparison at precision p, including the straddling case with interval [0,1].
The four input integers are in prepared registers. -/
theorem box_stage_exec {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {W : Widths G} {oracle : Corner W → IntervalResult} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ}
    (hs : ∀ c : Corner W, let a := oracle c
      CornerSpec w y B deg c a ∧
      (∃ z : ℤ, a.lo = (z : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
      (∃ z : ℤ, a.hi = (z : ℚ) / 2 ^ Exp.gridPrec c.p))
    (j : Fin G.count) (p : ℕ) (hp : 1 ≤ p) (l h : Point F.dim)
    (u : ℕ) (hu : u < 2^p) :
    ∃ (μ : ℕ) (lo hi : ℤ), 0 < μ ∧ μ ≤ G.count ∧
      Decision.boxInterval oracle j p hp l h =
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) ∧
      let vs : List ℤ := [u, μ, lo, hi]
      ∃ out, Cmd.Runs (program [stageExpr] 4) (frame vs) (cmpCost G.count p) (frame (vs ++ out)) ∧
        (outputs [stageExpr] 4).map (get (vs ++ out)) =
          [stageFlag (Decision.stageDecision u p (Decision.boxInterval oracle j p hp l h))] := by
  obtain ⟨μ, lo, hi, hm, hj, hl, hh, he⟩ := box_data hs j p hp l h
  refine ⟨μ, lo, hi, hm, hj, he, ?_⟩
  rw [he]
  exact cmp_exec G.count p u μ lo hi hu hm hj hl hh

end Compare

section Completion
open Cmd

/-- Even registers count unread bits in unary. Odd registers hold the address low bit first. -/
def fillAxis (i : ℕ) : Cmd := .loop (2*i) (.pop (2*i) ;; .readBit (2*i+1))

theorem fillAxis_exec (i : ℕ) (v : List Bool) (σ : Store) (h : (σ (2*i)).length = v.length) :
    ∃ τ, Exec (fillAxis i) σ v (3*v.length+1) 0 τ ∧ τ (2*i) = [] ∧
      τ (2*i+1) = v.reverse ++ σ (2*i+1) ∧
      ∀ r, r ≠ 2*i → r ≠ 2*i+1 → τ r = σ r := by
  induction v generalizing σ with
  | nil =>
    have he : σ (2*i) = [] := List.length_eq_zero_iff.mp h
    exact ⟨σ, .done he, he, rfl, fun _ _ _ => rfl⟩
  | cons b v ih =>
    let ρ := Function.update σ (2*i) (σ (2*i)).tail
    let η := Function.update ρ (2*i+1) (b :: ρ (2*i+1))
    have hn : σ (2*i) ≠ [] := by intro he; simp [he] at h
    have ht : (η (2*i)).length = v.length := by
      simp [η, ρ, h]
    obtain ⟨τ, he, hc, hd, hr⟩ := ih η ht
    refine ⟨τ, ?_, hc, ?_, fun r ha hb => (hr r ha hb).trans ?_⟩
    · rw [List.length_cons, show 3*(v.length+1)+1 = (1+1)+(3*v.length+1)+1 by omega]
      exact Exec.again hn (.seq .pop (.readBit b)) he
    · simpa [η, ρ, List.reverse_cons, Function.update_of_ne (show 2*i+1 ≠ 2*i by omega)] using hd
    · simp [η, ρ, Function.update_of_ne ha, Function.update_of_ne hb]

/-- A decision round extends each unfinished axis by one bit. -/
def nextAxis (i : ℕ) : Cmd :=
  let step := Cmd.pop (2*i) ;; Cmd.readBit (2*i+1)
  .branch (2*i) .skip step step

theorem nextAxis_exec (i : ℕ) (v : List Bool) (σ : Store)
    (h : min 1 (σ (2*i)).length = v.length) :
    ∃ τ, Exec (nextAxis i) σ v (2*v.length+1) 0 τ ∧ τ (2*i) = (σ (2*i)).tail ∧
      τ (2*i+1) = v.reverse ++ σ (2*i+1) ∧
      ∀ r, r ≠ 2*i → r ≠ 2*i+1 → τ r = σ r := by
  cases e : σ (2*i) with
  | nil =>
    simp [e] at h
    have hv := List.length_eq_zero_iff.mp h.symm
    subst v
    refine ⟨σ, ?_, by simp [e], rfl, fun _ _ _ => rfl⟩
    apply Exec.branch
    rw [e]
    exact .skip
  | cons b bs =>
    cases v with
    | nil => simp [e] at h
    | cons a v =>
      have hv : v = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      subst v
      let ρ := Function.update σ (2*i) (σ (2*i)).tail
      let η := Function.update ρ (2*i+1) (a :: ρ (2*i+1))
      refine ⟨η, ?_, by simp [η, ρ, e], ?_, fun r hr hs => ?_⟩
      · have hs : Exec (.pop (2*i) ;; .readBit (2*i+1)) σ [a] 2 0 η :=
          .seq .pop (.readBit a)
        apply Exec.branch
        rw [e]
        cases b <;> exact hs
      · simp [η, ρ]
      · simp [η, ρ, Function.update_of_ne hr, Function.update_of_ne hs]

def axisCmd {d : ℕ} (step : ℕ → Cmd) : List (Fin d) → Cmd
  | [] => .skip
  | i :: is => step i.val ;; axisCmd step is

def fillCmd {d : ℕ} (is : List (Fin d)) := axisCmd fillAxis is

theorem extract_same {d : ℕ} (i j : Fin d) (v : List Bool) :
    Decision.extract (List.replicate v.length (some i)) v (some j) =
      if i = j then v else [] := by
  induction v with
  | nil => simp [Decision.extract]
  | cons b v ih =>
    simp only [List.length_cons, List.replicate_succ, Decision.extract, Option.some.injEq, ih]
    split <;> rfl

/-- Execute one pass through the axes. The same proof covers reading one bit per
unfinished axis and draining all remaining counters on acceptance. -/
theorem axisCmd_exec {d : ℕ} (step : ℕ → Cmd) (takeN : ℕ → ℕ)
    (remain : List Bool → List Bool) (k : ℕ)
    (spec : ∀ (i : ℕ) (v : List Bool) (σ : Store), takeN (σ (2*i)).length = v.length →
      ∃ τ, Exec (step i) σ v (k*v.length+1) 0 τ ∧ τ (2*i) = remain (σ (2*i)) ∧
        τ (2*i+1) = v.reverse ++ σ (2*i+1) ∧
        ∀ r, r ≠ 2*i → r ≠ 2*i+1 → τ r = σ r)
    (n : Fin d → ℕ) (is : List (Fin d)) (hn : is.Nodup)
    (v : List Bool) (hv : v.length = (is.flatMap fun i => List.replicate (n i) (some i)).length)
    (σ : Store) (hc : ∀ i ∈ is, takeN (σ (2*i.val)).length = n i) :
    ∃ τ, Exec (axisCmd step is) σ v (k*v.length+is.length) 0 τ ∧
      (∀ i : Fin d, τ (2*i.val) = if i ∈ is then remain (σ (2*i.val)) else σ (2*i.val)) ∧
      τ (2*d) = σ (2*d) ∧
      ∀ i : Fin d, τ (2*i.val+1) =
        (Decision.extract (is.flatMap fun j => List.replicate (n j) (some j)) v (some i)).reverse ++
          σ (2*i.val+1) := by
  induction is generalizing σ v with
  | nil =>
    simp at hv
    subst v
    exact ⟨σ, .skip, by simp, rfl, fun _ => rfl⟩
  | cons i is ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    simp only [List.flatMap_cons, List.length_append, List.length_replicate] at hv
    let x := v.take (n i)
    let y := v.drop (n i)
    have hx : x.length = n i := by simp [x, Nat.min_eq_left (show n i ≤ v.length by omega)]
    have hy : y.length = (is.flatMap fun j => List.replicate (n j) (some j)).length := by
      simp [y, hv]
    obtain ⟨ρ, he, hzero, hdata, hrest⟩ := spec i.val x σ ((hc i (by simp)).trans hx.symm)
    obtain ⟨τ, ht, htzero, hu, htd⟩ := ih hn y hy ρ (by
      intro j hj
      have hne : j.val ≠ i.val := fun e => hi (Fin.ext e ▸ hj)
      rw [hrest _ (by omega) (by omega)]
      exact hc j (by simp [hj]))
    refine ⟨τ, ?_, ?_, hu.trans (hrest _ (by omega) (by omega)), ?_⟩
    · have hxy : x ++ y = v := List.take_append_drop _ _
      have e := Exec.seq he ht
      rw [hxy, show k*x.length+1+(k*y.length+is.length) =
        k*v.length+(i::is).length by rw [← hxy, List.length_append, List.length_cons]; ring] at e
      exact e
    · intro j
      rw [htzero]
      by_cases e : j = i
      · subst j; simp [hi, hzero]
      · have hne : j.val ≠ i.val := fun heq => e (Fin.ext heq)
        simp [e, hrest (2*j.val) (by omega) (by omega)]
    · intro j
      have hxy : x ++ y = v := List.take_append_drop _ _
      rw [htd, List.flatMap_cons, ← hxy, Decision.extract_append _ (by simp [hx]),
        ← hx, extract_same, List.reverse_append, List.append_assoc]
      by_cases e : i = j
      · subst j; simp [hdata]
      · have hne : i.val ≠ j.val := fun heq => e (Fin.ext heq)
        simp [e, hrest (2*j.val+1) (by omega) (by omega)]

theorem fillCmd_exec {d : ℕ} (n : Fin d → ℕ) (is : List (Fin d)) (hn : is.Nodup)
    (v : List Bool) (hv : v.length = (is.flatMap fun i => List.replicate (n i) (some i)).length)
    (σ : Store) (hc : ∀ i ∈ is, (σ (2*i.val)).length = n i) :
    ∃ τ, Exec (fillCmd is) σ v (3*v.length+is.length) 0 τ ∧
      (∀ i : Fin d, τ (2*i.val) = if i ∈ is then [] else σ (2*i.val)) ∧
      ∀ i : Fin d, τ (2*i.val+1) =
        (Decision.extract (is.flatMap fun j => List.replicate (n j) (some j)) v (some i)).reverse ++
          σ (2*i.val+1) := by
  obtain ⟨τ, he, hz, _, hd⟩ := axisCmd_exec fillAxis id (fun _ => []) 3 fillAxis_exec
    n is hn v hv σ hc
  exact ⟨τ, he, hz, hd⟩

end Completion

section Trial
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}

/-- A fixed program for the threshold bit and all unfinished address rows. -/
def readRound (d : ℕ) : Cmd :=
  Cmd.readBit (2*d) ;; axisCmd nextAxis (List.finRange d)

theorem readRound_exec (W : Widths G) (j : Fin G.count) (r : ℕ)
    (u : List Bool) (hu : u.length = (Decision.roundRows W j r).length)
    (σ : Cmd.Store) (hc : ∀ i : Fin F.dim, (σ (2*i.val)).length = W.exponent j i - r) :
    ∃ τ n, Cmd.Exec (readRound F.dim) σ u n 0 τ ∧ n ≤ 3*F.dim+1 ∧
      (∀ i : Fin F.dim, τ (2*i.val) = (σ (2*i.val)).tail) ∧
      τ (2*F.dim) = (Decision.extract (Decision.roundRows W j r) u none).reverse ++ σ (2*F.dim) ∧
      ∀ i : Fin F.dim, τ (2*i.val+1) =
        (Decision.extract (Decision.roundRows W j r) u (some i)).reverse ++ σ (2*i.val+1) := by
  cases u with
  | nil => simp [Decision.roundRows] at hu
  | cons a v =>
    let ρ := Function.update σ (2*F.dim) (a :: σ (2*F.dim))
    let n := fun i => min 1 (W.exponent j i - r)
    have eq : ∀ l : List (Fin F.dim), (l.flatMap fun i => List.replicate (n i) (some i)) =
        (l.filter fun i => decide (r < W.exponent j i)).map some := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        by_cases h : r < W.exponent j i
        · have e : n i = 1 := by unfold n; omega
          simp [e, ih, h]
        · have e : n i = 0 := by unfold n; omega
          simp [e, ih, h]
    simp only [Decision.roundRows, List.length_cons, Nat.succ.injEq] at hu
    obtain ⟨τ, he, hz, ht, hd⟩ := axisCmd_exec nextAxis (min 1) List.tail 2 nextAxis_exec
      n (List.finRange F.dim) (List.nodup_finRange _) v (by rw [eq]; exact hu) ρ (by
        intro i _
        simp [ρ, Function.update_of_ne (show 2*i.val ≠ 2*F.dim by omega), hc, n])
    have hlen : v.length ≤ F.dim := by
      rw [hu, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    refine ⟨τ, 1 + (2*v.length + (List.finRange F.dim).length), Cmd.Exec.seq (.readBit a) he,
      by simp; omega, ?_, ?_, ?_⟩
    · intro i
      simpa [ρ, Function.update_of_ne (show 2*i.val ≠ 2*F.dim by omega)] using hz i
    · have hempty : ∀ (l : List (Fin F.dim)) (w : List Bool),
          Decision.extract (l.map some) w none = [] := by
        intro l
        induction l with
        | nil => intro w; simp [Decision.extract]
        | cons i l ih => intro w; cases w <;> simp [Decision.extract, ih]
      simp [ht, ρ, Decision.roundRows, Decision.extract, hempty]
    · intro i
      rw [hd, eq]
      simp [Decision.roundRows, Decision.extract, ρ,
        Function.update_of_ne (show 2*i.val+1 ≠ 2*F.dim by omega)]

/-- The integer label weights `2^d V_j` of Section 14.2. Their sum is `W`. -/
noncomputable def labelW (W : Widths G) (j : Fin G.count) : ℕ := 2 ^ F.dim * W.volume j

theorem total_labelW (W : Widths G) : Choice.total (labelW W) = W.total := by
  simp [Choice.total, labelW, Widths.total, Finset.mul_sum]

theorem total_labelW_pos (W : Widths G) : 0 < Choice.total (labelW W) :=
  total_labelW W ▸ Trial.total_pos W

namespace Setup
open Cmd Function

theorem unary_split {x y : ℕ} {u v : List Bool}
    (h : Choice.unary x ++ u = Choice.unary y ++ v) : x = y ∧ u = v := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact ⟨rfl, List.append_cancel_left h⟩
    | succ y => rw [Choice.unary_succ] at h; simp [Choice.unary] at h
  | succ x ih =>
    rw [Choice.unary_succ] at h
    cases y with
    | zero => simp [Choice.unary] at h
    | succ y =>
      rw [Choice.unary_succ] at h
      obtain ⟨he,hv⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ he,hv⟩

def pick (r : ℕ) : List Cmd → Cmd
  | [] => .skip
  | c :: cs => .branch r .skip (.seq (.pop r) c) (.seq (.pop r) (pick r cs))

theorem pick_runs (σ : Store) {r : ℕ} (hr : σ r = []) (cs : List Cmd)
    (i : ℕ) (hi : i < cs.length) {T : ℕ} {τ : Store} (h : Runs cs[i] σ T τ) :
    Runs (pick r cs) (update σ r (Choice.unary i)) (T + 2*(i+1)) τ := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      have hp : Runs (.pop r) (update σ r (Choice.unary 0)) 1 σ := by
        apply Runs.pop.congr
        rw [update_self, update_idem, show (Choice.unary 0).tail = [] by rfl, ← hr, update_eq_self]
      refine (Runs.branch (T := 1+T) ?_).mono (by omega)
      rw [update_self]
      exact hp.seq h
    | succ i =>
      have hp : Runs (.pop r) (update σ r (Choice.unary (i+1))) 1
          (update σ r (Choice.unary i)) := by
        apply Runs.pop.congr
        rw [update_self, update_idem, Choice.unary_succ]; rfl
      refine (Runs.branch (T := 1+(T+2*(i+1))) ?_).mono (by omega)
      rw [update_self, Choice.unary_succ]
      exact hp.seq (ih i (by simpa using hi) h)

def slot (d j i : ℕ) := 2*d+3 + j*d + i
def base (J d : ℕ) := 2*d+3 + J*d
def seed (d j i : ℕ) : Cmd :=
  copy (slot d j i) (2*i) (2*d+1) ;; .pop (2*i) ;; .pop (2*i)

theorem seed_runs (σ : Store) {d j i : ℕ} (hi : i < d)
    (he : σ (2*i) = []) (hg : σ (2*d+1) = []) :
    Runs (seed d j i) σ (9*(σ (slot d j i)).length+4)
      (update σ (2*i) (σ (slot d j i)).tail.tail) := by
  have hs : 2*d+1 < slot d j i := by unfold slot; omega
  have h := copy_runs (a := slot d j i) (b := 2*i) (t := 2*d+1)
    (by omega) (by omega) (by omega) σ hg
  rw [he,List.append_nil] at h
  have h' := h.seq ((Runs.pop (r := 2*i)).seq (Runs.pop (r := 2*i)))
  simp only [update_self,update_idem] at h'
  exact h'

def row (d j : ℕ) : ℕ → Cmd
  | 0 => .skip
  | k+1 => row d j k ;; seed d j k

def filled (σ : Store) (d j : ℕ) : ℕ → Store
  | 0 => σ
  | k+1 => update (filled σ d j k) (2*k) (σ (slot d j k)).tail.tail

theorem outside (σ : Store) (d j k r : ℕ) (h : ∀ i < k, r ≠ 2*i) :
    filled σ d j k r = σ r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [filled,update_of_ne (h k (by omega)),ih (fun i hi => h i (by omega))]

theorem inside (σ : Store) (d j k i : ℕ) (h : i < k) :
    filled σ d j k (2*i) = (σ (slot d j i)).tail.tail := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [filled]
    by_cases he : i = k
    · subst i; rw [update_self]
    · rw [update_of_ne (by omega),ih (by omega)]

theorem row_runs (σ : Store) {d j L : ℕ} (h0 : ∀ r < 2*d+3, σ r = [])
    (hw : ∀ i < d, (σ (slot d j i)).length ≤ L) (k : ℕ) (hk : k ≤ d) :
    Runs (row d j k) σ (k*(9*L+4)) (filled σ d j k) := by
  induction k with
  | zero => simpa [row,filled] using (Runs.skip (σ := σ))
  | succ k ih =>
    have hs := seed_runs (filled σ d j k) (j := j) (i := k) (d := d) (by omega)
      (by rw [outside _ _ _ _ _ (by intros; omega), h0 _ (by omega)])
      (by rw [outside _ _ _ _ _ (by intros; omega), h0 _ (by omega)])
    rw [outside _ _ _ _ _ (by unfold slot; intros; omega)] at hs
    rw [row,filled,Nat.succ_mul]
    exact (ih (by omega)).seq (hs.mono (by have := hw k (by omega); omega))

def init (J d : ℕ) : Cmd :=
  copy (base J d) (2*d+2) (2*d+1) ;;
  pick (2*d+2) ((List.range J).map fun j => row d j d) ;;
  .push (2*d+1) true

def started (σ : Store) (d j : ℕ) := update (filled σ d j d) (2*d+1) [true]

def initCost (J d L : ℕ) := 11*J + 3 + d*(9*L+4)

theorem init_runs (σ : Store) {J d L : ℕ} (j : Fin J)
    (h0 : ∀ r < 2*d+3, σ r = []) (hj : σ (base J d) = Choice.unary j.val)
    (hw : ∀ i < d, (σ (slot d j.val i)).length ≤ L) :
    Runs (init J d) σ (initCost J d L) (started σ d j.val) := by
  have hbase : 2*d+2 < base J d := by unfold base; omega
  have hc := copy_runs (a := base J d) (b := 2*d+2) (t := 2*d+1)
    (by omega) (by omega) (by omega) σ (h0 _ (by omega))
  rw [hj,h0 _ (by omega),List.append_nil,Choice.length_unary] at hc
  have hr := row_runs σ h0 hw d le_rfl
  have hp := pick_runs σ (h0 (2*d+2) (by omega))
    ((List.range J).map fun k => row d k d) j.val (by simp)
    (T := d*(9*L+4)) (τ := filled σ d j.val d) (by simpa using hr)
  have hg := Runs.push (σ := filled σ d j.val d) (r := 2*d+1) (a := true)
  rw [outside _ _ _ _ _ (by intros; omega),h0 _ (by omega)] at hg
  exact (hc.seq (hp.seq hg)).mono (by unfold initCost; omega)

theorem started_high (σ : Store) (d j r : ℕ) (h : 2*d+2 ≤ r) :
    started σ d j r = σ r := by
  rw [started,update_of_ne (by omega),outside _ _ _ _ _ (by intros; omega)]



def address {J d : ℕ} (p : Fin J × Fin d) := slot d p.1.val p.2.val

theorem address_inj {J d : ℕ} : Injective (address (J := J) (d := d)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ he
  simp only [address,slot] at he
  have h : j.val = k.val := by
    rcases lt_trichotomy j.val k.val with h|h|h
    · have hx := Nat.mul_le_mul_right d h
      rw [Nat.succ_mul] at hx
      omega
    · exact h
    · have hx := Nat.mul_le_mul_right d h
      rw [Nat.succ_mul] at hx
      omega
  exact Prod.ext (Fin.ext h) (Fin.ext (by simp only; rw [h] at he; omega))

noncomputable def table (W : Widths G) : Store :=
  Function.extend address (fun p : Fin G.count × Fin F.dim => intBits (W.n p.1 p.2)) (fun _ => [])

def work (J d i : ℕ) := base J d + 2*i
def cell (J d i : ℕ) := work J d i + 1

theorem work_inj (J d : ℕ) : Injective (work J d) := by
  intro i k h; unfold work at h; omega

theorem cell_inj (J d : ℕ) : Injective (fun i : Fin m => cell J d i.val) := by
  intro i k h; exact Fin.ext (work_inj J d (Nat.add_right_cancel h))

noncomputable def context (W : Widths G) (y : Point m) : Store :=
  Function.extend (fun i : Fin m => cell G.count F.dim i.val) (fun i => intBits (y i)) (table W)

noncomputable def place (W : Widths G) (y : Point m) (σ : Store) :=
  graft (work G.count F.dim) σ (context W y)

theorem place_below (W : Widths G) (y : Point m) (σ : Store) (r : ℕ)
    (hr : r < base G.count F.dim) : place W y σ r = table W r := by
  rw [place, graft, Function.extend_apply' _ _ _ (by rintro ⟨i,h⟩; unfold work at h; omega)]
  exact Function.extend_apply' _ _ _ (by rintro ⟨i,h⟩; unfold cell work at h; omega)

theorem place_low (W : Widths G) (y : Point m) (σ : Store) (r : ℕ) (hr : r < 2*F.dim+3) :
    place W y σ r = [] := by
  rw [place_below _ _ _ _ (by unfold base; omega)]
  exact Function.extend_apply' _ _ _ (by rintro ⟨p,h⟩; unfold address slot at h; omega)

theorem place_high (W : Widths G) (y : Point m) (σ : Store) (r : ℕ) :
    place W y σ (work G.count F.dim r) = σ r :=
  graft_apply (work_inj _ _) _ _ _

theorem place_cell (W : Widths G) (y : Point m) (σ : Store) (i : Fin m) :
    place W y σ (cell G.count F.dim i.val) = intBits (y i) := by
  rw [place, graft, Function.extend_apply' _ _ _ (by rintro ⟨k,h⟩; unfold cell work at h; omega)]
  exact (cell_inj _ _).extend_apply (fun i => intBits (y i)) (table W) i

theorem place_width (W : Widths G) (y : Point m) (σ : Store) (j : Fin G.count) (i : Fin F.dim) :
    place W y σ (slot F.dim j.val i.val) = intBits (W.n j i) := by
  have h := Nat.mul_le_mul_right F.dim j.isLt
  rw [Nat.succ_mul] at h
  rw [place_below _ _ _ _ (by unfold slot base; omega)]
  exact address_inj.extend_apply (fun p : Fin G.count × Fin F.dim => intBits (W.n p.1 p.2))
    (fun _ => []) (j,i)

theorem width_length (W : Widths G) (j : Fin G.count) (i : Fin F.dim) :
    (intBits (W.n j i)).length = W.exponent j i + 2 := by
  rw [length_intBits, Int.natAbs_natCast, show (W.n j i).size = W.exponent j i + 1 from Nat.size_pow]
  omega

end Setup

/-- Prefix-free label output of the fixed selector. -/
def labelCode (J : ℕ) : Code (Fin J) where
  enc j := Choice.unary j.val
  prefix_free h := by
    obtain ⟨he, hu⟩ := Setup.unary_split h
    exact ⟨Fin.ext he, hu⟩

/-- Selection from the raw weight registers, including setup. -/
noncomputable def selRun (W : Widths G) : Run (Fin G.count) :=
  Choice.actual (labelW W) (labelCode G.count)

theorem sel_bits (W : Widths G) :
    (selRun W).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * G.count := by
  refine le_trans ?_ (Choice.expected_depth (cost := Choice.loopCost
    (Choice.testCost (labelW W) (labelCode G.count))) (total_labelW_pos W))
  rw [Choice.weight_nat _ (fun u _ => u.length), Choice.weight_nat _ (fun u _ => u.length)]
  exact le_of_eq (tsum_congr fun p => Choice.choose_mass _ _ (total_labelW_pos W)
    (fun u _ => p < u.length))

/-- The record kept before completion: label, block indices and the decision. -/
structure Pre (J d : ℕ) where
  j : Fin J
  t : Point d
  dec : Decision.DecisionOut d

/-- Selection, blocks and the sequential decision (before any completion bit). -/
noncomputable def preCore {W : Widths G} (oracle : Corner W → IntervalResult) :
    Run (Pre G.count F.dim) :=
  (selRun W).bind fun j => (blockRun F.dim).bind fun t =>
    Choice.mapOut (fun D => (⟨j, t, D⟩ : Pre G.count F.dim)) (Decision.decisionRun oracle j t)


/- The comparison includes the cost of clearing every local register.
The extra allowance covers input preparation, even on straddling rounds. -/
namespace Stage
def code := WidthCost.program [stageExpr] 4
def cap := code.regs.sup id + 4

def chargeFor (K J p T : ℕ) :=
  18*p+7 + (T + ((K+1)*(2*(1+(p+J+9)+T)+1) + 4)) + 9

noncomputable def probeCost (J p : ℕ) := chargeFor cap J p (cmpCost J p)

noncomputable def totalFor (K d J p : ℕ) := (d+1) * chargeFor K J p (cmpCost J p) + chargeFor K J p (cmpCost J p)
noncomputable def total := totalFor cap

theorem chargeFor_le (K J p T : ℕ) :
    chargeFor K J p T ≤ (3*K+30)*(p+J+10+T) := by
  unfold chargeFor
  nlinarith [Nat.zero_le (K*p), Nat.zero_le (K*J), Nat.zero_le (K*T)]

end Stage

/-- Bit pass and integer comparison budget, charged on every decision round. -/
noncomputable def roundCost {J d : ℕ} (p : Pre J d) : ℕ :=
  ∑ r ∈ Finset.Icc 1 p.dec.depth, (3*d + 4 + Stage.total d J r)

noncomputable def preRun {W : Widths G} (oracle : Corner W → IntervalResult) :
    Run (Pre G.count F.dim) := charge roundCost (preCore oracle)

/-- Coordinates of the accepted table `x = y + U_j k` with `k = n t + a`. -/
noncomputable def recover (W : Widths G) (y : Point m) (j : Fin G.count) (t : Point F.dim) :
    Option (W.Address j) → Outcome m
  | none => none
  | some a => some (Trial.point y (j, W.tuple j t fun i => a i))

/-- One loop test per axis plus a pop, a read and a loop iteration for each missing bit. -/
noncomputable def fillCost (W : Widths G) (j : Fin G.count) (D : ℕ) : ℕ :=
  3 * (Decision.completionSchedule W j D).length + F.dim

/-- The accepting branch extends each prefix on its own stack and clears all counters. -/
theorem complete_exec (W : Widths G) (j : Fin G.count) (D : ℕ) (pref : Fin F.dim → ℕ)
    (v : List Bool) (hv : v.length = (Decision.completionSchedule W j D).length)
    (σ : Cmd.Store) (hc : ∀ i : Fin F.dim, (σ (2*i.val)).length = W.exponent j i - D)
    (hp : ∀ i : Fin F.dim, Decision.bitsToNat (σ (2*i.val+1)).reverse =
      pref i % 2 ^ min (W.exponent j i) D) :
    ∃ τ, Cmd.Exec (fillCmd (List.finRange F.dim)) σ v (fillCost W j D) 0 τ ∧
      ∀ i : Fin F.dim, τ (2*i.val) = [] ∧ Decision.bitsToNat (τ (2*i.val+1)).reverse =
        (Decision.completeAddress W j D pref v hv i).val := by
  obtain ⟨τ, he, hz, hd⟩ := fillCmd_exec (fun i => W.exponent j i - D)
    (List.finRange F.dim) (List.nodup_finRange _) v hv σ (fun i _ => hc i)
  refine ⟨τ, ?_, fun i => ⟨by simpa using hz i, ?_⟩⟩
  · simpa only [List.length_finRange, hv, fillCost] using he
  · rw [hd, List.reverse_append, List.reverse_reverse, Decision.bitsToNat_append, hp]
    have hl : (Decision.extract (Decision.completionSchedule W j D) v (some i)).length =
        W.exponent j i - D := by
      rw [Decision.extract_length _ hv.symm, Decision.completionSchedule_count_some]
    unfold Decision.completionSchedule at hl
    rw [hl]
    rfl

/-- Contents of the address and threshold stacks after r passes. -/
def PrefixState (W : Widths G) (j : Fin G.count) (r : ℕ) (u : List Bool)
    (σ : Cmd.Store) : Prop :=
  u.length = Decision.bitsAt W j r ∧
  (∀ i : Fin F.dim, (σ (2*i.val)).length = W.exponent j i - r) ∧
  σ (2*F.dim) = (Decision.extract (Decision.decisionSchedule W j r) u none).reverse ∧
  ∀ i : Fin F.dim, σ (2*i.val+1) =
    (Decision.extract (Decision.decisionSchedule W j r) u (some i)).reverse

namespace Setup
open Cmd Function
theorem initial (W : Widths G) (y : Point m) (σ : Store) (j : Fin G.count) :
    PrefixState W j 0 [] (started (place W y σ) F.dim j.val) := by
  refine ⟨by simp [Decision.bitsAt,Decision.decisionSchedule],?_,?_,?_⟩
  · intro i
    rw [started,update_of_ne (by omega),inside _ _ _ _ _ i.isLt,place_width W y σ j i,
      List.length_tail,List.length_tail,width_length]; omega
  · rw [started,update_of_ne (by omega),outside _ _ _ _ _ (by intros; omega),
      place_low _ _ _ _ (by omega)]
    simp [Decision.decisionSchedule,Decision.extract]
  · intro i
    rw [started,update_of_ne (by omega),outside _ _ _ _ _ (by intros; omega),
      place_low _ _ _ _ (by omega)]
    simp [Decision.decisionSchedule,Decision.extract]

end Setup

theorem PrefixState.step {W : Widths G} {j : Fin G.count} {r : ℕ} {u : List Bool}
    {σ : Cmd.Store} (hs : PrefixState W j r u σ) (v : List Bool)
    (hv : v.length = (Decision.roundRows W j r).length) :
    ∃ τ n, Cmd.Exec (readRound F.dim) σ v n 0 τ ∧ n ≤ 3*F.dim+1 ∧
      PrefixState W j (r+1) (u ++ v) τ := by
  obtain ⟨hu, hc, ht, hd⟩ := hs
  obtain ⟨τ, n, he, hn, hz, ht', hd'⟩ := readRound_exec W j r v hv σ hc
  refine ⟨τ, n, he, hn, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hu, hv, Decision.bitsAt_succ]
  · intro i; rw [hz, List.length_tail, hc]; omega
  · rw [ht', ht, Decision.decisionSchedule_succ, Decision.extract_append _ hu.symm,
      List.reverse_append]
  · intro i
    rw [hd', hd, Decision.decisionSchedule_succ, Decision.extract_append _ hu.symm,
      List.reverse_append]

/-- At acceptance the counters and address stacks are already in the format of fillCmd. -/
theorem PrefixState.finish {W : Widths G} {j : Fin G.count} {r : ℕ} {u : List Bool}
    {σ : Cmd.Store} (hs : PrefixState W j r u σ) (v : List Bool)
    (hv : v.length = (Decision.completionSchedule W j r).length) :
    ∃ τ, Cmd.Exec (fillCmd (List.finRange F.dim)) σ v (fillCost W j r) 0 τ ∧
      ∀ i : Fin F.dim, τ (2*i.val) = [] ∧ Decision.bitsToNat (τ (2*i.val+1)).reverse =
        (Decision.completeAddress W j r (Decision.decodePref W j r u) v hv i).val ∧
        (τ (2*i.val+1)).length = W.exponent j i := by
  have hp : ∀ i : Fin F.dim, Decision.bitsToNat (σ (2*i.val+1)).reverse =
      Decision.decodePref W j r u i % 2 ^ min (W.exponent j i) r := by
    intro i
    rw [hs.2.2.2, List.reverse_reverse, Nat.mod_eq_of_lt (Decision.decodePref_lt W j r u hs.1.ge i)]
    unfold Decision.decodePref
    rw [← hs.1, List.take_length]
  obtain ⟨τ,he,ha⟩ := complete_exec W j r _ v hv σ hs.2.1 hp
  obtain ⟨ρ,hρ,_,hd⟩ := fillCmd_exec (fun i => W.exponent j i - r)
    (List.finRange F.dim) (List.nodup_finRange _) v hv σ (fun i _ => hs.2.1 i)
  obtain rfl := (he.unique hρ (w := []) (w' := []) rfl).2.2.2
  refine ⟨τ,he,fun i => ⟨(ha i).1,(ha i).2,?_⟩⟩
  rw [hd,hs.2.2.2,List.length_append,List.length_reverse,List.length_reverse,
    Decision.extract_length _ hs.1.symm, Decision.decisionSchedule_count_some]
  change (Decision.extract (Decision.completionSchedule W j r) v (some i)).length + _ = _
  rw [Decision.extract_length _ hv.symm,Decision.completionSchedule_count_some]
  omega

/-- The loop guard is separate from the threshold stack and both registers of each axis. -/
def decisionCmd (d : ℕ) (probe : Cmd) : Cmd :=
  .loop (2*d+1) (.seq (readRound d) probe)

/-- Only the data used by recovery must survive the probe. -/
structure Kept (W : Widths G) (y : Point m) (j : Fin G.count) (t : Point F.dim)
    (σ : Cmd.Store) : Prop where
  label : σ (Setup.base G.count F.dim) = Choice.unary j.val
  mode : ∀ i : Fin m, σ (Setup.cell G.count F.dim i.val) = intBits (y i)
  blocks : ∀ i : Fin F.dim, σ (Setup.work G.count F.dim (2*(3+i.val)+1)) = intBits (t i)
  widths : ∀ i : Fin F.dim, σ (Setup.slot F.dim j.val i.val) = intBits (W.n j i)

theorem Kept.transfer {W : Widths G} {y : Point m} {j : Fin G.count} {t : Point F.dim}
    {σ τ : Cmd.Store} (h : Kept W y j t σ) (he : ∀ i, 2*F.dim+3 ≤ i → τ i = σ i) :
    Kept W y j t τ :=
  ⟨(he _ (by unfold Setup.base; omega)).trans h.label,
    fun i => (he _ (by unfold Setup.cell Setup.work Setup.base; omega)).trans (h.mode i),
    fun i => (he _ (by unfold Setup.work Setup.base; omega)).trans (h.blocks i),
    fun i => (he _ (by unfold Setup.slot; omega)).trans (h.widths i)⟩

/-- Interface to the deterministic part of a round. It must preserve the prefixes, expose
the result on register 2d+2 and clear the guard exactly when the test decides. -/
def ProbeRuns {W : Widths G} (oracle : Corner W → IntervalResult) (j : Fin G.count)
    (t : Point F.dim) (probe : Cmd) (ready : ℕ → Cmd.Store → Prop) : Prop :=
  ∀ r (u v : List Bool) σ ρ n, PrefixState W j r u σ → ready r σ →
    v.length = (Decision.roundRows W j r).length →
    Cmd.Exec (readRound F.dim) σ v n 0 ρ →
    let p := r + 1
    let flag := Decision.stageOfWord oracle j t p (Nat.succ_pos _) (u ++ v)
    ∃ τ, Cmd.Runs probe ρ (Decision.stepsOfWord oracle j t p (Nat.succ_pos _) (u ++ v) +
        Stage.total F.dim G.count p) τ ∧ PrefixState W j p (u ++ v) τ ∧ ready p τ ∧
      (τ (2*F.dim+1) = [] ↔ flag.isSome) ∧ τ (2*F.dim+2) = flag.toList

/-- Conditional loop composition. No independence or repeated use of consumed bits is
assumed. The probe must run on the actual post-read store. -/
theorem decisionCmd_exec {W : Widths G} {oracle : Corner W → IntervalResult} {j : Fin G.count}
    {t : Point F.dim} {probe : Cmd} {ready : ℕ → Cmd.Store → Prop}
    (hs : ProbeRuns oracle j t probe ready) {u : List Bool} {tr : Trace (Decision.DecisionOut F.dim)}
    (h : (Decision.decisionRun oracle j t).leaf u = some tr) {σ : Cmd.Store}
    (h0 : PrefixState W j 0 [] σ) (hr : ready 0 σ) (hg : σ (2*F.dim+1) ≠ []) :
    ∃ τ n, Cmd.Exec (decisionCmd F.dim probe) σ u n 0 τ ∧
      n + 1 ≤ tr.steps + roundCost (⟨j, t, tr.output⟩ : Pre G.count F.dim) ∧
      PrefixState W j tr.output.depth u τ ∧ τ (2*F.dim+2) = [tr.output.accept] ∧ ready tr.output.depth τ := by
  obtain ⟨hp, ⟨hl, hmiss, hhit⟩, _, hsteps, _⟩ := Decision.decisionRun_leaf_iff.mp h
  let D := tr.output.depth
  let k := Decision.bitsAt W j
  let cost := fun r => Decision.stepsOfWord oracle j t (r+1) (Nat.succ_pos _) u +
    (3*F.dim + 2 + Stage.total F.dim G.count (r+1))
  have run : ∀ r ≤ D, ∀ s, PrefixState W j r (u.take (k r)) s → ready r s →
      (s (2*F.dim+1) = [] ↔ r = D) → (r = D → s (2*F.dim+2) = [tr.output.accept]) →
      ∃ τ n, Cmd.Exec (decisionCmd F.dim probe) s (u.drop (k r)) n 0 τ ∧
        n + (∑ i ∈ Finset.range r, cost i) ≤ 1 + ∑ i ∈ Finset.range D, cost i ∧
        PrefixState W j D u τ ∧ τ (2*F.dim+2) = [tr.output.accept] ∧ ready tr.output.depth τ := by
    intro r hle
    induction hle using Nat.decreasingInduction with
    | self =>
      intro s hpre hready hstop hout
      have hk : k D = u.length := hl.symm
      rw [hk, List.drop_length]
      rw [hk, List.take_length] at hpre
      exact ⟨s, 1, .done (hstop.mpr rfl), le_rfl, hpre, hout rfl, hready⟩
    | of_succ r hlt ih =>
      intro s hpre hready hstop _
      have hk : k (r+1) ≤ u.length := ((Decision.bitsAt_strictMono W j).monotone hlt).trans_eq hl.symm
      have hk' : k r ≤ k (r+1) := (Decision.bitsAt_strictMono W j).monotone (by omega)
      let v := (u.take (k (r+1))).drop (k r)
      have hv : v.length = (Decision.roundRows W j r).length := by
        unfold v
        rw [List.length_drop, List.length_take, Nat.min_eq_left hk]
        unfold k; rw [Decision.bitsAt_succ]; omega
      have ha : u.take (k r) ++ v = u.take (k (r+1)) := by
        simpa [v, List.take_take, Nat.min_eq_left hk'] using
          List.take_append_drop (k r) (u.take (k (r+1)))
      have hb : v ++ u.drop (k (r+1)) = u.drop (k r) := by
        apply List.append_cancel_left (as := u.take (k r))
        rw [← List.append_assoc, ha, List.take_append_drop, List.take_append_drop]
      obtain ⟨ρ, n, he, hn, _⟩ := hpre.step v hv
      obtain ⟨τ, ⟨m', hm, hx⟩, hnext, hready', hguard, hout⟩ :=
        hs r _ v s ρ n hpre hready hv he
      have hdp : Decision.decodePref W j (r+1) (u.take (k (r+1))) =
          Decision.decodePref W j (r+1) u := by
        funext i; simp [Decision.decodePref, k, List.take_take]
      have hd : Decision.stageOfWord oracle j t (r+1) (Nat.succ_pos _) (u.take (k (r+1))) =
          Decision.stageOfWord oracle j t (r+1) (Nat.succ_pos _) u := by
        rw [Decision.stageOfWord, Decision.stageOfWord, hdp]
        simp [Decision.decodeU, k, List.take_take]
      rw [ha] at hnext hm hguard hout
      rw [hd] at hguard hout
      have hend : (τ (2*F.dim+1) = [] ↔ r+1 = D) ∧
          (r+1 = D → τ (2*F.dim+2) = [tr.output.accept]) := by
        by_cases eq : r+1 = D
        · have es : Decision.stageOfWord oracle j t (r+1) (Nat.succ_pos _) u =
              some tr.output.accept := by
            have aux : ∀ (q : ℕ) (hq : 1 ≤ q), q = D → Decision.stageOfWord oracle j t q hq u = some tr.output.accept := by
              intro q hq e; subst q; exact hhit
            exact aux _ _ eq
          rw [es] at hguard hout
          exact ⟨⟨fun _ => eq, fun _ => hguard.mpr rfl⟩, fun _ => hout⟩
        · have es := hmiss (r+1) (Nat.succ_pos _) (by change r+1 < D; omega)
          simp [hguard, es, eq]
      obtain ⟨z, l, hz, hl', hfin⟩ := ih τ hnext hready' hend.1 hend.2
      refine ⟨z, n + m' + l + 1, ?_, ?_, hfin⟩
      · rw [← hb]
        have hh := Cmd.Exec.seq he hx
        rw [List.append_nil] at hh
        exact .again (fun e => (by omega : r ≠ D) (hstop.mp e)) hh hz
      · simp only [Decision.stepsOfWord, hdp] at hm
        rw [Finset.sum_range_succ] at hl'
        unfold cost at hl' ⊢
        simp only [Decision.stepsOfWord] at hl' ⊢
        omega
  obtain ⟨τ, n, he, hn, hf⟩ := run 0 (Nat.zero_le _) σ h0 hr
    (by simp [hg, D, show 0 ≠ tr.output.depth by omega]) (by intro e; unfold D at e; omega)
  refine ⟨τ, n, he, ?_, hf⟩
  have esum (d : ℕ) (f : ℕ → ℕ) :
      ∑ i ∈ Finset.Icc 1 d, f i = ∑ i ∈ Finset.range d, f (i+1) := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [hsteps, Decision.totalStepsOfWord, roundCost, esum]
  simp only [cost, D, Finset.sum_add_distrib, Finset.sum_range_zero, add_zero,
    Finset.sum_const, Finset.card_range, smul_eq_mul] at hn ⊢
  nlinarith

/-- Execute the same decision loop for either outcome. Only true reaches the fill loops. -/
def decideFillCmd (d : ℕ) (probe : Cmd) : Cmd :=
  .seq (decisionCmd d probe) (.branch (2*d+2) .skip .skip (fillCmd (List.finRange d)))

theorem decideFill_exec {W : Widths G} {oracle : Corner W → IntervalResult} {j : Fin G.count}
    {y : Point m} {t : Point F.dim} {probe : Cmd} {ready : ℕ → Cmd.Store → Prop}
    (hs : ProbeRuns oracle j t probe ready)
    (hk : ∀ r σ, ready r σ → Kept W y j t σ) {u v : List Bool} {s : Trace (Decision.DecisionOut F.dim)}
    (h : (Decision.decisionRun oracle j t).leaf u = some s)
    {o : Trace (Option (W.Address j))} (hv : (Decision.complete W j s.output).leaf v = some o)
    {σ : Cmd.Store} (h0 : PrefixState W j 0 [] σ) (hr : ready 0 σ) (hg : σ (2*F.dim+1) ≠ []) :
    ∃ τ n, Cmd.Exec (decideFillCmd F.dim probe) σ (u ++ v) n 0 τ ∧
      n ≤ s.steps + roundCost (⟨j, t, s.output⟩ : Pre G.count F.dim) +
        (if o.output.isSome then fillCost W j s.output.depth else 0) ∧
      τ (2*F.dim+2) = [o.output.isSome] ∧
      Kept W y j t τ ∧ ∀ a, o.output = some a → ∀ i : Fin F.dim,
        τ (2*i.val) = [] ∧ Decision.bitsToNat (τ (2*i.val+1)).reverse = (a i).val ∧
        (τ (2*i.val+1)).length = W.exponent j i := by
  obtain ⟨τ, n, he, hn, hf, hout, hready⟩ := decisionCmd_exec hs h h0 hr hg
  obtain ⟨_, _, hp, _⟩ := Decision.decisionRun_leaf_iff.mp h
  rcases s with ⟨⟨acc, D, pref⟩, k, q⟩
  change pref = Decision.decodePref W j D u at hp
  subst pref
  cases acc with
  | false =>
    simp only [Decision.complete] at hv
    split_ifs at hv with hem
    cases hv
    subst v
    have hb : Cmd.Exec (.branch (2*F.dim+2) .skip .skip (fillCmd (List.finRange F.dim)))
        τ [] 1 0 τ := .branch (by rw [hout]; exact .skip)
    refine ⟨τ, n+1, .seq he hb, ?_, hout, hk _ _ hready, ?_⟩
    · exact hn
    · intro a ha; cases ha
  | true =>
    simp only [Decision.complete] at hv
    split_ifs at hv with hlen
    cases hv
    obtain ⟨ρ, hfill, hval⟩ := hf.finish v hlen
    have hregs : ∀ r, 2*F.dim ≤ r → ∀ (is : List (Fin F.dim)), r ∉ (fillCmd is).regs := by
      intro r hr is
      unfold fillCmd
      induction is with
      | nil => simp [axisCmd, Cmd.regs]
      | cons i is ih =>
        simp only [axisCmd, Cmd.regs, Finset.mem_union, not_or]
        exact ⟨by simp [fillAxis, Cmd.regs]; omega, ih⟩
    have hb : Cmd.Exec (.branch (2*F.dim+2) .skip .skip (fillCmd (List.finRange F.dim)))
        τ v (fillCost W j D + 1) 0 ρ := .branch (by rw [hout]; exact hfill)
    refine ⟨ρ, n + (fillCost W j D + 1), .seq he hb, ?_, ?_, ?_, ?_⟩
    · rw [show n + (fillCost W j D + 1) = n+1 + fillCost W j D by omega]
      exact Nat.add_le_add_right hn _
    · rw [hfill.frame _ (hregs _ (by omega) _)]; exact hout
    · exact (hk _ _ hready).transfer fun r hr => hfill.frame r (hregs r (by omega) _)
    · intro a ha; cases ha; exact hval

/-- Completion of the address on acceptance and recovery of the coordinates; the recovery
is charged `rc` steps on acceptance. -/
noncomputable def postRun (W : Widths G) (y : Point m) (rc : Pre G.count F.dim → ℕ)
    (p : Pre G.count F.dim) : Run (Outcome m) :=
  charge (fun o => if o.isSome then fillCost W p.j p.dec.depth + emitCost m (inputLength b) + rc p else 0)
    (Choice.mapOut (recover W y p.j p.t) (Decision.complete W p.j p.dec))

/-- One implemented trial on a single fair bit stream. -/
noncomputable def trial {W : Widths G} (oracle : Corner W → IntervalResult) (y : Point m)
    (rc : Pre G.count F.dim → ℕ) : Run (Outcome m) :=
  (preRun oracle).bind (postRun W y rc)

/-! ### Reading expectations through the stages -/

variable {W : Widths G} {oracle : Corner W → IntervalResult} {y : Point m}
  {rc : Pre G.count F.dim → ℕ}

/-- The selection and block programs consume consecutive pieces of the same decision
transcript. The two executions still start from their respective input stores. -/
theorem preRun_exec_prefix {u : List Bool} {p : Trace (Pre G.count F.dim)}
    (h : (preRun oracle).leaf u = some p) (w₀ : List Bool) :
    ∃ a b' c n τ s,
      u = a ++ (b' ++ c) ∧
      Cmd.Exec (Choice.chooseCmd (labelCode G.count)) (Choice.raw (labelW W)) a n 0 τ ∧
      τ 0 = (labelCode G.count).enc p.output.j ∧
      b' = (List.ofFn p.output.t).flatMap Choice.unary ∧
      Cmd.Exec (Choice.blocksCmd F.dim) (Choice.bank w₀ []) b'
        (3 * (∑ i, p.output.t i) + 6 * F.dim) 0 (Choice.bank (b'.reverse ++ w₀) []) ∧
      (Decision.decisionRun oracle p.output.j p.output.t).leaf c = some s ∧
      s.output = p.output.dec ∧
      p.steps = n + (3 * (∑ i, p.output.t i) + 6 * F.dim + s.steps) + roundCost p.output := by
  obtain ⟨p₀, hcore, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a, v, j, r, rfl, hj, hr, rfl⟩ := (Run.bind_leaf _).mp hcore
  obtain ⟨b', c, t, z, rfl, ht, hz, rfl⟩ := (Run.bind_leaf _).mp hr
  obtain ⟨s, hs, rfl⟩ := mapOut_leaf.mp hz
  obtain ⟨τ, he, ho⟩ := Cmd.leaf_iff.mp hj
  obtain ⟨hu, hb⟩ := blockRun_exec ht w₀
  obtain ⟨_, hn, hq⟩ := blockRun_leaf ht
  rw [hn, hq] at hb
  have hzq : j.proposals = 0 := by
    unfold selRun at hj
    cases e : (Choice.model (labelW W) (labelCode G.count)).leaf a with
    | none => rw [Choice.choose_none _ _ (total_labelW_pos W) e] at hj; contradiction
    | some t =>
      obtain ⟨v, hv, _, hzero, _⟩ := Choice.choose_exec _ _ e
      exact Option.some.inj (hj.symm.trans hv) ▸ hzero
  rw [hzq] at he
  refine ⟨a, b', c, j.steps, τ, s, rfl, he, ho, hu, hb, hs, rfl, ?_⟩
  simp only [hn]

section Paired
open Cmd

/-- Interleave two stores on even and odd indices. No register copying is needed. -/
def paired (a b : Store) : Store := fun i => if i % 2 = 0 then a (i/2) else b (i/2)

def pairCmd (c d : Cmd) : Cmd :=
  c.rename (fun i => 2*i) ;; d.rename (fun i => 2*i+1)

theorem pairCmd_exec {c d : Cmd} {a a' b b' : Store} {u v : List Bool} {n m p q : ℕ}
    (h : Exec c a u n p a') (g : Exec d b v m q b') :
    Exec (pairCmd c d) (paired a b) (u ++ v) (n+m) (p+q) (paired a' b') := by
  have he : Function.Injective (fun i : ℕ => 2*i) := by intro i j e; dsimp at e; omega
  have ho : Function.Injective (fun i : ℕ => 2*i+1) := by intro i j e; dsimp at e; omega
  have left (x : Store) : graft (fun i => 2*i) x (paired a b) = paired x b := by
    funext i
    by_cases hi : i % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2*j := ⟨i/2, by omega⟩
      rw [graft_apply he]; simp [paired]
    · have hn : ¬ ∃ j : ℕ, 2*j = i := by rintro ⟨j, hj⟩; omega
      simp [graft, Function.extend_apply' _ _ _ hn, paired, hi]
  have right (x : Store) : graft (fun i => 2*i+1) x (paired a' b) = paired a' x := by
    funext i
    by_cases hi : i % 2 = 0
    · have hn : ¬ ∃ j : ℕ, 2*j+1 = i := by rintro ⟨j, hj⟩; omega
      simp [graft, Function.extend_apply' _ _ _ hn, paired, hi]
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2*j+1 := ⟨i/2, by omega⟩
      rw [graft_apply ho]
      simp [paired, show (2*j+1)/2 = j by omega]
  have h₁ := h.rename he (paired a b)
  have h₂ := g.rename ho (paired a' b)
  rw [left, left] at h₁
  rw [right, right] at h₂
  exact .seq h₁ h₂

end Paired

/-- A single fixed program for selection and geometric blocks, on the actual trial prefix. -/
def prefixCmd (J d : ℕ) :=
  pairCmd (Choice.chooseCmd (labelCode J)) (Choice.blocksCmd d)

theorem prefixCmd_exec {u : List Bool} {p : Trace (Pre G.count F.dim)}
    (h : (preRun oracle).leaf u = some p) (w₀ : List Bool) :
    ∃ v c n τ s,
      u = v ++ c ∧
      Cmd.Exec (prefixCmd G.count F.dim) (paired (Choice.raw (labelW W)) (Choice.bank w₀ []))
        v n 0 τ ∧
      τ 0 = (labelCode G.count).enc p.output.j ∧
      τ 1 = ((List.ofFn p.output.t).flatMap Choice.unary).reverse ++ w₀ ∧
      (∃ ρ, τ = paired ρ (Choice.bank (((List.ofFn p.output.t).flatMap Choice.unary).reverse ++ w₀) [])) ∧
      (Decision.decisionRun oracle p.output.j p.output.t).leaf c = some s ∧
      s.output = p.output.dec ∧ p.steps = n + s.steps + roundCost p.output := by
  obtain ⟨a, b', c, n, τ, s, hu, he, ho, hb, hx, hd, hs, ht⟩ :=
    preRun_exec_prefix h w₀
  refine ⟨a ++ b', c, _, _, s, by rw [hu, List.append_assoc], pairCmd_exec he hx,
    ho, ?_, ?_, hd, hs, ?_⟩
  · rw [← hb]; rfl
  · rw [← hb]; exact ⟨τ,rfl⟩
  · simp only [ht, Nat.add_assoc]

namespace Decode
open Cmd Function

def body (d : ℕ) : Cmd :=
  .branch 1 .skip (.seq (.pop 1) (.pop 2))
    (.seq (.pop 1) (Multiply.incrementMachine.rename fun r => d+r))

def axis (d : ℕ) : Cmd :=
  .push d false ;; .push 2 true ;; .loop 2 (body d) ;; .push d false

def state (σ : Store) (d : ℕ) (w f : List Bool) (a : ℕ) :=
  update (update (update σ 1 w) 2 f) d (natBits a)

theorem pop_word (σ : Store) {d : ℕ} (hd : 2 < d) (w f : List Bool) (b : Bool) (a : ℕ) :
    Runs (.pop 1) (state σ d (b :: w) f a) 1 (state σ d w f a) := by
  apply Runs.pop.congr
  funext i
  by_cases h : i = 1
  · subst i; simp [state, show 1 ≠ d by omega]
  · simp [state, Function.update_apply, h]

theorem inc (σ : Store) {d : ℕ} (hd : 2 < d) (hz : ∀ i, d ≤ i → σ i = [])
    (w f : List Bool) (a : ℕ) :
    Runs (Multiply.incrementMachine.rename fun r => d+r)
      (state σ d w f a) (8 * (natBits a).length + 8) (state σ d w f (a+1)) := by
  let τ := update (update σ 1 w) 2 f
  have hg (l : List Bool) :
      graft (fun r => d+r) (Multiply.incStore (fun _ => []) l [] []) τ =
        update τ d l := by
    funext r
    rw [Division.graft_block]
    by_cases h : r = d
    · subst r; simp
    rw [update_of_ne h]
    split
    · rfl
    · simp [Multiply.incStore, show r-d ≠ 0 by omega, τ, show r ≠ 2 by omega,
        show r ≠ 1 by omega, hz r (by omega)]
  have hf : Injective (fun r : ℕ => d+r) := fun _ _ => Nat.add_left_cancel
  have hm := (Multiply.incrementMachine_runs (fun _ => []) (natBits a)).rename hf τ
  rw [hg,hg,Division.increment_natBits] at hm
  exact hm

theorem count (σ : Store) {d : ℕ} (hd : 2 < d) (hz : ∀ i, d ≤ i → σ i = [])
    (w : List Bool) (n a : ℕ) :
    Runs (.loop 2 (body d)) (state σ d (Choice.unary n ++ w) [true] a)
      (n * (8*(a+n)+19)+5) (state σ d w [] (a+n)) := by
  have hflag (l : List Bool) (k : ℕ) (f : List Bool) : state σ d l f k 2 = f := by
    simp [state, show 2 ≠ d by omega]
  induction n generalizing a with
  | zero =>
    have hp : Runs (.pop 2) (state σ d w [true] a) 1 (state σ d w [] a) := by
      apply Runs.pop.congr
      funext i
      by_cases h : i = 2
      · subst i; simp [hflag]
      · simp [state, Function.update_apply, h]
    have hb : Runs (body d) (state σ d (false :: w) [true] a) 3 (state σ d w [] a) := by
      refine Runs.branch (T := 2) ?_
      rw [show state σ d (false :: w) [true] a 1 = false :: w by simp [state, show 1 ≠ d by omega]]
      exact (pop_word σ hd w _ false a).seq hp
    exact (Runs.again (r := 2) (by rw [hflag]; decide) hb (Runs.done (hflag _ _ _))).mono (by simp)
  | succ n ih =>
    rw [Choice.unary_succ, List.cons_append]
    let l := Choice.unary n ++ w
    have hb : Runs (body d) (state σ d (true :: l) [true] a)
        (1 + (8*(natBits a).length+8) + 1) (state σ d l [true] (a+1)) := by
      apply Runs.branch
      rw [show state σ d (true :: l) [true] a 1 = true :: l by simp [state, show 1 ≠ d by omega]]
      exact (pop_word σ hd l _ true a).seq (inc σ hd hz l _ a)
    rw [show a + (n+1) = a+1+n by omega]
    refine (Runs.again (by rw [hflag]; decide) hb (ih (a+1))).mono ?_
    rw [length_natBits, Nat.succ_mul n]
    have : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
    omega

theorem axis_runs (σ : Store) {d : ℕ} (hd : 2 < d) (hz : ∀ i, d ≤ i → σ i = [])
    (hf : σ 2 = []) (w : List Bool) (n : ℕ) :
    Runs (axis d) (update σ 1 (Choice.unary n ++ w)) (n*(8*n+19)+8)
      (update (update σ d (intBits n)) 1 w) := by
  have h1 : 1 ≠ d := by omega
  have h2 : 2 ≠ d := by omega
  let l := Choice.unary n ++ w
  have ha : Runs (.push 2 true) (update (update σ 1 l) d [false]) 1
      (state σ d l [true] 0) := by
    apply Runs.push.congr
    funext i
    by_cases hi : i = 2
    · subst i; simp [state, h2, hf]
    · simp [state, Function.update_apply, hi, natBits]
  have hb : Runs (.push d false) (state σ d w [] n) 1
      (update (update σ d (intBits n)) 1 w) := by
    apply Runs.push.congr
    funext i
    by_cases hi : i = d
    · subst i; simp [state, intBits, Ne.symm h1]
    by_cases hi' : i = 1
    · subst i; simp [state, h1]
    by_cases hi'' : i = 2
    · subst i; simp [state, h2, hf]
    simp [state, hi, hi', hi'']
  have hc := count σ hd hz w n 0
  rw [zero_add] at hc
  have hp := Runs.push (r := d) (a := false) (σ := update σ 1 l)
  rw [update_of_ne h1.symm, hz d le_rfl] at hp
  exact (hp.seq (ha.seq (hc.seq hb))).mono (by omega)

def axes : ℕ → ℕ → Cmd
  | _, 0 => .skip
  | d, k+1 => axis d ;; axes (d+1) k

def write (σ : Store) (d : ℕ) : List ℕ → Store
  | [] => σ
  | n :: ns => write (update σ d (intBits n)) (d+1) ns

theorem axes_runs (σ : Store) {d : ℕ} (hd : 2 < d) (hz : ∀ i, d ≤ i → σ i = [])
    (hf : σ 2 = []) (ns : List ℕ) :
    Runs (axes d ns.length) (update σ 1 (ns.flatMap Choice.unary))
      (ns.sum*(8*ns.sum+19)+8*ns.length) (update (write σ d ns) 1 []) := by
  induction ns generalizing σ d with
  | nil => simpa [axes, write] using (Runs.skip (σ := update σ 1 []))
  | cons n ns ih =>
    have h := ih (update σ d (intBits n)) (d := d+1) (by omega)
      (fun i hi => by rw [update_of_ne (by omega), hz i (by omega)])
      (by rw [update_of_ne (by omega), hf])
    simp only [List.length_cons, List.sum_cons, List.flatMap_cons, axes, write]
    refine ((axis_runs σ hd hz hf _ n).seq h).mono ?_
    nlinarith [Nat.zero_le (n * ns.sum)]

theorem write_get (σ : Store) (d : ℕ) (ns : List ℕ) (i : ℕ) (hi : i < ns.length) :
    write σ d ns (d+i) = intBits ns[i] := by
  induction ns generalizing σ d i with
  | nil => simp at hi
  | cons n ns ih =>
    cases i with
    | zero =>
      have low (l : List ℕ) (τ : Store) (k : ℕ) (hk : d < k) : write τ k l d = τ d := by
        induction l generalizing τ k with
        | nil => rfl
        | cons x xs h =>
          rw [write, h _ _ (by omega), update_of_ne hk.ne]
      simp [write, low ns _ _ (Nat.lt_succ_self d)]
    | succ i =>
      simp only [write, List.getElem_cons_succ]
      rw [show d + i.succ = d+1+i by omega]
      apply ih

def program (k : ℕ) : Cmd := drain 0 1 ;; axes 3 k

def result (ns : List ℕ) := update (write (fun _ => []) 3 ns) 1 []

def cost (k s : ℕ) := 4*(s+k)+1 + (s*(8*s+19)+8*k)

theorem program_runs (ns : List ℕ) :
    Runs (program ns.length) (Choice.bank (ns.flatMap Choice.unary).reverse [])
      (cost ns.length ns.sum) (result ns) := by
  let w := ns.flatMap Choice.unary
  have h := drain_runs (a := 0) (b := 1) (by decide) (Choice.bank w.reverse [])
  have hw : w.length = ns.sum + ns.length := by
    unfold w
    induction ns with
    | nil => rfl
    | cons n ns ih => simp; omega
  have he : update (Choice.bank w.reverse []) 0 [] = (fun _ => []) := by
    funext i
    by_cases hi : i = 0 <;> simp [Choice.bank,hi]
  rw [show Choice.bank w.reverse [] 0 = w.reverse by rfl,
      show Choice.bank w.reverse [] 1 = [] by rfl, he, List.reverse_reverse,
      List.append_nil, List.length_reverse, hw] at h
  exact h.seq (axes_runs _ (d := 3) (by decide) (fun _ _ => rfl) rfl ns)

end Decode

/-- Decode the odd bank without disturbing any label-selection register. -/
def decodeCmd (d : ℕ) := pairCmd .skip (Decode.program d)

theorem decodeCmd_runs {d : ℕ} (t : Point d) (ρ : Cmd.Store) :
    Cmd.Runs (decodeCmd d)
      (paired ρ (Choice.bank ((List.ofFn t).flatMap Choice.unary).reverse []))
      (Decode.cost d (∑ i, t i)) (paired ρ (Decode.result (List.ofFn t))) := by
  obtain ⟨n,hn,he⟩ := Decode.program_runs (List.ofFn t)
  rw [List.length_ofFn, List.sum_ofFn] at hn
  rw [List.length_ofFn] at he
  exact ⟨0+n, by omega, pairCmd_exec (Cmd.Exec.skip (σ := ρ)) he⟩

theorem decodeCmd_get {d : ℕ} (t : Point d) (ρ : Cmd.Store) (i : Fin d) :
    paired ρ (Decode.result (List.ofFn t)) (2*(3+i.val)+1) = intBits (t i) := by
  have hi : i.val < (List.ofFn t).length := by simp
  unfold paired
  rw [ite_eq_right (by omega), show (2*(3+i.val)+1)/2 = 3+i.val by omega,
    Decode.result, Function.update_of_ne (by omega), Decode.write_get _ _ _ _ hi]
  simp

theorem decode_cost_bound {d m : ℕ} (hd : d ≤ m) (s : ℕ) :
    Decode.cost d s ≤ (1+s)^2 * (12*m+23) := by
  unfold Decode.cost
  have h : 12*m ≤ (1+s)^2 * (12*m) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  nlinarith [Nat.zero_le (s*s)]

/-- The transfer and probe must be fixed before sampling. Only their initial
invariant and the transfer time bound may depend on the sampled pair. -/
def LoadsProbe (oracle : Corner W → IntervalResult) (y : Point m) (load probe : Cmd)
    (cost : Fin G.count → Point F.dim → ℕ) : Prop :=
  ∀ j t (τ : Cmd.Store) u n, Cmd.Exec (prefixCmd G.count F.dim)
      (paired (Choice.raw (labelW W)) (Choice.bank [] [])) u n 0
      (paired τ (Choice.bank ((List.ofFn t).flatMap Choice.unary).reverse [])) →
    τ 0 = (labelCode G.count).enc j →
    ∃ σ k ready, Cmd.Exec load (Setup.place W y (paired τ (Choice.bank ((List.ofFn t).flatMap Choice.unary).reverse []))) [] k 0 σ ∧ k ≤ cost j t ∧
      PrefixState W j 0 [] σ ∧ σ (2*F.dim+1) ≠ [] ∧ ready 0 σ ∧
      ProbeRuns oracle j t probe ready ∧ (∀ r σ, ready r σ → Kept W y j t σ)

/-- After decoding only the setup of the decision state remains. -/
theorem loads_after_decode {setup probe : Cmd} {cost : Fin G.count → Point F.dim → ℕ}
    (hs : ∀ j t (ρ : Cmd.Store) u n, Cmd.Exec (prefixCmd G.count F.dim)
      (paired (Choice.raw (labelW W)) (Choice.bank [] [])) u n 0
      (paired ρ (Choice.bank ((List.ofFn t).flatMap Choice.unary).reverse [])) →
      ρ 0 = (labelCode G.count).enc j →
      ∃ σ k ready, Cmd.Exec setup (Setup.place W y (paired ρ (Decode.result (List.ofFn t)))) [] k 0 σ ∧
        k ≤ cost j t ∧ PrefixState W j 0 [] σ ∧ σ (2*F.dim+1) ≠ [] ∧ ready 0 σ ∧
        ProbeRuns oracle j t probe ready ∧ (∀ r σ, ready r σ → Kept W y j t σ)) :
    LoadsProbe oracle y (.seq ((decodeCmd F.dim).rename (Setup.work G.count F.dim)) setup) probe
      (fun j t => Decode.cost F.dim (∑ i, t i) + cost j t) := by
  intro j t ρ u n he hj
  obtain ⟨σ,k,ready,hx,hk,hs'⟩ := hs j t ρ u n he hj
  obtain ⟨l,hl,hd⟩ := decodeCmd_runs t ρ
  exact ⟨σ,l+k,ready,(hd.rename (f := Setup.work G.count F.dim) (Setup.work_inj _ _) (Setup.context W y)).seq hx,Nat.add_le_add hl hk,hs'⟩

/-- The input table is read only. The selector and decoded tuple live above it. -/
def loadCmd (J d : ℕ) : Cmd :=
  .seq ((decodeCmd d).rename (Setup.work J d)) (Setup.init J d)

noncomputable def probeStart (W : Widths G) (y : Point m) (j : Fin G.count) (t : Point F.dim)
    (ρ : Cmd.Store) :=
  Setup.started (Setup.place W y (paired ρ (Decode.result (List.ofFn t)))) F.dim j.val

theorem start_label (W : Widths G) (j : Fin G.count) (t : Point F.dim) (ρ : Cmd.Store) :
    probeStart W y j t ρ (Setup.base G.count F.dim) = ρ 0 := by
  rw [probeStart,Setup.started_high _ _ _ _ (by unfold Setup.base; omega)]
  exact Setup.place_high W y _ 0

theorem start_tuple (W : Widths G) (j : Fin G.count) (t : Point F.dim) (ρ : Cmd.Store)
    (i : Fin F.dim) :
    probeStart W y j t ρ (Setup.work G.count F.dim (2*(3+i.val)+1)) = intBits (t i) := by
  rw [probeStart,Setup.started_high _ _ _ _ (by unfold Setup.work Setup.base; omega),Setup.place_high]
  exact decodeCmd_get t ρ i

theorem start_mode (W : Widths G) (j : Fin G.count) (t : Point F.dim) (ρ : Cmd.Store)
    (i : Fin m) :
    probeStart W y j t ρ (Setup.cell G.count F.dim i.val) = intBits (y i) := by
  rw [probeStart,Setup.started_high _ _ _ _ (by unfold Setup.cell Setup.work Setup.base; omega),
    Setup.place_cell]

theorem start_width (W : Widths G) (j : Fin G.count) (t : Point F.dim) (ρ : Cmd.Store)
    (k : Fin G.count) (i : Fin F.dim) :
    probeStart W y j t ρ (Setup.slot F.dim k.val i.val) = intBits (W.n k i) := by
  rw [probeStart,Setup.started_high _ _ _ _ (by unfold Setup.slot; omega),Setup.place_width]

theorem loadCmd_spec {L : ℕ} (hw : ∀ j i, W.exponent j i + 2 ≤ L) {probe : Cmd}
    (hp : ∀ j t (ρ : Cmd.Store), ρ 0 = (labelCode G.count).enc j →
      ∃ ready, ready 0 (probeStart W y j t ρ) ∧ ProbeRuns oracle j t probe ready ∧ (∀ r σ, ready r σ → Kept W y j t σ)) :
    LoadsProbe oracle y (loadCmd G.count F.dim) probe
      (fun _ t => Decode.cost F.dim (∑ i, t i) + Setup.initCost G.count F.dim L) := by
  refine loads_after_decode (setup := Setup.init G.count F.dim)
    (cost := fun _ _ => Setup.initCost G.count F.dim L) ?_
  intro j t ρ u n he hj
  let τ := paired ρ (Decode.result (List.ofFn t))
  have hr := Setup.init_runs (Setup.place W y τ) (d := F.dim) (L := L) j
    (Setup.place_low W y τ) (by
      have h := Setup.place_high W y τ 0
      exact h.trans hj) (by
      intro i hi
      rw [Setup.place_width W y τ j ⟨i,hi⟩,Setup.width_length]
      exact hw j ⟨i,hi⟩)
  obtain ⟨k,hk,hx⟩ := hr
  obtain ⟨ready,hr,hp'⟩ := hp j t ρ hj
  refine ⟨_,k,ready,hx,hk,Setup.initial W y τ j,?_,hr,hp'⟩
  rw [Setup.started, Function.update_self]
  decide


def throughFill (J d : ℕ) (load probe : Cmd) : Cmd :=
  .seq ((prefixCmd J d).rename (Setup.work J d)) (.seq load (decideFillCmd d probe))

theorem throughFill_exec {load probe : Cmd} {cost : Fin G.count → Point F.dim → ℕ}
    (hl : LoadsProbe oracle y load probe cost)
    {u v : List Bool} {p : Trace (Pre G.count F.dim)}
    (h : (preRun oracle).leaf u = some p)
    {o : Trace (Option (W.Address p.output.j))}
    (hv : (Decision.complete W p.output.j p.output.dec).leaf v = some o) :
    ∃ τ n, Cmd.Exec (throughFill G.count F.dim load probe)
        (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) (u ++ v) n 0 τ ∧
      n ≤ p.steps + cost p.output.j p.output.t +
        (if o.output.isSome then fillCost W p.output.j p.output.dec.depth else 0) ∧
      τ (2*F.dim+2) = [o.output.isSome] ∧
      Kept W y p.output.j p.output.t τ ∧ ∀ a, o.output = some a → ∀ i : Fin F.dim,
        τ (2*i.val) = [] ∧ Decision.bitsToNat (τ (2*i.val+1)).reverse = (a i).val ∧
        (τ (2*i.val+1)).length = W.exponent p.output.j i := by
  obtain ⟨a, c, n, τ, s, rfl, he, hj, _, ⟨ρ,hρ⟩, hd, hs, hn⟩ := prefixCmd_exec h []
  rw [List.append_nil] at hρ
  subst τ
  obtain ⟨σ, k, ready, hx, hk, h0, hg, hr, hp, hkpt⟩ := hl _ _ ρ a n he hj
  rw [← hs] at hv
  obtain ⟨η, l, hy, hb, hf, hkeep, ha⟩ := decideFill_exec hp hkpt hd hv h0 hr hg
  refine ⟨η, n + (k + l), ?_, ?_, hf, hkeep, ha⟩
  · rw [List.append_assoc]
    exact (he.rename (f := Setup.work G.count F.dim) (Setup.work_inj _ _) (Setup.context W y)).seq (hx.seq hy)
  · rw [hs] at hb
    rcases p with ⟨⟨j, t, D⟩, w, q⟩
    dsimp only at hb hn hk ⊢
    omega

/-- On the actual trial leaf, keep the output budget available after filling.
The transfer is charged separately, including on rejection. -/
theorem trial_throughFill {load probe : Cmd} {cost : Fin G.count → Point F.dim → ℕ}
    (hl : LoadsProbe oracle y load probe cost)
    {u : List Bool} {o : Trace (Outcome m)} (h : (trial oracle y rc).leaf u = some o) :
    ∃ (p : Pre G.count F.dim) (a : Option (W.Address p.j)), ∃ τ n,
      Cmd.Exec (throughFill G.count F.dim load probe)
        (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) u n 0 τ ∧
      (∃ l v z, u = l ++ v ∧ (preRun oracle).leaf l = some z ∧ z.output = p) ∧
      o.output = recover W y p.j p.t a ∧ τ (2*F.dim+2) = [o.output.isSome] ∧
      n + (if o.output.isSome then emitCost m (inputLength b) + rc p else 0)
        ≤ o.steps + cost p.j p.t ∧
      ∀ x, a = some x → ∀ i : Fin F.dim,
        τ (2*i.val) = [] ∧ Decision.bitsToNat (τ (2*i.val+1)).reverse = (x i).val ∧
        (τ (2*i.val+1)).length = W.exponent p.j i := by
  obtain ⟨u₁, v, p, o', rfl, hp, hv, rfl⟩ := (Run.bind_leaf _).mp h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨tr, ht, rfl⟩ := mapOut_leaf.mp hz
  obtain ⟨τ, n, he, hn, hf, _, ha⟩ := throughFill_exec hl hp ht
  refine ⟨p.output, tr.output, τ, n, he, ⟨u₁,v,p,rfl,hp,rfl⟩, rfl, ?_, ?_, ha⟩
  · cases e : tr.output <;> simp [e, recover] at hf ⊢ <;> exact hf
  · cases e : tr.output <;> simp [e, recover] at hn ⊢ <;> omega

theorem weight_bind_out {α β : Type} (r : Run α) (k : α → Run β) (g : β → ℝ≥0∞) :
    (r.bind k).weight (fun _ t => g t.output) =
      r.weight (fun _ t => (k t.output).weight (fun _ t' => g t'.output)) := by
  rw [Run.weight_bind]

theorem preRun_weight_out (g : Pre G.count F.dim → ℝ≥0∞) :
    (preRun oracle).weight (fun _ p => g p.output) =
      ∑ j, (labelW W j : ℝ≥0∞) / W.total * ∑' t : Point F.dim, blockProb F.dim t *
        (Decision.decisionRun oracle j t).weight (fun _ D => g ⟨j, t, D.output⟩) := by
  rw [preRun, weight_charge, preCore, weight_bind_out, selRun,
    weight_out_fintype _ (fun j => ((blockRun F.dim).bind fun t =>
      Choice.mapOut (fun D => (⟨j, t, D⟩ : Pre G.count F.dim))
        (Decision.decisionRun oracle j t)).weight fun _ t' => g t'.output)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Choice.choose_label _ _ (total_labelW_pos W), total_labelW, weight_bind_out,
    blockRun_weight_out F.dim (fun t => (Choice.mapOut (fun D => (⟨j, t, D⟩ : Pre G.count F.dim))
        (Decision.decisionRun oracle j t)).weight fun _ t' => g t'.output)]
  congr 1
  refine tsum_congr fun t => ?_
  rw [Choice.weight_mapOut]

theorem postRun_mass_out (p : Pre G.count F.dim) (P : Outcome m → Prop) :
    (postRun W y rc p).mass (fun _ t => P t.output) =
      (Decision.complete W p.j p.dec).mass (fun _ t => P (recover W y p.j p.t t.output)) := by
  classical
  rw [Run.mass, postRun, weight_charge, Choice.weight_mapOut]
  rfl

/-- The decision followed by completion is the run `trialRun` of 26. -/
theorem decision_complete_mass (j : Fin G.count) (t : Point F.dim) (P : Outcome m → Prop) :
    (Decision.decisionRun oracle j t).weight (fun _ D =>
        (postRun W y rc ⟨j, t, D.output⟩).mass (fun _ o => P o.output)) =
      (Decision.trialRun oracle j t).mass (fun _ tr => P (recover W y j t tr.output)) := by
  classical
  simp only [postRun_mass_out]
  exact (mass_bind_out _ _ (fun o => P (recover W y j t o))).symm

/-- Every output event of the trial, averaged over the label and the blocks. -/
theorem trial_mass_out (P : Outcome m → Prop) :
    (trial oracle y rc).mass (fun _ o => P o.output) =
      ∑ j, (labelW W j : ℝ≥0∞) / W.total * ∑' t : Point F.dim, blockProb F.dim t *
        (Decision.trialRun oracle j t).mass (fun _ tr => P (recover W y j t tr.output)) := by
  rw [trial, mass_bind_out,
    preRun_weight_out (fun p => (postRun W y rc p).mass fun _ o => P o.output)]
  simp only [decision_complete_mass]

/-- Tuples `k` correspond to block indices and addresses `k = n t + a`. -/
theorem tsum_tuple (W : Widths G) (j : Fin G.count) (f : Point F.dim → ℝ≥0∞) :
    ∑' k, f k = ∑' t : Point F.dim, ∑ a : W.Address j, f (W.tuple j t fun i => a i) := by
  have hb : Function.Bijective (Trial.encode W j) := by
    refine ⟨fun r r' h => ?_, fun k => ⟨_, (Trial.encode_eq_iff W j _ k).mpr rfl⟩⟩
    exact ((Trial.encode_eq_iff W j r _).mp h).trans ((Trial.encode_eq_iff W j r' _).mp rfl).symm
  rw [← (Equiv.ofBijective _ hb).tsum_eq]
  refine (tsum_prod (f := fun t (a : W.Address j) => f (Trial.encode W j (t, a)))).trans ?_
  refine tsum_congr fun t => ?_
  rw [tsum_fintype]
  rfl

variable {w : Weights m}

/-- The trial of 26 at fixed `(j, t)` returns the table `x` with probability
`V_j⁻¹ ∑_a [x(j, n t + a) = x] f_j(n t + a)`. -/
theorem trialRun_recover_some (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (x : Point m) :
    (Decision.trialRun oracle j t).mass (fun _ tr => recover W y j t tr.output = some x) =
      ∑ a : W.Address j, if Trial.point y (j, W.tuple j t fun i => a i) = x then
        (W.volume j : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (Decision.trueThreshold W w y j (W.tuple j t fun i => a i)) else 0 := by
  classical
  have e : (Decision.trialRun oracle j t).mass (fun _ tr => recover W y j t tr.output = some x) =
      (Decision.trialRun oracle j t).weight (fun _ tr =>
        (fun o => if recover W y j t o = some x then (1 : ℝ≥0∞) else 0) tr.output) := by
    rw [Run.mass]
    exact Run.weight_congr _ fun _ _ _ => by split_ifs <;> simp_all
  rw [e, weight_out_fintype _ (fun o => if recover W y j t o = some x then (1 : ℝ≥0∞) else 0),
    Fintype.sum_option]
  simp only [recover, reduceCtorEq, ite_false, mul_zero, zero_add, Option.some.injEq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Decision.trialRun_law_some hy hW hG hSpec]
  split_ifs <;> simp

/-- The factor `2^d V_j / W · 2^(-K-d) · V_j⁻¹ = 2^(-K) / W`. -/
theorem label_block_factor (W : Widths G) (j : Fin G.count) (t : Point F.dim) :
    (labelW W j : ℝ≥0∞) / W.total * (blockProb F.dim t * (W.volume j : ℝ≥0∞)⁻¹) =
      2⁻¹ ^ (∑ i, t i) / W.total := by
  have hV : (W.volume j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (W.volume_pos j).ne'
  have h2 : (2 : ℝ≥0∞) ^ F.dim * 2⁻¹ ^ F.dim = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  rw [blockProb_eq, labelW, pow_add]
  push_cast
  calc _ = (2 ^ F.dim * 2⁻¹ ^ F.dim) * ((W.volume j : ℝ≥0∞) * (W.volume j : ℝ≥0∞)⁻¹) *
        (2⁻¹ ^ (∑ i, t i) / W.total) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [h2, ENNReal.mul_inv_cancel hV (ENNReal.natCast_ne_top _), one_mul, one_mul]

/-- Proposition 12.1 for the implemented trial: each table has the probability of the ideal trial. -/
theorem trial_some (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (x : Point m) :
    (trial oracle y rc).mass (fun _ o => o.output = some x) =
      Trial.law W {ω | Trial.outcome W w y ω = some x} := by
  rw [trial_mass_out (fun o => o = some x), Trial.law_some_tsum hW]
  refine Eq.trans ?_ (tsum_prod (f := fun (j : Fin G.count) (k : Point F.dim) =>
    if Trial.point y (j, k) = x then
      ENNReal.ofReal (G.rel w y j k / W.total / Trial.copies (j, k)) else 0)).symm
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [tsum_tuple W j]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [trialRun_recover_some hy hW hG hSpec, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [← Trial.cancel (W := W) (w := w) (y := y) (j, W.tuple j t fun i => a i)]
    calc _ = (labelW W j : ℝ≥0∞) / W.total * (blockProb F.dim t * (W.volume j : ℝ≥0∞)⁻¹) *
          ENNReal.ofReal (Decision.trueThreshold W w y j (W.tuple j t fun i => a i)) := by ring
      _ = _ := by
        rw [label_block_factor, ← Trial.encode_block W j (t, a)]
        rfl
  · simp

/-- The trial stops with probability one. -/
theorem trial_total (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (trial oracle y rc).mass (fun _ _ => True) = 1 := by
  rw [trial_mass_out (oracle := oracle) (y := y) (rc := rc) (fun _ => True)]
  simp only [Decision.trialRun_halts hy hW hG hSpec, mul_one]
  rw [tsum_blockProb]
  simp only [mul_one]
  exact Trial.sum_labelWeight W

/-- Acceptance: the trial returns some table with probability `∑_x Pr(x)`. -/
theorem trial_isSome (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (trial oracle y rc).mass (fun _ o => o.output.isSome) =
      Trial.law W (Trial.accept W w y) := by
  classical
  have e : (trial oracle y rc).mass (fun _ o => o.output.isSome) =
      (trial oracle y rc).weight (fun u o => ∑' x : Point m,
        (fun x (_ : List Bool) (o : Trace (Outcome m)) =>
          if o.output = some x then (1 : ℝ≥0∞) else 0) x u o) := by
    rw [Run.mass]
    refine Run.weight_congr _ fun _ o _ => ?_
    cases h : o.output with
    | none => simp [h]
    | some z =>
      rw [tsum_eq_single z fun x hx => by simp [h, Ne.symm hx]]
      simp [h]
  have hd : Pairwise (Function.onFun Disjoint fun x => {ω | Trial.outcome W w y ω = some x}) := by
    intro x x' hne
    refine Set.disjoint_left.mpr fun ω h h' => hne (Option.some_injective _ ?_)
    exact Eq.trans (Eq.symm h) h'
  rw [e, weight_tsum', Trial.accept_eq, measure_iUnion hd fun x => Trial.measurable_some x]
  refine tsum_congr fun x => ?_
  rw [← trial_some (rc := rc) hy hW hG hSpec x, Run.mass]
  exact Run.weight_congr _ fun _ _ _ => by split_ifs <;> simp_all

/-- Rejection has the probability of the ideal trial. -/
theorem trial_none (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (trial oracle y rc).mass (fun _ o => o.output = none) =
      Trial.law W {ω | Trial.outcome W w y ω = none} := by
  classical
  have hsum : (trial oracle y rc).mass (fun _ o => o.output = none) +
      (trial oracle y rc).mass (fun _ o => o.output.isSome) = 1 := by
    rw [← trial_total (rc := rc) hy hW hG hSpec, Run.mass, Run.mass, Run.mass, ← Run.weight_add]
    refine Run.weight_congr _ fun _ o _ => ?_
    cases o.output <;> simp
  have hcompl : {ω | Trial.outcome W w y ω = none} = (Trial.accept W w y)ᶜ := by
    ext ω; simp [Trial.accept]
  rw [hcompl, prob_compl_eq_one_sub Trial.measurable_accept, ← trial_isSome (rc := rc) hy hW hG hSpec]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)) hsum

/-- **The joint law of acceptance and output.** For every outcome (the empty symbol or a table)
the implemented trial has the probability of the ideal trial of 24. -/
theorem trial_law (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (o : Outcome m) :
    (trial oracle y rc).mass (fun _ tr => tr.output = o) =
      Trial.law W {ω | Trial.outcome W w y ω = o} := by
  cases o with
  | none => exact trial_none hy hW hG hSpec
  | some x => exact trial_some hy hW hG hSpec x

/-- Section 12.1 for the implemented trial: a table of the fiber has probability `q(x)/q(y)/W`,
no other table is returned, and acceptance has probability `Z/W`. -/
theorem trial_prop121 (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (∀ x ∈ A.fiber b, (trial oracle y rc).mass (fun _ tr => tr.output = some x) =
        ENNReal.ofReal (q w x / q w y / W.total)) ∧
    (∀ x ∉ A.fiber b, (trial oracle y rc).mass (fun _ tr => tr.output = some x) = 0) ∧
    (trial oracle y rc).mass (fun _ tr => tr.output.isSome) =
      ENNReal.ofReal (relMass A w b y / W.total) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [trial_some hy hW hG hSpec, Trial.law_some hy.1 hW hx]
  · rw [trial_some hy hW hG hSpec, Trial.law_outside hy.1 hW hx]
  · rw [trial_isSome hy hW hG hSpec, Trial.law_accept hy.1 hW]

/-! ### Bits: `O(1)` before completion, `log₂ V_j` after acceptance (Section 14.11) -/

theorem volume_eq_pow (W : Widths G) (j : Fin G.count) :
    W.volume j = 2 ^ ∑ i, W.exponent j i := by
  rw [Widths.volume]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- `log₂ V_j` is the number of address bits of label `j`. -/
theorem logb_volume (W : Widths G) (j : Fin G.count) :
    Real.logb 2 (W.volume j) = ∑ i, W.exponent j i := by
  rw [volume_eq_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

theorem blockRun_bits (d : ℕ) : (blockRun d).weight (fun u _ => (u.length : ℝ≥0∞)) = 2 * d := by
  rw [blockRun, Choice.weight_mapOut, weight_charge]
  have e : (Choice.blocks d).weight (fun u _ => (u.length : ℝ≥0∞)) =
      (Choice.blocks d).weight (fun _ t => (t.output.sum : ℝ≥0∞) + (d : ℝ≥0∞)) :=
    Run.weight_congr _ fun u t h => by
      rw [(Choice.blocks_leaf d h).1]
      push_cast
      rfl
  rw [e, Run.weight_add (Choice.blocks d) (fun _ t => (t.output.sum : ℝ≥0∞)) (fun _ _ => (d : ℝ≥0∞)),
    Choice.blocks_mean]
  have := Run.weight_mul (Choice.blocks d) (d : ℝ≥0∞) fun _ _ => 1
  simp only [one_mul] at this
  rw [this, Choice.blocks_total, one_mul, two_mul]

/-- The expected number of bits before completion is at most `2J + 2d + 2(d+1)(2d+3)`. -/
theorem preRun_bits (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (preRun oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      2 * G.count + (2 * F.dim + (F.dim + 1) * (2 * Decision.tailConst F.dim)) := by
  rw [preRun, weight_charge]
  refine (bits_bind_le _ _).trans (add_le_add (sel_bits W) ?_)
  refine weight_le_const _ fun _ j _ => ?_
  refine (bits_bind_le _ _).trans (add_le_add (blockRun_bits F.dim).le ?_)
  refine weight_le_const _ fun _ t _ => ?_
  rw [Choice.weight_mapOut]
  exact Decision.decisionRun_expected_bits_le hy hW hG hSpec j.output t.output

/-- Leaves of the post-acceptance run: no bit on rejection, `∑_i (b_ji - D)` bits on acceptance. -/
theorem postRun_leaf {p : Pre G.count F.dim} {v : List Bool} {o : Trace (Outcome m)}
    (h : (postRun W y rc p).leaf v = some o) :
    (p.dec.accept = false → v = [] ∧ o.output = none) ∧
    (p.dec.accept = true → o.output.isSome ∧
      v.length = ∑ i, (W.exponent p.j i - p.dec.depth)) := by
  obtain ⟨o', h', rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨o'', h'', rfl⟩ := mapOut_leaf.mp h'
  rcases p with ⟨j, t, acc, D, pref⟩
  cases acc with
  | false =>
    simp only [Decision.complete] at h''
    split_ifs at h'' with hv
    cases h''
    exact ⟨fun _ => ⟨hv, rfl⟩, fun h => (by cases h)⟩
  | true =>
    simp only [Decision.complete] at h''
    split_ifs at h'' with hv
    cases h''
    exact ⟨fun h => (by cases h),
      fun _ => ⟨rfl, hv.trans (Decision.completionSchedule_length W j D)⟩⟩

/-- On every accepting transcript the actual address gives the exact signed coordinates. -/
theorem trial_leaf_coords (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    {u : List Bool} {o : Trace (Outcome m)} {x : Point m}
    (h : (trial oracle y rc).leaf u = some o) (hx : o.output = some x) :
    x ∈ A.fiber b ∧ ∃ u₁ v p, u = u₁ ++ v ∧ (preRun oracle).leaf u₁ = some p ∧
      ∃ a : W.Address p.output.j, ∃ tr,
        (Decision.complete W p.output.j p.output.dec).leaf v = some tr ∧ tr.output = some a ∧
        ∀ i, (x i : ℤ) = shifted (G := G) y p.output.j
          (W.tuple p.output.j p.output.t fun l => a l) i := by
  obtain ⟨u₁, v, p, o', rfl, hp, hv, rfl⟩ := (Run.bind_leaf _).mp h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨tr, ht, rfl⟩ := mapOut_leaf.mp hz
  change recover W y p.output.j p.output.t tr.output = some x at hx
  cases ha : tr.output with
  | none => rw [ha] at hx; cases hx
  | some a =>
    rw [ha, recover, Option.some.injEq] at hx
    subst x
    have hd : ∃ d s, (Decision.decisionRun oracle p.output.j p.output.t).leaf d = some s ∧
        s.output = p.output.dec := by
      obtain ⟨_, hcore, rfl⟩ := Option.map_eq_some_iff.mp hp
      obtain ⟨_, _, _, _, _, _, hr, rfl⟩ := (Run.bind_leaf _).mp hcore
      obtain ⟨_, d, _, _, _, _, hd, rfl⟩ := (Run.bind_leaf _).mp hr
      obtain ⟨s, hs, rfl⟩ := mapOut_leaf.mp hd
      exact ⟨d, s, hs, rfl⟩
    obtain ⟨d, s, hs, he⟩ := hd
    let r := Decision.trialRun oracle p.output.j p.output.t
    have hl : r.leaf (d ++ v) = some ⟨tr.output, s.steps + tr.steps, s.proposals + tr.proposals⟩ :=
      (Run.bind_leaf _).mpr ⟨d, v, s, tr, rfl, hs, by rw [he]; exact ht, rfl⟩
    have hm : 0 < r.mass (fun _ t => t.output = some a) := by
      classical
      rw [Run.mass, Run.weight]
      refine lt_of_lt_of_le ?_ (le_tsum _ (d ++ v))
      simp [hl, ha]
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    unfold r at hm
    rw [Decision.trialRun_law_some hy hW hG hSpec] at hm
    have hpos : 0 < Trial.threshold W w y
        (p.output.j, W.tuple p.output.j p.output.t fun l => a l) :=
      ENNReal.ofReal_pos.mp (pos_of_mul_pos_right hm (by positivity))
    exact ⟨Trial.point_mem hy.1 hpos, u₁, v, p, rfl, hp, a, tr, ht, ha,
      fun i => Int.toNat_of_nonneg ((Trial.threshold_pos_iff _).mp hpos i)⟩

/-- **Bits of one trial, on the same record.** Every leaf splits as `u ++ v` with `u` a leaf of the
run before completion; on rejection `v` is empty and nothing is returned; on acceptance `v` has at
most `∑_i b_ji = log₂ V_j` bits. -/
theorem trial_leaf_bits {u : List Bool} {o : Trace (Outcome m)}
    (h : (trial oracle y rc).leaf u = some o) :
    ∃ u₁ v p, u = u₁ ++ v ∧ (preRun oracle).leaf u₁ = some p ∧
      (o.output = none → v = []) ∧
      (o.output.isSome → p.output.dec.accept = true ∧
        (v.length : ℝ) ≤ Real.logb 2 (W.volume p.output.j)) := by
  obtain ⟨u₁, v, p, o', rfl, hp, hv, rfl⟩ := (Run.bind_leaf _).mp h
  refine ⟨u₁, v, p, rfl, hp, fun hn => ?_, fun hs => ?_⟩
  · cases hacc : p.output.dec.accept
    · exact ((postRun_leaf hv).1 hacc).1
    · have h1 := ((postRun_leaf hv).2 hacc).1
      have h2 : o'.output = none := hn
      rw [h2] at h1
      exact absurd h1 (by simp)
  · have hacc : p.output.dec.accept = true := by
      cases hacc : p.output.dec.accept
      · simp [(postRun_leaf hv).1 hacc] at hs
      · rfl
    refine ⟨hacc, ?_⟩
    rw [logb_volume, ((postRun_leaf hv).2 hacc).2]
    exact_mod_cast Finset.sum_le_sum fun i _ => Nat.sub_le _ _

/-- Expected bits of one trial: `O(1)` before completion plus `log₂ V_j` bits on acceptance only. -/
theorem trial_bits (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) :
    (trial oracle y rc).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      (2 * G.count + (2 * F.dim + (F.dim + 1) * (2 * Decision.tailConst F.dim))) +
        (preRun oracle).weight (fun _ p =>
          if p.output.dec.accept then ENNReal.ofReal (Real.logb 2 (W.volume p.output.j)) else 0) := by
  refine (bits_bind_le _ _).trans (add_le_add (preRun_bits hy hW hG hSpec) ?_)
  refine Run.weight_mono _ fun _ p _ => weight_le_const _ fun v o h => ?_
  cases hacc : p.output.dec.accept
  · simp [((postRun_leaf h).1 hacc).1]
  · simp only [ite_true]
    rw [logb_volume, ((postRun_leaf h).2 hacc).2, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    exact_mod_cast Finset.sum_le_sum fun i _ => Nat.sub_le _ _

/-! ### Time of the sequential decision (Sections 14.7–14.8) -/

/-- The uncharged decision model of 26. The sampler adds the machine cost in postRun. -/
theorem complete_steps (j : Fin G.count) (D : Decision.DecisionOut F.dim) {v : List Bool}
    {t : Trace (Option (W.Address j))} (h : (Decision.complete W j D).leaf v = some t) :
    t.steps = 0 := by
  rcases D with ⟨acc, D, pref⟩
  cases acc <;> simp only [Decision.complete] at h <;> split_ifs at h <;> cases h <;> rfl

/-- On acceptance charge both the address loops and recovery. -/
theorem postRun_steps (p : Pre G.count F.dim) :
    (postRun W y rc p).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤ ((fillCost W p.j p.dec.depth + emitCost m (inputLength b) + rc p : ℕ) : ℝ≥0∞) := by
  rw [postRun, weight_charge, Choice.weight_mapOut]
  refine weight_le_const _ fun v t h => ?_
  rw [complete_steps p.j p.dec h, zero_add]
  split_ifs <;> simp

/-- The address whose depth-`p` box is the one decoded from the transcript. -/
noncomputable def boxAddress (W : Widths G) (j : Fin G.count) (p : ℕ) (u : List Bool)
    (hu : Decision.bitsAt W j p ≤ u.length) : W.Address j := fun i =>
  ⟨Decision.decodePref W j p u i * 2 ^ (W.exponent j i - p), by
    have h1 := Decision.decodePref_lt W j p u hu i
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (W.exponent j i - p))
    rw [← Grid.split] at h2
    exact h2⟩

theorem boxAddress_low (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) (u : List Bool)
    (hu : Decision.bitsAt W j p ≤ u.length) :
    W.low j t p (boxAddress W j p u hu) = Decision.boxLow W j t p (Decision.decodePref W j p u) := by
  funext i
  simp only [Widths.low, Decision.boxLow, Widths.tuple, Grid.lower, boxAddress,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem boxAddress_high (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) (u : List Bool)
    (hu : Decision.bitsAt W j p ≤ u.length) :
    W.high j t p (boxAddress W j p u hu) = Decision.boxHigh W j t p (Decision.decodePref W j p u) := by
  funext i
  simp only [Widths.high, Decision.boxHigh, Widths.tuple, Grid.upper, Grid.lower, boxAddress,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- One round at depth `p` costs at most `2 v^deg soft(L + v)` with `v = p + K + 2`. -/
theorem stepsOfWord_le {B : Budget} {deg : ℕ}
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p) (u : List Bool)
    (hu : Decision.bitsAt W j p ≤ u.length) :
    (Decision.stepsOfWord oracle j t p hp u : ℝ) ≤
      2 * ((p + (∑ i, t i) + 2 : ℕ) : ℝ) ^ deg * B.soft (inputLength b + (p + (∑ i, t i) + 2)) := by
  have h := Decision.boxSteps_le hSpec j t p hp (boxAddress W j p u hu)
  rw [boxAddress_low, boxAddress_high] at h
  exact h

/-- The cost of the rounds `1, …, D` of the decision at fixed `(j, t)`, averaged with the tail
`Pr(D > q) ≤ C_D 2^(-q)` of 26: the inner sum of the double sum of 32. -/
theorem decision_steps (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) :
    (Decision.decisionRun oracle j t).weight (fun _ tr => (tr.steps : ℝ≥0∞)) ≤
      ∑' q : ℕ, ((q + 1 + (∑ i, t i) + 2 : ℕ) : ℝ≥0∞) ^ deg *
        ENNReal.ofReal ((B.scale 2 two_pos).soft (inputLength b + (q + 1 + (∑ i, t i) + 2))) *
        min 1 ((Decision.tailConst F.dim : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ q) := by
  set K := ∑ i, t i
  let f : ℕ → ℝ≥0∞ := fun p => ((p + K + 2 : ℕ) : ℝ≥0∞) ^ deg *
    ENNReal.ofReal ((B.scale 2 two_pos).soft (inputLength b + (p + K + 2)))
  have hstep : ∀ u tr, (Decision.decisionRun oracle j t).leaf u = some tr →
      (tr.steps : ℝ≥0∞) ≤ ∑ p ∈ Finset.Icc 1 tr.output.depth, f p := by
    intro u tr h
    obtain ⟨hp0, hl, -, hsteps, -⟩ := Decision.decisionRun_leaf_iff.mp h
    rw [hsteps, Decision.totalStepsOfWord, sum_Icc_one_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r + 1 ≤ tr.output.depth := Finset.mem_range.mp hr
    have hu : Decision.bitsAt W j (r + 1) ≤ u.length :=
      hl.1 ▸ (Decision.bitsAt_strictMono W j).monotone hr'
    have h1 := stepsOfWord_le hSpec j t (r + 1) (Nat.succ_pos r) u hu
    have hs := B.soft_nonneg (inputLength b + (r + 1 + K + 2))
    simp only [f]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Budget.soft_scale]
    refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
    ring
  refine (Run.weight_mono _ hstep).trans ?_
  refine (Run.weight_round_sum_le _ (fun _ (tr : Trace (Decision.DecisionOut F.dim)) =>
    tr.output.depth) f fun q => ?_).trans le_rfl
  exact Decision.decisionRun_tail hy hW hG hSpec j t q

/-- Number of bits before completion, determined by the stopping prefix. -/
noncomputable def beforeFill {α : Type} (r : Run α) (u : List Bool) : ℕ := by
  classical
  exact if h : ∃ l, ∃ v t, u = l ++ v ∧ r.leaf l = some t then h.choose.length else 0

theorem beforeFill_eq {α : Type} {r : Run α} {l : List Bool} {z : Trace α}
    (h : r.leaf l = some z) (v : List Bool) :
    beforeFill r (l ++ v) = l.length := by
  have he : ∃ a, ∃ b t, l ++ v = a ++ b ∧ r.leaf a = some t := ⟨l,v,z,rfl,h⟩
  rw [beforeFill, dite_eq_left he]
  obtain ⟨b,t,hab,ha⟩ := he.choose_spec
  exact congrArg List.length (Run.split h ha hab).1.symm

/-- The marked machine itself has the pre-completion expectation and the
per-success suffix bound, on the same leaves used for retry. -/
theorem body_fill_bits (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    {extra : ℕ} {fee : Pre G.count F.dim → ℕ} {c : Cmd} {σ : Cmd.Store} {K L : ℕ}
    (he : Restart.Implements c σ K L (billed (preRun oracle) (postRun W y rc) fee extra)) :
    let r := Cmd.tree (Restart.body K c) (Restart.layout K σ σ)
    r.weight (fun u _ => (beforeFill (preRun oracle) u : ℝ≥0∞)) ≤
      2 * G.count + (2 * F.dim + (F.dim + 1) * (2 * Decision.tailConst F.dim)) ∧
    ∀ u z, r.leaf u = some z → ∃ l v p, u = l ++ v ∧ (preRun oracle).leaf l = some p ∧
      beforeFill (preRun oracle) u = l.length ∧
      (z.output 1 ≠ [] → v = []) ∧
      (z.output 1 = [] → p.output.dec.accept = true ∧
        (v.length : ℝ) ≤ Real.logb 2 (W.volume p.output.j)) := by
  intro r
  let q := billed (preRun oracle) (postRun W y rc) fee extra
  have full : q.mass (fun _ _ => True) = 1 :=
    (billed_mass (extra := extra) _ _ _ (fun _ _ => True)).trans (trial_total hy hW hG hSpec)
  constructor
  · rw [show r.weight (fun u _ => (beforeFill (preRun oracle) u : ℝ≥0∞)) =
        q.weight (fun u _ => (beforeFill (preRun oracle) u : ℝ≥0∞)) from
        he.transcript_weight full _]
    unfold q
    rw [billed_weight, Run.weight_bind]
    refine le_trans ?_ (preRun_bits hy hW hG hSpec)
    refine Run.weight_mono _ fun l p hp => weight_le_const _ fun v _ _ => ?_
    simp [beforeFill_eq hp]
  · intro u z hz
    cases hq : q.leaf u with
    | none => exact absurd hz (by rw [show r.leaf u = none from he.no_extra full hq]; simp)
    | some t =>
      obtain ⟨z',hz',_,_,ho⟩ := he.leaf hq
      obtain rfl := Option.some.inj (hz'.symm.trans hz)
      obtain ⟨o,hl,rfl⟩ := Option.map_eq_some_iff.mp hq
      obtain ⟨l,v,p,rfl,hp,hn,hs⟩ := trial_leaf_bits (oracle := oracle) (y := y) (rc := rc) hl
      refine ⟨l,v,p,rfl,hp,beforeFill_eq hp v,?_,?_⟩
      · intro h
        apply hn
        change Restart.Result _ _ o.output at ho
        cases hx : o.output with
        | none => rfl
        | some x => rw [hx] at ho; exact absurd ho.1 h
      · intro h
        apply hs
        change Restart.Result _ _ o.output at ho
        cases hx : o.output with
        | none =>
          rw [hx] at ho
          change z'.output = Restart.layout K σ σ at ho
          rw [ho, Restart.guard] at h
          contradiction
        | some x => rfl

end Trial

/-! ## Lengths for the fixed fan family -/

section Lengths
variable {s m : ℕ} {A : Model s m} {b : RHS s}

/-- Interface for the retry lemma of 35. All masses refer to the same trial. -/
theorem retry_law (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w y B deg c (oracle c))
    (rc : Pre (T.fan F).count F.dim → ℕ) :
    let r := trial oracle y rc
    let α := r.mass (fun _ o => o.output.isSome)
    r.mass (fun _ _ => True) = 1 ∧ 0 < T.loss ∧ ENNReal.ofReal (1 / T.loss) ≤ α ∧
      0 < α ∧ α = ENNReal.ofReal (relMass A w b y / (T.widths w F y).total) ∧
      ∀ (hne : (A.fiber b).Nonempty) x,
        r.mass (fun _ o => o.output = some x) / α = ENNReal.ofReal (A.prob w b hne x) := by
  intro r α
  obtain ⟨hW, -⟩ := T.envelope (w := w) F hy
  have hG := T.pattern F
  obtain ⟨hl, hbound, hmass, hcond⟩ := Trial.family T F hy
  have ha : α = Trial.law (T.widths w F y) (Trial.accept (T.widths w F y) w y) :=
    trial_isSome hy hW hG hSpec
  rw [ha]
  refine ⟨trial_total hy hW hG hSpec, hl, hbound,
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hbound, hmass, fun hne x => ?_⟩
  have he := hcond hne x
  have hsub : Trial.accept (T.widths w F y) w y ∩
      {ω | Trial.outcome (T.widths w F y) w y ω = some x} =
      {ω | Trial.outcome (T.widths w F y) w y ω = some x} :=
    Set.inter_eq_right.mpr fun ω h => by
      change Trial.outcome (T.widths w F y) w y ω = some x at h
      simp [Trial.accept, h]
  rw [ProbabilityTheory.cond_apply Trial.measurable_accept, hsub] at he
  unfold r
  rw [trial_some hy hW hG hSpec, div_eq_mul_inv, mul_comm]
  exact he

/-- Specialize the restart wrapper to this sampler. These eight conjuncts correspond
to the fields of Exact.Contract. The unmarked single-program implementation is explicit. -/
theorem restart_contract (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Cmd.Store} {K L : ℕ}
    (he : Restart.Implements c σ K L (trial oracle y rc)) (hne : (A.fiber b).Nonempty) :
    let s := Restart.layout K σ σ
    let r := Cmd.tree (Restart.body K c) s
    let α := relMass A w b y / (T.widths w F y).total
    let π := A.prob w b hne
    s 1 ≠ [] ∧ r.mass (fun _ _ => True) = 1 ∧
    (∀ u t, r.leaf u = some t → t.output = s ∨ t.output 1 = []) ∧
    (∀ u t, r.leaf u = some t → t.output 1 = [] →
      ∃ x, t.output 0 = (Code.option (Code.point m)).enc (some x)) ∧
    0 < α ∧ r.event (fun t => t.output 1 = []) α ∧
    (∀ x, r.mass (fun _ t => t.output 1 = [] ∧
      t.output 0 = (Code.option (Code.point m)).enc (some x)) = ENNReal.ofReal (α * π x)) ∧
    ∀ x, 0 ≤ π x := by
  obtain ⟨ht, _, _, ha, hs, hl⟩ := retry_law T F hy hSpec rc
  rw [hs] at ha
  refine he.contract ht (ENNReal.ofReal_pos.mp ha) hs (hl hne) ?_
  intro x
  by_cases hx : x ∈ A.fiber b
  · exact (A.prob_pos w b hne hx).le
  · simp [Model.prob, hx]

theorem billed_contract (T : FanFamily A) (F : Face A b) {w : Weights m} {y : Point m}
    (hy : IsMode A w b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hSpec : ∀ c, CornerSpec w y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Cmd.Store} {K L : ℕ}
    {extra : ℕ} {fee : Pre (T.fan F).count F.dim → ℕ}
    (he : Restart.Implements c σ K L
      (billed (preRun oracle) (postRun (T.widths w F y) y rc) fee extra)) (hne : (A.fiber b).Nonempty) :
    let s := Restart.layout K σ σ
    let r := Cmd.tree (Restart.body K c) s
    let α := relMass A w b y / (T.widths w F y).total
    let π := A.prob w b hne
    s 1 ≠ [] ∧ r.mass (fun _ _ => True) = 1 ∧
    (∀ u t, r.leaf u = some t → t.output = s ∨ t.output 1 = []) ∧
    (∀ u t, r.leaf u = some t → t.output 1 = [] →
      ∃ x, t.output 0 = (Code.option (Code.point m)).enc (some x)) ∧
    0 < α ∧ r.event (fun t => t.output 1 = []) α ∧
    (∀ x, r.mass (fun _ t => t.output 1 = [] ∧
      t.output 0 = (Code.option (Code.point m)).enc (some x)) = ENNReal.ofReal (α * π x)) ∧
    ∀ x, 0 ≤ π x := by
  obtain ⟨ht, _, _, ha, hs, hl⟩ := retry_law T F hy hSpec rc
  rw [hs] at ha
  refine he.contract ?_ (ENNReal.ofReal_pos.mp ha) ?_ ?_ ?_
  · exact (billed_mass (extra := extra) _ _ _ (fun _ _ => True)).trans ht
  · exact (billed_mass (extra := extra) _ _ _ (fun _ (x : Outcome m) => x.isSome)).trans hs
  · intro x
    rw [billed_mass (extra := extra) _ _ _ (fun _ z => z = some x), billed_mass (extra := extra) _ _ _ (fun _ (z : Outcome m) => z.isSome)]
    exact hl hne x
  · intro x
    by_cases hx : x ∈ A.fiber b
    · exact (A.prob_pos w b hne hx).le
    · simp [Model.prob, hx]

/-- Every width exponent is at most `log₂ D₀ + L`, with `D₀` fixed by the family. -/
theorem exponent_le (T : FanFamily A) {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) (j : Fin (T.fan F).count) (i : Fin F.dim) :
    (T.widths w F y).exponent j i ≤ Ray.multExp T.entry + inputLength b := by
  show Ray.widthExp w y ((T.fan F).ray j i) T.entry ≤ _
  unfold Ray.widthExp
  have hr := Ray.rho_le_one ((T.fan F).kernel j i) hy
  have h1 := Ray.scaleExp_le_time hr
  obtain ⟨h, -, hm⟩ := Ray.minCount_mem y (Ray.ray_ne_zero (T.fan F) j i)
  have h2 : Ray.timeExp y ((T.fan F).ray j i) ≤ Nat.log 2 (y h + 1) := by
    unfold Ray.timeExp
    rw [hm]
    exact Nat.div_le_self _ _
  have h3 : Nat.log 2 (y h + 1) ≤ (y h).size := by
    have := Nat.log_lt_of_lt_pow (b := 2) (x := (y h).size + 1) (y := y h + 1) (by omega)
      (by have := Nat.lt_size_self (y h); rw [pow_succ]; omega)
    omega
  have h4 := WidthCost.len_le_input hy.1 h
  have h5 : (y h).size ≤ WidthCost.len (y h : ℤ) := by
    unfold WidthCost.len
    simp
  omega

/-- Uniform budget for constructing the address from prepared counters and prefixes. -/
noncomputable def finishBudget (T : FanFamily A) : Budget :=
  Budget.unit.scale ((3 * (m * (Ray.multExp T.entry + 1)) + 35*m + 1 : ℕ) : ℝ) (by positivity)

theorem finishCost_le (T : FanFamily A) {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) (j : Fin (T.fan F).count) (D : ℕ) :
    ((fillCost (T.widths w F y) j D + emitCost m (inputLength b) : ℕ) : ℝ) ≤ (finishBudget T).soft (inputLength b) := by
  let E := Ray.multExp T.entry
  let L := inputLength b
  have hL : 1 ≤ L := le_trans (by decide : 1 ≤ 2) (A.two_le_inputLength b)
  have hE : E + L ≤ (E + 1) * L := by nlinarith
  have hs : (Decision.completionSchedule (T.widths w F y) j D).length ≤ m * ((E+1)*L) := by
    rw [Decision.completionSchedule_length]
    calc
      _ ≤ ∑ _i : Fin F.dim, ((E+1)*L) :=
        Finset.sum_le_sum fun i _ => (Nat.sub_le _ _).trans ((exponent_le T F hy j i).trans hE)
      _ = F.dim * ((E+1)*L) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ F.dim_le
  rw [finishBudget, Budget.soft_scale, Budget.soft_unit]
  unfold fillCost emitCost
  norm_cast
  change 3 * _ + F.dim + (m * (18*L+16)+1) ≤ (3 * (m * (E + 1)) + 35*m + 1) * L
  nlinarith [F.dim_le, Nat.mul_le_mul_left m hL]

/-- The bit length of `W` is linear in `L`, with constants fixed by the family. -/
theorem total_size_le (T : FanFamily A) {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) :
    (T.widths w F y).total.size ≤ m + T.labels + m * (Ray.multExp T.entry + inputLength b) := by
  set W := T.widths w F y
  set E := Ray.multExp T.entry + inputLength b
  rw [Nat.size_le]
  have hV : ∀ j, W.volume j ≤ 2 ^ (m * E) := fun j => by
    rw [volume_eq_pow]
    refine Nat.pow_le_pow_right two_pos ?_
    calc ∑ i, W.exponent j i ≤ ∑ _i : Fin F.dim, E :=
          Finset.sum_le_sum fun i _ => exponent_le T F hy j i
      _ = F.dim * E := by simp
      _ ≤ m * E := Nat.mul_le_mul_right _ F.dim_le
  have hsum : ∑ j, W.volume j ≤ T.labels * 2 ^ (m * E) := by
    calc ∑ j, W.volume j ≤ ∑ _j : Fin (T.fan F).count, 2 ^ (m * E) := Finset.sum_le_sum fun j _ => hV j
      _ = (T.fan F).count * 2 ^ (m * E) := by simp
      _ ≤ T.labels * 2 ^ (m * E) := Nat.mul_le_mul_right _ (T.labels_le F)
  have hd : 2 ^ F.dim ≤ 2 ^ m := Nat.pow_le_pow_right two_pos F.dim_le
  have hl : T.labels < 2 ^ T.labels := Nat.lt_two_pow_self
  calc W.total = 2 ^ F.dim * ∑ j, W.volume j := rfl
    _ ≤ 2 ^ m * (T.labels * 2 ^ (m * E)) := Nat.mul_le_mul hd hsum
    _ < 2 ^ m * (2 ^ T.labels * 2 ^ (m * E)) := by
        refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.two_pow_pos _)
        exact Nat.mul_lt_mul_of_pos_right hl (Nat.two_pow_pos _)
    _ = 2 ^ (m + T.labels + m * E) := by rw [← pow_add, ← pow_add, add_assoc]

/-- The initial trial store contains the width table from 23 and raw selector weights. -/
theorem setup_width {F : Face A b} {G : Fan F} {W : Widths G} {L : ℕ} {y : Point m}
    (hy : ∀ i, WidthCost.len (y i : ℤ) ≤ L) (hw : ∀ j i, W.exponent j i ≤ L) (r : ℕ) :
    (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) r).length ≤
      W.total.size + L + 2 := by
  by_cases hwk : ∃ i, Setup.work G.count F.dim i = r
  · obtain ⟨i,rfl⟩ := hwk
    rw [Setup.place_high]
    have hraw (k : ℕ) : (Choice.raw (labelW W) k).length ≤ W.total.size + L + 2 := by
      unfold Choice.raw
      split
      · split <;> simp
      · split
        · unfold Choice.seed
          split <;> change 2 ≤ _ <;> omega
        · split
          · rename_i hk
            have hle (j : Fin G.count) : (labelW W j).size ≤ W.total.size := by
              apply Nat.size_le_size
              rw [← total_labelW]
              exact Finset.single_le_sum (f := labelW W) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            rw [length_intBits, Int.natAbs_natCast]
            have := hle ⟨_,hk⟩
            omega
          · simp
    unfold paired
    split
    · exact hraw _
    · simp [Choice.bank]

  by_cases hc : ∃ i : Fin m, Setup.cell G.count F.dim i.val = r
  · obtain ⟨i,rfl⟩ := hc
    rw [Setup.place_cell,WidthCost.length_intBits_len]
    have := hy i
    omega
  rw [Setup.place,Cmd.graft,Function.extend_apply' _ _ _ hwk,Setup.context,
    Function.extend_apply' _ _ _ hc]

  · by_cases h : ∃ p : Fin G.count × Fin F.dim, Setup.address p = r
    · obtain ⟨⟨j,i⟩,rfl⟩ := h
      have ht : Setup.table W (Setup.address (j,i)) = intBits (W.n j i) :=
        Setup.address_inj.extend_apply (fun p : Fin G.count × Fin F.dim => intBits (W.n p.1 p.2))
          (fun _ => []) (j,i)
      rw [ht,Setup.width_length]
      have := hw j i
      omega
    · rw [Setup.table,Function.extend_apply' _ _ _ h]; simp

def inputFactor (T : FanFamily A) :=
  m + T.labels + m * Ray.multExp T.entry + m + Ray.multExp T.entry + 4

theorem setup_width_family (T : FanFamily A) {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) (r : ℕ) :
    let W := T.widths w F y
    (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) r).length + 1 ≤
      inputFactor T * inputLength b := by
  intro W
  have h := setup_width (y := y)
    (fun i => (WidthCost.len_le_input hy.1 i).trans (Nat.le_add_left _ _)) (exponent_le T F hy) r
  have ht := total_size_le T F hy
  have hL := A.two_le_inputLength b
  unfold inputFactor W
  have h0 := Nat.mul_le_mul_left
    (m + T.labels + m * Ray.multExp T.entry + Ray.multExp T.entry + 3)
    (show 1 ≤ inputLength b by omega)
  nlinarith

theorem initCost_family (T : FanFamily A) (F : Face A b) :
    Setup.initCost (T.fan F).count F.dim (Ray.multExp T.entry + inputLength b + 2) ≤
      (11*T.labels + 3 + m*(9*(Ray.multExp T.entry+3)+4)) * inputLength b := by
  have hL := A.two_le_inputLength b
  unfold Setup.initCost
  have h := Nat.mul_le_mul_right (9*(Ray.multExp T.entry + inputLength b + 2)+4) F.dim_le
  have hc := Nat.mul_le_mul_left (11*T.labels + 3 + m*(9*(Ray.multExp T.entry+2)+4))
    (show 1 ≤ inputLength b by omega)
  nlinarith [T.labels_le F]

/-- A finite constant factor in front of `ofReal`. -/
theorem ofReal_mul_le {x : ℝ} (hx : 0 ≤ x) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) :
    ENNReal.ofReal x * κ = ENNReal.ofReal (x * κ.toReal) := by
  rw [ENNReal.ofReal_mul hx, ENNReal.ofReal_toReal hκ]

theorem timeConst_mono {J J' : ℕ} (h : J ≤ J') (k : ℕ) :
    Choice.timeConst J k ≤ Choice.timeConst J' k := by
  unfold Choice.timeConst
  gcongr

/-- Section 14.2 for the family: the expected selection time is `O(soft L)` with one budget. -/
theorem sel_time (T : FanFamily A) :
    ∃ S : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m},
      IsMode A w b y →
      (selRun (T.widths w F y)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
        ENNReal.ofReal (S.soft (inputLength b)) := by
  let coeff := fun J : ℕ => Choice.scratch J * (J * (2*(500*6+250)) + (2*6+1)) +
    (2*J*(1000*6+500)+2 + Choice.scanCost (labelCode J) (List.finRange J) + 3)
  let M := (Finset.range (T.labels + 1)).sup coeff
  let D := m + (m + T.labels + m * Ray.multExp T.entry) + 1
  let κ := Choice.timeConst T.labels 1
  have hk : κ ≠ ⊤ := Choice.timeConst_ne_top _ _
  let C := M * D
  refine ⟨Budget.unit.scale (((C : ℝ) + 1) * (1 + κ.toReal)) (by positivity),
    fun {b w} F {y} hy => ?_⟩
  let W := T.widths w F y
  let J := (T.fan F).count
  let L := inputLength b
  have hL : 2 ≤ L := A.two_le_inputLength b
  have hlen : Choice.len (labelW W) + 1 ≤ D * L := by
    unfold Choice.len
    rw [total_labelW]
    have h := total_size_le T F hy
    dsimp [D, W, L] at *
    nlinarith [Nat.mul_le_mul_left (m + T.labels + m * Ray.multExp T.entry) hL]
  have hc : coeff J ≤ M := Finset.le_sup (f := coeff) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (T.labels_le F)))
  have hcost : Choice.initCost (labelW W) + Choice.factor (labelW W) (labelCode J) ≤ C * L := by
    rw [show C * L = M * (D * L) by unfold C; ring]
    refine le_trans ?_ (Nat.mul_le_mul hc hlen)
    unfold Choice.initCost Choice.slotCost Choice.factor Choice.loopCost Choice.testCost
      Choice.prepCost Choice.width
    dsimp only [coeff, J]
    refine le_trans (Nat.le_add_right _ ((Choice.scratch J * (J * 5500 + 11) +
      (J * 11000 + 5 + Choice.scanCost (labelCode J) (List.finRange J))) *
      Choice.len (labelW W))) (le_of_eq ?_)
    unfold J
    ring
  have hb : ((Choice.initCost (labelW W) : ℝ≥0∞) + Choice.factor (labelW W) (labelCode J)) ≤
      (C : ℝ≥0∞) * L := by exact_mod_cast hcost
  refine (Choice.choose_time _ _ (total_labelW_pos W)).trans ?_
  calc
    _ ≤ (C : ℝ≥0∞) * L + (C : ℝ≥0∞) * L * κ := by
      apply add_le_add (le_self_add.trans hb)
      exact (mul_le_mul_left (le_add_self.trans hb) _).trans
        (mul_le_mul_right (timeConst_mono (T.labels_le F) 1) _)
    _ = ENNReal.ofReal ((C : ℝ) * L * (1 + κ.toReal)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_toReal hk]
      simp [mul_add]
    _ ≤ _ := by
      rw [Budget.soft_scale, Budget.soft_unit]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ _ * (L : ℝ)
      nlinarith [mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) κ.toReal_nonneg]

/-- One budget above finitely many. -/
theorem budget_upto (f : ℕ → Budget) : ∀ N, ∃ B : Budget, ∀ d ≤ N, ∀ n, (f d).soft n ≤ B.soft n
  | 0 => ⟨f 0, fun d hd n => by rw [Nat.le_zero.mp hd]⟩
  | N + 1 => by
    obtain ⟨B, hB⟩ := budget_upto f N
    refine ⟨B.join (f (N + 1)), fun d hd n => ?_⟩
    rcases Nat.lt_or_ge d (N + 1) with h | h
    · exact (hB d (by omega) n).trans (B.soft_le_join_left _ n)
    · rw [show d = N + 1 by omega]
      exact B.soft_le_join_right _ n

theorem add_ofReal_le {x y : ℝ≥0∞} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : x ≤ ENNReal.ofReal X) (hy : y ≤ ENNReal.ofReal Y) : x + y ≤ ENNReal.ofReal (X + Y) := by
  rw [ENNReal.ofReal_add hX hY]
  exact add_le_add hx hy

end Lengths

/-! ## Expected time of one trial (Sections 14.7–14.8) -/

section Time
variable {s m : ℕ} {A : Model s m}

/-- Additional work at every round, including boxes that skip both corner calls. -/
theorem round_overhead_time (T : FanFamily A) (B : Budget) (deg : ℕ) (C : Budget) :
    ∃ B' : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
      (_ : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult),
      (∀ c, CornerSpec w y B deg c (oracle c)) →
      (preRun oracle).weight (fun _ tr =>
        ∑ p ∈ Finset.Icc 1 tr.output.dec.depth,
          ENNReal.ofReal (C.soft (inputLength b + (p + (∑ i, tr.output.t i) + 2)))) ≤
        ENNReal.ofReal (B'.soft (inputLength b)) := by
  have hC : ∀ d, (0 : ℝ) < (Decision.tailConst d : ℝ) := fun d => by
    unfold Decision.tailConst; positivity
  let fam : ℕ → Budget := fun d => (double_sum_budget C d 0 (hC d)).choose
  have hfam : ∀ d L, 1 ≤ L → (∑' t : Fin d → ℕ, blockProb d t *
      (∑' q : ℕ, ((q + 1 + (∑ i : Fin d, t i) + 2 : ℕ) : ℝ≥0∞) ^ 0 *
        ENNReal.ofReal (C.soft (L + (q + 1 + (∑ i : Fin d, t i) + 2))) *
        min 1 (ENNReal.ofReal (Decision.tailConst d : ℝ) * (2⁻¹ : ℝ≥0∞) ^ q))) ≤
      ENNReal.ofReal ((fam d).soft L) := fun d =>
    (double_sum_budget C d 0 (hC d)).choose_spec
  obtain ⟨Bd, hBd⟩ := budget_upto fam m
  refine ⟨Bd, fun {b w} F {y} hy oracle hSpec => ?_⟩
  obtain ⟨hW, -⟩ := T.envelope (w := w) F hy
  have hL := A.two_le_inputLength b
  let W := T.widths w F y
  rw [preRun_weight_out (fun z => ∑ p ∈ Finset.Icc 1 z.dec.depth,
    ENNReal.ofReal (C.soft (inputLength b + (p + (∑ i, z.t i) + 2))))]
  calc
    _ ≤ ∑ j, (labelW W j : ℝ≥0∞) / W.total *
        ENNReal.ofReal (Bd.soft (inputLength b)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      gcongr
      refine le_trans ?_ ((hfam F.dim (inputLength b) (by omega)).trans
        (ENNReal.ofReal_le_ofReal (hBd F.dim F.dim_le (inputLength b))))
      refine tsum_le_tsum fun t => ?_
      gcongr
      simp only [pow_zero, one_mul, ENNReal.ofReal_natCast]
      exact Run.weight_round_sum_le (Decision.decisionRun oracle j t)
        (fun _ tr => tr.output.depth)
        (fun p => ENNReal.ofReal (C.soft (inputLength b + (p + (∑ i, t i) + 2))))
        (fun q => Decision.decisionRun_tail hy hW (T.pattern F) hSpec j t q)
    _ = _ := by rw [← Finset.sum_mul, show ∑ j, (labelW W j : ℝ≥0∞) / W.total = 1 from Trial.sum_labelWeight W, one_mul]

/-- The rounded program budget and the bit pass fit one uniform budget per round. -/
theorem stage_cost_budget_aux (T : FanFamily A) (K : ℕ) :
    ∃ C : Budget, ∀ (d J r n : ℕ), d ≤ m → J ≤ T.labels → 1 ≤ n → r ≤ n →
      ((3*d + 4 + Stage.totalFor K d J r : ℕ) : ℝ) ≤ C.soft n := by
  obtain ⟨D, hD⟩ := WidthCost.soft_linear cmpBudget 1 (T.labels + 10)
  let H := (m+2)*(3*K+30)
  let E := Budget.unit.scale (3 * (m : ℝ) + 4 + H * ((T.labels : ℝ)+12)) (by positivity)
  have hh : (0 : ℝ) < H := by unfold H; positivity
  refine ⟨(D.scale H hh).join E, fun d J r n hd hj hn hr => ?_⟩
  have he : r + J + 9 ≤ (T.labels + 10) * n + 2 := by
    nlinarith [Nat.mul_le_mul_left T.labels hn]
  have hs := hD n hn
  simp only [Nat.cast_one, one_mul] at hs
  have hb := (cmpBudget.soft_mono he).trans hs
  have hu : (cmpCost J r : ℝ) < cmpBudget.soft (r + J + 9) + 1 :=
    Nat.ceil_lt_add_one (cmpBudget.soft_nonneg _)
  have hstage : Stage.totalFor K d J r ≤ H * (r + J + 10 + cmpCost J r) := by
    rw [Stage.totalFor, ← Nat.succ_mul]
    unfold H
    rw [mul_assoc]
    exact Nat.mul_le_mul (by omega) (Stage.chargeFor_le _ _ _ _)
  have hsmall : 3*d + 4 + H*(r+J+11) ≤ (3*m+4+H*(T.labels+12))*n := by
    rw [add_mul, mul_assoc H]
    exact Nat.add_le_add (by nlinarith) (Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left T.labels hn]))
  have hsmall' : (3*(d:ℝ) + 4 + H*(r+J+11)) ≤
      (3*(m:ℝ)+4+H*((T.labels:ℝ)+12))*n := by exact_mod_cast hsmall
  have hcast : (Stage.totalFor K d J r : ℝ) ≤ H*((r:ℝ)+J+10+cmpCost J r) := by exact_mod_cast hstage
  refine le_trans ?_ (Budget.soft_add_le _ _ n)
  unfold E
  rw [Budget.soft_scale, Budget.soft_scale, Budget.soft_unit]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (hu.le.trans (add_le_add_left hb 1)) hh.le]

theorem stage_cost_budget (T : FanFamily A) :
    ∃ C : Budget, ∀ (d J r n : ℕ), d ≤ m → J ≤ T.labels → 1 ≤ n → r ≤ n →
      ((3*d + 4 + Stage.total d J r : ℕ) : ℝ) ≤ C.soft n := stage_cost_budget_aux T Stage.cap

/-- Uniform polynomial moment bound shared by recovery and data transfers. -/
theorem pre_moment_constant (T : FanFamily A) {b : RHS s} {w : Weights m}
    (F : Face A b) (y : Point m) (oracle : Corner (T.widths w F y) → IntervalResult)
    (C : ℝ) (hC : 0 ≤ C) (a : ℕ) :
    let x : ℝ := (2⁻¹ * ENNReal.ofReal (geomPolySum a)).toReal
    (preRun oracle).weight (fun _ z => ((1 + ∑ i, z.output.t i : ℕ) : ℝ≥0∞) ^ a *
      ENNReal.ofReal C) ≤
      ENNReal.ofReal (((1 + x) ^ m + 1) * C) := by
    intro x
    have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
    rw [preRun_weight_out (fun p => ((1 + ∑ i, p.t i : ℕ) : ℝ≥0∞) ^ a * ENNReal.ofReal C)]
    have hinner : ∀ j : Fin (T.fan F).count, ∑' t : Point F.dim, blockProb F.dim t *
        (Decision.decisionRun oracle j t).weight (fun _ _ =>
          ((1 + ∑ i, t i : ℕ) : ℝ≥0∞) ^ a * ENNReal.ofReal C) ≤
        ENNReal.ofReal ((1 + x) ^ m) * ENNReal.ofReal C := by
      intro j
      calc _ ≤ ∑' t : Point F.dim, ((1 + ∑ i, t i : ℕ) : ℝ≥0∞) ^ a * blockProb F.dim t *
            ENNReal.ofReal C := by
            refine tsum_le_tsum fun t => ?_
            rw [mul_comm _ (blockProb F.dim t), mul_assoc]
            gcongr
            exact weight_le_const _ fun _ _ _ => le_rfl
        _ = (∑' t : Point F.dim, ((1 + ∑ i, t i : ℕ) : ℝ≥0∞) ^ a * blockProb F.dim t) *
            ENNReal.ofReal C := ENNReal.tsum_mul_right
        _ ≤ _ := by
            gcongr
            refine (tsum_block_moment_le F.dim a).trans ?_
            have hne : 2⁻¹ * ENNReal.ofReal (geomPolySum a) ≠ ⊤ :=
              ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
            rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_pow hx0]
            refine ENNReal.ofReal_le_ofReal ?_
            calc x ^ F.dim ≤ (1 + x) ^ F.dim := pow_le_pow_left₀ hx0 (by linarith) _
              _ ≤ (1 + x) ^ m := pow_le_pow_right₀ (by linarith) F.dim_le
    calc ∑ j, (labelW (T.widths w F y) j : ℝ≥0∞) / (T.widths w F y).total * _
        ≤ ∑ j, (labelW (T.widths w F y) j : ℝ≥0∞) / (T.widths w F y).total *
            (ENNReal.ofReal ((1 + x) ^ m) * ENNReal.ofReal C) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact hinner j
      _ = ENNReal.ofReal ((1 + x) ^ m) * ENNReal.ofReal C := by
          rw [← Finset.sum_mul]
          rw [show ∑ j, (labelW (T.widths w F y) j : ℝ≥0∞) / (T.widths w F y).total = 1 from Trial.sum_labelWeight (T.widths w F y), one_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith

theorem pre_moment_bound (T : FanFamily A) {b : RHS s} {w : Weights m}
    (F : Face A b) (y : Point m) (oracle : Corner (T.widths w F y) → IntervalResult)
    (R : Budget) (a : ℕ) :
    let x : ℝ := (2⁻¹ * ENNReal.ofReal (geomPolySum a)).toReal
    (preRun oracle).weight (fun _ z => ((1 + ∑ i, z.output.t i : ℕ) : ℝ≥0∞) ^ a *
      ENNReal.ofReal (R.soft (inputLength b))) ≤
      ENNReal.ofReal (((1 + x) ^ m + 1) * R.soft (inputLength b)) :=
  pre_moment_constant T F y oracle _ (R.soft_nonneg _) a

/-- Uniform expected decoding time, independent of the right hand side. -/
theorem decode_expected (T : FanFamily A) {b : RHS s} {w : Weights m}
    (F : Face A b) (y : Point m) (oracle : Corner (T.widths w F y) → IntervalResult) :
    let x : ℝ := (2⁻¹ * ENNReal.ofReal (geomPolySum 2)).toReal
    (preRun oracle).weight (fun _ z => (Decode.cost F.dim (∑ i, z.output.t i) : ℝ≥0∞)) ≤
      ENNReal.ofReal (((1 + x) ^ m + 1) * (12*m+23)) := by
  refine le_trans ?_ (pre_moment_constant T F y oracle (12*m+23) (by positivity) 2)
  refine Run.weight_mono _ fun _ z _ => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast decode_cost_bound F.dim_le (∑ i, z.output.t i)

/-- Transfer fees may grow polynomially in the sampled block sizes.
Both budgets and the degree are fixed before the right hand side. -/
theorem billed_time (T : FanFamily A) (B R : Budget) (a : ℕ) (extra : ℕ := 0) :
    ∃ D : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) (y : Point m)
      (oracle : Corner (T.widths w F y) → IntervalResult) (rc fee : Pre (T.fan F).count F.dim → ℕ),
      (trial oracle y rc).weight (fun _ z => (z.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (B.soft (inputLength b)) →
      (∀ p, (fee p : ℝ) ≤ ((1 + ∑ i, p.t i : ℕ) : ℝ) ^ a * R.soft (inputLength b)) →
      (billed (preRun oracle) (postRun (T.widths w F y) y rc) fee extra).weight
        (fun _ z => (z.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (D.soft (inputLength b)) := by
  let x : ℝ := (2⁻¹ * ENNReal.ofReal (geomPolySum a)).toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  let c := (1 + x)^m + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(B.scale (↑(extra+3 : ℕ)) (by positivity)).join (R.scale c hc), fun {b w} F y oracle rc fee ht hf => ?_⟩
  refine (billed_steps _ _ _).trans (le_trans ?_
    (ENNReal.ofReal_le_ofReal (Budget.soft_add_le _ _ _)))
  refine add_ofReal_le (Budget.soft_nonneg _ _) (Budget.soft_nonneg _ _) ?_ ?_
  · rw [Budget.soft_scale, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
    simpa [trial] using mul_le_mul_right ht ((extra+3 : ℕ) : ℝ≥0∞)
  · rw [Budget.soft_scale]
    refine le_trans ?_ (pre_moment_bound T F y oracle R a)
    refine Run.weight_mono _ fun _ z _ => ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hf _)

/-- **Expected time of one trial.** For the fixed family, corner budget `(B, deg)` and recovery
charge `R (1 + K)^a soft(L)`, one budget `B'` chosen before `b` bounds the expected number of
steps of selection, blocks, all executed decision rounds, completion and recovery by `soft(L)`. -/
theorem trial_time (T : FanFamily A) (B : Budget) (deg : ℕ) (R : Budget) (a : ℕ) :
    ∃ B' : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
      (_ : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult),
      (∀ c, CornerSpec w y B deg c (oracle c)) →
      ∀ rc : Pre (T.fan F).count F.dim → ℕ,
      (∀ p, ((fillCost (T.widths w F y) p.j p.dec.depth + emitCost m (inputLength b) + rc p : ℕ) : ℝ) ≤ ((1 + ∑ i, p.t i : ℕ) : ℝ) ^ a * R.soft (inputLength b)) →
      (trial oracle y rc).weight (fun _ tr => (tr.steps : ℝ≥0∞)) ≤
        ENNReal.ofReal (B'.soft (inputLength b)) := by
  obtain ⟨C, hCstage⟩ := stage_cost_budget T
  obtain ⟨H, hH⟩ := round_overhead_time T B deg C
  obtain ⟨S, hS⟩ := sel_time (m := m) T
  have hC : ∀ d, (0 : ℝ) < (Decision.tailConst d : ℝ) := fun d => by
    unfold Decision.tailConst; positivity
  let fam : ℕ → Budget := fun d => (double_sum_budget (B.scale 2 two_pos) d deg (hC d)).choose
  have hfam : ∀ d L, 1 ≤ L → (∑' t : Fin d → ℕ, blockProb d t *
      (∑' q : ℕ, ((q + 1 + (∑ i : Fin d, t i) + 2 : ℕ) : ℝ≥0∞) ^ deg *
        ENNReal.ofReal ((B.scale 2 two_pos).soft (L + (q + 1 + (∑ i : Fin d, t i) + 2))) *
        min 1 (ENNReal.ofReal (Decision.tailConst d : ℝ) * (2⁻¹ : ℝ≥0∞) ^ q))) ≤
      ENNReal.ofReal ((fam d).soft L) := fun d =>
    (double_sum_budget (B.scale 2 two_pos) d deg (hC d)).choose_spec
  obtain ⟨Bd, hBd⟩ := budget_upto fam m
  set x : ℝ := (2⁻¹ * ENNReal.ofReal (geomPolySum a)).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  set cR : ℝ := (1 + x) ^ m + 1
  have hcR : 0 < cR := by positivity
  refine ⟨(((S.join Bd).join (Budget.unit.scale (9 * m + 1) (by positivity))).join
    (R.scale cR hcR)).join H, fun {b w} F {y} hy oracle hSpec rc hrc => ?_⟩
  have hL : 2 ≤ (inputLength b) := A.two_le_inputLength b
  obtain ⟨hW, -⟩ := T.envelope (w := w) F hy
  have hG := T.pattern F
  -- the recovery after acceptance
  have hpost : (preRun oracle).weight (fun _ p => (postRun (T.widths w F y) y rc p.output).weight
      (fun _ t => (t.steps : ℝ≥0∞))) ≤ ENNReal.ofReal (cR * R.soft (inputLength b)) := by
    refine (Run.weight_mono _ fun _ p _ => (postRun_steps (rc := rc) p.output).trans
      (show ((fillCost (T.widths w F y) p.output.j p.output.dec.depth + emitCost m (inputLength b) + rc p.output : ℕ) : ℝ≥0∞) ≤ ((1 + ∑ i, p.output.t i : ℕ) : ℝ≥0∞) ^ a *
        ENNReal.ofReal (R.soft (inputLength b)) by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hrc _))).trans ?_
    exact pre_moment_bound T F y oracle R a
  -- blocks and the decision, for a fixed label
  have hblock : ∀ j : Fin (T.fan F).count, ((blockRun F.dim).bind fun t =>
      Choice.mapOut (fun D => (⟨j, t, D⟩ : Pre (T.fan F).count F.dim))
        (Decision.decisionRun oracle j t)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (9 * m + Bd.soft (inputLength b)) := by
    intro j
    refine (steps_bind_le _ _).trans (add_ofReal_le (by positivity) (Bd.soft_nonneg (inputLength b)) ?_ ?_)
    · rw [blockRun_steps]
      rw [show (9 * (F.dim : ℝ≥0∞)) = ENNReal.ofReal (9 * F.dim) by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]]
      refine ENNReal.ofReal_le_ofReal ?_
      have := F.dim_le
      have : (F.dim : ℝ) ≤ m := by exact_mod_cast F.dim_le
      linarith
    · rw [blockRun_weight_out F.dim (fun t => (Choice.mapOut (fun D => (⟨j, t, D⟩ :
          Pre (T.fan F).count F.dim)) (Decision.decisionRun oracle j t)).weight
            fun _ t' => (t'.steps : ℝ≥0∞))]
      simp only [Choice.weight_mapOut]
      refine le_trans ?_ ((hfam F.dim (inputLength b) (by omega)).trans
        (ENNReal.ofReal_le_ofReal (hBd F.dim F.dim_le (inputLength b))))
      refine tsum_le_tsum fun t => ?_
      gcongr
      refine (decision_steps hy hW hG hSpec j t).trans (le_of_eq ?_)
      simp only [ENNReal.ofReal_natCast]
  -- assemble
  have hcore : (preCore oracle).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (S.soft (inputLength b) + (9 * m + Bd.soft (inputLength b))) :=
    (steps_bind_le _ _).trans (add_ofReal_le (S.soft_nonneg (inputLength b))
      (by have := Bd.soft_nonneg (inputLength b); positivity) (hS F hy)
      (weight_le_const _ fun _ j _ => hblock j.output))
  have hread : (preCore oracle).weight (fun _ t => (roundCost t.output : ℝ≥0∞)) ≤
      ENNReal.ofReal (H.soft (inputLength b)) := by
    have h := hH F hy oracle hSpec
    rw [preRun, weight_charge] at h
    refine le_trans (Run.weight_mono _ ?_) h
    intro u t _
    simp only [roundCost, Nat.cast_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact hCstage F.dim _ r _ F.dim_le (T.labels_le F) (by omega) (by omega)
  have hpre : (preRun oracle).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (S.soft (inputLength b) + (9 * m + Bd.soft (inputLength b)) +
        H.soft (inputLength b)) := by
    rw [preRun, weight_charge]
    simp only [Nat.cast_add]
    rw [Run.weight_add]
    exact add_ofReal_le (by have := S.soft_nonneg (inputLength b)
                            have := Bd.soft_nonneg (inputLength b)
                            positivity) (H.soft_nonneg _) hcore hread
  refine (steps_bind_le _ _).trans ?_
  have hn := H.soft_nonneg (inputLength b)
  refine (add_ofReal_le (by have := S.soft_nonneg (inputLength b); have := Bd.soft_nonneg (inputLength b); positivity)
    (by have := R.soft_nonneg (inputLength b); positivity) hpre hpost).trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 := Budget.soft_add_le (((S.join Bd).join (Budget.unit.scale (9 * m + 1) (by positivity))).join
    (R.scale cR hcR)) H (inputLength b)
  have h1 := Budget.soft_add_le ((S.join Bd).join (Budget.unit.scale (9 * m + 1) (by positivity)))
    (R.scale cR hcR) (inputLength b)
  have h2 := Budget.soft_add_le (S.join Bd) (Budget.unit.scale (9 * m + 1) (by positivity)) (inputLength b)
  have h3 := Budget.soft_add_le S Bd (inputLength b)
  simp only [Budget.soft_scale, Budget.soft_unit] at h1 h2
  have hL' : (2 : ℝ) ≤ (inputLength b) := by exact_mod_cast hL
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith

end Time

/-! ## Recovery of the coordinates on the machine of 05 (compiled by 23)

After acceptance the table is `x_h = y_h + ∑_i (n_i t_i + a_i) r_ih`. The ray entries are inputs,
so the straight-line program depends only on `m` and `d`. -/

section Recovery
open WidthCost

/-- Number of input registers: `y`, `t`, `a`, `n` and the `d × m` ray entries. -/
def nIn (m d : ℕ) : ℕ := m + 3 * d + d * m

/-- The expression of `x_h`. -/
def recE (m d : ℕ) (h : Fin m) : Expr :=
  .add (.var h) (sumE (List.ofFn fun i : Fin d =>
    .mul (.add (.mul (.var (m + 2 * d + i)) (.var (m + i))) (.var (m + d + i)))
      (.var (m + 3 * d + (h + m * i)))))

def recExprs (m d : ℕ) : List Expr := List.ofFn (recE m d)

theorem recExprs_vars (m d : ℕ) : ∀ e ∈ recExprs m d, e.Vars (nIn m d) := by
  intro e he
  obtain ⟨h, rfl⟩ := List.mem_ofFn.mp he
  refine ⟨show (h : ℕ) < nIn m d by unfold nIn; omega, sumE_vars fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have hi := i.isLt
  have hh := h.isLt
  have hmi : (h : ℕ) + m * i < d * m := by
    have : (h : ℕ) + m * i < m * (i + 1) := by rw [mul_add, mul_one]; omega
    calc _ < m * (i + 1) := this
      _ ≤ m * d := Nat.mul_le_mul_left _ hi
      _ = d * m := mul_comm _ _
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp only [Expr.Vars, nIn] <;> omega

/-- The ray entries, the entry `r_ih` at index `h + m i`. -/
def rayFlat {m d : ℕ} (r : Fin d → Fin m → ℤ) : List ℤ :=
  List.ofFn fun q : Fin (d * m) => r (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

/-- The input registers. -/
def recInputs {m d : ℕ} (y : Point m) (t a n : Point d) (r : Fin d → Fin m → ℤ) : List ℤ :=
  ys y ++ (List.ofFn (fun i => (t i : ℤ)) ++ (List.ofFn (fun i => (a i : ℤ)) ++
    (List.ofFn (fun i => (n i : ℤ)) ++ rayFlat r)))

theorem get_eq (vs : List ℤ) (i : ℕ) : get vs i = vs.getD i 0 := rfl

theorem get_ofFn {k : ℕ} (f : Fin k → ℤ) (i : Fin k) : get (List.ofFn f) i = f i := by
  simp [get_eq]

theorem get_shift (vs ws : List ℤ) (k : ℕ) : get (vs ++ ws) (vs.length + k) = get ws k := by
  simp [get_eq, List.getElem?_append_right]

theorem recInputs_length {m d : ℕ} (y : Point m) (t a n : Point d) (r : Fin d → Fin m → ℤ) :
    (recInputs y t a n r).length = nIn m d := by
  simp [recInputs, rayFlat, length_ys, nIn]
  ring

theorem get_ray {m d : ℕ} (r : Fin d → Fin m → ℤ) (i : Fin d) (h : Fin m) :
    get (rayFlat r) (h + m * i) = r i h := by
  have hq : (h : ℕ) + m * i < d * m := (finProdFinEquiv (i, h)).isLt
  have e := get_ofFn (fun q : Fin (d * m) => r (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)
    (finProdFinEquiv (i, h))
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem recE_val {m d : ℕ} (y : Point m) (t a n : Point d) (r : Fin d → Fin m → ℤ) (h : Fin m) :
    (recE m d h).val (recInputs y t a n r) = y h + ∑ i, ((n i * t i + a i : ℕ) : ℤ) * r i h := by
  have ly : (ys y).length = m := length_ys y
  have lt : (List.ofFn fun i => (t i : ℤ)).length = d := by simp
  have la : (List.ofFn fun i => (a i : ℤ)).length = d := by simp
  have ln : (List.ofFn fun i => (n i : ℤ)).length = d := by simp
  have g0 : get (recInputs y t a n r) h = y h := by
    rw [recInputs, get_append (by rw [ly]; exact h.isLt), get_ys]
  have g1 : ∀ i : Fin d, get (recInputs y t a n r) (m + i) = t i := fun i => by
    rw [recInputs, show m + (i : ℕ) = (ys y).length + i by rw [ly], get_shift,
      get_append (by rw [lt]; exact i.isLt), get_ofFn]
  have g2 : ∀ i : Fin d, get (recInputs y t a n r) (m + d + i) = a i := fun i => by
    rw [recInputs, show m + d + i = (ys y).length + ((List.ofFn fun i => (t i : ℤ)).length + i) by
      rw [ly, lt]; ring, get_shift, get_shift, get_append (by rw [la]; exact i.isLt), get_ofFn]
  have g3 : ∀ i : Fin d, get (recInputs y t a n r) (m + 2 * d + i) = n i := fun i => by
    rw [recInputs, show m + 2 * d + i = (ys y).length + ((List.ofFn fun i => (t i : ℤ)).length +
      ((List.ofFn fun i => (a i : ℤ)).length + i)) by rw [ly, lt, la]; ring,
      get_shift, get_shift, get_shift, get_append (by rw [ln]; exact i.isLt), get_ofFn]
  have g4 : ∀ (i : Fin d) (h : Fin m), get (recInputs y t a n r) (m + 3 * d + (h + m * i)) = r i h :=
    fun i h => by
    rw [recInputs, show m + 3 * d + (h + m * i) = (ys y).length + ((List.ofFn fun i => (t i : ℤ)).length +
      ((List.ofFn fun i => (a i : ℤ)).length + ((List.ofFn fun i => (n i : ℤ)).length +
        (h + m * i)))) by rw [ly, lt, la, ln]; ring,
      get_shift, get_shift, get_shift, get_shift, get_ray]
  simp only [recE, Expr.val, sumE_val, List.map_ofFn, List.sum_ofFn, Function.comp_def, g0, g1, g2,
    g3, g4]
  push_cast
  rfl

/-- The recovery program for `d` axes. -/
def recProgram (m d : ℕ) : Cmd := program (recExprs m d) (nIn m d)

/-- Registers holding `x_1, …, x_m` at the end. -/
def recOutputs (m d : ℕ) : List ℕ := outputs (recExprs m d) (nIn m d)

/-- One budget for every `d ≤ m`: the compiled recovery runs in `soft` of the input length. -/
theorem recover_budget (m : ℕ) : ∃ Rb : Budget, ∀ d ≤ m, ∀ (y : Point m) (t a n : Point d)
    (r : Fin d → Fin m → ℤ) (S : ℕ), 1 ≤ S →
    (∀ x ∈ recInputs y t a n r, len x ≤ S) →
    ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ Rb.soft S ∧
      Cmd.Runs (recProgram m d) (frame (recInputs y t a n r)) T
        (frame (recInputs y t a n r ++ out)) ∧
      (recOutputs m d).map (get (recInputs y t a n r ++ out)) =
        List.ofFn fun h => (y h : ℤ) + ∑ i, ((n i * t i + a i : ℕ) : ℤ) * r i h := by
  let fam : ℕ → Budget := fun d => (program_spec (recExprs m d) (nIn m d) (recExprs_vars m d)).choose
  obtain ⟨Rb, hRb⟩ := budget_upto fam m
  refine ⟨Rb, fun d hd y t a n r S hS hlen => ?_⟩
  have spec := (program_spec (recExprs m d) (nIn m d) (recExprs_vars m d)).choose_spec
  have hl := recInputs_length y t a n r
  obtain ⟨T, out, hT, hrun, hval, -⟩ := spec (recInputs y t a n r) S hl hS fun i hi => by
    refine hlen _ ?_
    have hi' : i < (recInputs y t a n r).length := by rw [hl]; exact hi
    rw [get_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact List.getElem_mem _
  refine ⟨T, out, hT.trans (hRb d hd S), hrun, ?_⟩
  rw [recOutputs, hval, recExprs, List.map_ofFn]
  congr 1
  funext h
  exact recE_val y t a n r h

end Recovery

/-! ## The implemented trial for the fixed family -/

section Main
variable {s m : ℕ} {A : Model s m}
open WidthCost

/-- Execute the compiled recovery away from the output stacks, then encode a success. -/
def recoverEmit (m d : ℕ) : Cmd :=
  .seq ((recProgram m d).rename fun i => i+3) (emitProgram (recOutputs m d))

noncomputable def outputFrame (vs : List ℤ) := Cmd.graft (fun i => i+3) (frame vs) (fun _ => [])

theorem recoverEmit_runs {b : RHS s} {d T : ℕ} {vs out : List ℤ}
    {x : Point m} (hx : x ∈ A.fiber b)
    (he : Cmd.Runs (recProgram m d) (frame vs) T (frame (vs ++ out)))
    (hv : (recOutputs m d).map (get (vs ++ out)) = List.ofFn fun i => (x i : ℤ)) :
    Cmd.Runs (recoverEmit m d) (outputFrame vs) (T + emitCost m (inputLength b))
      (Function.update (outputFrame (vs ++ out)) 0 ((Code.option (Code.point m)).enc (some x))) := by
  have hr := he.rename (f := fun i => i+3) (by intro i j h; exact Nat.add_right_cancel h)
    (fun _ => [])
  refine hr.seq (emitProgram_runs _ _ _ _ hv ?_)
  intro i
  simpa [length_natBits, len] using len_le_input hx i

/-- The ray entries of label `j`. -/
def rays {b : RHS s} {F : Face A b} (G : Fan F) (j : Fin G.count) : Fin F.dim → Fin m → ℤ :=
  fun i h => G.ray j i h

namespace AddressPack
open Cmd Function

/-- Consume the most significant bit first. Suppress zeroes until the first one. -/
def step (s d : ℕ) : Cmd :=
  .branch s .skip (.pop s ;; .branch d .skip (.push d false) (.push d false))
    (.pop s ;; .push d true)

def bank (σ : Store) (s d : ℕ) (w : List Bool) (a : ℕ) :=
  update (update σ s w) d a.bits

theorem one (σ : Store) {s d : ℕ} (hs : s ≠ d) (w : List Bool) (a : ℕ) (b : Bool) :
    Runs (step s d) (bank σ s d (b::w) a) 4 (bank σ s d w (Nat.bit b a)) := by
  have hp : Runs (.pop s) (bank σ s d (b::w) a) 1 (bank σ s d w a) := by
    apply Runs.pop.congr
    funext i
    by_cases hi : i = s
    · subst i; simp [bank,hs]
    · simp [bank,update_apply,hi]
  have hu : Runs (.push d b) (bank σ s d w a) 1 (update (update σ s w) d (b::a.bits)) := by
    apply Runs.push.congr
    simp [bank]
  refine Runs.branch (T := 3) ?_
  rw [show bank σ s d (b::w) a s = b::w by simp [bank,hs]]
  cases b with
  | true =>
    unfold bank
    rw [Nat.bits_append_bit _ _ (fun _ => rfl)]
    exact (hp.seq hu).mono (by decide)
  | false =>
    apply hp.seq (T := 2)
    apply Runs.branch (T := 1)
    rw [show bank σ s d w a d = a.bits by simp [bank]]
    by_cases ha : a = 0
    · subst a; exact Runs.skip.mono (by decide)
    have hn : a.bits ≠ [] := fun he => ha (by
      have h := value_bits a; rw [he] at h; exact h.symm)
    have hsel : select a.bits .skip (.push d false) (.push d false) = .push d false := by
      cases he : a.bits with
      | nil => contradiction
      | cons x xs => cases x <;> rfl
    rw [hsel]; unfold bank; rw [Nat.bits_append_bit _ _ (by intro h; contradiction)]
    exact hu

theorem loop_runs (σ : Store) {s d : ℕ} (hs : s ≠ d) (w : List Bool) (a : ℕ) :
    Runs (.loop s (step s d)) (bank σ s d w a) (5*w.length+1)
      (bank σ s d [] (w.foldl (fun n b => 2*n+b.toNat) a)) := by
  induction w generalizing a with
  | nil => exact Runs.done (by simp [bank,hs])
  | cons b w ih =>
    have hb : Nat.bit b a = 2*a+b.toNat := by cases b <;> simp [Nat.bit]
    have h := one σ hs w a b
    rw [hb] at h
    exact (Runs.again (by simp [bank,hs]) h (ih _)).mono (by simp; omega)

def pack (s d : ℕ) : Cmd :=
  drain d s ;; .loop s (step s d) ;;
    Division.padZero d ;; .push d false

theorem pack_runs (σ : Store) (s d : ℕ) (hs : s ≠ d) (he : σ s = []) :
    Runs (pack s d) σ (9*(σ d).length+5)
      (update σ d (intBits (Decision.bitsToNat (σ d).reverse))) := by
  let w := (σ d).reverse
  let a := Decision.bitsToNat w
  have hd : Runs (drain d s) σ (4*(σ d).length+1) (bank σ s d w 0) := by
    apply (drain_runs hs.symm σ).congr
    rw [he,List.append_nil]
    funext r
    by_cases hr : r = d
    · subst r; simp [bank,hs.symm]
    · simp [bank,update_apply,hr,w]
  have hl : Runs (.loop s (step s d)) (bank σ s d w 0) (5*w.length+1)
      (update σ d a.bits) := by
    apply (loop_runs σ hs w 0).congr
    unfold bank
    rw [← he,update_eq_self]
    rfl
  have hp := Division.pad_runs d (update σ d a.bits)
  have hz : (if a.bits = [] then [false] else a.bits) = natBits a := by
    by_cases h : a = 0
    · simp [h,natBits]
    have hn : a.bits ≠ [] := fun e => h (by
      have hv := value_bits a; rw [e] at hv; exact hv.symm)
    simp [hn,natBits,h]
  rw [update_self,hz,update_idem] at hp
  have hu := hp.seq (Runs.push (r := d) (a := false))
  rw [update_self,update_idem] at hu
  apply (hd.seq (hl.seq hu)).mono (by simp [w]; omega) |>.congr
  simp [intBits,a,w,decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))]

def axis (i : ℕ) : Cmd := pack (2*i) (2*i+1)

theorem axis_runs (σ : Store) (i : ℕ) (he : σ (2*i) = []) :
    Runs (axis i) σ (9*(σ (2*i+1)).length+5)
      (update σ (2*i+1) (intBits (Decision.bitsToNat (σ (2*i+1)).reverse))) :=
  pack_runs σ _ _ (by omega) he

def axes : ℕ → Cmd
  | 0 => .skip
  | k+1 => axes k ;; axis k

def packed (σ : Store) : ℕ → Store
  | 0 => σ
  | k+1 => update (packed σ k) (2*k+1) (intBits (Decision.bitsToNat (σ (2*k+1)).reverse))

theorem outside (σ : Store) (k r : ℕ) (hr : ∀ i < k, r ≠ 2*i+1) :
    packed σ k r = σ r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [packed,update_of_ne (hr k (by omega)),ih (fun i hi => hr i (by omega))]

theorem inside (σ : Store) (k i : ℕ) (hi : i < k) :
    packed σ k (2*i+1) = intBits (Decision.bitsToNat (σ (2*i+1)).reverse) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [packed]
    by_cases h : i = k
    · subst i; rw [update_self]
    · rw [update_of_ne (by omega),ih (by omega)]

theorem axes_runs (σ : Store) (d : ℕ) (he : ∀ i < d, σ (2*i) = []) :
    Runs (axes d) σ (9*(∑ i ∈ Finset.range d, (σ (2*i+1)).length)+5*d) (packed σ d) := by
  induction d with
  | zero => simpa [axes,packed] using (Runs.skip (σ := σ))
  | succ d ih =>
    have h := axis_runs (packed σ d) d
      (by rw [outside _ _ _ (by intros; omega),he _ (by omega)])
    rw [outside _ _ _ (by intros; omega)] at h
    rw [axes,packed,Finset.sum_range_succ]
    exact ((ih (fun i hi => he i (by omega))).seq h).mono (by omega)

end AddressPack

namespace Transfer
open Cmd Function WidthCost

abbrev Source := ℕ ⊕ ℤ

def Valid (K : ℕ) (σ : Store) : Source → ℤ → Prop
  | .inl r, x => r < K ∧ σ r = intBits x
  | .inr z, x => z = x

def save (K r : ℕ) : Source → Cmd
  | .inl i => copy i r K
  | .inr x => pushList r (intBits x)

theorem save_runs {σ : Store} {K r L : ℕ} {s : Source} {x : ℤ}
    (h : Valid K σ s x) (hr : K < r) (ht : σ K = []) (he : σ r = [])
    (hl : (intBits x).length ≤ L) :
    Runs (save K r s) σ (9*L+2) (update σ r (intBits x)) := by
  cases s with
  | inl i =>
    obtain ⟨hi,hx⟩ := h
    have hc := copy_runs (a := i) (b := r) (by omega) (by omega) (by omega) σ ht
    rw [hx,he,List.append_nil] at hc
    exact hc.mono (by omega)
  | inr z =>
    change z = x at h
    subst z
    have hc := pushList_runs r (intBits x) σ
    rw [he,List.append_nil] at hc
    exact hc.mono (by omega)

noncomputable def overlay (K : ℕ) (σ : Store) (xs : List ℤ) : Store :=
  fun r => if r < K then outputFrame xs r else σ r

theorem frame_high (xs : List ℤ) (r : ℕ) : outputFrame xs (r+3) = frame xs r :=
  graft_apply (fun _ _ => Nat.add_right_cancel) _ _ _

theorem frame_low (xs : List ℤ) (r : ℕ) (hr : r < 3) : outputFrame xs r = [] := by
  unfold outputFrame graft
  exact Function.extend_apply' _ _ _ (by rintro ⟨i,h⟩; omega)

theorem snoc (xs : List ℤ) (x : ℤ) :
    outputFrame (xs ++ [x]) = update (outputFrame xs) (xs.length+3) (intBits x) := by
  unfold outputFrame
  rw [frame_snoc]
  exact graft_update (fun _ _ => Nat.add_right_cancel) _ _ _ _

def gather (K : ℕ) : List Source → Cmd
  | [] => .clear 0 ;; Division.eraseWork K
  | s :: ss =>
    let r := K+1+ss.length
    save K r s ;; gather K ss ;; copy r (ss.length+3) K ;; clear r

def cost (K n L : ℕ) := (K+1)*(2*L+1) + n*(20*L+5)

theorem base_runs {K L : ℕ} {σ : Store} (hk : 0 < K) (ht : σ K = [])
    (hl : ∀ i, (σ i).length ≤ L) :
    Runs (gather K []) σ (cost K 0 L) (overlay K σ []) := by
  have h := Division.erase_runs (update σ 0 []) K L (by
    intro i; by_cases hi : i = 0
    · simp [hi]
    · rw [update_of_ne hi]; exact hl i)
  apply ((clear_runs 0 σ).seq h).mono (by unfold cost; rw [Nat.succ_mul K]; have := hl 0; omega) |>.congr
  funext i
  by_cases hi : i < K
  · have he : outputFrame [] i = [] := by
      by_cases h : i < 3
      · exact frame_low _ _ h
      obtain ⟨j,rfl⟩ : ∃ j, i = j+3 := ⟨i-3,by omega⟩
      rw [frame_high,frame_ge (by simp)]
    rw [overlay,ite_eq_left hi,he]
    by_cases hz : i = 0 <;> simp [Division.erased,hz,show ¬K < i by omega]
  · by_cases he : i = K
    · subst i; simp [overlay,Division.erased,ht,hk.ne']
    · simp [overlay,Division.erased,hi,show K < i by omega,show i ≠ 0 by omega]

theorem gather_runs {K L : ℕ} {σ : Store} {ss : List Source} {xs : List ℤ}
    (hv : List.Forall₂ (Valid K σ) ss xs) (hk : ss.length+3 ≤ K)
    (hl : ∀ i, (σ i).length ≤ L) (hb : ∀ x ∈ xs, (intBits x).length ≤ L)
    (he : ∀ i, K ≤ i → i ≤ K+ss.length → σ i = []) :
    Runs (gather K ss) σ (cost K ss.length L) (overlay K σ xs.reverse) := by
  induction ss generalizing σ xs with
  | nil => cases hv; exact base_runs (by simp at hk; omega) (he K le_rfl (by omega)) hl
  | cons s ss ih =>
    cases xs with
    | nil => cases hv
    | cons x xs =>
      obtain ⟨hs,hv⟩ := List.forall₂_cons.mp hv
      simp only [List.length_cons] at hk he ⊢
      let r := K+1+ss.length
      have hr : K < r := by unfold r; omega
      have hx := hb x (by simp)
      have hsave := save_runs hs hr (he K le_rfl (by omega)) (he r hr.le (by unfold r; omega)) hx
      let η := update σ r (intBits x)
      have hu : List.Forall₂ (Valid K η) ss xs := by
        apply hv.imp
        intro a b h
        cases a with
        | inl i =>
          obtain ⟨hi,hv⟩ := h
          exact ⟨hi, (update_of_ne (by omega : i ≠ r) _ _).trans hv⟩
        | inr z => exact h
      have hrec := ih (σ := η) hu (by omega) (by
        intro i; by_cases hi : i = r
        · subst i; simpa [η] using hx
        · rw [show η i = σ i from update_of_ne hi _ _]; exact hl i)
        (fun z hz => hb z (by simp [hz])) (by
          intro i hi hi'
          rw [show η i = σ i from update_of_ne (by unfold r; omega) _ _]; exact he i hi (by omega))
      let τ := overlay K η xs.reverse
      have ht : τ K = [] := by simp [τ,overlay,η,hr.ne,he K le_rfl (by omega)]
      have hu' : τ r = intBits x := by simp [τ,overlay,η,show ¬r < K by omega]
      have heq : xs.reverse.length = ss.length := by rw [List.length_reverse,hv.length_eq]
      have hd : τ (ss.length+3) = [] := by
        rw [show τ (ss.length+3) = outputFrame xs.reverse (ss.length+3) from
          ite_eq_left (by omega),frame_high,frame_ge heq.le]
      have hc := copy_runs (a := r) (b := ss.length+3) (by omega) (by omega) (by omega) τ ht
      rw [hu',hd,List.append_nil] at hc
      have hw := clear_runs r (update τ (ss.length+3) (intBits x))
      rw [update_of_ne (by omega : r ≠ ss.length+3),hu'] at hw
      apply (hsave.seq (hrec.seq (hc.seq hw))).mono (by unfold cost; rw [Nat.succ_mul ss.length]; omega) |>.congr
      rw [List.reverse_cons]
      funext i
      by_cases hi : i < K
      · simp [τ,overlay,hi,snoc,heq,show i ≠ r by omega,update_apply]
      · by_cases hir : i = r
        · subst i; simp [overlay,hi,he r hr.le (by unfold r; omega)]
        · simp [τ,overlay,η,hi,hir,show i ≠ ss.length+3 by omega]

theorem transfer_runs {K L : ℕ} {σ : Store} {ss : List Source} {xs : List ℤ}
    (hv : List.Forall₂ (Valid K σ) ss xs) (hk : xs.length+3 ≤ K)
    (hl : ∀ i, (σ i).length ≤ L) (hb : ∀ x ∈ xs, (intBits x).length ≤ L)
    (he : ∀ i, K ≤ i → σ i = []) :
    Runs (gather K ss.reverse) σ (cost K xs.length L) (outputFrame xs) := by
  have h := gather_runs (List.rel_reverse hv) (by simpa [hv.length_eq] using hk) hl
    (by simpa using hb) (fun i hi _ => he i hi)
  rw [List.reverse_reverse,List.length_reverse,hv.length_eq] at h
  apply h.congr
  funext i
  by_cases hi : i < K
  · simp [overlay,hi]
  obtain ⟨r,rfl⟩ : ∃ r, i = r+3 := ⟨i-3,by omega⟩
  rw [overlay,ite_eq_right hi,he _ (by omega),frame_high,frame_ge (by omega)]

def inputs (m d J j : ℕ) (r : Fin d → Fin m → ℤ) : List Source :=
  (List.ofFn fun i : Fin m => Sum.inl (Setup.cell J d i.val)) ++
  ((List.ofFn fun i : Fin d => Sum.inl (Setup.work J d (2*(3+i.val)+1))) ++
  ((List.ofFn fun i : Fin d => Sum.inl (2*i.val+1)) ++
  ((List.ofFn fun i : Fin d => Sum.inl (Setup.slot d j i.val)) ++
  (rayFlat r).map Sum.inr)))

theorem vector {d K : ℕ} {σ : Store} {f : Fin d → Source} {g : Fin d → ℤ}
    (h : ∀ i, Valid K σ (f i) (g i)) :
    List.Forall₂ (Valid K σ) (List.ofFn f) (List.ofFn g) := by
  refine List.forall₂_of_length_eq_of_get (by simp) ?_
  intro i hi hi'
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact h _

theorem inputs_valid {m d J j K : ℕ} {σ : Store}
    (y : Point m) (t a n : Point d) (r : Fin d → Fin m → ℤ)
    (hy : ∀ i, Valid K σ (.inl (Setup.cell J d i.val)) (y i))
    (ht : ∀ i, Valid K σ (.inl (Setup.work J d (2*(3+i.val)+1))) (t i))
    (ha : ∀ i, Valid K σ (.inl (2*i.val+1)) (a i))
    (hn : ∀ i, Valid K σ (.inl (Setup.slot d j i.val)) (n i)) :
    List.Forall₂ (Valid K σ) (inputs m d J j r) (recInputs y t a n r) := by
  unfold inputs recInputs ys
  refine List.rel_append (vector hy) (List.rel_append (vector ht) (List.rel_append (vector ha)
    (List.rel_append (vector hn) ?_)))
  generalize rayFlat r = xs
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

end Transfer

namespace Stage
open Cmd Function WidthCost

def empty : Store := fun _ => []
def result (f : Option Bool) : Store := update empty 0 f.toList

theorem wipe {K L : ℕ} {σ : Store} (hk : 0 < K) (hz : ∀ i, K ≤ i → σ i = [])
    (hl : ∀ i, (σ i).length ≤ L) :
    Runs (Transfer.gather K []) σ (Transfer.cost K 0 L) empty := by
  apply (Transfer.base_runs hk (hz _ le_rfl) hl).congr
  funext i
  unfold Transfer.overlay
  split
  · by_cases h : i < 3
    · exact Transfer.frame_low _ _ h
    obtain ⟨r,rfl⟩ : ∃ r, i = r+3 := ⟨i-3,by omega⟩
    rw [Transfer.frame_high,frame_ge (by simp)]; rfl
  · exact hz _ (by omega)

def finish (K : ℕ) (f : Option Bool) : Cmd :=
  Transfer.gather K [] ;; pushList 0 f.toList

theorem finish_runs {K L : ℕ} {σ : Store} (hk : 0 < K) (hz : ∀ i, K ≤ i → σ i = [])
    (hl : ∀ i, (σ i).length ≤ L) (f : Option Bool) :
    Runs (finish K f) σ (Transfer.cost K 0 L + 1) (result f) := by
  have h := pushList_runs 0 f.toList empty
  rw [show empty 0 = [] by rfl, List.append_nil] at h
  exact (wipe hk hz hl).seq (h.mono (by cases f <;> simp))

def classify (K r : ℕ) : Cmd :=
  .branch r (finish K none)
    (.pop r ;; .branch r (finish K none) (finish K none) (finish K (some true)))
    (finish K (some false))

theorem classify_runs {K L r : ℕ} {σ : Store} {f : Option Bool}
    (hk : 0 < K) (hz : ∀ i, K ≤ i → σ i = []) (hl : ∀ i, (σ i).length ≤ L)
    (hf : σ r = intBits (stageFlag f) ∨ (σ r = [] ∧ f = none)) :
    Runs (classify K r) σ (Transfer.cost K 0 L + 4) (result f) := by
  let τ := update σ r (σ r).tail
  have htz (i : ℕ) (hi : K ≤ i) : τ i = [] := by
    by_cases he : i = r
    · subst i; simp [τ,hz r hi]
    · simp [τ,he,hz i hi]
  have htl (i : ℕ) : (τ i).length ≤ L := by
    by_cases he : i = r
    · subst i; simp [τ]; have := hl r; omega
    · simpa [τ,he] using hl i
  refine Runs.branch (T := Transfer.cost K 0 L + 3) ?_
  rcases hf with h|⟨h,rfl⟩
  · rw [h]
    cases f with
    | none =>
      refine ((Runs.pop (r := r)).seq (T := Transfer.cost K 0 L + 2) ?_).mono (by omega)
      apply Runs.branch (T := Transfer.cost K 0 L + 1)
      rw [update_self]; nth_rw 1 [h]
      exact finish_runs hk htz htl none
    | some b =>
      cases b with
      | false => exact (finish_runs hk hz hl (some false)).mono (by omega)
      | true =>
        refine ((Runs.pop (r := r)).seq (T := Transfer.cost K 0 L + 2) ?_).mono (by omega)
        apply Runs.branch (T := Transfer.cost K 0 L + 1)
        rw [update_self]; nth_rw 1 [h]
        exact finish_runs hk htz htl (some true)
  · rw [h]; exact (finish_runs hk hz hl none).mono (by omega)

def outReg := (outputs [stageExpr] 4).headD 0
def compareCmd := code ;; classify cap outReg

theorem not_touched (c : Cmd) (i : ℕ) (hi : c.regs.sup id + 4 ≤ i) : i ∉ c.regs := by
  intro hh
  have hle : i ≤ c.regs.sup id := Finset.le_sup (f := id) hh
  omega

theorem compare_runs {vs out : List ℤ} {f : Option Bool} {T L : ℕ}
    (hv : vs.length = 4) (hl : ∀ x ∈ vs, len x ≤ L)
    (he : Runs code (frame vs) T (frame (vs ++ out)))
    (ho : (outputs [stageExpr] 4).map (get (vs ++ out)) = [stageFlag f]) :
    Runs compareCmd (frame vs) (T + (Transfer.cost cap 0 (1+L+T) + 4)) (result f) := by
  apply he.seq
  have hout : get (vs ++ out) outReg = stageFlag f := by
    unfold outReg
    generalize outputs [stageExpr] 4 = l at *
    cases l with
    | nil => contradiction
    | cons a l => exact (List.cons.inj ho).1
  refine classify_runs (by unfold cap; omega) ?_ ?_ ?_
  · intro i hi
    obtain ⟨n,hn,h⟩ := he
    have hi' := not_touched code i hi
    rw [h.frame _ hi',frame_ge (by unfold cap at hi; omega)]
  · intro i
    refine (he.length_le i).trans (Nat.add_le_add_right ?_ _)
    by_cases hi : i < vs.length
    · rw [frame_lt hi,length_intBits_len]
      apply Nat.add_le_add_left
      apply hl
      simp [WidthCost.get,List.getD,List.getElem?_eq_getElem hi]
    · rw [frame_ge (by omega)]; simp
  · by_cases h : outReg < (vs ++ out).length
    · left; rw [frame_lt h,hout]
    · right
      refine ⟨frame_ge (by omega),?_⟩
      have heq : get (vs ++ out) outReg = 0 := by
        simp [WidthCost.get,List.getD,List.getElem?_eq_none (by omega : (vs ++ out).length ≤ outReg)]
      rw [heq] at hout
      cases f with
      | none => rfl
      | some b => cases b <;> simp [stageFlag] at hout

def report (r g z : ℕ) : Cmd :=
  (clear g ;; clear z) ;; .branch r (.push g true)
    (.pop r ;; .push z false) (.pop r ;; .push z true)

def reported (σ : Store) (g z : ℕ) (f : Option Bool) :=
  update (update σ g (if f.isSome then [] else [true])) z f.toList

theorem report_runs (σ : Store) {r g z : ℕ} (hr : σ r = [])
    (hg : (σ g).length ≤ 1) (hz : (σ z).length ≤ 1)
    (hrg : r ≠ g) (hrz : r ≠ z) (hgz : g ≠ z) (f : Option Bool) :
    Runs (report r g z) (update σ r f.toList) 9 (reported σ g z f) := by
  let τ := update (update σ g []) z []
  have hτ : τ r = [] := by simp [τ,hrg,hrz,hr]
  have h1 := clear_runs g (update σ r f.toList)
  have h2 := clear_runs z (update (update σ r f.toList) g [])
  rw [update_of_ne hrg.symm] at h1
  rw [update_of_ne hgz.symm,update_of_ne hrz.symm] at h2
  have h := h1.seq h2
  have e : update (update (update σ r f.toList) g []) z [] = update τ r f.toList := by
    funext i; by_cases hi : i = r
    · subst i; simp [hrg,hrz]
    · simp [τ,update_apply,hi]
  rw [e] at h
  refine (h.seq (Runs.branch (T := 2) (e := .push g true)
    (z := .seq (.pop r) (.push z false)) (o := .seq (.pop r) (.push z true)) (r := r) ?_)).mono
      (T := 9) (by omega)
  rw [update_self]
  cases f with
  | none =>
    rw [show (none : Option Bool).toList = [] by rfl, ← hτ, update_eq_self, hτ]
    apply (Runs.push (σ := τ) (r := g) (a := true)).mono (show 1 ≤ 2 by decide) |>.congr
    funext i
    by_cases hi : i = g
    · subst i; simp [reported,τ,hgz]
    · simp [reported,τ,hi,update_apply]
  | some b =>
    have hp : Runs (.pop r) (update τ r [b]) 1 τ := by
      apply Runs.pop.congr
      rw [update_self,update_idem,show [b].tail = [] by rfl,← hτ,update_eq_self]
    have hb : Runs (.push z b) τ 1 (reported σ g z (some b)) := by
      apply Runs.push.congr
      simp [τ,reported]
    cases b <;> exact hp.seq hb

def slot (m J d i : ℕ) := Setup.cell J d (m+i)

theorem inj (m J d : ℕ) : Injective (slot m J d) := by
  intro i j h; unfold slot Setup.cell Setup.work at h; omega

theorem high (m J d i : ℕ) : 2*d+2 < slot m J d i := by
  unfold slot Setup.cell Setup.work Setup.base; omega

def args (μ : ℕ) (lo hi : ℤ) := update (frame [0,μ,lo,hi]) 0 []

theorem args_fill (μ u : ℕ) (lo hi : ℤ) :
    update (args μ lo hi) 0 (intBits u) = frame [u,μ,lo,hi] := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | k+4 => simp [args,frame]

def evaluate (m J d : ℕ) : Cmd :=
  copy (2*d) (slot m J d 0) (slot m J d 4) ;;
    (AddressPack.pack 4 0 ;; compareCmd).rename (slot m J d) ;;
    report (slot m J d 0) (2*d+1) (2*d+2)

theorem restore (m J d : ℕ) (σ : Store) (h : ∀ i, σ (slot m J d i) = []) :
    graft (slot m J d) empty σ = σ := by
  funext r
  by_cases he : ∃ i, slot m J d i = r
  · obtain ⟨i,rfl⟩ := he
    rw [graft_apply (inj _ _ _),h]; rfl
  · exact Function.extend_apply' _ _ _ he

theorem evaluate_runs {m J d p μ : ℕ} {σ : Store} {lo hi : ℤ} {f : Option Bool}
    (hs : ∀ i, σ (slot m J d i) = []) (hg : (σ (2*d+1)).length ≤ 1)
    (hz : (σ (2*d+2)).length ≤ 1) (hp : (σ (2*d)).length = p)
    (hμ : 0 < μ) (hj : μ ≤ J) (hl : len lo ≤ p+8) (hh : len hi ≤ p+8)
    (hf : Decision.stageDecision (Decision.bitsToNat (σ (2*d)).reverse) p
          ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) = f) :
    Runs (evaluate m J d) (graft (slot m J d) (args μ lo hi) σ) (probeCost J p)
      (reported σ (2*d+1) (2*d+2) f) := by
  let u := Decision.bitsToNat (σ (2*d)).reverse
  have hu : u < 2^p := by
    have h := Decision.bitsToNat_lt (σ (2*d)).reverse
    rwa [List.length_reverse,hp] at h
  obtain ⟨out,he,ho⟩ := cmp_exec J p u μ lo hi hu hμ hj hl hh
  change Decision.stageDecision u p _ = f at hf
  rw [hf] at ho
  have hc := compare_runs (L := p+J+9) rfl (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · have := Nat.size_le.mpr hu
      simp only [len,Int.natAbs_natCast]; omega
    · have : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [len,Int.natAbs_natCast]; omega
    · omega
    · omega) he ho
  have hk := AddressPack.pack_runs (update (args μ lo hi) 0 (σ (2*d))) 4 0 (by decide) (by rfl)
  rw [update_self,update_idem,args_fill,hp] at hk
  have heval := (hk.seq hc).rename (inj m J d) σ
  rw [graft_update (inj m J d),result,graft_update (inj m J d),restore _ _ _ _ hs] at heval
  have h0 := high m J d 0
  have h4 := high m J d 4
  have ht : slot m J d 0 ≠ slot m J d 4 := (inj m J d).ne (by decide)
  have hcopy := copy_runs (a := 2*d) (b := slot m J d 0) (t := slot m J d 4)
    (by omega) (by omega) ht (graft (slot m J d) (args μ lo hi) σ)
    (by rw [graft_apply (inj m J d)]; rfl)
  have hlow : graft (slot m J d) (args μ lo hi) σ (2*d) = σ (2*d) :=
    Function.extend_apply' _ _ _ (by rintro ⟨i,e⟩; have := high m J d i; omega)
  rw [hlow,hp,graft_apply (inj m J d),show args μ lo hi 0 = [] by rfl,List.append_nil] at hcopy
  have hr := report_runs σ (hs 0) hg hz (by omega) (by omega) (by omega) f
  exact (hcopy.seq (heval.seq hr)).mono (by unfold probeCost chargeFor Transfer.cost; rw [Nat.zero_mul]; omega)

end Stage

section Assembly
variable {b : RHS s} {F : Face A b} {G : Fan F} {W : Widths G}
  {oracle : Corner W → IntervalResult} {y : Point m} {w : Weights m}
  {rc : Pre G.count F.dim → ℕ}

namespace Transfer
open Cmd Function

noncomputable def send (G : Fan F) (K : ℕ) : Cmd :=
  Setup.pick (Setup.base G.count F.dim) ((List.finRange G.count).map fun j =>
    gather K (inputs m F.dim G.count j.val (rays G j)).reverse)

theorem send_runs (K L : ℕ) (j : Fin G.count) (t a : Point F.dim) (σ : Store)
    (hk : nIn m F.dim + 3 ≤ K)
    (hlabel : σ (Setup.base G.count F.dim) = Choice.unary j.val)
    (hy : ∀ i : Fin m, Valid K σ (.inl (Setup.cell G.count F.dim i.val)) (y i))
    (ht : ∀ i : Fin F.dim, Valid K σ (.inl (Setup.work G.count F.dim (2*(3+i.val)+1))) (t i))
    (ha : ∀ i : Fin F.dim, Valid K σ (.inl (2*i.val+1)) (a i))
    (hn : ∀ i : Fin F.dim, Valid K σ (.inl (Setup.slot F.dim j.val i.val)) (W.n j i))
    (hl : ∀ i, (σ i).length ≤ L)
    (hb : ∀ x ∈ recInputs y t a (fun i => W.n j i) (rays G j), (intBits x).length ≤ L)
    (he : ∀ i, K ≤ i → σ i = []) :
    Runs (send G K) σ (cost K (nIn m F.dim) L + 2*G.count)
      (outputFrame (recInputs y t a (fun i => W.n j i) (rays G j))) := by
  let r := Setup.base G.count F.dim
  let τ := update σ r []
  have keep (i : ℕ) (x : ℤ) (h : Valid K σ (.inl i) x) (hi : i ≠ r) :
      Valid K τ (.inl i) x := ⟨h.1, (update_of_ne hi _ _).trans h.2⟩
  have hv := inputs_valid (σ := τ) (K := K) (J := G.count) (j := j.val)
    y t a (fun i => W.n j i) (rays G j)
    (fun i => keep _ _ (hy i) (by unfold r Setup.cell Setup.work; omega))
    (fun i => keep _ _ (ht i) (by unfold r Setup.work; omega))
    (fun i => keep _ _ (ha i) (by unfold r Setup.base; omega))
    (fun i => keep _ _ (hn i) (by
      have h := Nat.mul_le_mul_right F.dim j.isLt
      rw [Nat.succ_mul] at h
      unfold r Setup.slot Setup.base; omega))
  have hg := transfer_runs hv (by rw [recInputs_length]; exact hk)
    (fun i => by by_cases h : i = r <;> simp [τ,h,hl]) hb
    (fun i hi => by by_cases h : i = r <;> simp [τ,h,he i hi])
  rw [recInputs_length] at hg
  let cs := (List.finRange G.count).map fun k =>
    gather K (inputs m F.dim G.count k.val (rays G k)).reverse
  have hs := Setup.pick_runs τ (r := r) (by simp [τ]) cs j.val (by simp [cs])
    (T := cost K (nIn m F.dim) L)
    (τ := outputFrame (recInputs y t a (fun i => W.n j i) (rays G j)))
    (by simpa [cs] using hg)
  have hu : update τ r (Choice.unary j.val) = σ := by
    unfold τ r
    rw [update_idem,← hlabel,update_eq_self]
  rw [hu] at hs
  exact hs.mono (by omega)

end Transfer

def trialTail (m d : ℕ) (arrange : Cmd) : Cmd :=
  .branch (2*d+2) .skip (.seq (Cmd.clear 0) (.push 0 false))
    (.seq arrange (recoverEmit m d))

def trialCmd (m J d : ℕ) (load probe arrange : Cmd) : Cmd :=
  .seq (throughFill J d load probe) (trialTail m d arrange)

theorem trialTail_reject {d : ℕ} {τ : Cmd.Store} (arrange : Cmd)
    (hf : τ (2*d+2) = [false]) :
    Cmd.Runs (trialTail m d arrange) τ (2*(τ 0).length+2+1)
      (Function.update (Function.update τ 0 []) 0 [false]) := by
  apply Cmd.Runs.branch
  rw [hf]
  simpa [Cmd.select] using (Cmd.clear_runs 0 τ).seq (Cmd.Runs.push (r := 0) (a := false))

/-- The transport must work on the store reached by this program, using no more bits. -/
def Arranges (W : Widths G) (oracle : Corner W → IntervalResult) (y : Point m) (load probe arrange : Cmd)
    (moveCost : Fin G.count → Point F.dim → ℕ) (extra : ℕ := 0) : Prop :=
  ∀ u n τ (p : Pre G.count F.dim) (a : W.Address p.j),
    Cmd.Exec (throughFill G.count F.dim load probe)
      (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) u n 0 τ →
    (∃ l v z tr, u = l ++ v ∧ (preRun oracle).leaf l = some z ∧ z.output = p ∧
      (Decision.complete W p.j p.dec).leaf v = some tr ∧ tr.output = some a) →
    τ (2*F.dim+2) = [true] → Kept W y p.j p.t τ →
    (∀ i : Fin F.dim, τ (2*i.val) = [] ∧
      Decision.bitsToNat (τ (2*i.val+1)).reverse = (a i).val ∧
      (τ (2*i.val+1)).length = W.exponent p.j i) →
    Cmd.Runs arrange τ (moveCost p.j p.t + extra*n)
      (outputFrame (recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays G p.j)))

/-- The remaining transfer receives canonical signed addresses in the odd
registers. The packed store agrees with the old store everywhere else. -/
theorem arrange_after_pack {extra : ℕ} {load probe transfer : Cmd} {L : ℕ}
    {cost : Fin G.count → Point F.dim → ℕ}
    (hw : ∀ j i, W.exponent j i ≤ L)
    (hm : ∀ u n τ (p : Pre G.count F.dim) (a : W.Address p.j),
      Cmd.Exec (throughFill G.count F.dim load probe)
        (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) u n 0 τ →
      (∃ l v z tr, u = l ++ v ∧ (preRun oracle).leaf l = some z ∧ z.output = p ∧
        (Decision.complete W p.j p.dec).leaf v = some tr ∧ tr.output = some a) →
      τ (2*F.dim+2) = [true] → Kept W y p.j p.t τ →
      (∀ i : Fin F.dim, AddressPack.packed τ F.dim (2*i.val) = [] ∧
        AddressPack.packed τ F.dim (2*i.val+1) = intBits (a i).val) →
      Cmd.Runs transfer (AddressPack.packed τ F.dim) (cost p.j p.t + extra*n)
        (outputFrame (recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays G p.j)))) :
    Arranges W oracle y load probe (.seq (AddressPack.axes F.dim) transfer)
      (fun j t => F.dim*(9*L+5) + cost j t) extra := by
  intro u n τ p a he hl hf hkeep ha
  have h := AddressPack.axes_runs τ F.dim (fun i hi => (ha ⟨i,hi⟩).1)
  have hb : (∑ i ∈ Finset.range F.dim, (τ (2*i+1)).length) ≤ F.dim*L := by
    calc
      _ ≤ ∑ _i ∈ Finset.range F.dim, L := by
        refine Finset.sum_le_sum fun i hi => ?_
        let k : Fin F.dim := ⟨i,Finset.mem_range.mp hi⟩
        exact (ha k).2.2.le.trans (hw _ _)
      _ = _ := by simp
  rw [Nat.add_assoc]
  refine (h.mono (show _ ≤ F.dim*(9*L+5) by nlinarith)).seq (hm u n τ p a he hl hf hkeep ?_)
  intro i
  rw [AddressPack.outside _ _ _ (by intros; omega),
    AddressPack.inside _ _ _ i.isLt, (ha i).2.1]
  exact ⟨(ha i).1,rfl⟩


theorem kept_start (j : Fin G.count) (t : Point F.dim) (ρ : Cmd.Store)
    (h : ρ 0 = (labelCode G.count).enc j) :
    Kept W y j t (probeStart W y j t ρ) :=
  ⟨(start_label W j t ρ).trans h,start_mode W j t ρ,start_tuple W j t ρ,start_width W j t ρ j⟩


namespace Stage
open Cmd Function

def Ready (W : Widths G) (y : Point m) (j : Fin G.count) (t : Point F.dim)
    (_ : ℕ) (σ : Store) : Prop :=
  Kept W y j t σ ∧ (∀ i, σ (slot m G.count F.dim i) = []) ∧
  (σ (2*F.dim+1)).length ≤ 1 ∧ (σ (2*F.dim+2)).length ≤ 1

theorem ready_start (j : Fin G.count) (t : Point F.dim) (ρ : Store)
    (h : ρ 0 = (labelCode G.count).enc j) :
    Ready W y j t 0 (probeStart W y j t ρ) := by
  refine ⟨kept_start j t ρ h,?_,?_,?_⟩
  · intro i
    have hslot := high m G.count F.dim i
    rw [probeStart,Setup.started_high _ _ _ _ (by omega)]
    have hw : ¬∃ k, Setup.work G.count F.dim k = slot m G.count F.dim i := by
      rintro ⟨k,hk⟩
      unfold slot Setup.cell Setup.work at hk; omega
    have hc : ¬∃ k : Fin m, Setup.cell G.count F.dim k.val = slot m G.count F.dim i := by
      rintro ⟨k,hk⟩
      unfold slot Setup.cell Setup.work at hk; omega
    have ha : ¬∃ p : Fin G.count × Fin F.dim, Setup.address p = slot m G.count F.dim i := by
      rintro ⟨⟨k,l⟩,he⟩
      have hk := Nat.mul_le_mul_right F.dim k.isLt
      rw [Nat.succ_mul] at hk
      simp only [Setup.address,Setup.slot,slot,Setup.cell,Setup.work,Setup.base] at he
      omega
    rw [Setup.place,graft,Function.extend_apply' _ _ _ hw,Setup.context,
      Function.extend_apply' _ _ _ hc,Setup.table,Function.extend_apply' _ _ _ ha]
  · rw [probeStart,Setup.started,update_self]; decide
  · rw [probeStart,Setup.started_high _ _ _ _ le_rfl,Setup.place_low _ _ _ _ (by omega)]
    decide

theorem read_high {d i : ℕ} (hi : 2*d < i) : i ∉ (readRound d).regs := by
  have h : ∀ is : List (Fin d), i ∉ (axisCmd nextAxis is).regs := by
    intro is
    induction is with
    | nil => simp [axisCmd,regs]
    | cons a is ih =>
      simp only [axisCmd,regs,Finset.mem_union,not_or]
      exact ⟨by simp [nextAxis,regs]; omega,ih⟩
  simp only [readRound,regs,Finset.mem_union,not_or,Finset.mem_singleton]
  exact ⟨by omega,h _⟩

theorem ready_read {j : Fin G.count} {t : Point F.dim} {r n : ℕ} {σ ρ : Store} {v : List Bool}
    (hr : Ready W y j t r σ) (he : Exec (readRound F.dim) σ v n 0 ρ) :
    Ready W y j t (r+1) ρ := by
  obtain ⟨hk,hs,hg,hz⟩ := hr
  refine ⟨hk.transfer (fun i hi => he.frame i (read_high (by omega))),?_,?_,?_⟩
  · intro i
    rw [he.frame _ (read_high (by have := high m G.count F.dim i; omega)),hs]
  · rw [he.frame _ (read_high (by omega))]; exact hg
  · rw [he.frame _ (read_high (by omega))]; exact hz

theorem reported_spec {j : Fin G.count} {t : Point F.dim} {p : ℕ} {σ : Store} {u : List Bool}
    (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ) (f : Option Bool) :
    let τ := reported σ (2*F.dim+1) (2*F.dim+2) f
    PrefixState W j p u τ ∧ Ready W y j t p τ ∧
      (τ (2*F.dim+1) = [] ↔ f.isSome) ∧ τ (2*F.dim+2) = f.toList := by
  intro τ
  have keep (i : ℕ) (hi : i ≠ 2*F.dim+1) (hi' : i ≠ 2*F.dim+2) : τ i = σ i := by
    simp [τ,reported,hi,hi']
  have hg : τ (2*F.dim+1) = if f.isSome then [] else [true] := by
    simp [τ,reported]
  have hz : τ (2*F.dim+2) = f.toList := update_self _ _ _
  obtain ⟨hk,hs,_,_⟩ := hr
  refine ⟨⟨hp.1,?_,?_,?_⟩,⟨hk.transfer (fun i hi => keep i (by omega) (by omega)),?_,?_,?_⟩,?_,hz⟩
  · intro i; rw [keep _ (by omega) (by omega),hp.2.1]
  · rw [keep _ (by omega) (by omega),hp.2.2.1]
  · intro i; rw [keep _ (by omega) (by omega),hp.2.2.2]
  · intro i
    have := high m G.count F.dim i
    rw [keep _ (by omega) (by omega),hs]
  · rw [hg]; cases f <;> simp
  · rw [hz]; cases f <;> simp
  · rw [hg]; cases f <;> simp

/-- The box routine returns the multiplicity and two grid numerators on
the actual post-read store. Register zero is reserved for the threshold. -/
def Prepares (oracle : Corner W → IntervalResult) (y : Point m) (prep : Cmd) : Prop :=
  ∀ j t p (hp : 1 ≤ p) u σ, PrefixState W j p u σ → Ready W y j t p σ →
    let pref := Decision.decodePref W j p u
    let l := Decision.boxLow W j t p pref
    let h := Decision.boxHigh W j t p pref
    ∃ (μ : ℕ) (lo hi : ℤ), 0 < μ ∧ μ ≤ G.count ∧ len lo ≤ p+8 ∧ len hi ≤ p+8 ∧
      Decision.boxInterval oracle j p hp l h =
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) ∧
      Runs prep σ (Decision.stepsOfWord oracle j t p hp u + (F.dim+1)*probeCost G.count p)
        (graft (slot m G.count F.dim) (args μ lo hi) σ)

/-- Add the seven guard digits after generating the power from the threshold length. -/
def padGrid : ℕ → Cmd
  | 0 => .skip
  | k+1 => padGrid k ;; .push 3 false

theorem padGrid_runs (σ : Store) (k : ℕ) :
    Runs (padGrid k) σ k (update σ 3 (List.replicate k false ++ σ 3)) := by
  induction k with
  | zero => simpa [padGrid] using (Runs.skip (σ := σ))
  | succ k ih =>
    have h := ih.seq (Runs.push (r := 3) (a := false))
    rw [update_self,update_idem] at h
    simpa [padGrid,List.replicate_succ] using h

def wideTail : Cmd :=
  padGrid 7 ;; .push 1 true ;; .push 1 false ;; .push 2 false ;; .push 2 false

theorem wideTail_runs (p : ℕ) :
    Runs wideTail (update empty 3 (intBits ((2:ℤ)^p))) 11
      (args 1 0 ((2:ℤ)^Exp.gridPrec p)) := by
  have h := (padGrid_runs (update empty 3 (intBits ((2:ℤ)^p))) 7).seq
    ((Runs.push (r := 1) (a := true)).seq ((Runs.push (r := 1) (a := false)).seq
      ((Runs.push (r := 2) (a := false)).seq (Runs.push (r := 2) (a := false)))))
  apply h.congr
  funext i
  match i with
  | 0 => rfl
  | 1 | 2 =>
    simp [args,empty,frame,WidthCost.get]
    decide
  | 3 =>
    change _ = intBits ((2:ℤ)^Exp.gridPrec p)
    simp only [update_of_ne (show (3:ℕ) ≠ 2 by decide),update_of_ne (show (3:ℕ) ≠ 1 by decide),
      update_self,Division.pow_word,Exp.gridPrec,Nat.add_comm p 7,List.replicate_add]
    rfl
  | k+4 => simp [args,frame,empty]

def wide (m J d : ℕ) : Cmd :=
  Division.makePower (2*d) (slot m J d 3) (slot m J d 0) ;; wideTail.rename (slot m J d)

theorem wide_runs {m J d p : ℕ} {σ : Store} (hs : ∀ i, σ (slot m J d i) = [])
    (hp : (σ (2*d)).length = p) :
    Runs (wide m J d) σ (12*p+16)
      (graft (slot m J d) (args 1 0 ((2:ℤ)^Exp.gridPrec p)) σ) := by
  have h3 := high m J d 3
  have h0 := high m J d 0
  have ha := Division.power_runs σ (2*d) _ _ (by omega) (by omega)
    ((inj m J d).ne (show (3:ℕ) ≠ 0 by decide)) (hs 3) (hs 0)
  have hb := (wideTail_runs p).rename (inj m J d) σ
  rw [graft_update (inj m J d),restore _ _ _ _ hs] at hb
  rw [hp] at ha
  exact ha.seq hb

def ifNil (r : ℕ) (yes no : Cmd) := Cmd.branch r yes no no

theorem ifNil_runs {r T : ℕ} {σ τ : Store} {yes no : Cmd}
    (h : Runs (if σ r = [] then yes else no) σ T τ) :
    Runs (ifNil r yes no) σ (T+1) τ := by
  apply Runs.branch
  cases hw : σ r with
  | nil => simpa [hw,Cmd.select] using h
  | cons b bs => cases b <;> simpa [hw,Cmd.select] using h

def putBack (r : ℕ) := Division.padZero r ;; Cmd.push r false

theorem bits_nil (a : ℕ) : a.bits = [] ↔ a = 0 := by
  constructor
  · intro he
    have h := value_bits a
    rw [he] at h
    exact h.symm
  · rintro rfl; rfl

theorem strip_runs {r a : ℕ} {σ : Store} (ha : σ r = intBits a) :
    Runs (.pop r ;; Division.unpad r) σ 5 (update σ r a.bits) := by
  have h := Runs.pop (σ := σ) (r := r)
  rw [ha,show (intBits a).tail = natBits a by simp [intBits]] at h
  simpa only [update_idem] using h.seq (Division.unpad_runs _ r a (update_self _ _ _))

theorem putBack_runs {r a : ℕ} {σ : Store} (ha : σ r = intBits a) :
    Runs (putBack r) (update σ r a.bits) 3 σ := by
  have h := (Division.pad_runs r (update σ r a.bits)).seq (Runs.push (r := r) (a := false))
  rw [update_self,update_self,update_idem,update_idem] at h
  simp only [bits_nil] at h
  have he : false :: (if a = 0 then [false] else a.bits) = σ r := by
    simp [ha,intBits,natBits]
  rw [he,update_eq_self] at h
  exact h

def ifZero (r : ℕ) (yes no : Cmd) :=
  (Cmd.pop r ;; Division.unpad r) ;; ifNil r (putBack r ;; yes) (putBack r ;; no)

theorem ifZero_runs {r a T : ℕ} {σ τ : Store} {yes no : Cmd}
    (ha : σ r = intBits a) (h : Runs (if a = 0 then yes else no) σ T τ) :
    Runs (ifZero r yes no) σ (5+(3+T+1)) τ := by
  refine (strip_runs ha).seq (ifNil_runs ?_)
  rw [update_self]; simp only [bits_nil]
  split <;> rename_i he <;> simp only [he,ite_true,ite_false] at h <;>
    exact (putBack_runs ha).seq h

def ifPrefixZero (r a b : ℕ) (yes no : Cmd) :=
  copy r a b ;; AddressPack.pack b a ;; (Cmd.pop a ;; Division.unpad a) ;;
    ifNil a (clear a ;; yes) (clear a ;; no)

theorem ifPrefixZero_runs {r a b T : ℕ} {σ τ : Store} {yes no : Cmd}
    (hra : r ≠ a) (hrb : r ≠ b) (hab : a ≠ b) (ha : σ a = []) (hb : σ b = [])
    (h : Runs (if Decision.bitsToNat (σ r).reverse = 0 then yes else no) σ T τ) :
    Runs (ifPrefixZero r a b yes no) σ (20*(σ r).length+14+T) τ := by
  let n := Decision.bitsToNat (σ r).reverse
  have hcopy := copy_runs hra hrb hab σ hb
  rw [ha,List.append_nil] at hcopy
  have hpack := AddressPack.pack_runs (update σ a (σ r)) b a hab.symm
    (by rw [update_of_ne hab.symm,hb])
  rw [update_self,update_idem] at hpack
  have hs := strip_runs (σ := update σ a (intBits n)) (r := a) (a := n) (update_self _ _ _)
  rw [update_idem] at hs
  have hc := clear_runs a (update σ a n.bits)
  rw [update_self,update_idem,← ha,update_eq_self] at hc
  have hl : n.bits.length ≤ (σ r).length := by
    rw [Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    simpa [n] using Decision.bitsToNat_lt (σ r).reverse
  refine (hcopy.seq (hpack.seq (hs.seq (ifNil_runs (T := 2*n.bits.length+1+T) ?_)))).mono
    (by omega)
  rw [update_self]; simp only [bits_nil]
  change Runs (if n = 0 then yes else no) _ _ _ at h
  split <;> rename_i he <;> simp only [he,ite_true,ite_false] at h <;> exact hc.seq h

def blockReg (J d i : ℕ) := Setup.work J d (2*(3+i)+1)

def testAxis (m J d i : ℕ) (yes no : Cmd) : Cmd :=
  ifNil (2*i) no (ifZero (blockReg J d i)
    (ifPrefixZero (2*i+1) (slot m J d 1) (slot m J d 2) yes no) no)

section
variable {j : Fin G.count} {t : Point F.dim}
  {p : ℕ} {u : List Bool} {σ τ : Store}

def hit (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) (u : List Bool)
    (i : Fin F.dim) : Prop :=
  let a := Decision.decodePref W j p u
  Decision.boxLow W j t p a i = 0 ∧ 0 < Decision.boxHigh W j t p a i

theorem hit_iff (hp : PrefixState W j p u σ) (i : Fin F.dim) :
    hit W j t p u i ↔ σ (2*i.val) ≠ [] ∧ t i = 0 ∧
      Decision.bitsToNat (σ (2*i.val+1)).reverse = 0 := by
  have hnil : σ (2*i.val) = [] ↔ W.exponent j i - p = 0 := by
    rw [← hp.2.1 i,List.length_eq_zero_iff]
  have hval : Decision.bitsToNat (σ (2*i.val+1)).reverse = Decision.decodePref W j p u i := by
    rw [hp.2.2.2,List.reverse_reverse,Decision.decodePref,← hp.1,List.take_length]
  rw [hval,ne_eq,hnil]
  have hn := (W.n_pos j i).ne'
  have hz : (2:ℕ)^(W.exponent j i-p) ≠ 0 := by positivity
  have he : 0 < 2^(W.exponent j i-p)-1 ↔ W.exponent j i-p ≠ 0 := by
    cases W.exponent j i-p with
    | zero => decide
    | succ k => have := Nat.two_pow_pos k; rw [pow_succ]; omega
  simp only [hit,Decision.boxLow,Decision.boxHigh,Widths.tuple,Nat.add_eq_zero_iff,
    Nat.mul_eq_zero,hn,hz,false_or,or_false]
  constructor
  · rintro ⟨⟨ht,hv⟩,hh⟩
    exact ⟨he.mp (by simpa [ht,hv] using hh),ht,hv⟩
  · rintro ⟨hh,ht,hv⟩
    exact ⟨⟨ht,hv⟩,by simpa [ht,hv] using he.mpr hh⟩

theorem testAxis_runs (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ)
    (i : Fin F.dim) {yes no : Cmd} {T : ℕ}
    (hy : hit W j t p u i → Runs yes σ T τ)
    (hn : ¬hit W j t p u i → Runs no σ T τ) :
    Runs (testAxis m G.count F.dim i.val yes no) σ (20*p+24+T) τ := by
  have hlen : (σ (2*i.val+1)).length ≤ p := by
    rw [hp.2.2.2,List.length_reverse,Decision.extract_length _ hp.1.symm,
      Decision.decisionSchedule_count_some]
    exact min_le_right _ _
  have h1 := high m G.count F.dim 1
  have h2 := high m G.count F.dim 2
  refine (ifNil_runs (T := 20*p+23+T) ?_).mono (by omega)
  split
  · rename_i he
    exact (hn (fun h => ((hit_iff hp i).mp h).1 he)).mono (by omega)
  · rename_i he
    refine (ifZero_runs (T := 20*p+14+T) (hr.1.blocks i) ?_).mono (by omega)
    split
    · rename_i ht
      refine (ifPrefixZero_runs (T := T) (r := 2*i.val+1) (by omega) (by omega)
        ((inj m G.count F.dim).ne (show (1:ℕ) ≠ 2 by decide))
        (hr.2.1 1) (hr.2.1 2) ?_).mono (by omega)
      split
      · rename_i hv; exact hy ((hit_iff hp i).mpr ⟨he,ht,hv⟩)
      · rename_i hv; exact hn fun h => hv ((hit_iff hp i).mp h).2.2
    · rename_i ht
      exact (hn fun h => ht ((hit_iff hp i).mp h).2.1).mono (by omega)

/-- Short circuit at the first crossing. Only the empty branch contains the remaining scan. -/
def scan {d : ℕ} (m J : ℕ) (yes no : Cmd) : List (Fin d) → Cmd
  | [] => no
  | i :: is =>
    let r := slot m J d 0
    testAxis m J d i.val (.push r true) .skip ;;
      ifNil r (scan m J yes no is) (.pop r ;; yes)

theorem scan_runs (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ)
    (is : List (Fin F.dim)) {yes no : Cmd} {T : ℕ}
    (hy : (∃ i ∈ is, hit W j t p u i) → Runs yes σ T τ)
    (hn : (¬∃ i ∈ is, hit W j t p u i) → Runs no σ T τ) :
    Runs (scan m G.count yes no is) σ (is.length*(20*p+27)+T) τ := by
  classical
  induction is with
  | nil => simpa [scan] using hn (by simp)
  | cons i is ih =>
    let r := slot m G.count F.dim 0
    have he : σ r = [] := hr.2.1 0
    rw [scan,List.length_cons,Nat.succ_mul]
    by_cases hi : hit W j t p u i
    · have ha := testAxis_runs hp hr i (yes := .push r true) (no := .skip)
        (fun _ => Runs.push) (fun h => False.elim (h hi))
      rw [he] at ha
      have hb := Runs.pop (σ := update σ r [true]) (r := r)
      rw [update_self,List.tail_cons,update_idem,← he,update_eq_self,he] at hb
      refine (ha.seq (ifNil_runs (T := 1+T) ?_)).mono (by omega)
      rw [update_self,ite_eq_right (by simp)]
      exact hb.seq (hy ⟨i,List.mem_cons_self,hi⟩)
    · have ha := testAxis_runs hp hr i (yes := .push r true) (no := .skip)
        (fun h => False.elim (hi h)) (fun _ => Runs.skip)
      have hb := ih (fun ⟨k,hk,h⟩ => hy ⟨k,List.mem_cons_of_mem _ hk,h⟩)
        (fun h => hn (by simpa [hi] using h))
      refine (ha.seq (ifNil_runs (T := is.length*(20*p+27)+T) ?_)).mono (by omega)
      rw [he,ite_eq_left rfl]
      exact hb

theorem scan_budget (d J p : ℕ) :
    d*(20*p+27) + probeCost J p ≤ (d+1)*probeCost J p := by
  rw [Nat.succ_mul d]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have h (K T : ℕ) : 20*p+27 ≤ chargeFor K J p T := by
    unfold chargeFor
    rw [Nat.succ_mul K]
    omega
  exact h _ _

/-- Append an extremal suffix of the unread length without inspecting its digits. -/
def extendBits (c r : ℕ) (v : Bool) : Cmd := .loop c (.pop c ;; .push r v)

theorem extendBits_runs (v : Bool) (σ : Cmd.Store) (c r : ℕ) (hne : r ≠ c) :
    Cmd.Runs (extendBits c r v) σ (3*(σ c).length+1)
      (Function.update (Function.update σ c []) r
        (List.replicate (σ c).length v ++ σ r)) := by
  generalize h : σ c = xs
  induction xs generalizing σ with
  | nil =>
    have he : Function.update σ c [] = σ := by rw [← h, Function.update_eq_self]
    simp only [List.length_nil,List.replicate_zero,List.nil_append,he,
      Function.update_eq_self,Nat.mul_zero,Nat.zero_add]
    exact Cmd.Runs.done h
  | cons b bs ih =>
    have body := (Cmd.Runs.pop (σ := σ) (r := c)).seq (Cmd.Runs.push (r := r) (a := v))
    rw [h,List.tail_cons,Function.update_of_ne hne] at body
    have sub := ih (Function.update (Function.update σ c bs) r (v :: σ r))
      (by simp [hne.symm])
    apply ((Cmd.Runs.again (by simp [h]) body sub).mono ?_).congr
    · funext i
      by_cases hi : i = r
      · subst i
        simp only [Function.update_self,List.length_cons]
        rw [List.replicate_succ',List.append_assoc]
        rfl
      by_cases hj : i = c
      · subst i; simp [hne.symm]
      simp [hi,hj]
    · simp only [List.length_cons]; omega

theorem reverse_value (w : List Bool) :
    Decision.bitsToNat w.reverse = value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons,Decision.bitsToNat_append,ih]
    change value w * 2^1 + Decision.bitsToNat [b] = Nat.bit b (value w)
    cases b <;> simp [Nat.bit,Decision.bitsToNat] <;> omega

theorem suffix_value (v : Bool) (k : ℕ) :
    Decision.bitsToNat (List.replicate k v) = if v then 2^k-1 else 0 := by
  induction k with
  | zero => cases v <;> rfl
  | succ k ih =>
    rw [List.replicate_succ',Decision.bitsToNat_append,ih]
    have := Nat.two_pow_pos k
    cases v <;> simp [Decision.bitsToNat,pow_succ]
    omega

def endpoint (v : Bool) (block counter pref out tmp aux : ℕ) : Cmd :=
  copy block out tmp ;; (Cmd.pop out ;; Division.unpad out) ;;
    copy pref out tmp ;; copy counter tmp aux ;;
    extendBits tmp out v ;; AddressPack.pack tmp out

theorem endpoint_runs (v : Bool) {block counter pref out tmp aux n : ℕ}
    (hblock : σ block = intBits n)
    (ho : σ out = []) (ht : σ tmp = []) (ha : σ aux = [])
    (hbo : block ≠ out) (hbt : block ≠ tmp) (hpo : pref ≠ out) (hpt : pref ≠ tmp)
    (hco : counter ≠ out) (hct : counter ≠ tmp) (hca : counter ≠ aux)
    (hot : out ≠ tmp) (hoa : out ≠ aux) (hta : tmp ≠ aux) :
    let w := List.replicate (σ counter).length v ++ (σ pref ++ n.bits)
    Runs (endpoint v block counter pref out tmp aux) σ
      (21*((σ counter).length + (σ pref).length + n.size + 2))
      (update σ out (intBits (Decision.bitsToNat w.reverse))) := by
  intro w
  have h1 := copy_runs hbo hbt hot σ ht
  rw [ho,List.append_nil,hblock] at h1
  have h2 := strip_runs (σ := update σ out (intBits n)) (r := out) (a := n) (update_self _ _ _)
  rw [update_idem] at h2
  have h3 := copy_runs hpo hpt hot (update σ out n.bits) (by simp [hot.symm,ht])
  rw [update_of_ne hpo,update_self,update_idem] at h3
  let ρ := update σ out (σ pref ++ n.bits)
  have h4 := copy_runs hct hca hta ρ (by simp [ρ,hoa.symm,ha])
  have hρ : ρ tmp = [] := by simp [ρ,hot.symm,ht]
  rw [hρ,List.append_nil,show ρ counter = σ counter from update_of_ne hco _ _] at h4
  have h5 := extendBits_runs v (update ρ tmp (σ counter)) tmp out hot
  rw [update_self,update_idem,update_of_ne hot] at h5
  have he : update ρ tmp [] = ρ := by rw [← hρ,update_eq_self]
  rw [he,show ρ out = σ pref ++ n.bits from update_self _ _ _] at h5
  unfold ρ at h5
  rw [update_idem] at h5
  have h6 := AddressPack.pack_runs (update σ out w) tmp out hot.symm (by simp [hot.symm,ht])
  rw [update_self,update_idem] at h6
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono ?_
  simp only [w,List.length_append,List.length_replicate,Nat.size_eq_bits_len,
    length_intBits,Int.natAbs_natCast]
  omega

noncomputable def edge (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ)
    (u : List Bool) (x : Fin F.dim × Bool) :=
  let a := Decision.decodePref W j p u
  if x.2 then Decision.boxHigh W j t p a x.1 else Decision.boxLow W j t p a x.1

theorem edge_value (hp : PrefixState W j p u σ) (i : Fin F.dim) (v : Bool) :
    Decision.bitsToNat (List.replicate (σ (2*i.val)).length v ++
      (σ (2*i.val+1) ++ (t i).bits)).reverse = edge W j t p u (i,v) := by
  have hl : (σ (2*i.val+1)).length = min (W.exponent j i) p := by
    rw [hp.2.2.2,List.length_reverse,Decision.extract_length _ hp.1.symm,
      Decision.decisionSchedule_count_some]
  have hv : Decision.bitsToNat (σ (2*i.val+1)).reverse = Decision.decodePref W j p u i := by
    rw [hp.2.2.2,List.reverse_reverse,Decision.decodePref,← hp.1,List.take_length]
  rw [List.reverse_append,List.reverse_append,List.reverse_replicate,Decision.bitsToNat_append,
    Decision.bitsToNat_append,reverse_value,value_bits,hv,List.length_reverse,hl,
    List.length_replicate,hp.2.1,suffix_value,add_mul,mul_assoc,← pow_add,
    show min (W.exponent j i) p + (W.exponent j i-p) = W.exponent j i by omega,
    mul_comm (t i)]
  cases v <;> simp [edge,Decision.boxHigh,Decision.boxLow,Widths.tuple,Widths.n,add_assoc]

def edgeSlot {d : ℕ} (m J : ℕ) (x : Fin d × Bool) :=
  slot m J d (4 + 2*x.1.val + x.2.toNat)

theorem edgeSlot_inj (m J d : ℕ) : Injective (edgeSlot (d := d) m J) := by
  rintro ⟨i,v⟩ ⟨k,w⟩ he
  have h := inj m J d he
  cases v <;> cases w <;> simp at h ⊢ <;> omega

def edges {d : ℕ} (m J : ℕ) : List (Fin d × Bool) → Cmd
  | [] => .skip
  | x :: xs => edges m J xs ;;
      endpoint x.2 (blockReg J d x.1.val) (2*x.1.val) (2*x.1.val+1)
        (edgeSlot m J x) (slot m J d 0) (slot m J d 1)

def placed (m J : ℕ) {d : ℕ} (f : Fin d × Bool → ℕ) (σ : Store) :
    List (Fin d × Bool) → Store
  | [] => σ
  | x :: xs => update (placed m J f σ xs) (edgeSlot m J x) (intBits (f x))

theorem placed_out {d : ℕ} (m J : ℕ) (f : Fin d × Bool → ℕ) (σ : Store)
    (xs : List (Fin d × Bool)) (r : ℕ) (h : ∀ x ∈ xs, r ≠ edgeSlot m J x) :
    placed m J f σ xs r = σ r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [placed,update_of_ne (h x List.mem_cons_self),ih (fun k hk => h k (by simp [hk]))]

theorem placed_in {d : ℕ} (m J : ℕ) (f : Fin d × Bool → ℕ) (σ : Store)
    (xs : List (Fin d × Bool)) (x : Fin d × Bool) (hx : x ∈ xs) :
    placed m J f σ xs (edgeSlot m J x) = intBits (f x) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [placed]
    by_cases he : x = y
    · subst y; rw [update_self]
    · rw [update_of_ne ((edgeSlot_inj m J d).ne he),ih (by simpa [he] using hx)]

def edgeCost (W : Widths G) (j : Fin G.count) (t : Point F.dim)
    (x : Fin F.dim × Bool) := 21*(W.exponent j x.1 + (t x.1).size + 2)

theorem block_ne (m J d i k : ℕ) : blockReg J d i ≠ slot m J d k := by
  unfold blockReg slot Setup.cell Setup.work
  rw [add_assoc (Setup.base J d)]
  intro h
  have := Nat.add_left_cancel h
  omega

theorem edges_runs (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ)
    (xs : List (Fin F.dim × Bool)) (hd : xs.Nodup) :
    Runs (edges m G.count xs) σ (xs.map (edgeCost W j t)).sum
      (placed m G.count (edge W j t p u) σ xs) := by
  induction xs with
  | nil => exact Runs.skip
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    let J := G.count
    let d := F.dim
    let ρ := placed m J (edge W j t p u) σ xs
    have hlow (r : ℕ) (h : r < 2*F.dim) : ρ r = σ r := by
      exact placed_out _ _ _ _ _ _ fun k _ => by
        unfold edgeSlot
        have := high m J F.dim (4+2*k.1.val+k.2.toNat)
        omega
    have hfree (k : ℕ) (hk : k < 2) : ρ (slot m J d k) = [] := by
      refine (placed_out _ _ _ _ _ _ ?_).trans (hr.2.1 k)
      intro z _
      exact (inj _ _ _).ne (by omega)
    have hb : ρ (blockReg J d x.1.val) = intBits (t x.1) := by
      refine (placed_out _ _ _ _ _ _ ?_).trans (hr.1.blocks x.1)
      intro z _
      exact block_ne _ _ _ _ _
    have ho : ρ (edgeSlot m J x) = [] := by
      refine (placed_out _ _ _ _ _ _ ?_).trans (hr.2.1 _)
      exact fun z hz => (edgeSlot_inj _ _ _).ne (fun h => hx (h.symm ▸ hz))
    have h0 := high m J F.dim 0
    have h1 := high m J F.dim 1
    have he : 2*F.dim+2 < edgeSlot m J x := high _ _ _ _
    have h := endpoint_runs x.2 (counter := 2*x.1.val) (pref := 2*x.1.val+1)
      hb ho (hfree 0 (by decide)) (hfree 1 (by decide))
      (block_ne _ _ _ _ _)
      (block_ne _ _ _ _ _)
      (by omega) (by unfold d; omega) (by omega) (by unfold d; omega) (by unfold d; omega)
      ((inj _ _ _).ne (by omega)) ((inj _ _ _).ne (by omega)) ((inj _ _ _).ne (by decide))
    dsimp only at h
    rw [hlow _ (by omega),hlow _ (by omega),edge_value hp] at h
    have hl : (σ (2*x.1.val+1)).length = min (W.exponent j x.1) p := by
      rw [hp.2.2.2,List.length_reverse,Decision.extract_length _ hp.1.symm,
        Decision.decisionSchedule_count_some]
    rw [hp.2.1,hl,show W.exponent j x.1-p + min (W.exponent j x.1) p =
      W.exponent j x.1 by omega] at h
    rw [edges,placed,List.map_cons,List.sum_cons,add_comm (edgeCost W j t x)]
    exact (ih hd).seq h

def edgeList (d : ℕ) := (List.finRange d).product [false,true]

theorem edgeList_all {d : ℕ} (x : Fin d × Bool) : x ∈ edgeList d := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [edgeList]

noncomputable def edgeTime (W : Widths G) (j : Fin G.count) (t : Point F.dim) :=
  ∑ i, 42*(W.exponent j i + (t i).size + 2)

noncomputable def edgeFrame (W : Widths G) (j : Fin G.count) (t : Point F.dim) (p : ℕ) (u : List Bool)
    (σ : Store) := placed m G.count (edge W j t p u) σ (edgeList F.dim)

theorem edgeFrame_get (i : Fin F.dim) (v : Bool) :
    edgeFrame W j t p u σ (edgeSlot m G.count (i,v)) =
      intBits (edge W j t p u (i,v)) :=
  placed_in _ _ _ _ _ _ (edgeList_all _)

theorem edgeTime_eq (W : Widths G) (j : Fin G.count) (t : Point F.dim) :
    ((edgeList F.dim).map (edgeCost W j t)).sum = edgeTime W j t := by
  have hd : (edgeList F.dim).Nodup := (List.nodup_finRange _).product (by decide)
  have hall : (edgeList F.dim).toFinset = Finset.univ := by
    ext x; simp [edgeList_all]
  rw [← List.sum_toFinset _ hd,hall,Fintype.sum_prod_type]
  have he (i : Fin F.dim) : (∑ v, edgeCost W j t (i,v)) =
      42*(W.exponent j i + (t i).size + 2) := by
    rw [Fintype.sum_bool]
    unfold edgeCost
    dsimp
    omega
  simp_rw [he]
  rfl

theorem all_edges_runs (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ) :
    Runs (edges m G.count (edgeList F.dim)) σ (edgeTime W j t) (edgeFrame W j t p u σ) := by
  rw [← edgeTime_eq]
  exact edges_runs hp hr _ ((List.nodup_finRange _).product (by decide))

theorem edgeTime_le (T : FanFamily A) (F : Face A b) (hy : IsMode A w b y)
    (j : Fin (T.fan F).count) (t : Point F.dim) :
    edgeTime (T.widths w F y) j t ≤
      42*(F.dim*(Ray.multExp T.entry + inputLength b + 2) + ∑ i, t i) := by
  calc
    _ ≤ ∑ i, 42*((Ray.multExp T.entry + inputLength b + 2) + t i) := by
      apply Finset.sum_le_sum
      intro i _
      have ht : (t i).size ≤ t i := Nat.size_le.mpr Nat.lt_two_pow_self
      have he := exponent_le T F hy j i
      omega
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp

/-- The remaining program is only entered when no axis crosses zero. -/
def Interior (oracle : Corner W → IntervalResult) (y : Point m) (core : Cmd) : Prop :=
  ∀ j t p (hp : 1 ≤ p) u σ, PrefixState W j p u σ → Ready W y j t p σ →
    (¬∃ i, hit W j t p u i) →
    let pref := Decision.decodePref W j p u
    let l := Decision.boxLow W j t p pref
    let h := Decision.boxHigh W j t p pref
    ∃ (μ : ℕ) (lo hi : ℤ), 0 < μ ∧ μ ≤ G.count ∧ len lo ≤ p+8 ∧ len hi ≤ p+8 ∧
      Decision.boxInterval oracle j p hp l h =
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) ∧
      Runs core σ (Decision.stepsOfWord oracle j t p hp u +
        ((F.dim+1)*probeCost G.count p - F.dim*(20*p+27)))
        (graft (slot m G.count F.dim) (args μ lo hi) σ)

/-- A fixed fan supplies a finite table indexed by the zero pattern.
Only one path of the table is visited in a trial. -/
noncomputable def patternCmd (G : Fan F) (j : Fin G.count) :
    List (Fin F.dim) → Point F.dim → Cmd
  | [], k => pushList (slot m G.count F.dim 1)
      (intBits (G.multiplicity (G.displacement j k)))
  | i :: is, k => ifZero (edgeSlot m G.count (i,false))
      (patternCmd G j is (update k i 0)) (patternCmd G j is (update k i 1))

theorem pattern_runs (hg : G.PatternRule) (j : Fin G.count) (l : Point F.dim)
    (hl : ∀ i, σ (edgeSlot m G.count (i,false)) = intBits (l i))
    (ho : σ (slot m G.count F.dim 1) = [])
    (is : List (Fin F.dim)) (k : Point F.dim) (hk : ∀ i, i ∉ is → (k i = 0 ↔ l i = 0)) :
    Runs (patternCmd G j is k) σ (9*is.length + G.count + 2)
      (update σ (slot m G.count F.dim 1) (intBits (G.multiplicity (G.displacement j l)))) := by
  classical
  induction is generalizing k with
  | nil =>
    let μ := G.multiplicity (G.displacement j l)
    have hu : μ ≤ G.count := by
      unfold μ Fan.multiplicity
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hs : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [patternCmd,G.multiplicity_pattern hg j k l (fun i => hk i (by simp))]
    have hw := pushList_runs (slot m G.count F.dim 1) (intBits μ) σ
    rw [ho,List.append_nil] at hw
    exact hw.mono (by rw [length_intBits,Int.natAbs_natCast]; omega)
  | cons i is ih =>
    rw [patternCmd,List.length_cons]
    refine (ifZero_runs (T := 9*is.length + G.count + 2) (hl i) ?_).mono (by omega)
    split
    · rename_i hi
      apply ih
      intro r hr
      by_cases he : r = i
      · subst r; simp [hi]
      rw [update_of_ne he]
      exact hk r (by simp [he,hr])
    · rename_i hi
      apply ih
      intro r hr
      by_cases he : r = i
      · subst r; simp [hi]
      rw [update_of_ne he]
      exact hk r (by simp [he,hr])

noncomputable def multiplicityCmd (G : Fan F) : Cmd :=
  copy (Setup.base G.count F.dim) (slot m G.count F.dim 0) (slot m G.count F.dim 1) ;;
  Setup.pick (slot m G.count F.dim 0) ((List.finRange G.count).map fun j =>
    patternCmd G j (List.finRange F.dim) 0)

def multiplicityTime (J d : ℕ) := 12*J + 9*d + 4

noncomputable def cornerFrame (W : Widths G) (j : Fin G.count) (t : Point F.dim)
    (p : ℕ) (u : List Bool) (σ : Store) :=
  let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
  update (edgeFrame W j t p u σ) (slot m G.count F.dim 1)
    (intBits (G.multiplicity (G.displacement j l)))

theorem multiplicity_runs (hg : G.PatternRule) (hr : Ready W y j t p σ) :
    Runs (multiplicityCmd G) (edgeFrame W j t p u σ) (multiplicityTime G.count F.dim)
      (cornerFrame W j t p u σ) := by
  let ρ := edgeFrame W j t p u σ
  let r := slot m G.count F.dim 0
  let a := Setup.base G.count F.dim
  let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
  have hfree (k : ℕ) (hk : k < 2) : ρ (slot m G.count F.dim k) = [] := by
    refine (placed_out _ _ _ _ _ _ ?_).trans (hr.2.1 k)
    exact fun _ _ => (inj _ _ _).ne (by omega)
  have ha (k : ℕ) : a ≠ slot m G.count F.dim k := by
    unfold a slot Setup.cell Setup.work
    omega
  have hj : ρ a = Choice.unary j.val := by
    refine (placed_out _ _ _ _ _ _ ?_).trans hr.1.label
    exact fun _ _ => ha _
  have hc := copy_runs (ha 0) (ha 1) ((inj _ _ _).ne (by decide)) ρ (hfree 1 (by decide))
  rw [hj,hfree 0 (by decide),List.append_nil,Choice.length_unary] at hc
  have ht := pattern_runs (σ := ρ) hg j l
    (fun i => edgeFrame_get (W := W) (j := j) (t := t) (p := p) (u := u) (σ := σ) i false)
    (hfree 1 (by decide)) (List.finRange F.dim) 0 (by simp)
  let cs := (List.finRange G.count).map fun k => patternCmd G k (List.finRange F.dim) 0
  have hp := Setup.pick_runs ρ (r := r) (hfree 0 (by decide)) cs j.val (by simp [cs])
    (T := 9*F.dim + G.count + 2) (τ := cornerFrame W j t p u σ)
    (by simpa [cs,cornerFrame,l,ρ] using ht)
  exact (hc.seq hp).mono (by unfold multiplicityTime; omega)

theorem cornerFrame_get (i : Fin F.dim) (v : Bool) :
    cornerFrame W j t p u σ (edgeSlot m G.count (i,v)) =
      intBits (edge W j t p u (i,v)) := by
  unfold cornerFrame
  have hn : edgeSlot m G.count (i,v) ≠ slot m G.count F.dim 1 := (inj _ _ _).ne (by omega)
  rw [update_of_ne hn,edgeFrame_get]

theorem edge_size (hp : PrefixState W j p u σ) (t : Point F.dim) (x : Fin F.dim × Bool) :
    (edge W j t p u x).size ≤ W.exponent j x.1 + (t x.1).size := by
  obtain ⟨i,v⟩ := x
  rw [← edge_value hp i v]
  apply Nat.size_le.mpr
  apply lt_of_lt_of_le (Decision.bitsToNat_lt _)
  apply Nat.pow_le_pow_right (by decide)
  simp only [List.length_reverse,List.length_append,List.length_replicate,
    Nat.size_eq_bits_len,hp.2.1,hp.2.2.2]
  rw [Decision.extract_length _ hp.1.symm,Decision.decisionSchedule_count_some]
  omega

def eraseEdges {d : ℕ} (m J : ℕ) : List (Fin d × Bool) → Cmd
  | [] => .skip
  | x :: xs => clear (edgeSlot m J x) ;; eraseEdges m J xs

theorem eraseEdges_runs (hp : PrefixState W j p u σ) (t : Point F.dim)
    (ρ : Store) (hρ : ∀ x : Fin F.dim × Bool, ρ (edgeSlot m G.count x) = [])
    (xs : List (Fin F.dim × Bool)) (hd : xs.Nodup) :
    Runs (eraseEdges m G.count xs) (placed m G.count (edge W j t p u) ρ xs)
      (xs.map (edgeCost W j t)).sum ρ := by
  induction xs with
  | nil => exact Runs.skip
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    let a := edgeSlot m G.count x
    let τ := placed m G.count (edge W j t p u) ρ xs
    have ha : τ a = [] := by
      refine (placed_out _ _ _ _ _ _ ?_).trans (hρ x)
      exact fun z hz => (edgeSlot_inj _ _ _).ne (fun h => hx (h.symm ▸ hz))
    have he := clear_runs a (update τ a (intBits (edge W j t p u x)))
    rw [update_self,update_idem,← ha,update_eq_self] at he
    have hb : 2*(intBits (edge W j t p u x)).length+1 ≤ edgeCost W j t x := by
      rw [length_intBits,Int.natAbs_natCast,edgeCost]
      have := edge_size hp t x
      omega
    rw [eraseEdges,placed,List.map_cons,List.sum_cons]
    exact (he.mono hb).seq (ih hd)

/-- The remaining calculation starts with both corners present. Its time bound
includes the preceding writes, so the two programs cannot spend the same steps. -/
def OnEdges (oracle : Corner W → IntervalResult) (y : Point m) (calcCmd : Cmd) : Prop :=
  ∀ j t p (hp : 1 ≤ p) u σ, PrefixState W j p u σ → Ready W y j t p σ →
    (¬∃ i, hit W j t p u i) →
    let pref := Decision.decodePref W j p u
    let l := Decision.boxLow W j t p pref
    let h := Decision.boxHigh W j t p pref
    let μ := G.multiplicity (G.displacement j l)
    ∃ (lo hi : ℤ) (T : ℕ),
      (oracle ⟨j,h,p,hp⟩).lo = (lo : ℚ) / 2 ^ Exp.gridPrec p ∧
      (oracle ⟨j,l,p,hp⟩).hi = (hi : ℚ) / 2 ^ Exp.gridPrec p ∧
      Runs calcCmd (edgeFrame W j t p u σ) T (graft (slot m G.count F.dim) (args μ lo hi) σ) ∧
      edgeTime W j t + T ≤ Decision.stepsOfWord oracle j t p hp u +
        ((F.dim+1)*probeCost G.count p - F.dim*(20*p+27))

theorem frame_update {r : ℕ} (hr : r < 4) (bs : List Bool) :
    edgeFrame W j t p u (update σ (slot m G.count F.dim r) bs) =
      update (edgeFrame W j t p u σ) (slot m G.count F.dim r) bs := by
  unfold edgeFrame
  generalize edgeList F.dim = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [placed,placed,ih]
    have hn : slot m G.count F.dim r ≠ edgeSlot m G.count x := (inj _ _ _).ne (by omega)
    funext i
    by_cases hi : i = slot m G.count F.dim r
    · subst i; simp [hn]
    · simp [update_apply,hi]

theorem pair_output (hr : Ready W y j t p σ) (lo hi : ℤ) :
    let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
    let μ := G.multiplicity (G.displacement j l)
    edgeFrame W j t p u (graft (slot m G.count F.dim) (args μ lo hi) σ) =
      update (update (cornerFrame W j t p u σ) (slot m G.count F.dim 2) (intBits lo))
        (slot m G.count F.dim 3) (intBits hi) := by
  intro l μ
  have ha : args μ lo hi =
      update (update (update empty 1 (intBits μ)) 2 (intBits lo)) 3 (intBits hi) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp [args,frame,empty]
  rw [ha,graft_update (inj _ _ _),graft_update (inj _ _ _),graft_update (inj _ _ _),
    restore _ _ _ _ hr.2.1,frame_update (r := 3) (by decide),frame_update (r := 2) (by decide),
    frame_update (r := 1) (by decide)]
  rfl

/-- The corner routine reads both endpoints and writes just two grid numerators.
The label, multiplicity and endpoint stacks survive the call. -/
def PairRuns (oracle : Corner W → IntervalResult) (y : Point m) (pair : Cmd) : Prop :=
  ∀ j t p (hp : 1 ≤ p) u σ, PrefixState W j p u σ → Ready W y j t p σ →
    (¬∃ i, hit W j t p u i) →
    let pref := Decision.decodePref W j p u
    let l := Decision.boxLow W j t p pref
    let h := Decision.boxHigh W j t p pref
    let μ := G.multiplicity (G.displacement j l)
    ∃ (lo hi : ℤ) (T : ℕ),
      (oracle ⟨j,h,p,hp⟩).lo = (lo : ℚ) / 2 ^ Exp.gridPrec p ∧
      (oracle ⟨j,l,p,hp⟩).hi = (hi : ℚ) / 2 ^ Exp.gridPrec p ∧
      Runs pair (cornerFrame W j t p u σ) T
        (edgeFrame W j t p u (graft (slot m G.count F.dim) (args μ lo hi) σ)) ∧
      edgeTime W j t + (multiplicityTime G.count F.dim + (T + edgeTime W j t)) ≤
        Decision.stepsOfWord oracle j t p hp u +
        ((F.dim+1)*probeCost G.count p - F.dim*(20*p+27))

noncomputable def calculate (G : Fan F) (pair : Cmd) :=
  multiplicityCmd G ;; pair ;; eraseEdges m G.count (edgeList F.dim)

theorem eraseFrame_runs (hp : PrefixState W j p u σ) (t : Point F.dim)
    (μ : ℕ) (lo hi : ℤ) :
    let ρ := graft (slot m G.count F.dim) (args μ lo hi) σ
    Runs (eraseEdges m G.count (edgeList F.dim)) (edgeFrame W j t p u ρ)
      (edgeTime W j t) ρ := by
  intro ρ
  have hf (x : Fin F.dim × Bool) : ρ (edgeSlot m G.count x) = [] := by
    unfold ρ edgeSlot
    rw [graft_apply (inj _ _ _)]
    simp [args,frame,update_of_ne,
      show ¬ 4+2*x.1.val+x.2.toNat < 4 by omega]
  rw [← edgeTime_eq]
  exact eraseEdges_runs hp t ρ hf _ ((List.nodup_finRange _).product (by decide))

theorem onEdges {oracle : Corner W → IntervalResult} {pair : Cmd}
    (hg : G.PatternRule) (hc : PairRuns oracle y pair) :
    OnEdges oracle y (calculate G pair) := by
  intro j t p hp u σ hpre hr hx pref l h μ
  obtain ⟨lo,hi,T,hlo,hhi,he,ht⟩ := hc j t p hp u σ hpre hr hx
  exact ⟨lo,hi,_,hlo,hhi,(multiplicity_runs hg hr).seq
    (he.seq (eraseFrame_runs hpre t μ lo hi)),ht⟩

/-- A separate charge for one pass over the endpoints and the fixed pattern table. -/
noncomputable def allowance (T : FanFamily A) (L K : ℕ) :=
  42*(m*(Ray.multExp T.entry + L + 2) + K) + multiplicityTime T.labels m

noncomputable def factor (T : FanFamily A) :=
  42*(m*(Ray.multExp T.entry + 3) + 1) + multiplicityTime T.labels m

theorem allowance_le (T : FanFamily A) (L K p : ℕ) :
    allowance T L K ≤ factor T * (L + (p + K + 2)) := by
  let n := L + (p + K + 2)
  have hn : 1 ≤ n := by unfold n; omega
  have h : Ray.multExp T.entry + L + 2 ≤ (Ray.multExp T.entry + 3)*n := by
    have he := Nat.mul_le_mul_left (Ray.multExp T.entry) hn
    rw [Nat.mul_one] at he
    rw [add_mul]
    unfold n at *
    omega
  have ht := Nat.mul_le_mul_left (multiplicityTime T.labels m) hn
  rw [Nat.mul_one] at ht
  unfold allowance factor
  change _ ≤ _ * n
  rw [add_mul,mul_assoc 42,add_mul,mul_assoc m,one_mul]
  have := Nat.mul_le_mul_left m h
  have hk : K ≤ n := by unfold n; omega
  omega

noncomputable def account (T : FanFamily A) (oracle : Corner W → IntervalResult)
    (c : Corner W) : IntervalResult :=
  { oracle c with steps := (oracle c).steps + allowance T (inputLength b) c.K }

noncomputable def accountBudget (T : FanFamily A) (B : Budget) :=
  B.join (Budget.unit.scale (factor T) (by unfold factor; positivity))

theorem account_spec (T : FanFamily A) {B : Budget} {deg : ℕ}
    (hs : ∀ c : Corner W, CornerSpec w y B deg c (oracle c)) (c : Corner W) :
    CornerSpec w y (accountBudget T B) deg c (account T oracle c) := by
  obtain ⟨a,b₁,b₂,e,f,g,h⟩ := hs c
  refine ⟨a,b₁,b₂,e,f,g,?_⟩
  let v := c.p + c.K + 2
  let n := inputLength b + v
  have hv : (1 : ℝ) ≤ (v : ℝ)^deg := one_le_pow₀ (by unfold v; norm_cast; omega)
  have he : (allowance T (inputLength b) c.K : ℝ) ≤ (factor T : ℝ) * n := by
    exact_mod_cast allowance_le T (inputLength b) c.K c.p
  rw [show (account T oracle c).steps = (oracle c).steps + allowance T (inputLength b) c.K from rfl, Nat.cast_add]
  change (↑(oracle c).steps + ↑(allowance T (inputLength b) c.K) : ℝ) ≤
    (v:ℝ)^deg * (accountBudget T B).soft n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Budget.soft_add_le B _ n) (by positivity))
  rw [mul_add,Budget.soft_scale,Budget.soft_unit]
  exact add_le_add h (he.trans (le_mul_of_one_le_left (by positivity) hv))

/-- Each corner call is responsible only for its own grid numerator and cost.
The second call starts on the actual store left by the first one. -/
def Calls (oracle : Corner W → IntervalResult) (y : Point m) (upper lower : Cmd) : Prop :=
  ∀ j t p (hp : 1 ≤ p) u σ, PrefixState W j p u σ → Ready W y j t p σ →
    (¬∃ i, hit W j t p u i) →
    let pref := Decision.decodePref W j p u
    let l : Corner W := ⟨j, Decision.boxLow W j t p pref,p,hp⟩
    let h : Corner W := ⟨j, Decision.boxHigh W j t p pref,p,hp⟩
    let ρ := cornerFrame W j t p u σ
    ∃ lo hi : ℤ,
      (oracle h).lo = (lo : ℚ) / 2 ^ Exp.gridPrec p ∧
      (oracle l).hi = (hi : ℚ) / 2 ^ Exp.gridPrec p ∧
      let τ := update ρ (slot m G.count F.dim 2) (intBits lo)
      Runs upper ρ (oracle h).steps τ ∧
      Runs lower τ (oracle l).steps (update τ (slot m G.count F.dim 3) (intBits hi))

theorem calls_pair (T : FanFamily A) (F : Face A b) (hy : IsMode A w b y)
    {oracle : Corner (T.widths w F y) → IntervalResult} {upper lower : Cmd}
    (hc : Calls oracle y upper lower) :
    PairRuns (account T oracle) y (upper ;; lower) := by
  classical
  intro j t p hp u σ hs hr hx pref l h μ
  let W := T.widths w F y
  let cl : Corner W := ⟨j,l,p,hp⟩
  let ch : Corner W := ⟨j,h,p,hp⟩
  obtain ⟨lo,hi,hlo,hhi,hup,hdown⟩ := hc j t p hp u σ hs hr hx
  refine ⟨lo,hi,(oracle ch).steps + (oracle cl).steps,hlo,hhi,?_,?_⟩
  · rw [pair_output hr]
    exact hup.seq hdown
  · have hu : Decision.bitsAt W j p ≤ u.length := hs.1.symm.le
    have hkl : cl.K = ∑ i, t i := by
      unfold cl l pref
      rw [← boxAddress_low W j t p u hu]
      exact Widths.block_low _
    have hkh : ch.K = ∑ i, t i := by
      unfold ch h pref
      rw [← boxAddress_high W j t p u hu]
      exact Widths.block_high _
    have he : edgeTime W j t + multiplicityTime (T.fan F).count F.dim ≤
        allowance T (inputLength b) (∑ i, t i) := by
      unfold allowance
      refine Nat.add_le_add ((edgeTime_le T F hy j t).trans ?_) ?_
      · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ F.dim_le) _)
      · unfold multiplicityTime
        have := T.labels_le F
        have := F.dim_le
        omega
    have hn : ¬∃ i, l i = 0 ∧ 0 < h i := hx
    have hcost : Decision.stepsOfWord (account T oracle) j t p hp u =
        (account T oracle cl).steps + (account T oracle ch).steps := by
      change Decision.boxSteps _ _ _ _ l h = _
      rw [Decision.boxSteps,ite_eq_right hn]
    rw [hcost]
    simp only [account,hkl,hkh]
    unfold W at he
    omega

def coreCmd (m J d : ℕ) (calcCmd : Cmd) := edges m J (edgeList d) ;; calcCmd

theorem interior {oracle : Corner W → IntervalResult} {calcCmd : Cmd} {B : Budget} {deg : ℕ}
    (hs : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (hc : OnEdges oracle y calcCmd) : Interior oracle y (coreCmd m G.count F.dim calcCmd) := by
  classical
  intro j t p hp u σ hpre hr hx pref l h
  obtain ⟨lo,hi,T,hlo,hhi,he,ht⟩ := hc j t p hp u σ hpre hr hx
  let cl : Corner W := ⟨j,l,p,hp⟩
  let ch : Corner W := ⟨j,h,p,hp⟩
  change (oracle ch).lo = _ at hlo
  change (oracle cl).hi = _ at hhi
  have hle (c : Corner W) : (oracle c).lo ≤ (oracle c).hi := by
    exact_mod_cast (hs c).2.1.trans (hs c).2.2.1
  refine ⟨G.multiplicity (G.displacement j l),lo,hi,
    G.multiplicity_pos _ (G.displacement_kernel j l),?_,?_,?_,?_,
    ((all_edges_runs hpre hr).seq he).mono ht⟩
  · unfold Fan.multiplicity
    exact (Finset.card_filter_le _ _).trans (by simp)
  · apply grid_len <;> rw [← hlo]
    · exact (hs ch).1
    · exact (hle ch).trans (hs ch).2.2.2.1
  · apply grid_len <;> rw [← hhi]
    · exact (hs cl).1.trans (hle cl)
    · exact (hs cl).2.2.2.1
  · have hn : ¬∃ i, l i = 0 ∧ 0 < h i := hx
    rw [Decision.boxInterval,ite_eq_right hn,← hlo,← hhi]

def prepare (m J d : ℕ) (core : Cmd) :=
  scan m J (wide m J d) core (List.finRange d)

theorem prepares {oracle : Corner W → IntervalResult} {core : Cmd} (hc : Interior oracle y core) :
    Prepares oracle y (prepare m G.count F.dim core) := by
  classical
  intro j t p hp u σ hs hr pref l h
  have hb := scan_budget F.dim G.count p
  have he : (∃ i ∈ List.finRange F.dim, hit W j t p u i) ↔ ∃ i, hit W j t p u i := by simp
  by_cases hx : ∃ i, hit W j t p u i
  · refine ⟨1,0,2 ^ Exp.gridPrec p,by decide,Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) j.isLt),?_,?_,?_,?_⟩
    · simp [len]
    · rw [WidthCost.Expr.len_pow,Exp.gridPrec]
    · have hh : ∃ i, l i = 0 ∧ 0 < h i := hx
      rw [Decision.boxInterval,ite_eq_left hh]
      simp
    · have hl : (σ (2*F.dim)).length = p := by
        rw [hs.2.2.1,List.length_reverse,Decision.extract_length _ hs.1.symm,
          Decision.decisionSchedule_count_none]
      have hw := wide_runs hr.2.1 hl
      have hlower : 12*p+16 ≤ probeCost G.count p := by
        have haux (K T : ℕ) : 12*p+16 ≤ chargeFor K G.count p T := by
          unfold chargeFor; omega
        exact haux _ _
      refine (scan_runs hs hr (List.finRange F.dim) (fun _ => hw)
        (no := core) (fun hn => False.elim (hn (he.mpr hx)))).mono ?_
      rw [List.length_finRange]
      omega
  · obtain ⟨μ,lo,hi,hm,hj,hl,hh,hbox,hrun⟩ := hc j t p hp u σ hs hr hx
    refine ⟨μ,lo,hi,hm,hj,hl,hh,hbox,?_⟩
    refine (scan_runs hs hr (List.finRange F.dim) (yes := wide m G.count F.dim)
      (fun hy => False.elim (hx (he.mp hy))) (fun _ => hrun)).mono ?_
    rw [List.length_finRange]
    omega


end

def probe (m J d : ℕ) (prep : Cmd) := prep ;; evaluate m J d

theorem probe_runs {prep : Cmd} (h : Prepares oracle y prep) (j : Fin G.count) (t : Point F.dim) :
    ProbeRuns oracle j t (probe m G.count F.dim prep) (Ready W y j t) := by
  intro r u v σ ρ n hpre hready hv he
  obtain ⟨ρ',n',he',_,hp⟩ := hpre.step v hv
  obtain rfl := (he.unique he' (w := []) (w' := []) rfl).2.2.2
  have hr := ready_read hready he
  obtain ⟨μ,lo,hi,hm,hj,hl,hh,hbox,hprep⟩ := h j t (r+1) (Nat.succ_pos _) _ _ hp hr
  let f := Decision.stageOfWord oracle j t (r+1) (Nat.succ_pos _) (u ++ v)
  have hlen : (ρ (2*F.dim)).length = r+1 := by
    rw [hp.2.2.1,List.length_reverse,Decision.extract_length _ hp.1.symm,
      Decision.decisionSchedule_count_none]
  have hval : Decision.bitsToNat (ρ (2*F.dim)).reverse =
      Decision.decodeU W j (r+1) (u ++ v) := by
    rw [hp.2.2.1,List.reverse_reverse,Decision.decodeU,← hp.1,List.take_length]
  have hc := evaluate_runs (f := f) hr.2.1 hr.2.2.1 hr.2.2.2 hlen hm hj hl hh (by
    unfold f Decision.stageOfWord
    dsimp only
    rw [hval,hbox])
  refine ⟨_,(hprep.seq hc).mono ?_,reported_spec hp hr f⟩
  exact le_of_eq (Nat.add_assoc _ _ _)

theorem supplies {prep : Cmd} (h : Prepares oracle y prep) :
    ∀ j t (ρ : Store), ρ 0 = (labelCode G.count).enc j →
      ∃ ready, ready 0 (probeStart W y j t ρ) ∧
        ProbeRuns oracle j t (probe m G.count F.dim prep) ready ∧
        (∀ r σ, ready r σ → Kept W y j t σ) :=
  fun j t ρ hj => ⟨Ready W y j t,ready_start j t ρ hj,probe_runs h j t,fun _ _ h => h.1⟩

end Stage

noncomputable def arrangeCmd (G : Fan F) (K : ℕ) : Cmd :=
  .seq (AddressPack.axes F.dim) (Transfer.send G K)

def sweepFactor (K m d : ℕ) := 2*(K+1) + 20*nIn m d

theorem arrangeCmd_spec {load probe : Cmd} {K L : ℕ} {size : Fin G.count → Point F.dim → ℕ}
    (hk : nIn m F.dim + 3 ≤ K) (hw : ∀ j i, W.exponent j i ≤ L)
    (hregs : ∀ i ∈ (throughFill G.count F.dim load probe).regs, i < K)
    (hzero : ∀ i, K ≤ i →
      Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) i = [])
    (hsize : ∀ j t i, (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) i).length ≤ size j t)
    (hrec : ∀ j t (a : W.Address j) x,
      x ∈ recInputs y t (fun i => a i) (fun i => W.n j i) (rays G j) →
      (intBits x).length ≤ size j t) :
    Arranges W oracle y load probe (arrangeCmd G K)
      (fun j t => F.dim*(9*L+5) + (Transfer.cost K (nIn m F.dim) (size j t) + 2*G.count))
      (sweepFactor K m F.dim) := by
  refine arrange_after_pack (transfer := Transfer.send G K)
    (cost := fun j t => Transfer.cost K (nIn m F.dim) (size j t) + 2*G.count) hw ?_
  intro u n τ p a he _ _ keep ha
  let σ := AddressPack.packed τ F.dim
  have upper (r : ℕ) (hr : 2*F.dim ≤ r) : σ r = τ r :=
    AddressPack.outside _ _ _ (by intros; omega)
  have clean (r : ℕ) (hr : K ≤ r) : σ r = [] := by
    have hdim : 2*F.dim ≤ K := by unfold nIn at hk; omega
    rw [upper _ (by omega),he.frame r (fun h => (Nat.not_lt_of_ge hr) (hregs _ h)),hzero _ hr]
  have valid (r : ℕ) (x : ℤ) (h : σ r = intBits x) : Transfer.Valid K σ (.inl r) x := by
    refine ⟨?_,h⟩
    by_contra! hn
    rw [clean _ hn] at h
    simp [intBits] at h
  have height : ∀ r, (σ r).length ≤ size p.j p.t + n := by
    intro r
    by_cases h : ∃ i < F.dim, r = 2*i+1
    · obtain ⟨i,hi,rfl⟩ := h
      let k : Fin F.dim := ⟨i,hi⟩
      have hm : ((a k).val : ℤ) ∈ recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays G p.j) := by
        simp only [recInputs,List.mem_append,List.mem_ofFn]
        exact .inr (.inr (.inl ⟨k,rfl⟩))
      exact ((congrArg List.length (ha k).2).le.trans (hrec p.j p.t a _ hm)).trans (Nat.le_add_right _ _)
    · rw [show σ r = τ r from AddressPack.outside _ _ _ (by push Not at h; exact h)]
      exact (he.length_le r).trans (Nat.add_le_add_right (hsize p.j p.t r) _)
  have hsend := Transfer.send_runs K (size p.j p.t+n) p.j p.t (fun i => a i) σ hk
    ((upper _ (by unfold Setup.base; omega)).trans keep.label)
    (fun i => valid _ _ ((upper _ (by unfold Setup.cell Setup.work Setup.base; omega)).trans (keep.mode i)))
    (fun i => valid _ _ ((upper _ (by unfold Setup.work Setup.base; omega)).trans (keep.blocks i)))
    (fun i => valid _ _ (ha i).2)
    (fun i => valid _ _ ((upper _ (by unfold Setup.slot; omega)).trans (keep.widths i)))
    height (fun x hx => (hrec p.j p.t a x hx).trans (Nat.le_add_right _ _)) clean
  exact hsend.mono (by unfold Transfer.cost sweepFactor; exact le_of_eq (by ring))

/-- One program for both outcomes. The factor three covers clearing register zero
on rejection, whose initial contents are empty. -/
theorem trialCmd_exec (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    {extra : ℕ} {load probe arrange : Cmd} {cost moveCost : Fin G.count → Point F.dim → ℕ}
    (hl : LoadsProbe oracle y load probe cost)
    (hm : Arranges W oracle y load probe arrange moveCost extra)
    (hr : ∀ (p : Pre G.count F.dim) (a : W.Address p.j), ∃ out : List ℤ,
      let vs := recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays G p.j)
      ∀ x ∈ A.fiber b, (∀ i, (x i : ℤ) =
        shifted (G := G) y p.j (W.tuple p.j p.t fun i => a i) i) →
        Cmd.Runs (recoverEmit m F.dim) (outputFrame vs) (rc p + emitCost m (inputLength b))
          (Function.update (outputFrame (vs ++ out)) 0 ((Code.option (Code.point m)).enc (some x))))
    {u : List Bool} {o : Trace (Outcome m)} (h : (trial oracle y rc).leaf u = some o) :
    ∃ j t τ n, Cmd.Exec (trialCmd m G.count F.dim load probe arrange)
        (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) u n 0 τ ∧
      τ 0 = (Code.option (Code.point m)).enc o.output ∧
      (∃ l v z, u = l ++ v ∧ (preRun oracle).leaf l = some z ∧ z.output.j = j ∧ z.output.t = t) ∧
      n ≤ (extra+3)*(o.steps + cost j t) + (if o.output.isSome then moveCost j t else 0) + 3 := by
  cases hx : o.output with
  | none =>
    obtain ⟨p, a, τ, n, he, ⟨l,v,z,hu,hp,hz⟩, _, hf, hn, _⟩ := trial_throughFill hl h
    simp [hx] at hf hn
    obtain ⟨k, hk, ht⟩ := trialTail_reject (m := m) arrange hf
    have hlen := he.length_le 0
    rw [Setup.place_low _ _ _ _ (by omega), List.length_nil] at hlen
    have hex := he.seq ht
    rw [List.append_nil] at hex
    refine ⟨p.j, p.t, _, n+k, hex, ?_, ⟨l,v,z,hu,hp,by rw [hz],by rw [hz]⟩, ?_⟩
    · rw [Function.update_self]; rfl
    · rw [Nat.add_mul]; omega
  | some x =>
    obtain ⟨hmem, l, v, z, rfl, hp, a, tr, ht, ha, hc⟩ :=
      trial_leaf_coords hy hW hG hSpec h hx
    obtain ⟨τ, n, he, hn, hf, hkeep, hv⟩ := throughFill_exec hl hp ht
    simp [ha] at hn hf
    have hmove := hm _ _ _ z.output a he ⟨l,v,z,tr,rfl,hp,rfl,ht,ha⟩ hf hkeep (hv a ha)
    obtain ⟨out, hout⟩ := hr z.output a
    have hs := hmove.seq (hout x hmem hc)
    obtain ⟨k, hk, hs'⟩ := hs
    have hb : Cmd.Exec (trialTail m F.dim arrange) τ [] (k+1) 0 _ :=
      .branch (by rw [hf]; exact hs')
    have hpost : ∃ r, (postRun W y rc z.output).leaf v = some r ∧
        r.steps = tr.steps + (fillCost W z.output.j z.output.dec.depth +
          emitCost m (inputLength b) + rc z.output) := by
      simp [postRun, charge, Choice.mapOut, ht, ha, recover]
    obtain ⟨r, hpost, hsteps⟩ := hpost
    have hfull : (trial oracle y rc).leaf (l ++ v) =
        some ⟨r.output, z.steps+r.steps, z.proposals+r.proposals⟩ :=
      (Run.bind_leaf _).mpr ⟨l,v,z,r,rfl,hp,hpost,rfl⟩
    have ho : o.steps = z.steps+r.steps := congrArg Trace.steps (Option.some.inj (h.symm.trans hfull))
    have hex := he.seq hb
    rw [List.append_nil] at hex
    refine ⟨z.output.j, z.output.t, _, n+(k+1), hex, ?_, ⟨l,v,z,rfl,hp,rfl,rfl⟩, ?_⟩
    · rw [Function.update_self]
    · simp only [Option.isSome_some, ite_true]
      have hmul := Nat.mul_le_mul_left extra (show n ≤ o.steps + cost z.output.j z.output.t by omega)
      rw [Nat.add_mul]; omega

theorem trialCmd_implements (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    {B : Budget} {deg : ℕ} (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    {extra : ℕ} {load probe arrange : Cmd} {cost moveCost : Fin G.count → Point F.dim → ℕ}
    (hl : LoadsProbe oracle y load probe cost)
    (hm : Arranges W oracle y load probe arrange moveCost extra)
    (hr : ∀ (p : Pre G.count F.dim) (a : W.Address p.j), ∃ out : List ℤ,
      let vs := recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays G p.j)
      ∀ x ∈ A.fiber b, (∀ i, (x i : ℤ) =
        shifted (G := G) y p.j (W.tuple p.j p.t fun i => a i) i) →
        Cmd.Runs (recoverEmit m F.dim) (outputFrame vs) (rc p + emitCost m (inputLength b))
          (Function.update (outputFrame (vs ++ out)) 0 ((Code.option (Code.point m)).enc (some x))))
    {K L : ℕ} (hk : 0 < K)
    (ht : ∀ i ∈ (trialCmd m G.count F.dim load probe arrange).regs, i < K)
    (hw : ∀ i < K, (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) i).length ≤ L) :
    Restart.Implements (trialCmd m G.count F.dim load probe arrange)
      (Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))) K L
      (billed (preRun oracle) (postRun W y rc)
        (fun p => (extra+3) * cost p.j p.t + moveCost p.j p.t + 3) extra) := by
  refine ⟨hk,ht,hw,?_⟩
  intro u t h
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨j,t,τ,n,he,hout,⟨l,v,z,rfl,hp,rfl,rfl⟩,hn⟩ :=
    trialCmd_exec hy hW hG hSpec hl hm hr ho
  refine ⟨τ,n,he,hout,?_⟩
  dsimp only
  rw [prefixFee_eq _ hp]
  rw [Nat.mul_add] at hn
  split_ifs at hn <;> omega

end Assembly

/-- Constant added to the input length in the recovery charge. -/
def recConst (T : FanFamily A) : ℕ := Ray.multExp T.entry + T.entry + 1

/-- The recovery charge `⌈R soft(L + c + K)⌉`. -/
noncomputable def recCharge {J d : ℕ} (Rb : Budget) (L c : ℕ) (p : Pre J d) : ℕ :=
  ⌈Rb.soft (L + c + ∑ i, p.t i)⌉₊

theorem len_nat_le (z : ℕ) : len (z : ℤ) ≤ 1 + z := by
  have : z.size ≤ z := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold len; rw [Int.natAbs_natCast]; omega

/-- Every input register of the recovery is at most `L + K + c` digits long. -/
theorem recInputs_len (T : FanFamily A) {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
    (hy : IsMode A w b y) (j : Fin (T.fan F).count) (t : Point F.dim)
    (a : (T.widths w F y).Address j) :
    ∀ x ∈ recInputs y t (fun i => a i) (fun i => (T.widths w F y).n j i) (rays (T.fan F) j),
      len x ≤ inputLength b + recConst T + ∑ i, t i := by
  intro x hx
  have hE := exponent_le T F hy j
  simp only [recInputs, List.mem_append, ys, rayFlat, List.mem_ofFn] at hx
  unfold recConst
  rcases hx with ⟨h, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨q, rfl⟩
  · have := len_le_input hy.1 h; omega
  · have h1 := len_nat_le (t i)
    have h2 : t i ≤ ∑ i, t i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have h1 : (a i : ℕ).size ≤ (T.widths w F y).exponent j i :=
      Nat.size_le.mpr (a i).isLt
    have := hE i
    unfold len; rw [Int.natAbs_natCast]; omega
  · have h1 : ((T.widths w F y).n j i).size = (T.widths w F y).exponent j i + 1 := Nat.size_pow
    have := hE i
    unfold len; rw [Int.natAbs_natCast]; omega
  · have h1 := T.entry_le F j (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
    have h2 : (((T.fan F).ray j (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2).natAbs).size ≤
        T.entry := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h1
    unfold len rays; omega

/-- A fixed boundary above the supplied input, irrespective of the RHS. -/
def inputEnd (m J d : ℕ) := Setup.base J d + 4*(Choice.scratch J + m + 1)

def transferBase (m J d : ℕ) (load probe : Cmd) :=
  nIn m d + 3 + inputEnd m J d + (throughFill J d load probe).regs.sup id

theorem initial_empty {b : RHS s} {F : Face A b} {G : Fan F}
    (W : Widths G) (y : Point m) (r : ℕ) (hr : inputEnd m G.count F.dim ≤ r) :
    Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] [])) r = [] := by
  unfold inputEnd at hr
  by_cases hw : ∃ i, Setup.work G.count F.dim i = r
  · obtain ⟨i,rfl⟩ := hw
    rw [Setup.place_high]
    unfold Setup.work at hr
    unfold paired
    split
    · unfold Choice.raw
      unfold Choice.scratch Choice.baseReg at hr
      unfold Choice.baseReg
      split_ifs <;> first | rfl | omega
    · simp [Choice.bank]
  have hc : ¬∃ i : Fin m, Setup.cell G.count F.dim i.val = r := by
    rintro ⟨i,h⟩; unfold Setup.cell Setup.work at h; omega
  have ha : ¬∃ p : Fin G.count × Fin F.dim, Setup.address p = r := by
    rintro ⟨⟨j,i⟩,h⟩
    have hj := Nat.mul_le_mul_right F.dim j.isLt
    rw [Nat.succ_mul] at hj
    simp only [Setup.address,Setup.slot] at h
    unfold Setup.base at hr
    omega
  rw [Setup.place,Cmd.graft,Function.extend_apply' _ _ _ hw,Setup.context,
    Function.extend_apply' _ _ _ hc,Setup.table,Function.extend_apply' _ _ _ ha]

def transferSize (T : FanFamily A) {d : ℕ} (L : ℕ) (t : Point d) :=
  inputFactor T * L + L + recConst T + (∑ i, t i) + 1

/-- The fixed post-fill program and its affine charge require no oracle timing
or memory assumption beyond the preserved input fields in Arranges. -/
theorem arrange_family (T : FanFamily A) {b : RHS s} {w : Weights m} (F : Face A b)
    {y : Point m} (hy : IsMode A w b y) (load probe : Cmd)
    (oracle : Corner (T.widths w F y) → IntervalResult) :
    let J := (T.fan F).count
    let K := transferBase m J F.dim load probe
    Arranges (T.widths w F y) oracle y load probe (arrangeCmd (T.fan F) K)
      (fun _ t => F.dim*(9*(Ray.multExp T.entry + inputLength b)+5) +
        (Transfer.cost K (nIn m F.dim) (transferSize T (inputLength b) t) + 2*J))
      (sweepFactor K m F.dim) := by
  intro J K
  refine arrangeCmd_spec (size := fun _ t => transferSize T (inputLength b) t)
    (by unfold K transferBase; omega) (exponent_le T F hy) ?_ ?_ ?_ ?_
  · intro i hi
    have h : i ≤ (throughFill J F.dim load probe).regs.sup id := Finset.le_sup (f := id) hi
    unfold K transferBase; omega
  · intro i hi
    apply initial_empty
    unfold K transferBase J at hi
    omega
  · intro j t i
    have h := setup_width_family T F hy i
    unfold transferSize
    dsimp only at h
    omega
  · intro j t a x hx
    rw [length_intBits_len]
    have h := recInputs_len T F hy j t a x hx
    unfold transferSize
    omega

/-- The recovery charge is `(1 + K)^e soft(L)` with one budget. -/
theorem recCharge_le (Rb : Budget) (c : ℕ) : ∃ R : Budget, ∀ (L : ℕ), 1 ≤ L → ∀ {J d : ℕ}
    (p : Pre J d), (recCharge Rb L c p : ℝ) ≤
      ((1 + ∑ i, p.t i : ℕ) : ℝ) ^ (Rb.degree + 1) * R.soft L := by
  set e := Rb.degree + 1
  have hc : (0 : ℝ) < (1 + c) ^ e := by positivity
  refine ⟨(Rb.scale _ hc).join Budget.unit, fun L hL J d p => ?_⟩
  set K := ∑ i, p.t i
  have h1 := Nat.ceil_lt_add_one (Rb.soft_nonneg (L + c + K))
  have h2 := Rb.soft_split hL (c + K)
  rw [show L + (c + K) = L + c + K by ring] at h2
  have hK : (1 : ℝ) ≤ ((1 + K : ℕ) : ℝ) ^ e := one_le_pow₀ (by push_cast; linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)])
  have h3 : (1 + ((c + K : ℕ) : ℝ)) ^ e ≤ (1 + c) ^ e * ((1 + K : ℕ) : ℝ) ^ e := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    push_cast
    nlinarith [(K.cast_nonneg : (0 : ℝ) ≤ K), (c.cast_nonneg : (0 : ℝ) ≤ c)]
  have h4 := Budget.soft_add_le (Rb.scale _ hc) Budget.unit L
  rw [Budget.soft_scale, Budget.soft_unit] at h4
  have hs := Rb.soft_nonneg L
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  unfold recCharge
  calc (⌈Rb.soft (L + c + K)⌉₊ : ℝ) ≤ Rb.soft L * (1 + ((c + K : ℕ) : ℝ)) ^ e + 1 := by linarith
    _ ≤ Rb.soft L * ((1 + c) ^ e * ((1 + K : ℕ) : ℝ) ^ e) + ((1 + K : ℕ) : ℝ) ^ e * L := by
        gcongr; nlinarith
    _ = ((1 + K : ℕ) : ℝ) ^ e * ((1 + c) ^ e * Rb.soft L + L) := by ring
    _ ≤ _ := by gcongr

/-- **Ticket 34, conditional on the certified corner routine.** For the fixed model, the fixed fan
family and a corner budget `(B, deg)`, the recovery budget `Rb` and the time budget `B'` are chosen
before `b`. For every right-hand side, face, mode and every oracle meeting `CornerSpec`, the single
run `trial` (selection, blocks, sequential decision, completion and recovery) satisfies, on the same
record of bits, steps and outputs:
1. the joint law of acceptance and output of the ideal trial of 24, and halting with probability 1;
2. expected time `≤ B'.soft L`;
3. expected bits before completion `≤ 2J + 2m + 2(m+1)(2m+3)` and, on each leaf, no bit after the
   decision on rejection and at most `log₂ V_j` completion bits on acceptance, hence expected bits
   `≤ c + H + log₂ C₁`;
4. the recovery on the machine of 05 returns `x = y + U_j k` within the charged steps. -/
theorem one_trial (T : FanFamily A) (B : Budget) (deg : ℕ) :
    ∃ Rb B' : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
      (hy : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult),
      (∀ c, CornerSpec w y B deg c (oracle c)) →
      let W := T.widths w F y
      let rc : Pre (T.fan F).count F.dim → ℕ := recCharge Rb (inputLength b) (recConst T)
      let r := trial oracle y rc
      (∀ o : Outcome m, r.mass (fun _ tr => tr.output = o) =
        Trial.law W {ω | Trial.outcome W w y ω = o}) ∧
      r.mass (fun _ _ => True) = 1 ∧
      r.weight (fun _ tr => (tr.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (B'.soft (inputLength b)) ∧
      (preRun oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
        ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) ∧
      (∀ u o, r.leaf u = some o → ∃ u₁ v p, u = u₁ ++ v ∧ (preRun oracle).leaf u₁ = some p ∧
        (o.output = none → v = []) ∧
        (o.output.isSome → p.output.dec.accept = true ∧
          (v.length : ℝ) ≤ Real.logb 2 (W.volume p.output.j))) ∧
      r.weight (fun u _ => (u.length : ℝ≥0∞)) ≤
        ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (A.entropy w b ⟨y, hy.1⟩ + Real.logb 2 T.cone) ∧
      (∀ (p : Pre (T.fan F).count F.dim) (a : W.Address p.j), ∃ out : List ℤ,
        let vs := recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays (T.fan F) p.j)
        Cmd.Runs (recProgram m F.dim) (frame vs) (rc p) (frame (vs ++ out)) ∧
        (recOutputs m F.dim).map (get (vs ++ out)) =
          (List.ofFn fun h => shifted (G := T.fan F) y p.j (W.tuple p.j p.t fun i => a i) h) ∧
        ∀ x ∈ A.fiber b, (∀ i, (x i : ℤ) =
          shifted (G := T.fan F) y p.j (W.tuple p.j p.t fun i => a i) i) →
          Cmd.Runs (recoverEmit m F.dim) (outputFrame vs) (rc p + emitCost m (inputLength b))
            (Function.update (outputFrame (vs ++ out)) 0
              ((Code.option (Code.point m)).enc (some x)))) := by
  obtain ⟨Rb, hRb⟩ := recover_budget m
  obtain ⟨R, hR⟩ := recCharge_le Rb (recConst T)
  obtain ⟨B', hB'⟩ := trial_time T B deg ((finishBudget T).join R) (Rb.degree + 1)
  refine ⟨Rb, B', fun {b w} F {y} hy oracle hSpec => ?_⟩
  intro W rc r
  have hL : 2 ≤ inputLength b := A.two_le_inputLength b
  obtain ⟨hW, -, -, -, hlog⟩ := T.envelope (w := w) F hy
  have hG := T.pattern F
  have hconst : (2 * (T.fan F).count + (2 * F.dim + (F.dim + 1) *
      (2 * Decision.tailConst F.dim)) : ℝ≥0∞) ≤
      ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) := by
    have hJ : ((T.fan F).count : ℝ≥0∞) ≤ T.labels := by exact_mod_cast T.labels_le F
    have hd : (F.dim : ℝ≥0∞) ≤ m := by exact_mod_cast F.dim_le
    have hC : (Decision.tailConst F.dim : ℝ≥0∞) ≤ (2 * m + 3 : ℕ) := by
      unfold Decision.tailConst; exact_mod_cast (by have := F.dim_le; omega)
    push_cast at hC ⊢
    gcongr
  have hpre : (preRun oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) :=
    (preRun_bits hy hW hG hSpec).trans hconst
  refine ⟨trial_law hy hW hG hSpec, trial_total hy hW hG hSpec, ?_, hpre,
    fun u o h => trial_leaf_bits h, ?_, fun p a => ?_⟩
  · refine hB' F hy oracle hSpec rc fun p => ?_
    rw [Nat.cast_add]
    let z := ((1 + ∑ i, p.t i : ℕ) : ℝ) ^ (Rb.degree + 1)
    have hz : 1 ≤ z := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 1 + ∑ i, p.t i))
    have hf := finishCost_le T F hy p.j p.dec.depth
    refine le_trans (add_le_add (hf.trans (le_mul_of_one_le_left
      ((finishBudget T).soft_nonneg _) hz)) (hR (inputLength b) (by omega) p)) ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (Budget.soft_add_le _ _ _) (by linarith : 0 ≤ z)
  · refine (trial_bits hy hW hG hSpec).trans (add_le_add hconst ?_)
    refine weight_le_const _ fun _ p _ => ?_
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (hlog ⟨y, hy.1⟩ p.output.j)
    · exact bot_le
  · obtain ⟨T', out, hT', hrun, hval⟩ := hRb F.dim F.dim_le y p.t (fun i => a i)
      (fun i => W.n p.j i) (rays (T.fan F) p.j) (inputLength b + recConst T + ∑ i, p.t i)
      (by omega) (recInputs_len T F hy p.j p.t a)
    have ht : T' ≤ rc p := by
      have : (T' : ℝ) ≤ ⌈Rb.soft (inputLength b + recConst T + ∑ i, p.t i)⌉₊ :=
        hT'.trans (Nat.le_ceil _)
      exact_mod_cast this
    refine ⟨out, hrun.mono ht, ?_, fun x hx he => recoverEmit_runs hx (hrun.mono ht) ?_⟩
    · rw [hval]
      simp [shifted, Widths.tuple, rays]
    · rw [hval]
      simp [he, shifted, Widths.tuple, rays]

/-- Specialization to the actual precision and prefix used at every round of a trial.
The corner calls and the comparison still have separate input stores. -/
theorem stageOfWord_exec_rat (T : FanFamily A) (w : RatWeights m) {b : RHS s}
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (j : Fin (T.fan F).count) (t : Point F.dim) (p : ℕ) (hp : 1 ≤ p)
    (u : List Bool) (hu : Decision.bitsAt (T.widths w.toReal F y) j p ≤ u.length) :
    let W := T.widths w.toReal F y
    let oracle : Corner W → IntervalResult := Corner.cornerOracle (G := T.fan F) w y T.entry
    let pref := Decision.decodePref W j p u
    let l := Decision.boxLow W j t p pref
    let h := Decision.boxHigh W j t p pref
    (∀ c : Corner W, Corner.CornerCalls (G := T.fan F) w y T.entry c.j c.k c.p c.K
      (oracle c).steps) ∧
    ∃ (μ : ℕ) (lo hi : ℤ), 0 < μ ∧ μ ≤ (T.fan F).count ∧
      Decision.boxInterval oracle j p hp l h =
        ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) ∧
      let vs : List ℤ := [Decision.decodeU W j p u, μ, lo, hi]
      ∃ out, Cmd.Runs (program [stageExpr] 4) (frame vs) (cmpCost (T.fan F).count p)
          (frame (vs ++ out)) ∧
        (outputs [stageExpr] 4).map (get (vs ++ out)) =
          [stageFlag (Decision.stageOfWord oracle j t p hp u)] := by
  intro W oracle pref l h
  obtain ⟨deg, B, hs⟩ := Corner.FanFamily.corner_calls_spec T w
  have hU : Decision.decodeU W j p u < 2^p := by
    have he : (Decision.extract (Decision.decisionSchedule W j p)
        (u.take (Decision.bitsAt W j p)) none).length = p := by
      rw [Decision.extract_length, Decision.decisionSchedule_count_none]
      rw [List.length_take, Nat.min_eq_left hu]
      rfl
    have ht := Decision.bitsToNat_lt (Decision.extract (Decision.decisionSchedule W j p)
      (u.take (Decision.bitsAt W j p)) none)
    rw [he] at ht
    exact ht
  exact ⟨fun c => (hs F hy c).2.1,
    box_stage_exec (oracle := oracle) (w := w.toReal) (y := y) (B := B) (deg := deg)
      (fun c => ⟨(hs F hy c).1, (hs F hy c).2.2⟩) j p hp l h _ hU⟩

/-- Concrete rational-weight trial with the charges of ticket 30. -/
theorem one_trial_rat (T : FanFamily A) (w : RatWeights m) :
    ∃ Rb B' : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y),
      let oracle : Corner (T.widths w.toReal F y) → IntervalResult :=
        Corner.cornerOracle (G := T.fan F) w y T.entry
      let W := T.widths w.toReal F y
      let rc : Pre (T.fan F).count F.dim → ℕ := recCharge Rb (inputLength b) (recConst T)
      let r := trial oracle y rc
      (∀ o : Outcome m, r.mass (fun _ tr => tr.output = o) =
        Trial.law W {ω | Trial.outcome W w.toReal y ω = o}) ∧
      r.mass (fun _ _ => True) = 1 ∧
      r.weight (fun _ tr => (tr.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (B'.soft (inputLength b)) ∧
      (preRun oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
        ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) ∧
      (∀ u o, r.leaf u = some o → ∃ u₁ v p, u = u₁ ++ v ∧ (preRun oracle).leaf u₁ = some p ∧
        (o.output = none → v = []) ∧
        (o.output.isSome → p.output.dec.accept = true ∧
          (v.length : ℝ) ≤ Real.logb 2 (W.volume p.output.j))) ∧
      r.weight (fun u _ => (u.length : ℝ≥0∞)) ≤
        ((2 * T.labels + (2 * m + (m + 1) * (2 * (2 * m + 3))) : ℕ) : ℝ≥0∞) +
          ENNReal.ofReal (A.entropy w.toReal b ⟨y, hy.1⟩ + Real.logb 2 T.cone) ∧
      (∀ (p : Pre (T.fan F).count F.dim) (a : W.Address p.j), ∃ out : List ℤ,
        let vs := recInputs y p.t (fun i => a i) (fun i => W.n p.j i) (rays (T.fan F) p.j)
        Cmd.Runs (recProgram m F.dim) (frame vs) (rc p) (frame (vs ++ out)) ∧
        (recOutputs m F.dim).map (get (vs ++ out)) =
          (List.ofFn fun h => shifted (G := T.fan F) y p.j (W.tuple p.j p.t fun i => a i) h) ∧
        ∀ x ∈ A.fiber b, (∀ i, (x i : ℤ) =
          shifted (G := T.fan F) y p.j (W.tuple p.j p.t fun i => a i) i) →
          Cmd.Runs (recoverEmit m F.dim) (outputFrame vs) (rc p + emitCost m (inputLength b))
            (Function.update (outputFrame (vs ++ out)) 0
              ((Code.option (Code.point m)).enc (some x)))) := by
  obtain ⟨deg, B, hs⟩ := Corner.FanFamily.corner_spec T w
  obtain ⟨Rb, B', ht⟩ := one_trial T B deg
  exact ⟨Rb, B', fun {b} F {y} hy => ht F hy (Corner.cornerOracle (G := T.fan F) w y T.entry)
    (fun c => (hs F hy c).1)⟩

/-- The only supplied program is the deterministic stage probe. -/
noncomputable def assembled {b : RHS s} {F : Face A b} (G : Fan F) (probe : Cmd) : Cmd :=
  let load := loadCmd G.count F.dim
  trialCmd m G.count F.dim load probe
    (arrangeCmd G (transferBase m G.count F.dim load probe))

def assemblyFee (T : FanFamily A) {J d : ℕ} (K L : ℕ) (p : Pre J d) :=
  let E := Ray.multExp T.entry + L
  (sweepFactor K m d+3) * (Decode.cost d (∑ i, p.t i) + Setup.initCost J d (E+2)) +
    (d*(9*E+5) + (Transfer.cost K (nIn m d) (transferSize T L p.t) + 2*J)) + 3

def feeFactor (T : FanFamily A) (K J d : ℕ) :=
  let E := Ray.multExp T.entry + 1
  (sweepFactor K m d+3) * ((12*d+23) + Setup.initCost J d (E+2)) +
    (d*(9*E+5) + (Transfer.cost K (nIn m d) (inputFactor T + recConst T + 3) + 2*J)) + 3

theorem assemblyFee_le (T : FanFamily A) {J d : ℕ} (K L : ℕ) (hL : 1 ≤ L) (p : Pre J d) :
    assemblyFee T K L p ≤ (1 + ∑ i, p.t i)^2 * (feeFactor T K J d * L) := by
  let S := ∑ i, p.t i
  let q := (1+S)^2 * L
  have hq : 1 ≤ q := by unfold q; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hl : L ≤ q := Nat.le_mul_of_pos_left _ (by positivity)
  have hs : S ≤ q := by
    have := Nat.le_mul_of_pos_right ((1+S)^2) (by omega : 0 < L)
    unfold q; nlinarith
  have he : Ray.multExp T.entry + L ≤ (Ray.multExp T.entry+1)*q := by
    have := Nat.le_mul_of_pos_right (Ray.multExp T.entry) (by omega : 0 < q)
    nlinarith
  have hd : Decode.cost d S ≤ (12*d+23)*q := by
    refine (decode_cost_bound (le_refl d) S).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have hi : Setup.initCost J d (Ray.multExp T.entry+L+2) ≤
      Setup.initCost J d (Ray.multExp T.entry+1+2)*q := by
    unfold Setup.initCost
    rw [add_mul, mul_assoc d]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left d (by nlinarith))
  have ht : transferSize T L p.t ≤ (inputFactor T + recConst T + 3)*q := by
    have hf := Nat.mul_le_mul_left (inputFactor T) hl
    have hc := Nat.le_mul_of_pos_right (recConst T) (by omega : 0 < q)
    unfold transferSize
    change inputFactor T*L + L + recConst T + S + 1 ≤ _
    nlinarith
  have hc : Transfer.cost K (nIn m d) (transferSize T L p.t) ≤
      Transfer.cost K (nIn m d) (inputFactor T + recConst T + 3)*q := by
    unfold Transfer.cost
    rw [add_mul _ _ q, mul_assoc (K+1), mul_assoc (nIn m d)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) (Nat.mul_le_mul_left _ (by nlinarith))
  rw [mul_comm _ (feeFactor T K J d * L),mul_assoc, mul_comm L]
  change assemblyFee T K L p ≤ feeFactor T K J d * q
  unfold assemblyFee feeFactor
  dsimp only
  rw [add_mul _ _ q,add_mul _ _ q, mul_assoc (sweepFactor K m d + 3),add_mul _ _ q,
      add_mul (d * _),mul_assoc d,add_mul (Transfer.cost _ _ _)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add hd hi))
    (Nat.add_le_add (Nat.mul_le_mul_left d (by nlinarith))
      (Nat.add_le_add hc (Nat.le_mul_of_pos_right _ (by omega))))) (Nat.le_mul_of_pos_right _ (by omega))

noncomputable def feeBudget (T : FanFamily A) (K J d : ℕ) :=
  Budget.unit.scale (feeFactor T K J d : ℝ) (by unfold feeFactor; dsimp only; positivity)

noncomputable def assemblyBudget (T : FanFamily A) (B : Budget) (K J d : ℕ) :=
  (billed_time T B (feeBudget T K J d) 2 (sweepFactor K m d)).choose

/-- Supply a stage program with a preservation invariant. The load, transfer,
recovery and register bounds are all determined by the fixed program and fan. -/
theorem assembled_trial (T : FanFamily A) (B : Budget) (deg : ℕ) :
    ∃ Rb D : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
      (_ : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult),
      (∀ c, CornerSpec w y B deg c (oracle c)) →
      ∀ probe : Cmd, (∀ j t (ρ : Cmd.Store), ρ 0 = (labelCode (T.fan F).count).enc j →
        ∃ ready, ready 0 (probeStart (T.widths w F y) y j t ρ) ∧
          ProbeRuns oracle j t probe ready ∧
          (∀ r σ, ready r σ → Kept (T.widths w F y) y j t σ)) →
      let W := T.widths w F y
      let J := (T.fan F).count
      let K := transferBase m J F.dim (loadCmd J F.dim) probe
      let c := assembled (T.fan F) probe
      let σ := Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))
      let rc := recCharge (J := J) (d := F.dim) Rb (inputLength b) (recConst T)
      let q := billed (preRun oracle) (postRun W y rc) (assemblyFee T K (inputLength b))
        (sweepFactor K m F.dim)
      Restart.Implements c σ (c.regs.sup id + 1) (inputFactor T * inputLength b - 1) q ∧
        q.mass (fun _ _ => True) = 1 ∧
        q.weight (fun _ z => (z.steps : ℝ≥0∞)) ≤
          ENNReal.ofReal ((assemblyBudget T D K J F.dim).soft (inputLength b)) := by
  obtain ⟨Rb,D,hs⟩ := one_trial T B deg
  refine ⟨Rb,D,?_⟩
  intro b w F y hy oracle hSpec probe hp W J K c σ rc q
  obtain ⟨_,hfull,ht,_,_,_,hr⟩ := hs F hy oracle hSpec
  have hl := loadCmd_spec (oracle := oracle) (y := y)
    (L := Ray.multExp T.entry + inputLength b + 2)
    (fun j i => Nat.add_le_add_right (exponent_le T F hy j i) 2) hp
  have hm := arrange_family T F hy (loadCmd J F.dim) probe oracle
  obtain ⟨hW,_⟩ := T.envelope (w := w) F hy
  refine ⟨trialCmd_implements (rc := rc) hy hW (T.pattern F) hSpec hl hm ?_ (by omega) ?_ ?_,
    (billed_mass _ _ _ (fun _ _ => True)).trans hfull,?_⟩
  · intro p a
    obtain ⟨out,_,_,he⟩ := hr p a
    exact ⟨out,he⟩
  · intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  · intro i _
    have h := setup_width_family T F hy i
    dsimp only at h
    exact Nat.le_sub_of_add_le h
  · apply (billed_time T D (feeBudget T K J F.dim) 2 (sweepFactor K m F.dim)).choose_spec
      F y oracle rc _ ht
    intro p
    rw [feeBudget,Budget.soft_scale,Budget.soft_unit]
    exact_mod_cast assemblyFee_le T K (inputLength b) (by have := A.two_le_inputLength b; omega) p

noncomputable def callsProbe {b : RHS s} {F : Face A b} (G : Fan F) (upper lower : Cmd) :=
  Stage.probe m G.count F.dim (Stage.prepare m G.count F.dim
    (Stage.coreCmd m G.count F.dim (Stage.calculate G (.seq upper lower))))

/-- All sampler work outside the two corner calls is included in this trial.
For a uniform family, choose both commands for the fixed fan before supplying the RHS. -/
theorem calls_trial (T : FanFamily A) (B : Budget) (deg : ℕ) :
    ∃ Rb D : Budget, ∀ {b : RHS s} {w : Weights m} (F : Face A b) {y : Point m}
      (_ : IsMode A w b y) (oracle : Corner (T.widths w F y) → IntervalResult),
      (∀ c, CornerSpec w y B deg c (oracle c)) →
      ∀ upper lower : Cmd, Stage.Calls oracle y upper lower →
      let probe := callsProbe (T.fan F) upper lower
      let W := T.widths w F y
      let J := (T.fan F).count
      let K := transferBase m J F.dim (loadCmd J F.dim) probe
      let c := assembled (T.fan F) probe
      let σ := Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))
      let rc := recCharge (J := J) (d := F.dim) Rb (inputLength b) (recConst T)
      let q := billed (preRun (Stage.account T oracle)) (postRun W y rc) (assemblyFee T K (inputLength b))
        (sweepFactor K m F.dim)
      Restart.Implements c σ (c.regs.sup id + 1) (inputFactor T * inputLength b - 1) q ∧
        q.mass (fun _ _ => True) = 1 ∧
        q.weight (fun _ z => (z.steps : ℝ≥0∞)) ≤
          ENNReal.ofReal ((assemblyBudget T D K J F.dim).soft (inputLength b)) := by
  obtain ⟨Rb,D,hs⟩ := assembled_trial T (Stage.accountBudget T B) deg
  refine ⟨Rb,D,?_⟩
  intro b w F y hy oracle hSpec upper lower hc
  have ha := Stage.account_spec T hSpec
  have hp := Stage.calls_pair T F hy hc
  have he := Stage.onEdges (T.pattern F) hp
  exact hs F hy _ ha _ (Stage.supplies (Stage.prepares (Stage.interior ha he)))

namespace Link
open Cmd Function Stage WidthCost
variable {b : RHS s} {F : Face A b} {G : Fan F} {W : Widths G}
  {j : Fin G.count} {t : Point F.dim} {y : Point m} {p : ℕ} {u : List Bool} {σ : Store}

def bank (m J d i : ℕ) := slot m J d (4+2*d+i)

theorem bank_inj (m J d : ℕ) : Injective (bank m J d) :=
  fun _ _ h => Nat.add_left_cancel (inj m J d h)

def index (m r : ℕ) := if r = 3*m then 3 else if r = 3*m+1 then 4 else 5+r

theorem index_inj (m : ℕ) : Injective (index m) := by
  intro i k h
  unfold index at h
  split_ifs at h <;> omega

def dest (v : Bool) := 2 + (!v).toNat
def wanted (m : ℕ) (v : Bool) := Corner.outputBase m + (!v).toNat

def route (m J d : ℕ) (v : Bool) (r : ℕ) :=
  if r < m then Setup.cell J d r
  else if r < m+d then slot m J d (4+2*(r-m)+v.toNat)
  else if r = wanted m v then slot m J d (dest v)
  else bank m J d (index m r)

theorem route_inj (m J d : ℕ) (v : Bool) : Injective (route m J d v) := by
  intro i k h
  have hi := index_inj m
  by_cases he : index m i = index m k
  · exact hi he
  unfold route bank slot Setup.cell Setup.work at h
  cases v <;> simp only [dest,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] at h <;>
    split_ifs at h <;> omega

def flag (I : Finset (Fin m)) (r : ℕ) : ℤ :=
  if h : r < 3*m then
    if _hr : 2*m ≤ r then if (⟨r-2*m,by omega⟩ : Fin m) ∈ I then 1 else 0 else 0
  else 0

theorem flag_length (I : Finset (Fin m)) (r : ℕ) : (intBits (flag I r)).length = 2 := by
  unfold flag; split_ifs <;> decide

def stamps (I : Finset (Fin m)) : ℕ → Cmd
  | 0 => .skip
  | k+1 => stamps I k ;; pushList (5+k) (intBits (flag I k))

def stamped (I : Finset (Fin m)) (k : ℕ) (ρ : Store) : Store := fun r =>
  if 5 ≤ r ∧ r < 5+k then intBits (flag I (r-5)) else ρ r

theorem stamps_runs (I : Finset (Fin m)) (k : ℕ) (ρ : Store) (h : ∀ i, 5 ≤ i → ρ i = []) :
    Runs (stamps I k) ρ (2*k) (stamped I k ρ) := by
  induction k with
  | zero =>
    apply Runs.skip.congr
    funext i; simp [stamped]
  | succ k ih =>
    have hp := pushList_runs (5+k) (intBits (flag I k)) (stamped I k ρ)
    rw [flag_length,show stamped I k ρ (5+k) = [] by simp [stamped,h],List.append_nil] at hp
    rw [Nat.mul_succ]
    apply (ih.seq hp).congr
    funext i
    by_cases hi : i = 5+k
    · subst i; simp [stamped]
    rw [update_of_ne hi]
    unfold stamped; split_ifs <;> first | rfl | omega

def raw (a : ℕ) (w : List Bool) := update (update empty 0 w) 1 (Choice.unary a)
def numbers (a p : ℕ) := update (update empty 3 (intBits a)) 4 (intBits p)
def init (I : Finset (Fin m)) :=
  Decode.axis 3 ;; (.push 1 false ;; extendBits 0 1 true) ;; Decode.axis 4 ;; stamps I (3*m)
def initCost (m a p : ℕ) := a*(8*a+19)+8 + ((1+(3*p+1))+(p*(8*p+19)+8+2*(3*m)))

theorem init_runs (I : Finset (Fin m)) (a : ℕ) (w : List Bool) :
    Runs (init I) (raw a w) (initCost m a w.length)
      (stamped I (3*m) (numbers a w.length)) := by
  let ρ := update empty 0 w
  let τ := update empty 3 (intBits a)
  have h1 := Decode.axis_runs ρ (d := 3) (by decide)
    (by intro i hi; simp [ρ,empty,show i ≠ 0 by omega]) rfl [] a
  rw [List.append_nil] at h1
  have e : update (update ρ 3 (intBits a)) 1 [] = update τ 0 w := by
    funext i; match i with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp [ρ,τ,empty]
  rw [e] at h1
  have h2 := (Runs.push (σ := update τ 0 w) (r := 1) (a := false)).seq
    (extendBits_runs true _ 0 1 (by decide))
  have he : Runs (.push 1 false ;; extendBits 0 1 true) (update τ 0 w) (1+(3*w.length+1))
      (update τ 1 (Choice.unary w.length)) := by
    apply h2.mono (by simp) |>.congr
    funext i
    match i with
    | 0 | 1 => rfl
    | k+2 => simp
  have h3 := Decode.axis_runs τ (d := 4) (by decide)
    (by intro i hi; simp [τ,empty,show i ≠ 3 by omega]) rfl [] w.length
  rw [List.append_nil,show update (update τ 4 (intBits w.length)) 1 [] = numbers a w.length by
    exact update_eq_self (f := numbers a w.length) 1] at h3
  exact h1.seq (he.seq (h3.seq (stamps_runs I _ _ (by
    intro i hi; simp [numbers,empty,show i ≠ 3 by omega,show i ≠ 4 by omega]))))

def free (m J d : ℕ) (σ : Store) := ∀ i, σ (bank m J d i) = []

theorem blank {J d : ℕ} (h : free m J d σ) : graft (bank m J d) empty σ = σ := by
  funext r
  by_cases he : ∃ i, bank m J d i = r
  · obtain ⟨i,rfl⟩ := he
    rw [graft_apply (bank_inj _ _ _),h]; rfl
  · exact extend_apply' _ _ _ he

theorem off {J d r : ℕ} (ρ : Store) (hr : r < bank m J d 0) :
    graft (bank m J d) ρ σ r = σ r := by
  apply extend_apply'
  rintro ⟨i,hi⟩
  unfold bank slot Setup.cell Setup.work at hr hi
  omega

theorem label_lt (m J d : ℕ) : Setup.base J d < bank m J d 0 := by
  unfold bank slot Setup.cell Setup.work; omega

theorem small_lt (m J d r : ℕ) (hr : r < 4+2*d) : slot m J d r < bank m J d 0 := by
  unfold bank slot Setup.cell Setup.work; omega

theorem mode_lt (J d : ℕ) (i : Fin m) : Setup.cell J d i.val < bank m J d 0 := by
  unfold bank slot Setup.cell Setup.work; omega

theorem prec_lt (m J d : ℕ) : 2*d < bank m J d 0 := by
  unfold bank slot Setup.cell Setup.work Setup.base; omega

def load (I : Finset (Fin m)) (J d : ℕ) :=
  let f := bank m J d
  copy (2*d) (f 0) (f 2) ;; copy (Setup.base J d) (f 1) (f 2) ;; (init I).rename f

def loadCost (m a p : ℕ) := 9*p+2 + (9*(a+1)+2 + initCost m a p)

theorem load_runs (I : Finset (Fin m)) {J d a : ℕ} (hf : free m J d σ)
    (ha : σ (Setup.base J d) = Choice.unary a) (hp : (σ (2*d)).length = p) :
    Runs (load I J d) σ (loadCost m a p)
      (graft (bank m J d) (stamped I (3*m) (numbers a p)) σ) := by
  have ht (i : ℕ) : 2*d < bank m J d i := by unfold bank slot Setup.cell Setup.work Setup.base; omega
  have hl (i : ℕ) : Setup.base J d < bank m J d i := by unfold bank slot Setup.cell Setup.work; omega
  have hc := copy_runs (ht 0).ne (ht 2).ne ((bank_inj m J d).ne (by decide)) σ (hf 2)
  rw [hf 0,List.append_nil] at hc
  have h1 := (bank_inj m J d).ne (show 1 ≠ 0 by decide)
  have h2 := (bank_inj m J d).ne (show 2 ≠ 0 by decide)
  have hd := copy_runs (hl 1).ne (hl 2).ne ((bank_inj m J d).ne (by decide))
    (update σ (bank m J d 0) (σ (2*d))) (by simp [h2,hf 2])
  rw [update_of_ne (hl 0).ne,ha,update_of_ne h1,hf 1,List.append_nil,Choice.length_unary] at hd
  have hi := (init_runs I a (σ (2*d))).rename (bank_inj m J d) σ
  rw [raw,graft_update (bank_inj _ _ _),graft_update (bank_inj _ _ _),blank hf,hp] at hi
  rw [hp] at hc
  exact hc.seq (hd.seq hi)

structure Live (a : Corner.Arguments m) (J d : ℕ) (v : Bool) (σ : Store) : Prop where
  fresh : free m J d σ
  label : σ (Setup.base J d) = Choice.unary a.label
  prec : (σ (2*d)).length = a.p
  mode : ∀ i : Fin m, σ (Setup.cell J d i.val) = intBits (a.y i)
  coord : ∀ i : Fin d, σ (edgeSlot m J (i,v)) = intBits (a.coord i.val)
  out : σ (slot m J d (dest v)) = []

def prepared (a : Corner.Arguments m) := stamped a.support (3*m) (numbers a.label a.p)

theorem prepared_free (a : Corner.Arguments m) {r : ℕ} (hr : 5+3*m ≤ r) : prepared a r = [] := by
  simp [prepared,stamped,numbers,empty,show ¬r < 5+3*m by omega,
    show r ≠ 4 by omega,show r ≠ 3 by omega]

theorem input {a : Corner.Arguments m} {J d : ℕ} {v : Bool} (hd : d ≤ m)
    (hz : ∀ i, d ≤ i → a.coord i = 0) (h : Live a J d v σ) (r : ℕ) :
    graft (bank m J d) (prepared a) σ (route m J d v r) = a.store r := by
  have hw : 3*m+2 ≤ wanted m v := by unfold wanted Corner.outputBase; omega
  unfold route
  split
  · rename_i hr
    rw [off _ (mode_lt J d ⟨r,hr⟩),h.mode ⟨r,hr⟩,a.modeAt ⟨r,hr⟩]
  split
  · rename_i h1 h2
    let i : Fin d := ⟨r-m,by omega⟩
    have hi : 4+2*(r-m)+v.toNat < 4+2*d := by cases v <;> simp <;> omega
    rw [off _ (small_lt _ _ _ _ hi)]
    exact (h.coord i).trans ((a.coordAt i.val (by omega)).symm.trans
      (congrArg a.store (by unfold i; simp; omega)))
  split
  · rename_i _ _ he
    rw [off _ (small_lt _ _ _ _ (by cases v <;> simp [dest] <;> omega)),h.out,
      a.free _ (by unfold Corner.outputBase; omega)]
  rw [graft_apply (bank_inj _ _ _)]
  by_cases h3 : r = 3*m
  · subst r
    rw [a.labelAt]
    simp [prepared,index,stamped,numbers]
  by_cases h4 : r = 3*m+1
  · subst r
    rw [a.precisionAt]
    simp [prepared,index,stamped,numbers]
  rw [index,ite_eq_right h3,ite_eq_right h4]
  by_cases hr : r < 3*m
  · have hst : prepared a (5+r) = intBits (flag a.support r) := by simp [prepared,stamped,hr]
    rw [hst]
    by_cases hh : r < 2*m
    · simp [flag,Corner.Arguments.store,hr,hh,show ¬r < m by omega,
        show ¬2*m ≤ r by omega,hz (r-m) (by omega)]
    · simp [flag,Corner.Arguments.store,hr,hh,show ¬r < m by omega,le_of_not_gt hh]
  · rw [prepared_free _ (by omega),a.free _ (by unfold Corner.outputBase; omega)]

def limit (m : ℕ) := 3*m+9

theorem bank_gt (m J d i : ℕ) (v : Bool) :
    slot m J d (dest v) < bank m J d i := by
  unfold bank slot Setup.cell Setup.work dest
  cases v <;> simp <;> omega

theorem graft_live {J d : ℕ} (ρ σ : Store) (v : Bool) (bs : List Bool) :
    graft (bank m J d) ρ (update σ (slot m J d (dest v)) bs) =
      update (graft (bank m J d) ρ σ) (slot m J d (dest v)) bs := by
  funext r
  by_cases hr : r = slot m J d (dest v)
  · subst r; rw [off _ (bank_gt _ _ _ _ _),update_self,update_self]
  rw [update_of_ne hr]
  by_cases he : ∃ i, bank m J d i = r
  · obtain ⟨i,rfl⟩ := he; rw [graft_apply (bank_inj _ _ _),graft_apply (bank_inj _ _ _)]
  · simp only [graft,extend_apply' _ _ _ he,update_of_ne hr]

def extra (m a p : ℕ) := loadCost m a p + Transfer.cost (limit m) 0 (p+a+10)

noncomputable def call (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
    (J d : ℕ) (v : Bool) : Cmd :=
  load I J d ;; (Corner.cornerProgram T w).rename (route m J d v) ;;
    (Transfer.gather (limit m) []).rename (bank m J d)

variable {T : FanFamily A} {w : RatWeights m}

theorem tick_len (q : Corner.Query T w) (v : Bool) :
    (intBits (q.tick v)).length ≤ q.c.p+10 := by
  obtain ⟨ha,hb,hc,_⟩ := q.tick_bounds
  have hn : 0 ≤ q.tick v := by cases v <;> omega
  have hu : q.tick v ≤ (2:ℤ)^Exp.gridPrec q.c.p := by cases v <;> omega
  have hs : (q.tick v).natAbs ≤ 2^Exp.gridPrec q.c.p := by
    exact_mod_cast (show ((q.tick v).natAbs : ℤ) ≤ (2:ℤ)^Exp.gridPrec q.c.p by
      rw [Int.natCast_natAbs,abs_of_nonneg hn]; exact hu)
  have h := Nat.size_le_size hs
  rw [Nat.size_pow,Exp.gridPrec] at h
  rw [length_intBits]; omega

theorem prepared_len (a : Corner.Arguments m) (i : ℕ) :
    (prepared a i).length ≤ a.p+a.label+10 := by
  unfold prepared stamped
  split
  · rw [flag_length]; omega
  · have hs (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    by_cases hi : i = 4
    · subst i; simp [numbers,length_intBits]; have := hs a.p; omega
    by_cases hj : i = 3
    · subst i; simp [numbers,length_intBits]; have := hs a.label; omega
    simp [numbers,empty,hi,hj]

theorem cleanup (q : Corner.Query T w) {J d : ℕ} (v : Bool) (hf : free m J d σ)
    (r : ℕ) (hr : r < limit m) :
    let a := q.args
    let τ := update σ (slot m J d (dest v)) (intBits (q.tick (!v)))
    Runs ((Transfer.gather (limit m) []).rename (bank m J d))
      (graft (bank m J d) (update (prepared a) r (intBits (q.tick v))) τ)
      (Transfer.cost (limit m) 0 (a.p+a.label+10)) τ := by
  intro a τ
  have hs : free m J d τ := fun i => (update_of_ne (bank_gt m J d i v).ne.symm _ _).trans (hf i)
  have h := wipe (K := limit m) (L := a.p+a.label+10)
    (σ := update (prepared a) r (intBits (q.tick v))) (by unfold limit; omega)
    (by intro i hi; rw [update_of_ne (by omega),prepared_free _ (by unfold limit at hi; omega)])
    (by
      intro i
      by_cases he : i = r
      · subst i; rw [update_self]
        have ht := tick_len q v
        change _ ≤ q.c.p + q.c.j.val + 10
        omega
      rw [update_of_ne he]
      exact prepared_len a i)
  have hx := h.rename (bank_inj m J d) τ
  rw [blank hs] at hx
  exact hx

theorem call_runs (q : Corner.Query T w) (v : Bool)
    (h : Live q.args (T.fan q.face).count q.face.dim v σ) :
    Runs (call T w q.face.I (T.fan q.face).count q.face.dim v) σ
      (q.result.steps + extra m q.args.label q.args.p)
      (update σ (slot m (T.fan q.face).count q.face.dim (dest v)) (intBits (q.tick (!v)))) := by
  let J := (T.fan q.face).count
  let d := q.face.dim
  let ρ := graft (bank m J d) (prepared q.args) σ
  let f := route m J d v
  have hd := q.face.dim_le
  have he := q.exec_on ρ (route_inj m J d v)
    (input hd (by intro i hi; unfold d at hi; simp [Corner.Query.args,Nat.not_lt.mpr hi]) h)
  have hl := load_runs q.face.I h.fresh h.label h.prec
  have hx : Runs ((Corner.cornerProgram T w).rename f) ρ q.result.steps
      (update (update ρ (f (Corner.outputBase m)) (intBits (q.tick false)))
        (f (Corner.outputBase m+1)) (intBits (q.tick true))) := ⟨_,le_rfl,he⟩
  have hw := cleanup q v h.fresh (5+Corner.outputBase m+v.toNat)
    (by unfold Corner.outputBase limit; cases v <;> simp <;> omega)
  dsimp only at hw
  rw [graft_update (bank_inj _ _ _),graft_live] at hw
  have h0 : f (Corner.outputBase m) =
      if v then slot m J d (dest v) else bank m J d (5+Corner.outputBase m) := by
    unfold f route wanted index Corner.outputBase d
    cases v <;> simp [show ¬ 3*m+2 < m by omega,show ¬ 3*m+2 < m+q.face.dim by omega]
  have h1 : f (Corner.outputBase m+1) =
      if v then bank m J d (5+Corner.outputBase m+1) else slot m J d (dest v) := by
    unfold f route wanted index Corner.outputBase d
    cases v <;> simp [show ¬ 3*m+2+1 < m by omega,show ¬ 3*m+2+1 < m+q.face.dim by omega,add_assoc]
  rw [h0,h1] at hx
  unfold call
  cases v with
  | true => exact (hl.seq (hx.seq hw)).mono (by unfold extra; omega)
  | false =>
    rw [update_comm (bank_gt m (T.fan q.face).count q.face.dim (5+Corner.outputBase m+false.toNat) false).ne] at hw
    exact (hl.seq (hx.seq hw)).mono (by unfold extra; omega)

theorem live_frame (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ)
    (v : Bool) (I : Finset (Fin m)) :
    Live ⟨y,(fun r => if h : r < F.dim then edge W j t p u (⟨r,h⟩,v) else 0),I,j.val,p⟩
      G.count F.dim v (cornerFrame W j t p u σ) := by
  have keep (r : ℕ) (h : r ≠ slot m G.count F.dim 1)
      (he : ∀ x : Fin F.dim × Bool, r ≠ edgeSlot m G.count x) :
      cornerFrame W j t p u σ r = σ r := by
    unfold cornerFrame
    rw [update_of_ne h]
    exact placed_out _ _ _ _ _ _ fun x _ => he x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [keep (bank m G.count F.dim i) ((inj _ _ _).ne (by omega)) (fun x => (inj _ _ _).ne (by
      obtain ⟨k,b⟩ := x
      cases b <;> simp <;> omega))]
    exact hr.2.1 _
  · have ha (i : ℕ) : Setup.base G.count F.dim ≠ slot m G.count F.dim i := by
      unfold slot Setup.cell Setup.work; omega
    rw [keep _ (ha _) (fun _ => ha _)]
    exact hr.1.label
  · rw [keep _ (by have := high m G.count F.dim 1; omega)
      (fun x => (show 2*F.dim < edgeSlot m G.count x from
        lt_trans (by omega : 2*F.dim < 2*F.dim+2) (high _ _ _ _)).ne),
      hp.2.2.1,List.length_reverse,Decision.extract_length _ hp.1.symm,
      Decision.decisionSchedule_count_none]
  · intro i
    have ha (k : ℕ) : Setup.cell G.count F.dim i.val ≠ slot m G.count F.dim k := by
      unfold slot Setup.cell Setup.work; omega
    rw [keep _ (ha _) (fun _ => ha _)]
    exact hr.1.mode i
  · intro i
    rw [cornerFrame_get]
    simp [i.isLt]
  · have hd : dest v < 4 ∧ dest v ≠ 1 := by cases v <;> decide
    rw [keep _ ((inj _ _ _).ne hd.2) (fun x => (inj _ _ _).ne (by omega))]
    exact hr.2.1 _

theorem second {a : Corner.Arguments m} {J d : ℕ} (h : Live a J d false σ) (bs : List Bool) :
    Live a J d false (update σ (slot m J d 2) bs) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (update_of_ne (bank_gt m J d i true).ne.symm _ _).trans (h.fresh i)
  · rw [update_of_ne (by unfold slot Setup.cell Setup.work; omega),h.label]
  · rw [update_of_ne (by have := high m J d 2; omega),h.prec]
  · intro i
    rw [update_of_ne (by unfold slot Setup.cell Setup.work; omega),h.mode]
  · intro i
    have hn : edgeSlot m J (i,false) ≠ slot m J d 2 := (inj _ _ _).ne (by omega)
    rw [update_of_ne hn,h.coord]
  · rw [update_of_ne ((inj m J d).ne (show dest false ≠ 2 by decide)),h.out]

noncomputable def actual (T : FanFamily A) (w : RatWeights m) (F : Face A b)
    (hy : IsMode A w.toReal b y) (c : Corner (T.widths w.toReal F y)) : IntervalResult :=
  let r := Corner.programOracle T w F hy c
  { r with steps := r.steps + extra m c.j.val c.p }

theorem calls (T : FanFamily A) (w : RatWeights m) (F : Face A b)
    (hy : IsMode A w.toReal b y) :
    Calls (actual T w F hy) y (call T w F.I (T.fan F).count F.dim true)
      (call T w F.I (T.fan F).count F.dim false) := by
  intro j t p hp u σ hs hr _ pref l h ρ
  let qh : Corner.Query T w := ⟨b,F,y,hy,h⟩
  let ql : Corner.Query T w := ⟨b,F,y,hy,l⟩
  have hh : Live qh.args (T.fan F).count F.dim true ρ := live_frame hs hr true F.I
  have hl : Live ql.args (T.fan F).count F.dim false ρ := live_frame hs hr false F.I
  exact ⟨qh.tick false,ql.tick true,qh.tick_value false,ql.tick_value true,
    call_runs qh true hh, call_runs ql false (second hl _)⟩

theorem extra_le (m J a p v : ℕ) (ha : a ≤ J) (hp : p ≤ v) (hv : 1 ≤ v) :
    extra m a p ≤ extra m J 1 * v^2 := by
  have h (k : ℕ) : extra m J k =
      extra m J 0 + (31+2*(limit m+1))*k + 8*k^2 := by
    unfold extra loadCost initCost Transfer.cost
    ring
  have hm : extra m a p ≤ extra m J p := by
    unfold extra loadCost initCost Transfer.cost
    gcongr
  apply hm.trans
  rw [h p,h 1]
  have hvv : v ≤ v^2 := by nlinarith
  have h1 := Nat.mul_le_mul_left (extra m J 0) (hv.trans hvv)
  have h2 := Nat.mul_le_mul_left (31+2*(limit m+1)) (hp.trans hvv)
  have h3 : p^2 ≤ v^2 := by gcongr
  nlinarith

noncomputable def ioBudget (T : FanFamily A) (B : Budget) :=
  B.join (Budget.unit.scale (extra m T.labels 1 + 1 : ℝ) (by positivity))

theorem actual_spec (T : FanFamily A) (w : RatWeights m) (B : Budget) (deg : ℕ)
    (F : Face A b) (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y))
    (hs : CornerSpec w.toReal y B deg c (Corner.programOracle T w F hy c)) :
    CornerSpec w.toReal y (ioBudget T B) (deg+2) c (actual T w F hy c) := by
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅,h⟩ := hs
  refine ⟨a,h₁,h₂,h₃,h₄,h₅,?_⟩
  let v := c.p+c.K+2
  let n := inputLength b + v
  have hv : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by unfold v; omega)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n v; omega)
  have he : (extra m c.j.val c.p : ℝ) ≤ (extra m T.labels 1 : ℝ) * (v:ℝ)^2 := by
    exact_mod_cast extra_le m T.labels c.j.val c.p v
      (c.j.isLt.le.trans (T.labels_le F)) (by unfold v; omega) (by unfold v; omega)
  change (((Corner.programOracle T w F hy c).steps + extra m c.j.val c.p : ℕ) : ℝ) ≤
    (v:ℝ)^(deg+2) * (ioBudget T B).soft n
  rw [Nat.cast_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Budget.soft_add_le B _ n) (by positivity))
  rw [mul_add,Budget.soft_scale,Budget.soft_unit]
  refine add_le_add (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hv (by omega)) (B.soft_nonneg n))) (he.trans ?_)
  rw [mul_comm (extra m T.labels 1 : ℝ)]
  exact mul_le_mul (pow_le_pow_right₀ hv (by omega))
    ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) hn))
    (by positivity) (by positivity)

noncomputable def probeCmd (T : FanFamily A) (w : RatWeights m) (F : Face A b) :=
  callsProbe (T.fan F) (call T w F.I (T.fan F).count F.dim true)
    (call T w F.I (T.fan F).count F.dim false)

noncomputable def trialCmd (T : FanFamily A) (w : RatWeights m) (F : Face A b) :=
  assembled (T.fan F) (probeCmd T w F)

noncomputable def timeBudget (T : FanFamily A) (w : RatWeights m) (D : Budget) (F : Face A b) :=
  let J := (T.fan F).count
  let K := transferBase m J F.dim (loadCmd J F.dim) (probeCmd T w F)
  Restart.budget ((trialCmd T w F).regs.sup id + 1)
    (Budget.unit.scale (inputFactor T) (by unfold inputFactor; positivity))
    (assemblyBudget T D K J F.dim)

/-- A complete machine trial on the prepared face store. Distribution, cost and
the split of the bit string all refer to this same execution tree. -/
theorem machine_trial (T : FanFamily A) (w : RatWeights m) :
    ∃ D : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y) (hne : (A.fiber b).Nonempty),
    let W := T.widths w.toReal F y
    let c := trialCmd T w F
    let K := c.regs.sup id + 1
    let σ := Setup.place W y (paired (Choice.raw (labelW W)) (Choice.bank [] []))
    let start := Restart.layout K σ σ
    let r := Cmd.tree (Restart.body K c) start
    let α := relMass A w.toReal b y / W.total
    let π := A.prob w.toReal b hne
    let pre := preRun (account T (actual T w F hy))
    (start 1 ≠ [] ∧ r.mass (fun _ _ => True) = 1 ∧
      (∀ u t, r.leaf u = some t → t.output = start ∨ t.output 1 = []) ∧
      (∀ u t, r.leaf u = some t → t.output 1 = [] →
        ∃ x, t.output 0 = (Code.option (Code.point m)).enc (some x)) ∧
      0 < α ∧ r.event (fun t => t.output 1 = []) α ∧
      (∀ x, r.mass (fun _ t => t.output 1 = [] ∧
        t.output 0 = (Code.option (Code.point m)).enc (some x)) = ENNReal.ofReal (α * π x)) ∧
      ∀ x, 0 ≤ π x) ∧
    r.weight (fun _ z => (z.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal ((timeBudget T w D F).soft (inputLength b)) ∧
    r.mean (fun _ z => (z.proposals : ℝ)) 1 ∧
    r.weight (fun u _ => (beforeFill pre u : ℝ≥0∞)) ≤
      2 * (T.fan F).count + (2 * F.dim + (F.dim + 1) * (2 * Decision.tailConst F.dim)) ∧
    ∀ u z, r.leaf u = some z → ∃ l v p, u = l ++ v ∧ pre.leaf l = some p ∧
      beforeFill pre u = l.length ∧
      (z.output 1 ≠ [] → v = []) ∧
      (z.output 1 = [] → p.output.dec.accept = true ∧
        (v.length : ℝ) ≤ Real.logb 2 (W.volume p.output.j)) := by
  obtain ⟨deg,B,hs⟩ := Corner.FanFamily.program_oracle_spec T w
  obtain ⟨Rb,D,ht⟩ := calls_trial T (ioBudget T B) (deg+2)
  refine ⟨D,?_⟩
  intro b F y hy hne W c K σ start r α π pre
  have spec := fun z => actual_spec T w B deg F hy z (hs F hy z).1
  obtain ⟨he,hfull,htime⟩ := ht F hy _ spec _ _ (calls T w F hy)
  have ha := Stage.account_spec T spec
  obtain ⟨hw,_⟩ := T.envelope F hy
  refine ⟨billed_contract T F hy ha he hne,?_,he.proposals hfull,body_fill_bits hy hw (T.pattern F) ha he⟩
  unfold timeBudget
  refine he.time hfull _ _ _ ?_ htime
  rw [Budget.soft_scale,Budget.soft_unit]
  have hn : 1 ≤ inputFactor T * inputLength b :=
    Nat.mul_pos (by unfold inputFactor; omega)
      (by have := A.two_le_inputLength b; omega)
  exact_mod_cast (show inputFactor T * inputLength b - 1 + 1 ≤ inputFactor T * inputLength b by omega)

/-- A fixed model and weights need only one program and budget per support. -/
theorem same_support (T : FanFamily A) (w : RatWeights m) {b' : RHS s}
    (F : Face A b) (F' : Face A b') (h : F.I = F'.I) (D : Budget) :
    trialCmd T w F = trialCmd T w F' ∧ timeBudget T w D F = timeBudget T w D F' := by
  have ht : Stage.multiplicityCmd (T.fan F) = Stage.multiplicityCmd (T.fan F') := by
    rw [T.same F F' h]
    generalize T.fan F = G
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    unfold Stage.multiplicityCmd
    congr 2
    apply List.map_congr_left
    intro j _
    let F₀ : Face A b := ⟨I,e,a⟩
    let F₁ : Face A b' := ⟨I,e',a'⟩
    have eq (is : List (Fin F₀.dim)) (k : Point F₀.dim) :
        Stage.patternCmd G j is k = Stage.patternCmd (G.transport F₁ rfl) j is k := by
      induction is generalizing k with
      | nil => rfl
      | cons i is ih =>
        exact congrArg₂ (Stage.ifZero (Stage.edgeSlot m G.count (i,false)))
          (ih (update k i 0)) (ih (update k i 1))
    exact eq _ _
  have hp : probeCmd T w F = probeCmd T w F' := by
    unfold probeCmd callsProbe calculate
    rw [ht,T.same F F' h]
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    rfl
  unfold timeBudget trialCmd
  rw [hp,T.same F F' h]
  obtain ⟨I,e,a⟩ := F
  obtain ⟨I',e',a'⟩ := F'
  obtain rfl : I = I' := h
  exact ⟨rfl,rfl⟩

/-- One time budget works for every right-hand side, by the finite set of supports. -/
theorem uniform_time (T : FanFamily A) (w : RatWeights m) (D : Budget) :
    ∃ E : Budget, ∀ {b : RHS s} (F : Face A b) (n : ℕ),
      (timeBudget T w D F).soft n ≤ E.soft n := by
  classical
  have aux (S : Finset (Finset (Fin m))) :
      ∃ E : Budget, ∀ {b : RHS s} (F : Face A b), F.I ∈ S → ∀ n : ℕ,
        (timeBudget T w D F).soft n ≤ E.soft n := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Budget.unit,by simp⟩
    | insert I S _ ih =>
      obtain ⟨E,he⟩ := ih
      by_cases ho : ∃ b : RHS s, ∃ F : Face A b, F.I = I
      · obtain ⟨b,F,hF⟩ := ho
        refine ⟨(timeBudget T w D F).join E,?_⟩
        intro b' F' h n
        rcases Finset.mem_insert.mp h with hi | hi
        · rw [(same_support T w F' F (hi.trans hF.symm) D).2]
          exact Budget.soft_le_join_left _ _ _
        · exact (he F' hi n).trans (Budget.soft_le_join_right _ _ _)
      · refine ⟨E,?_⟩
        intro b' F' h
        exact he F' ((Finset.mem_insert.mp h).resolve_left (fun heq => ho ⟨b',F',heq⟩))
  obtain ⟨E,he⟩ := aux Finset.univ
  exact ⟨E,fun F => he F (Finset.mem_univ _)⟩

end Link

end Main

end EntropyFiber.Sampler
