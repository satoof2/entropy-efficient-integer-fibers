module
public import EntropyFiber.Machine
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
namespace EntropyFiber.Test
open Cmd

/-! Rejection with a fair coin. The execution on the all-zero stream diverges. -/

def round : Cmd := propose ;; readBit 2 ;; Cmd.branch 2 skip (pop 2) (pop 2 ;; pop 1)
def retry : Cmd := push 1 true ;; Cmd.loop 1 round ;; push 0 false

def live : Store := Function.update (fun _ => []) 1 [true]

theorem round_false : Exec round live [false] 4 1 live := by
  have h : Exec (Cmd.branch 2 skip (pop 2) (pop 2 ;; pop 1)) (Function.update live 2 [false])
      [] 2 0 live := by
    refine .branch (n := 1) ?_
    have := Exec.pop (σ := Function.update live 2 [false]) (r := 2)
    have e : Function.update (Function.update live 2 [false]) 2
        ((Function.update live 2 [false]) 2).tail = live := by
      funext r; by_cases h : r = 2 <;> simp [h, live]
    rw [e] at this
    simpa [select] using this
  exact .seq .propose (.seq (.readBit false) h)

theorem round_true : Exec round live [true] 5 1 (fun _ => []) := by
  have h : Exec (Cmd.branch 2 skip (pop 2) (pop 2 ;; pop 1)) (Function.update live 2 [true])
      [] 3 0 (fun _ => []) := by
    refine .branch (n := 2) ?_
    have := (Exec.pop (σ := Function.update live 2 [true]) (r := 2)).seq (Exec.pop (r := 1))
    have e : (Function.update (Function.update (Function.update live 2 [true]) 2
        ((Function.update live 2 [true]) 2).tail) 1
        ((Function.update (Function.update live 2 [true]) 2
        ((Function.update live 2 [true]) 2).tail) 1).tail) = fun _ => [] := by
      funext r
      by_cases h : r = 1
      · subst h; simp [live]
      · by_cases h' : r = 2 <;> simp [h, h', live]
    rw [e] at this
    simpa [select] using this
  exact .seq .propose (.seq (.readBit true) h)

theorem retry_loop (k : ℕ) : Exec (Cmd.loop 1 round) live (List.replicate k false ++ [true])
    (5 * k + 7) (k + 1) (fun _ => []) := by
  induction k with
  | zero => exact .again (by simp [live]) round_true (.done rfl)
  | succ k ih =>
    have := Exec.again (by simp [live]) round_false ih
    rw [List.replicate_succ, List.cons_append, show 5 * (k + 1) + 7 = 4 + (5 * k + 7) + 1 by ring,
      show k + 1 + 1 = 1 + (k + 1) by ring]
    exact this

noncomputable def retryRun : Run (Outcome 0) := retry.toRun (fun _ => []) (Code.point 0).option

/-- Every failed round contributes one bit, one proposal and its time. -/
theorem retry_leaf (k : ℕ) : retryRun.leaf (List.replicate k false ++ [true]) =
    some ⟨none, 5 * k + 9, k + 1⟩ := by
  refine leaf_iff.mpr ⟨Function.update (fun _ => []) 0 [false], ?_, rfl⟩
  have := Exec.push.seq ((retry_loop k).seq (Exec.push (r := 0) (a := false)))
  simp only [List.nil_append, List.append_nil] at this
  show Exec retry _ _ (5 * k + 9) (k + 1) _
  rw [show 5 * k + 9 = 1 + (5 * k + 7 + 1) by ring, show k + 1 = 0 + (k + 1 + 0) by ring]
  exact this

theorem retry_diverges (k : ℕ) : retryRun.leaf (List.replicate k false) = none := by
  by_contra h
  obtain ⟨t, h⟩ := Option.ne_none_iff_exists'.mp h
  have := retryRun.terminal _ t h [true] (by simp)
  rw [retry_leaf] at this
  cases this

theorem zeros_or (u : List Bool) : (∃ k, u = List.replicate k false) ∨
    ∃ k w, u = List.replicate k false ++ [true] ++ w := by
  induction u with
  | nil => exact .inl ⟨0, rfl⟩
  | cons a u ih =>
    cases a with
    | true => exact .inr ⟨0, u, rfl⟩
    | false =>
      rcases ih with ⟨k, rfl⟩ | ⟨k, w, rfl⟩
      · exact .inl ⟨k + 1, rfl⟩
      · exact .inr ⟨k + 1, w, rfl⟩

theorem retry_mean {f : List Bool → Trace (Outcome 0) → ℝ} {a : ℝ}
    (h : HasSum (fun k : ℕ => f (List.replicate k false ++ [true]) ⟨none, 5 * k + 9, k + 1⟩ /
      2 ^ (k + 1)) a) : retryRun.mean f a := by
  have inj : Function.Injective (fun k : ℕ => List.replicate k false ++ [true]) := fun i j e => by
    simpa using congrArg List.length e
  refine (inj.hasSum_iff ?_).mp ?_
  · intro u hu
    have : retryRun.leaf u = none := by
      rcases zeros_or u with ⟨k, rfl⟩ | ⟨k, w, rfl⟩
      · exact retry_diverges k
      · refine retryRun.terminal _ _ (retry_leaf k) w ?_
        rintro rfl
        exact hu ⟨k, by simp⟩
    simp only [this]
  · convert h using 2 with k
    simp only [Function.comp, retry_leaf, List.length_append, List.length_replicate,
      List.length_singleton]

theorem half : HasSum (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 1)) 1 := by
  convert hasSum_geometric_two' 1 using 2 with k
  rw [pow_succ]; field_simp

theorem half_mul : HasSum (fun k : ℕ => (k : ℝ) / 2 ^ (k + 1)) 1 := by
  have := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (1 / 2)
  convert this using 2 with k
  · rw [pow_succ, one_div_pow]; field_simp
  · norm_num

theorem retry_halts : retryRun.mean (fun _ _ => 1) 1 := retry_mean half

theorem retry_proposals : retryRun.mean (fun _ t => t.proposals) 2 := by
  refine retry_mean ?_
  convert half_mul.add half using 2 with k
  · push_cast; ring
  · norm_num

theorem retry_steps : retryRun.mean (fun _ t => t.steps) 14 := by
  refine retry_mean ?_
  convert (half_mul.mul_left 5).add (half.mul_left 9) using 2 with k
  · push_cast; ring
  · norm_num

/-! Input, output and deterministic enumeration. -/

/-- The signs and the digit of zero are counted: (-5,0) has length 4 + 2. -/
theorem signed_input : load ![-5, 0] 1 = [true, true, false, true] ∧
    load ![-5, 0] 2 = [false, false] ∧ inputLength ![-5, 0] = 6 := by
  have five : Nat.bits 5 = [true, false, true] := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [load, intBits, natBits, five]
  · simp [load, intBits, natBits]
  · simp [inputLength, ← Nat.size_eq_bits_len, five]

theorem empty_list {s m : ℕ} (b : RHS s) :
    ((bitMachine s m).enumerate (push 0 false) b).leaf [] = some ⟨[], 1, 0⟩ :=
  leaf_iff.mpr ⟨_, .push, rfl⟩

/-- The final statements accept this machine without further data. -/
example {s m : ℕ} (A : Model s m) (w : RatWeights m) : Prop :=
  TheoremAB (bitMachine s m) A w ∧ AllModes (bitMachine s m) A w ∧ TheoremD (bitMachine s m) A w

/-- Halting without a complete output is not a leaf. -/
theorem missing_output {s m : ℕ} (b : RHS s) (u : List Bool) :
    ((bitMachine s m).sample skip b).leaf u = none := by
  by_contra h
  obtain ⟨t, h⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨x, n, p⟩ := t
  obtain ⟨τ, h, o⟩ := leaf_iff.mp h
  cases h
  cases x <;> simp [Code.option] at o

/-! Composition of costs on a concrete loop: v copies of a word of length L. -/

def repeatCopy : Cmd := Cmd.loop 3 (pop 3 ;; copy 1 2 4)

def stage (x : ℕ × List Bool) (j : ℕ) : Store
  | 1 => x.2
  | 2 => (List.replicate j x.2).flatten
  | 3 => List.replicate (x.1 + 1 - j) true
  | _ => []

theorem repeatCopy_affordable : Affordable repeatCopy (fun x : ℕ × List Bool => x.2.length)
    (fun x => x.1 + 1) (fun x => stage x 0) (fun x => stage x (x.1 + 1)) := by
  have hv : ∀ x : ℕ × List Bool, 1 ≤ x.1 + 1 := fun x => by omega
  refine Affordable.loop hv (K := fun x => x.1 + 1) (s := stage) 1 1 (by simp)
    (fun x j hj => ?_) (fun x => by simp [stage]) ?_
  · simp only [stage, ne_eq, List.replicate_eq_nil_iff]; omega
  · refine affordable_iff.mpr ⟨fun y => 1 + (9 * y.1.1.2.length + 2), ?_, ?_⟩
    · refine ⟨0, Budget.unit.scale 12 (by norm_num), fun y => ?_⟩
      rw [Budget.soft_scale, Budget.soft_unit]
      push_cast
      linarith [(Nat.cast_nonneg y.1.1.1 : (0 : ℝ) ≤ y.1.1.1),
        (Nat.cast_nonneg y.1.1.2.length : (0 : ℝ) ≤ y.1.1.2.length)]
    · rintro ⟨⟨⟨v, l⟩, j⟩, hj⟩
      have h := (Runs.pop (σ := stage (v, l) j) (r := 3)).seq
        (copy_runs (a := 1) (b := 2) (t := 4) (by omega) (by omega) (by omega) _ (by simp [stage]))
      refine (h.congr ?_).mono (by simp [stage])
      funext r
      match r with
      | 0 => simp [stage]
      | 1 => simp [stage]
      | 2 => simp [stage, List.replicate_succ]
      | 3 =>
        simp only [stage, Function.update_of_ne (show 3 ≠ 2 by omega), Function.update_self,
          List.tail_replicate]
        congr 1
      | r + 4 => simp [stage]

/-- The class has content: at fixed precision a quadratic cost is excluded. -/
theorem quadratic_excluded : ¬PolySoft (fun n : ℕ => n) (fun _ => 1) (fun n => (n : ℝ) ^ 2) := by
  rintro ⟨a, B, h⟩
  have hB := B.positive
  have hc : 0 < 1 / (16 * B.factor) := by positivity
  have small := (Real.isLittleO_pow_log_id_atTop (n := B.degree)).bound hc
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp small
  obtain ⟨n, hn⟩ := exists_nat_ge (max x 1)
  have hn1 : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have h₁ := (le_abs_self _).trans (hx (n + 3) (by linarith [le_max_left x 1]))
  rw [id, Real.norm_of_nonneg (by linarith)] at h₁
  have h₂ := h n
  simp only [Budget.soft, Nat.cast_one, one_pow, one_mul] at h₂
  push_cast at h₂
  rw [show (2 : ℝ) + (n + 1) = n + 3 by ring] at h₂
  have h₃ : (n : ℝ) ^ 2 ≤ B.factor * (n + 1) * (1 / (16 * B.factor) * (n + 3)) :=
    h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ : B.factor * (n + 1) * (1 / (16 * B.factor) * (n + 3)) = ((n : ℝ) + 1) * (n + 3) / 16 := by
    field_simp
  nlinarith

end EntropyFiber.Test
