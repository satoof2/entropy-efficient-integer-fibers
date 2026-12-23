module
public import EntropyFiber.Streams
import Mathlib.Tactic.NormNum

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace EntropyFiber.Test.Streams
open Cmd

/-! ## Divergence -/

/-- Stop at once on true and run forever on false. -/
def half : Run Unit where
  leaf u := if u = [true] then some ⟨(), 0, 0⟩ else none
  terminal u t h v hv := by
    have hu : u = [true] := by by_contra hu; simp [hu] at h
    simp [hu, hv]

theorem half_mass : half.mass (fun _ _ => True) = 2⁻¹ := by
  have h : half.leaf [true] = some ⟨(), 0, 0⟩ := by simp [half]
  have hm := half.mass_leaf h
  rw [List.length_singleton, pow_one] at hm
  rw [← hm]
  refine Run.weight_congr _ fun u t ht => ?_
  have hu : u = [true] := by by_contra hu; simp [half, hu] at ht
  simp [hu]

/-- Half of the probability is divergence, although the mean number of bits is finite. -/
theorem half_diverges : bits (half.stops fun _ _ => True)ᶜ = 2⁻¹ ∧
    ¬ half.mean (fun _ _ => 1) 1 ∧ half.mean (fun u _ => u.length) (1 / 2) := by
  have h : bits (half.stops fun _ _ => True)ᶜ = 2⁻¹ := by
    rw [Run.diverges, half_mass, ENNReal.one_sub_inv_two]
  refine ⟨h, fun h' => ?_, ?_⟩
  · rw [Run.mean_one_iff, h] at h'
    simp at h'
  · have e : (match half.leaf [true] with
      | none => (0 : ℝ)
      | some _ => ([true].length : ℝ) / 2 ^ [true].length) = 1 / 2 := by simp [half]
    rw [Run.mean, ← e]
    refine hasSum_single [true] fun u hu => ?_
    have : half.leaf u = none := ite_eq_right hu
    rw [this]

/-- A loop that never ends has no leaves and mass zero. -/
theorem dead_loop (σ : Store) (h : σ 1 ≠ []) (P : List Bool → Trace Store → Prop) :
    (tree (loop 1 skip) σ).mass P = 0 := by
  have none : ∀ u, (tree (loop 1 skip) σ).leaf u = none := by
    intro u
    by_contra hu
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hu
    obtain ⟨l, hl, -⟩ := Exec.loop_iff.mp (tree_leaf.mp ht)
    generalize hτ : t.output = τ at hl
    clear hτ ht hu
    induction l with
    | nil => cases hl with | nil h' => exact h h'
    | cons a l ih =>
      cases hl with
      | cons _ b hl =>
        generalize a.bits = x, a.steps = n, a.proposals = p at b
        cases b
        exact ih hl
  simp [Run.mass, Run.weight, none]

/-! ## A retry: uniform choice among three values -/

/-- Two bits per trial. The word 11 is rejected; registers 2 and 3 hold the accepted word. -/
def trial : Cmd := readBit 2 ;; readBit 3 ;;
  branch 2 skip (pop 1) (branch 3 skip (pop 1) (pop 2 ;; pop 3))

def start : Store := fun r => if r = 1 then [true] else []

def result (a b : Bool) : Store := fun r => if r = 2 then [a] else if r = 3 then [b] else []

theorem trial_weight (g : List Bool → Trace Store → ℝ≥0∞) : (tree trial start).weight g =
    2⁻¹ * (2⁻¹ * g [false, false] ⟨result false false, 4, 0⟩ +
      2⁻¹ * g [false, true] ⟨result false true, 4, 0⟩) +
    2⁻¹ * (2⁻¹ * g [true, false] ⟨result true false, 5, 0⟩ +
      2⁻¹ * g [true, true] ⟨start, 6, 0⟩) := by
  let σ (a b : Bool) : Store := fun r => if r = 1 then [true] else result a b r
  have two : ∀ a b, Function.update (Function.update start 2 (a :: start 2)) 3
      (b :: Function.update start 2 (a :: start 2) 3) = σ a b := by
    intro a b; funext r
    by_cases h₃ : r = 3 <;> by_cases h₂ : r = 2 <;> by_cases h₁ : r = 1 <;>
      simp_all [σ, start, result]
  have one : ∀ a b, Function.update (σ a b) 1 (σ a b 1).tail = result a b := by
    intro a b; funext r
    by_cases h₁ : r = 1 <;> simp_all [σ, result]
  have back : Function.update (Function.update (σ true true) 2 (σ true true 2).tail) 3
      (Function.update (σ true true) 2 (σ true true 2).tail 3).tail = start := by
    funext r
    by_cases h₃ : r = 3 <;> by_cases h₂ : r = 2 <;> by_cases h₁ : r = 1 <;>
      simp_all [σ, start, result]
  have zero : ∀ b, Exec (branch 2 skip (pop 1) (branch 3 skip (pop 1) (pop 2 ;; pop 3)))
      (σ false b) [] 2 0 (result false b) := fun b => .branch (one false b ▸ .pop)
  have ten : Exec (branch 2 skip (pop 1) (branch 3 skip (pop 1) (pop 2 ;; pop 3)))
      (σ true false) [] 3 0 (result true false) := .branch (.branch (one true false ▸ .pop))
  have eleven : Exec (branch 2 skip (pop 1) (branch 3 skip (pop 1) (pop 2 ;; pop 3)))
      (σ true true) [] 4 0 start := .branch (.branch (back ▸ .seq .pop .pop))
  rw [trial, weight_seq, weight_readBit]
  simp only [weight_seq, weight_readBit, two]
  rw [weight_det _ (zero false), weight_det _ (zero true), weight_det _ ten, weight_det _ eleven]
  rfl

theorem quarter : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num

theorem start_ne (a b : Bool) : result a b ≠ start := fun h => by
  have := congrFun h 1; simp [result, start] at this

theorem trial_fail : (tree trial start).mass (fun _ t => t.output = start) = 4⁻¹ := by
  rw [Run.mass, trial_weight]
  simp [start_ne, quarter]

theorem trial_body (u : List Bool) (t : Trace Store) (h : (tree trial start).leaf u = some t) :
    t.output = start ∨ t.output 1 = [] := by
  classical
  by_contra hn
  have zero : (tree trial start).mass (fun _ t => ¬(t.output = start ∨ t.output 1 = [])) = 0 := by
    rw [Run.mass, trial_weight]
    simp [result]
  rw [Run.mass, Run.weight, tsum_eq_zero_iff] at zero
  have h₀ := zero u
  simp only [h, Option.elim_some, ite_eq_left hn, one_mul] at h₀
  simp at h₀

/-- Each of the three words has probability 1/3, and the unbounded loop halts almost surely. -/
theorem uniform_three :
    (tree (loop 1 trial) start).mass (fun _ t => t.output = result false false) = 3⁻¹ ∧
    (tree (loop 1 trial) start).mass (fun _ t => t.output = result false true) = 3⁻¹ ∧
    (tree (loop 1 trial) start).mass (fun _ t => t.output = result true false) = 3⁻¹ ∧
    (tree (loop 1 trial) start).mass (fun _ _ => True) = 1 := by
  have h1 : start 1 ≠ [] := by simp [start]
  have fail : (tree trial start).mass (fun _ t => t.output = start) < 1 := by
    rw [trial_fail]; simp
  have third : (4⁻¹ : ℝ≥0∞) / (1 - 4⁻¹) = 3⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.div_ne_top (by simp)
      (tsub_pos_of_lt (by simp)).ne') (by simp), ENNReal.toReal_div,
      ENNReal.toReal_sub_of_le (by simp) (by simp)]
    norm_num
  have ne : ∀ a b a' b', result a b = result a' b' ↔ a = a' ∧ b = b' := by
    intro a b a' b'
    constructor
    · intro h
      have h₂ := congrFun h 2
      have h₃ := congrFun h 3
      simp [result] at h₂ h₃
      exact ⟨h₂, h₃⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have out : ∀ a b, result a b 1 = [] := fun a b => by simp [result]
  refine ⟨?_, ?_, ?_, retry_halts h1 trial_body ?_ fail⟩
  all_goals first
    | rw [retry (fun τ => τ = _) h1 trial_body fail, trial_fail, ← third, Run.mass, trial_weight]
      simp [ne, out, h1, quarter]
    | rw [Run.mass, trial_weight]
      simp [ENNReal.inv_two_add_inv_two]

/-! ## Two rows in an adaptive order -/

/-- Start with row 0. Stay there after a zero and move to row 1 after a one. -/
def alternate : List Bool → Fin 2 := fun u => if u.getLast? = some true then 1 else 0

theorem alternate_requests : requests alternate [false, true, true] = [0, 0, 1] := by
  decide

theorem alternate_mass : rows (Fin 2) (sees alternate [false, true, true]) = 2⁻¹ ^ 3 :=
  rows_sees _ _

/-- After 0,1,1 row 0 resumes at its third bit and row 1 at its second. -/
theorem alternate_rest (ω : Fin 2 × ℕ → Bool) (n : ℕ) :
    rest alternate [false, true, true] ω (0, n) = ω (0, 2 + n) ∧
    rest alternate [false, true, true] ω (1, n) = ω (1, 1 + n) := by
  rw [rest_apply, rest_apply, alternate_requests]
  exact ⟨rfl, rfl⟩

end EntropyFiber.Test.Streams
