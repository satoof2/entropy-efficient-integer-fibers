module

public import EntropyFiber.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropyFiber.Test.Lower

/-! ## 1. Singleton output with a single zero-length leaf -/

def singletonZero : Run ℕ where
  leaf u := if u = [] then some ⟨0, 0, 0⟩ else none
  terminal u t h v hv := by
    have hu : u = [] := by by_contra hu; simp [hu] at h
    subst hu
    simp [hv]

theorem singletonZero_ae_stop : bits (singletonZero.stops fun _ _ => True)ᶜ = 0 := by
  rw [← Run.mean_one_iff, Run.mean]
  have hs : HasSum (fun u : List Bool => if u = [] then (1 : ℝ) else 0) 1 := by
    simpa using hasSum_single ([] : List Bool) (f := fun u : List Bool => if u = [] then (1 : ℝ) else 0)
      (fun u hu => ite_eq_right hu)
  refine hs.congr_fun fun u => ?_
  by_cases hu : u = []
  · subst hu; simp [singletonZero]
  · simp [singletonZero, hu]

theorem singletonZero_mean_length : singletonZero.mean (fun u _ => (u.length : ℝ)) 0 := by
  rw [Run.mean]
  refine hasSum_zero.congr_fun fun u => ?_
  by_cases hu : u = []
  · subst hu; simp [singletonZero]
  · simp [singletonZero, hu]

theorem singletonZero_lower :
    singletonZero.outputProb 0 = 1 ∧
    shannonEntropy {0} singletonZero.outputProb = 0 ∧
    shannonEntropy {0} singletonZero.outputProb ≤ 0 := by
  have hS : ∀ u t, singletonZero.leaf u = some t → t.output ∈ ({0} : Finset ℕ) := by
    intro u t h
    simp only [singletonZero] at h
    split at h
    · cases h; simp
    · cases h
  have ⟨hsum, hle⟩ :=
    singletonZero.entropy_le_mean_length_of_ae_stop singletonZero_ae_stop hS singletonZero_mean_length
  have hp : singletonZero.outputProb 0 = 1 := by simpa using hsum
  exact ⟨hp, shannonEntropy_singleton hp, hle⟩

/-! ## 2. Singleton output reached by multiple leaves -/

def singletonTwo : Run ℕ where
  leaf u := if u = [false] ∨ u = [true] then some ⟨0, 0, 0⟩ else none
  terminal u t h v hv := by
    have hu : u = [false] ∨ u = [true] := by by_contra hu; simp [hu] at h
    rcases hu with rfl | rfl <;> simp [hv]

theorem singletonTwo_sum_finset (f : List Bool → Trace ℕ → ℝ) :
    singletonTwo.mean f (f [false] ⟨0, 0, 0⟩ / 2 + f [true] ⟨0, 0, 0⟩ / 2) := by
  rw [Run.mean]
  have hsup : ∀ u ∉ ({[false], [true]} : Finset (List Bool)),
      (match singletonTwo.leaf u with
        | none => (0 : ℝ)
        | some t => f u t / 2 ^ u.length) = 0 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have : singletonTwo.leaf u = none := by simp [singletonTwo, hu.1, hu.2]
    rw [this]
  have hs : HasSum (fun u => match singletonTwo.leaf u with
      | none => (0 : ℝ)
      | some t => f u t / 2 ^ u.length)
      (∑ u ∈ ({[false], [true]} : Finset (List Bool)),
        match singletonTwo.leaf u with
        | none => (0 : ℝ)
        | some t => f u t / 2 ^ u.length) :=
    hasSum_sum_of_ne_finset_zero hsup
  have heq : (∑ u ∈ ({[false], [true]} : Finset (List Bool)),
      match singletonTwo.leaf u with
      | none => (0 : ℝ)
      | some t => f u t / 2 ^ u.length) =
      f [false] ⟨0, 0, 0⟩ / 2 + f [true] ⟨0, 0, 0⟩ / 2 := by
    simp [singletonTwo]
  exact (heq ▸ hs).congr_fun fun u => by cases singletonTwo.leaf u <;> rfl

theorem singletonTwo_lower :
    singletonTwo.outputProb 0 = 1 ∧
    shannonEntropy {0} singletonTwo.outputProb = 0 ∧
    shannonEntropy {0} singletonTwo.outputProb ≤ 1 := by
  have hstop : singletonTwo.mean (fun _ _ => 1) 1 := by
    convert singletonTwo_sum_finset (fun _ _ => 1) using 1
    norm_num
  have hE : singletonTwo.mean (fun u _ => (u.length : ℝ)) 1 := by
    convert singletonTwo_sum_finset (fun u _ => (u.length : ℝ)) using 1
    norm_num
  have hS : ∀ u t, singletonTwo.leaf u = some t → t.output ∈ ({0} : Finset ℕ) := by
    intro u t h
    simp only [singletonTwo] at h
    split at h
    · cases h; simp
    · cases h
  have ⟨hsum, hle⟩ := singletonTwo.entropy_le_mean_length_of_ae_stop
    (singletonTwo.mean_one_iff.mp hstop) hS hE
  have hp : singletonTwo.outputProb 0 = 1 := by simpa using hsum
  exact ⟨hp, shannonEntropy_singleton hp, hle⟩

/-! ## 3. Multiple leaves merging into one output (3/4 vs 1/4) -/

def threeVsOne : Run Bool where
  leaf
    | [false, false] => some ⟨false, 0, 0⟩
    | [false, true] => some ⟨false, 0, 0⟩
    | [true, false] => some ⟨false, 0, 0⟩
    | [true, true] => some ⟨true, 0, 0⟩
    | _ => none
  terminal u t h v hv := by
    cases u with
    | nil => simp at h
    | cons a u₁ =>
      cases u₁ with
      | nil => simp at h
      | cons b u₂ =>
        cases u₂ with
        | nil =>
          cases v with
          | nil => exact absurd rfl hv
          | cons c v' => cases a <;> cases b <;> rfl
        | cons _ _ => simp at h

theorem threeVsOne_mean (f : List Bool → Trace Bool → ℝ) :
    threeVsOne.mean f
      ((f [false, false] ⟨false, 0, 0⟩ + f [false, true] ⟨false, 0, 0⟩ +
        f [true, false] ⟨false, 0, 0⟩ + f [true, true] ⟨true, 0, 0⟩) / 4) := by
  rw [Run.mean]
  let S : Finset (List Bool) := {[false, false], [false, true], [true, false], [true, true]}
  have hsup : ∀ u ∉ S,
      (match threeVsOne.leaf u with
        | none => (0 : ℝ)
        | some t => f u t / 2 ^ u.length) = 0 := by
    intro u hu
    have hnone : threeVsOne.leaf u = none := by
      cases u with
      | nil => rfl
      | cons a u₁ =>
        cases u₁ with
        | nil => cases a <;> rfl
        | cons b u₂ =>
          cases u₂ with
          | nil =>
            cases a <;> cases b <;> simp [S] at hu
          | cons _ _ => cases a <;> cases b <;> rfl
    rw [hnone]
  have hs : HasSum (fun u => match threeVsOne.leaf u with
      | none => (0 : ℝ)
      | some t => f u t / 2 ^ u.length)
      (∑ u ∈ S, match threeVsOne.leaf u with
        | none => (0 : ℝ)
        | some t => f u t / 2 ^ u.length) :=
    hasSum_sum_of_ne_finset_zero hsup
  have heq : (∑ u ∈ S, match threeVsOne.leaf u with
      | none => (0 : ℝ)
      | some t => f u t / 2 ^ u.length) =
      (f [false, false] ⟨false, 0, 0⟩ + f [false, true] ⟨false, 0, 0⟩ +
        f [true, false] ⟨false, 0, 0⟩ + f [true, true] ⟨true, 0, 0⟩) / 4 := by
    simp [S, threeVsOne]
    ring
  exact (heq ▸ hs).congr_fun fun u => by cases threeVsOne.leaf u <;> rfl

theorem threeVsOne_lower :
    threeVsOne.event (fun t => t.output = false) (3 / 4) ∧
    threeVsOne.event (fun t => t.output = true) (1 / 4) ∧
    shannonEntropy {false, true} (fun b => if b then 1 / 4 else 3 / 4) ≤ 2 := by
  have hf : threeVsOne.event (fun t => t.output = false) (3 / 4) := by
    rw [Run.event]
    convert threeVsOne_mean (fun _ t => if t.output = false then 1 else 0)
    norm_num
  have ht : threeVsOne.event (fun t => t.output = true) (1 / 4) := by
    rw [Run.event]
    convert threeVsOne_mean (fun _ t => if t.output = true then 1 else 0)
    norm_num
  have hE : threeVsOne.mean (fun u _ => (u.length : ℝ)) 2 := by
    convert threeVsOne_mean (fun u _ => (u.length : ℝ)) using 1
    norm_num
  have hle : shannonEntropy {false, true} (fun b => if b then 1 / 4 else 3 / 4) ≤ 2 := by
    refine threeVsOne.shannonEntropy_le_mean_length ?_ hE
    intro b _
    cases b
    · simpa using hf
    · simpa using ht
  exact ⟨hf, ht, hle⟩

/-! ## 4. Countably many leaves merging into two outputs, stopping almost surely -/

/-- The geometric word `true^n ++ [false]` of length `n + 1`. -/
def geomWord (n : ℕ) : List Bool := List.replicate n true ++ [false]

theorem geomWord_length (n : ℕ) : (geomWord n).length = n + 1 := by
  simp [geomWord]

theorem geomWord_injective : Function.Injective geomWord := by
  intro m n h
  have := congrArg List.length h
  simpa [geomWord_length] using this

theorem geomWord_prefix_eq {m n : ℕ} {v : List Bool}
    (h : geomWord m ++ v = geomWord n) : m = n ∧ v = [] := by
  have hlen : m + 1 + v.length = n + 1 := by
    have := congrArg List.length h
    simpa [geomWord_length] using this
  have hmn : m ≤ n := by omega
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact ⟨rfl, List.append_cancel_left (h.trans (List.append_nil _).symm)⟩
  · have hidx : (geomWord m ++ v)[m]'(by simp [geomWord_length]; omega) =
        (geomWord n)[m]'(by simp [geomWord_length]; omega) := by
      simp [h]
    have hlhs : (geomWord m ++ v)[m]'(by simp [geomWord_length]; omega) = false := by
      rw [List.getElem_append_left (by simp [geomWord_length])]
      simp [geomWord]
    have hrhs : (geomWord n)[m]'(by simp [geomWord_length]; omega) = true := by
      simp [geomWord, List.getElem_append_left, hlt]
    rw [hlhs, hrhs] at hidx
    cases hidx

/-- Count leading `true`s before a single terminating `false`. -/
def geomCount : List Bool → Option ℕ
  | [false] => some 0
  | true :: rest => (geomCount rest).map (· + 1)
  | _ => none

theorem geomCount_geomWord (n : ℕ) : geomCount (geomWord n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geomWord, List.replicate_succ, List.cons_append, geomCount]
    rw [show List.replicate n true ++ [false] = geomWord n from rfl, ih]
    rfl

theorem geomWord_of_geomCount {u : List Bool} {n : ℕ} (h : geomCount u = some n) :
    u = geomWord n := by
  induction u generalizing n with
  | nil => simp [geomCount] at h
  | cons b rest ih =>
    cases b with
    | false =>
      cases rest with
      | nil =>
        simp [geomCount] at h
        subst h
        rfl
      | cons _ _ => simp [geomCount] at h
    | true =>
      simp only [geomCount, Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      rw [ih hm]
      rfl

/-- Countably many leaves: `true^n ++ [false]` outputs `decide (n % 2 = 0)`.
Both `true` (even `n`) and `false` (odd `n`) have infinitely many leaves. -/
def geomMod2 : Run Bool where
  leaf u := (geomCount u).map fun n => ⟨decide (n % 2 = 0), 0, 0⟩
  terminal u t h v hv := by
    simp only [Option.map_eq_some_iff] at h ⊢
    obtain ⟨m, hm, _⟩ := h
    have hu := geomWord_of_geomCount hm
    cases h' : geomCount (u ++ v) with
    | none => rfl
    | some n =>
      have huv := geomWord_of_geomCount h'
      rw [hu] at huv
      exact absurd (geomWord_prefix_eq huv).2 hv

theorem geomMod2_leaf_geomWord (n : ℕ) :
    geomMod2.leaf (geomWord n) = some ⟨decide (n % 2 = 0), 0, 0⟩ := by
  simp [geomMod2, geomCount_geomWord]

theorem geomMod2_leaf_none {u : List Bool} (h : ¬ ∃ n, u = geomWord n) :
    geomMod2.leaf u = none := by
  simp only [geomMod2]
  cases hc : geomCount u with
  | none => rfl
  | some n => exact absurd ⟨n, geomWord_of_geomCount hc⟩ h

theorem geomMod2_hasSum (f : ℕ → ℝ) (a : ℝ)
    (hf : HasSum (fun n => f n / (2 : ℝ) ^ (n + 1)) a) :
    HasSum (fun u => match geomMod2.leaf u with
      | none => (0 : ℝ)
      | some _ => f (u.length - 1) / (2 : ℝ) ^ u.length) a := by
  rw [← geomWord_injective.hasSum_iff]
  · refine hf.congr_fun fun n => ?_
    simp only [Function.comp_apply, geomMod2_leaf_geomWord, geomWord_length, Nat.add_sub_cancel]
  · intro u hu
    have hnot : ¬ ∃ n, u = geomWord n := by
      rintro ⟨n, rfl⟩
      exact hu (Set.mem_range_self n)
    rw [geomMod2_leaf_none hnot]

theorem geomMod2_ae_stop : bits (geomMod2.stops fun _ _ => True)ᶜ = 0 := by
  rw [← Run.mean_one_iff, Run.mean]
  have hgeom : HasSum (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n + 1)) 1 := by
    have h1 := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h2 := h1.mul_left (1 / 2 : ℝ)
    convert h2 using 1
    · funext n
      rw [one_div_pow, pow_succ']
      ring
    · norm_num
  exact (geomMod2_hasSum (fun _ => 1) 1 hgeom).congr_fun fun u => by cases geomMod2.leaf u <;> rfl

theorem geomMod2_mean_length : geomMod2.mean (fun u _ => (u.length : ℝ)) 2 := by
  rw [Run.mean]
  have hnat : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) 2 := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hadd := (h1.add h2).mul_left (1 / 2 : ℝ)
    convert hadd using 1
    · funext n
      push_cast
      rw [one_div_pow, pow_succ']
      ring
    · norm_num
  have hmain := geomMod2_hasSum (fun n => ((n + 1 : ℕ) : ℝ)) 2 hnat
  refine hmain.congr_fun fun u => ?_
  cases hu : geomMod2.leaf u with
  | none => rfl
  | some t =>
    by_cases hex : ∃ n, u = geomWord n
    · obtain ⟨n, rfl⟩ := hex
      simp [geomWord_length]
    · rw [geomMod2_leaf_none hex] at hu
      cases hu

/-- Countably many leaves, almost sure termination, two outputs each with infinitely many leaves:
output probabilities sum to 1 and Shannon entropy is bounded above by expected length `2`. -/
theorem geomMod2_lower :
    geomMod2.outputProb false + geomMod2.outputProb true = 1 ∧
    shannonEntropy {false, true} geomMod2.outputProb ≤ 2 := by
  have hS : ∀ u t, geomMod2.leaf u = some t → t.output ∈ ({false, true} : Finset Bool) := by
    intro _ t _; cases t.output <;> simp
  have ⟨hsum, hle⟩ :=
    geomMod2.entropy_le_mean_length_of_ae_stop geomMod2_ae_stop hS geomMod2_mean_length
  exact ⟨by simpa using hsum, hle⟩

/-! ## 5. Concrete Model singleton fiber check -/

def oneCellModel : Model 1 1 where
  A := !![1]
  total := 0
  ones := fun i => by fin_cases i; rfl

theorem oneCell_fiber (n : ℕ) :
    oneCellModel.fiber ![((n : ℤ))] = {fun _ => n} := by
  ext x
  simp only [Model.mem_fiber, Model.feasible, oneCellModel, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    fin_cases i
    have h0 := congrFun h 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, one_mul] at h0
    exact_mod_cast h0
  · rintro rfl
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]

theorem oneCell_entropy_zero (w : Weights 1) (n : ℕ)
    (h : (oneCellModel.fiber ![((n : ℤ))]).Nonempty) :
    oneCellModel.entropy w ![((n : ℤ))] h = 0 :=
  oneCellModel.entropy_singleton w ![((n : ℤ))] h (oneCell_fiber n)

end EntropyFiber.Test.Lower
