module

public import EntropyFiber.Renewal
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropyFiber.Test.Renewal
open Cmd

/-! ## 1. Correlated cost and success within a trial (Section 14.10) -/

/-- A retry body where failure is fast (3 steps, 0 proposals) and acceptance is slow
(9 steps, 1 proposal). Cost and outcome are strongly correlated within each trial. -/
def slowAcceptTrial : Cmd :=
  readBit 2 ;;
  branch 2 skip
    (pop 2)
    (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose)

def startStore : Store := fun r => if r = 1 then [true] else []

def doneStore : Store := fun _ => []

theorem startStore_ne : startStore 1 ≠ [] := by simp [startStore]

theorem doneStore_ne_start : doneStore ≠ startStore := fun h => by
  have := congrFun h 1
  simp [doneStore, startStore] at this

theorem slowAcceptTrial_weight (g : List Bool → Trace Store → ℝ≥0∞) :
    (tree slowAcceptTrial startStore).weight g =
      2⁻¹ * g [false] ⟨startStore, 3, 0⟩ + 2⁻¹ * g [true] ⟨doneStore, 9, 1⟩ := by
  let σ (b : Bool) : Store := Function.update startStore 2 (b :: startStore 2)
  have hfail_store : Function.update (σ false) 2 (σ false 2).tail = startStore := by
    funext r
    by_cases h2 : r = 2
    · subst h2; simp [σ, startStore]
    · simp [σ, h2]
  have hfail : Exec (branch 2 skip (pop 2)
      (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose))
      (σ false) [] 2 0 startStore := by
    refine .branch ?_
    have : select (σ false 2) skip (pop 2)
        (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose) = pop 2 := by
      simp [σ, startStore, select]
    rw [this]
    exact hfail_store ▸ .pop
  have hsucc : Exec (branch 2 skip (pop 2)
      (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose))
      (σ true) [] 8 1 doneStore := by
    refine .branch ?_
    have : select (σ true 2) skip (pop 2)
        (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose) =
        (push 3 true ;; push 3 true ;; pop 3 ;; pop 3 ;; pop 2 ;; pop 1 ;; propose) := by
      simp [σ, startStore, select]
    rw [this]
    have hstep1 : Exec (push 3 true) (σ true) [] 1 0
        (Function.update (σ true) 3 [true]) := by
      have h3 : σ true 3 = [] := by simp [σ, startStore]
      simpa [h3] using (Exec.push (σ := σ true) (r := 3) (a := true))
    have hstep2 : Exec (push 3 true) (Function.update (σ true) 3 [true]) [] 1 0
        (Function.update (σ true) 3 [true, true]) := by
      have := Exec.push (σ := Function.update (σ true) 3 [true]) (r := 3) (a := true)
      simpa using this
    have hstep3 : Exec (pop 3) (Function.update (σ true) 3 [true, true]) [] 1 0
        (Function.update (σ true) 3 [true]) := by
      have := Exec.pop (σ := Function.update (σ true) 3 [true, true]) (r := 3)
      simpa using this
    have hstep4 : Exec (pop 3) (Function.update (σ true) 3 [true]) [] 1 0 (σ true) := by
      have := Exec.pop (σ := Function.update (σ true) 3 [true]) (r := 3)
      have heq : Function.update (Function.update (σ true) 3 [true]) 3 [] = σ true := by
        funext r; by_cases h3 : r = 3 <;> simp_all [σ, startStore]
      simpa [heq] using this
    have hstep5 : Exec (pop 2) (σ true) [] 1 0 startStore := by
      have := Exec.pop (σ := σ true) (r := 2)
      have heq : Function.update (σ true) 2 (σ true 2).tail = startStore := by
        funext r; by_cases h2 : r = 2 <;> simp_all [σ, startStore]
      simpa [heq] using this
    have hstep6 : Exec (pop 1) startStore [] 1 0 doneStore := by
      have := Exec.pop (σ := startStore) (r := 1)
      have heq : Function.update startStore 1 (startStore 1).tail = doneStore := by
        funext r; by_cases h1 : r = 1 <;> simp_all [startStore, doneStore]
      simpa [heq] using this
    exact hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq (hstep5.seq (hstep6.seq .propose)))))
  rw [slowAcceptTrial, weight_seq, weight_readBit]
  change 2⁻¹ * (tree (branch 2 skip (pop 2) _) (σ false)).weight
      (fun v t' => g ([false] ++ v) ⟨t'.output, 1 + t'.steps, 0 + t'.proposals⟩) +
    2⁻¹ * (tree (branch 2 skip (pop 2) _) (σ true)).weight
      (fun v t' => g ([true] ++ v) ⟨t'.output, 1 + t'.steps, 0 + t'.proposals⟩) = _
  rw [weight_det _ hfail, weight_det _ hsucc]
  rfl

theorem slowAcceptTrial_body (u : List Bool) (t : Trace Store)
    (h : (tree slowAcceptTrial startStore).leaf u = some t) :
    t.output = startStore ∨ t.output 1 = [] := by
  classical
  by_contra hn
  have hzero : (tree slowAcceptTrial startStore).mass
      (fun _ t => ¬(t.output = startStore ∨ t.output 1 = [])) = 0 := by
    rw [Run.mass, slowAcceptTrial_weight]
    simp [doneStore]
  rw [Run.mass, Run.weight, tsum_eq_zero_iff] at hzero
  have h0 := hzero u
  simp only [h, Option.elim_some, ite_eq_left hn, one_mul] at h0
  simp at h0

theorem slowAcceptTrial_halts :
    (tree slowAcceptTrial startStore).mass (fun _ _ => True) = 1 := by
  rw [Run.mass, slowAcceptTrial_weight]
  simp [ENNReal.inv_two_add_inv_two]

theorem slowAcceptTrial_succ :
    (tree slowAcceptTrial startStore).mass (fun _ t => t.output 1 = []) = 2⁻¹ := by
  rw [Run.mass, slowAcceptTrial_weight]
  simp [startStore, doneStore]

/-- Despite strong correlation between cost and acceptance, the retry loop has:
- expected total bits = `1 / (1/2) = 2`,
- expected total proposals = `(1/2) / (1/2) = 1`,
- expected total steps = `(6 + 1) / (1/2) + 1 = 15`. -/
theorem slowAccept_renewal_means :
    (tree (loop 1 slowAcceptTrial) startStore).mean (fun u _ => (u.length : ℝ)) 2 ∧
    (tree (loop 1 slowAcceptTrial) startStore).mean (fun _ t => (t.proposals : ℝ)) 1 ∧
    (tree (loop 1 slowAcceptTrial) startStore).mean (fun _ t => (t.steps : ℝ)) 15 := by
  have hsucc_ev : (tree slowAcceptTrial startStore).event (fun t => t.output 1 = []) (1 / 2) := by
    rw [Run.event_iff]
    refine ⟨by norm_num, ?_⟩
    rw [slowAcceptTrial_succ, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hbits_one : (tree slowAcceptTrial startStore).mean (fun u _ => (u.length : ℝ)) 1 := by
    rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
    refine ⟨by norm_num, ?_⟩
    rw [slowAcceptTrial_weight]
    simp [ENNReal.inv_two_add_inv_two]
  have hprop_one : (tree slowAcceptTrial startStore).mean (fun _ t => (t.proposals : ℝ)) (1 / 2) := by
    rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
    refine ⟨by norm_num, ?_⟩
    rw [slowAcceptTrial_weight]
    simp [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsteps_one : (tree slowAcceptTrial startStore).mean (fun _ t => (t.steps : ℝ)) 6 := by
    rw [Run.mean_iff _ (fun _ _ => Nat.cast_nonneg _)]
    refine ⟨by norm_num, ?_⟩
    rw [slowAcceptTrial_weight]
    simp only [Nat.cast_ofNat]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 9),
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hb := retry_mean_bits startStore_ne slowAcceptTrial_body slowAcceptTrial_halts
    (by norm_num : (0 : ℝ) < 1 / 2) hsucc_ev hbits_one
  have hp := retry_mean_proposals startStore_ne slowAcceptTrial_body slowAcceptTrial_halts
    (by norm_num : (0 : ℝ) < 1 / 2) hsucc_ev hprop_one
  have hs := retry_mean_steps startStore_ne slowAcceptTrial_body slowAcceptTrial_halts
    (by norm_num : (0 : ℝ) < 1 / 2) hsucc_ev hsteps_one
  norm_num at hb hp hs
  exact ⟨hb, hp, hs⟩

/-! ## 2. Additive bit bound with completion only on acceptance (Section 14.11) -/

/-- Reads 1 decision bit; if `true` (accept), reads 2 additional completion bits and stops.
Total bits = 1 on failure, 3 on acceptance. -/
def splitTrial : Cmd :=
  readBit 2 ;;
  branch 2 skip
    (pop 2)
    (readBit 3 ;; readBit 3 ;; pop 2 ;; pop 1)

def splitOut (a b : Bool) : Store := fun r => if r = 3 then [b, a] else []

theorem splitTrial_bits_bound :
    (tree (loop 1 splitTrial) startStore).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 4 := by
  let σ (b : Bool) : Store := Function.update startStore 2 (b :: startStore 2)
  have hfail_store : Function.update (σ false) 2 (σ false 2).tail = startStore := by
    funext r; by_cases h2 : r = 2 <;> simp_all [σ, startStore]
  have hfail : Exec (branch 2 skip (pop 2) (readBit 3 ;; readBit 3 ;; pop 2 ;; pop 1))
      (σ false) [] 2 0 startStore := by
    refine .branch ?_
    have : select (σ false 2) skip (pop 2) (readBit 3 ;; readBit 3 ;; pop 2 ;; pop 1) = pop 2 := by
      simp [σ, startStore, select]
    rw [this]; exact hfail_store ▸ .pop
  have hwt : ∀ g : List Bool → Trace Store → ℝ≥0∞,
      (tree splitTrial startStore).weight g =
        2⁻¹ * g [false] ⟨startStore, 3, 0⟩ +
        2⁻¹ * (2⁻¹ * (2⁻¹ * g [true, false, false] ⟨splitOut false false, 6, 0⟩ +
                      2⁻¹ * g [true, false, true] ⟨splitOut false true, 6, 0⟩) +
               2⁻¹ * (2⁻¹ * g [true, true, false] ⟨splitOut true false, 6, 0⟩ +
                      2⁻¹ * g [true, true, true] ⟨splitOut true true, 6, 0⟩)) := by
    intro g
    rw [splitTrial, weight_seq, weight_readBit]
    change 2⁻¹ * (tree (branch 2 skip (pop 2) _) (σ false)).weight
        (fun v t' => g ([false] ++ v) ⟨t'.output, 1 + t'.steps, 0 + t'.proposals⟩) +
      2⁻¹ * (tree (branch 2 skip (pop 2) _) (σ true)).weight
        (fun v t' => g ([true] ++ v) ⟨t'.output, 1 + t'.steps, 0 + t'.proposals⟩) = _
    rw [weight_det _ hfail]
    congr 1
    rw [weight_branch]
    have hsel : select (σ true 2) skip (pop 2) (readBit 3 ;; readBit 3 ;; pop 2 ;; pop 1) =
        (readBit 3 ;; readBit 3 ;; pop 2 ;; pop 1) := by
      simp [σ, startStore, select]
    rw [hsel, weight_seq, weight_readBit]
    simp only [weight_seq (c := readBit 3), weight_readBit]
    have hdet : ∀ a b : Bool,
        Exec (pop 2 ;; pop 1)
          (Function.update (Function.update (σ true) 3 (a :: σ true 3)) 3
            (b :: Function.update (σ true) 3 (a :: σ true 3) 3))
          [] 2 0 (splitOut a b) := fun a b => by
      have hstep1 : Exec (pop 2)
          (Function.update (Function.update (σ true) 3 (a :: σ true 3)) 3
            (b :: Function.update (σ true) 3 (a :: σ true 3) 3))
          [] 1 0 (fun r => if r = 1 then [true] else if r = 3 then [b, a] else []) := by
        have := Exec.pop (σ := Function.update (Function.update (σ true) 3 (a :: σ true 3)) 3
            (b :: Function.update (σ true) 3 (a :: σ true 3) 3)) (r := 2)
        have heq : Function.update (Function.update (Function.update (σ true) 3 (a :: σ true 3)) 3
            (b :: Function.update (σ true) 3 (a :: σ true 3) 3)) 2
            (Function.update (Function.update (σ true) 3 (a :: σ true 3)) 3
              (b :: Function.update (σ true) 3 (a :: σ true 3) 3) 2).tail =
            fun r => if r = 1 then [true] else if r = 3 then [b, a] else [] := by
          funext r
          by_cases h1 : r = 1 <;> by_cases h2 : r = 2 <;> by_cases h3 : r = 3 <;>
            simp_all [σ, startStore]
        exact heq ▸ this
      have hstep2 : Exec (pop 1)
          (fun r => if r = 1 then [true] else if r = 3 then [b, a] else [])
          [] 1 0 (splitOut a b) := by
        have := Exec.pop (σ := fun r => if r = 1 then [true] else if r = 3 then [b, a] else []) (r := 1)
        have heq : Function.update (fun r => if r = 1 then [true] else if r = 3 then [b, a] else []) 1
            ((fun r => if r = 1 then [true] else if r = 3 then [b, a] else []) 1).tail =
            splitOut a b := by
          funext r
          by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> simp_all [splitOut]
        exact heq ▸ this
      exact hstep1.seq hstep2
    rw [weight_det _ (hdet false false), weight_det _ (hdet false true),
      weight_det _ (hdet true false), weight_det _ (hdet true true)]
    rfl
  have hbody : ∀ u t, (tree splitTrial startStore).leaf u = some t →
      t.output = startStore ∨ t.output 1 = [] := by
    classical
    intro u t ht
    by_contra hn
    have hzero : (tree splitTrial startStore).mass
        (fun _ t => ¬(t.output = startStore ∨ t.output 1 = [])) = 0 := by
      rw [Run.mass, hwt]
      simp [splitOut]
    rw [Run.mass, Run.weight, tsum_eq_zero_iff] at hzero
    have h0 := hzero u
    simp only [ht, Option.elim_some, ite_eq_left hn, one_mul] at h0
    simp at h0
  have hhalts : (tree splitTrial startStore).mass (fun _ _ => True) = 1 := by
    rw [Run.mass, hwt]
    simp [ENNReal.inv_two_add_inv_two]
  have hfail_m : (tree splitTrial startStore).mass (fun _ t => t.output = startStore) < 1 := by
    have : (tree splitTrial startStore).mass (fun _ t => t.output = startStore) = 2⁻¹ := by
      rw [Run.mass, hwt]
      have hne : ∀ a b : Bool, splitOut a b ≠ startStore :=
        fun a b h => by have := congrFun h 1; simp [splitOut, startStore] at this
      simp [hne]
    rw [this]; simp
  have hsucc_m : (tree splitTrial startStore).mass (fun _ t => t.output 1 = []) = 2⁻¹ := by
    rw [Run.mass, hwt]
    simp [startStore, splitOut, ENNReal.inv_two_add_inv_two]
  have hle : ∀ u t, (tree splitTrial startStore).leaf u = some t →
      (u.length : ℝ≥0∞) ≤ (1 : ℝ≥0∞) + if t.output 1 = [] then 2 else 0 := by
    classical
    intro u t ht
    by_contra hlt
    have hzero : (tree splitTrial startStore).mass
        (fun u t => ¬((u.length : ℝ≥0∞) ≤ 1 + if t.output 1 = [] then 2 else 0)) = 0 := by
      rw [Run.mass, hwt]
      have h3 : (3 : ℝ≥0∞) ≤ 1 + 2 := by norm_num
      simp [startStore, splitOut, h3]
    rw [Run.mass, Run.weight, tsum_eq_zero_iff] at hzero
    have h0 := hzero u
    simp only [ht, Option.elim_some, ite_eq_left hlt, one_mul] at h0
    simp at h0
  have hsplit := retry_weight_bits_split startStore_ne hbody hhalts hfail_m (fun _ _ => 1) 2 hle
  have hpre : (tree splitTrial startStore).weight (fun _ _ => (1 : ℝ≥0∞)) = 1 := by
    simpa [Run.mass] using hhalts
  rw [hpre, hsucc_m] at hsplit
  refine hsplit.trans (le_of_eq ?_)
  rw [ENNReal.div_eq_inv_mul, inv_inv, mul_one]
  norm_num

/-! ## 3. Executed round `p` contributes `{D ≥ p}`, not `{D > p}` (Section 14.7) -/

/-- A run with depth `D = 1` on `[false]` (prob 1/2) and `D = 2` on `[true]` (prob 1/2). -/
def twoRoundRun : Run ℕ where
  leaf u :=
    if u = [false] then some ⟨1, 1, 0⟩
    else if u = [true] then some ⟨2, 2, 0⟩
    else none
  terminal u t h v hv := by
    by_cases h1 : u = [false]
    · subst h1; simp [hv]
    · by_cases h2 : u = [true]
      · subst h2; simp [hv]
      · simp [h1, h2] at h

/-- Round 1 costs 1, round 2 costs 100. The true expected cost using `{D ≥ p}` is `51`,
whereas replacing `{D ≥ p}` with `{D > p}` would drop round 2 and give `1/2 < 51`. -/
theorem executed_round_uses_ge :
    let f : ℕ → ℝ≥0∞ := fun p => if p = 1 then 1 else if p = 2 then 100 else 0
    twoRoundRun.weight (fun _ t => ∑ p ∈ Finset.Icc 1 t.output, f p) = 51 ∧
    (∑' p : ℕ, if 1 ≤ p then f p * twoRoundRun.mass (fun _ t => p < t.output) else 0) < 51 := by
  intro f
  have hge1 : twoRoundRun.mass (fun _ t => 1 ≤ t.output) = 1 := by
    rw [Run.mass, Run.weight, tsum_eq_sum (s := {[false], [true]})]
    · rw [Finset.sum_pair (by decide)]
      simp [twoRoundRun, ENNReal.inv_two_add_inv_two]
    · intro u hu
      have h1 : u ≠ [false] := fun h => hu (by simp [h])
      have h2 : u ≠ [true] := fun h => hu (by simp [h])
      simp [twoRoundRun, h1, h2]
  have hge2 : twoRoundRun.mass (fun _ t => 2 ≤ t.output) = 2⁻¹ := by
    rw [Run.mass, Run.weight, tsum_eq_single [true]]
    · simp [twoRoundRun]
    · intro u hu
      by_cases h1 : u = [false]
      · simp [twoRoundRun, h1]
      · simp [twoRoundRun, h1, hu]
  have hgt1 : twoRoundRun.mass (fun _ t => 1 < t.output) = 2⁻¹ := by
    have : (fun (_ : List Bool) (t : Trace ℕ) => 1 < t.output) = fun _ t => 2 ≤ t.output := by
      funext _ t; exact propext Nat.succ_le_iff.symm
    rw [this, hge2]
  have hgt2 : twoRoundRun.mass (fun _ t => 2 < t.output) = 0 := by
    rw [Run.mass, Run.weight]
    refine tsum_eq_zero_iff.mpr fun u => ?_
    by_cases h1 : u = [false]
    · simp [twoRoundRun, h1]
    · by_cases h2 : u = [true]
      · simp [twoRoundRun, h2]
      · simp [twoRoundRun, h1, h2]
  constructor
  · rw [twoRoundRun.weight_round_sum (fun _ t => t.output) f,
      tsum_eq_sum (s := {1, 2})]
    · rw [Finset.sum_pair (by decide)]
      simp only [f, hge1, hge2, show 1 ≤ 1 by decide, show 1 ≤ 2 by decide,
        show (2 : ℕ) ≠ 1 by decide, ite_true, ite_false, mul_one]
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
        ENNReal.toReal_add (by finiteness) (by finiteness),
        ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
      norm_num
    · intro p hp
      have h1 : p ≠ 1 := fun h => hp (by simp [h])
      have h2 : p ≠ 2 := fun h => hp (by simp [h])
      simp [f, h1, h2]
  · rw [tsum_eq_sum (s := {1, 2})]
    · rw [Finset.sum_pair (by decide)]
      simp only [f, hgt1, hgt2, show 1 ≤ 1 by decide, show 1 ≤ 2 by decide,
        show (2 : ℕ) ≠ 1 by decide, ite_true, ite_false, mul_zero, add_zero, one_mul]
      rw [← ENNReal.toReal_lt_toReal (by simp) (by simp),
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
      norm_num
    · intro p hp
      have h1 : p ≠ 1 := fun h => hp (by simp [h])
      have h2 : p ≠ 2 := fun h => hp (by simp [h])
      simp [f, h1, h2]

/-! ## 4. Abstract renewal identity, Equation (14.1), and double-sum budgets -/

theorem abstract_renewal_example :
    ∫⁻ ω, trialTotalCost ({true} : Set Bool) (fun b => if b then 9 else 3) ω
        ∂(Measure.infinitePi fun _ : ℕ => fair) = 12 := by
  rw [lintegral_trialTotalCost fair (measurableSet_singleton true)
    (measurable_of_countable _), fair_singleton]
  have hsingle : ∫⁻ b, (if b then (9 : ℝ≥0∞) else 3) ∂fair = 6 := by
    rw [lintegral_fintype]
    simp only [Fintype.sum_bool, fair_singleton, ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    norm_num
  rw [hsingle, ENNReal.div_eq_inv_mul, inv_inv]
  norm_num

/-- Equation (14.1) check: for `d = 2` and `k = 3`, `Pr(K = 3) = C(4, 1) * 2^(-5) = 4 * 2^(-5)`. -/
theorem blockSum_law_example :
    (∑' t : Fin 2 → ℕ, if ∑ i : Fin 2, t i = 3 then blockProb 2 t else 0) =
      4 * (2⁻¹ : ℝ≥0∞) ^ 5 := by
  have h := blockSum_law 2 3 (by omega)
  norm_num at h
  exact h

theorem blockSum_mean_three :
    ∑' t : Fin 3 → ℕ, ((∑ i : Fin 3, t i : ℕ) : ℝ≥0∞) * blockProb 3 t = 3 :=
  tsum_blockSum_eq 3

/-- Double-sum budget produces a uniform `Budget` independent of `L`. -/
theorem double_sum_budget_exists :
    ∃ B' : Budget, ∀ L : ℕ, 1 ≤ L →
      (∑' t : Fin 2 → ℕ, blockProb 2 t *
        (∑' q : ℕ, ((q + 1 + (∑ i : Fin 2, t i) + 2 : ℕ) : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (Budget.unit.soft (L + (q + 1 + (∑ i : Fin 2, t i) + 2))) *
          min 1 (ENNReal.ofReal 7 * (2⁻¹ : ℝ≥0∞) ^ q))) ≤
        ENNReal.ofReal (B'.soft L) :=
  double_sum_budget Budget.unit 2 2 (by norm_num : (0 : ℝ) < 7)

end EntropyFiber.Test.Renewal
