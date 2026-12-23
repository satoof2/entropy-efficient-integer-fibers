module
public import EntropyFiber.Choice

@[expose] public section
namespace EntropyFiber.Choice
open Cmd
open scoped ENNReal

variable {J : ℕ} {W : Fin J → ℕ}

/-- Register 1 controls the loop. Register 2 receives the next bit on each miss.
The test clears register 1 on success and leaves it set on failure. -/
def selector (test : Cmd) : Cmd :=
  .loop 1 (test ;; .branch 1 .skip (.readBit 2) (.readBit 2))

/-- The test operates on the same store between rounds. No free reset or
external update of the state is permitted. -/
structure TestSpec (W : Fin J → ℕ) (test : Cmd) (cost : ℕ → ℕ)
    (state : ℕ → ℕ → Store) (out : Fin J → List Bool) : Prop where
  active : ∀ q a, a < 2 ^ q → state q a 1 ≠ []
  miss : ∀ q a, a < 2 ^ q → pick W q a = none →
    ∃ τ, Runs test (state q a) (cost q) τ ∧ τ 1 ≠ [] ∧
      ∀ b : Bool, Function.update τ 2 (b :: τ 2) = state (q+1) (2*a+b.toNat)
  hit : ∀ q a j, a < 2 ^ q → pick W q a = some j →
    ∃ τ, Runs test (state q a) (cost q) τ ∧ τ 1 = [] ∧ τ 0 = out j

variable {test : Cmd} {cost : ℕ → ℕ} {state : ℕ → ℕ → Store} {out : Fin J → List Bool}

def loopCost (cost : ℕ → ℕ) (q : ℕ) := cost q + 3

theorem selector_exec (spec : TestSpec W test cost state out)
    {u : List Bool} {t : Trace (Fin J)}
    (leaf : (run W (loopCost cost)).leaf u = some t) :
    ∃ τ n, Cmd.Exec (selector test) (state 0 0) u n 0 τ ∧ τ 0 = out t.output ∧ n ≤ t.steps := by
  obtain ⟨hit, miss, time, _⟩ := leaf_spec leaf
  let a := prefixVal (pad u)
  have aux (q : ℕ) (hq : q ≤ u.length) :
      ∃ τ n, Cmd.Exec (selector test) (state q (a q)) (u.drop q) n 0 τ ∧
        τ 0 = out t.output ∧ n + (∑ i ∈ Finset.range q, loopCost cost i) ≤ t.steps := by
    induction hq using Nat.decreasingInduction with
    | self =>
      obtain ⟨τ, ⟨n, hn, he⟩, stop, ho⟩ := spec.hit _ _ _ (prefixVal_lt _ _) hit
      have hs : Cmd.Exec (.branch 1 .skip (.readBit 2) (.readBit 2)) τ [] 1 0 τ :=
        .branch (by rw [stop]; exact .skip)
      rw [List.drop_length]
      refine ⟨τ, n + 1 + 1 + 1, ?_, ho, ?_⟩
      · exact .again (spec.active _ _ (prefixVal_lt _ _)) (.seq he hs) (.done stop)
      · rw [time, steps, Finset.sum_range_succ, loopCost]
        omega
    | of_succ q hq ih =>
      obtain ⟨τ, ⟨m, hm, he⟩, cont, upd⟩ := spec.miss _ _ (prefixVal_lt _ _) (miss q hq)
      obtain ⟨ρ, n, hn, ho, bound⟩ := ih
      have hr : Cmd.Exec (.branch 1 .skip (.readBit 2) (.readBit 2)) τ [pad u q] 2 0
          (state (q+1) (a (q+1))) := by
        change Cmd.Exec _ _ _ _ _ (state (q+1) (2*a q + (pad u q).toNat))
        rw [← upd]
        apply Cmd.Exec.branch
        cases e : τ 1 with
        | nil => exact (cont e).elim
        | cons b l => cases b <;> exact .readBit _
      have hd : u.drop q = [pad u q] ++ u.drop (q+1) := by
        rw [List.drop_eq_getElem_cons hq]
        simp [pad, List.getD_eq_getElem?_getD, hq]
      rw [hd]
      refine ⟨ρ, m + 2 + n + 1, .again (spec.active _ _ (prefixVal_lt _ _)) (.seq he hr) hn, ho, ?_⟩
      rw [Finset.sum_range_succ, loopCost] at bound
      omega
  simpa [a, prefixVal] using aux 0 (Nat.zero_le _)

open MeasureTheory

/-- Almost sure termination excludes extra machine leaves: every finite
cylinder has strictly positive measure. -/
theorem transfer_time {α : Type} (r s : Run α)
    (full : bits (r.stops fun _ _ => True)ᶜ = 0)
    (sim : ∀ u t, r.leaf u = some t → ∃ v, s.leaf u = some v ∧ v.steps ≤ t.steps) :
    s.weight (fun _ t => (t.steps : ℝ≥0∞)) ≤ r.weight (fun _ t => (t.steps : ℝ≥0∞)) := by
  unfold Run.weight
  apply tsum_le_tsum
  intro u
  dsimp only
  cases hs : s.leaf u with
  | none => simp
  | some v =>
    have meet : ∃ ω ∈ cyl u, ω ∈ r.stops fun _ _ => True := by
      by_contra! h
      have sub : cyl u ⊆ (r.stops fun _ _ => True)ᶜ := fun ω hw => h ω hw
      have le := measure_mono (μ := bits) sub
      rw [full, bits_cyl] at le
      exact (pow_ne_zero _ (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)) (le_antisymm le bot_le)
    obtain ⟨ω, hu, w, t, hw, _, hω⟩ := meet
    obtain ⟨v', hv', bound⟩ := sim w t hw
    obtain ⟨rfl, rfl⟩ := s.leaf_unique hs hv' hu hω
    rw [hw]
    simp only [Option.elim_some]
    gcongr

theorem selector_time {E : Code (Fin J)} (hS : 0 < total W)
    (spec : TestSpec W test cost state E.enc) {M : ℝ≥0∞} {k : ℕ}
    (bound : ∀ q, (loopCost cost q : ℝ≥0∞) ≤ M * ((q + 1 : ℕ) : ℝ≥0∞) ^ k) :
    (Cmd.toRun (selector test) (state 0 0) E).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      M * timeConst J k := by
  refine (transfer_time _ _ (halts hS) ?_).trans (expected_time_poly hS bound)
  intro u t h
  obtain ⟨τ, n, he, ho, hn⟩ := selector_exec spec h
  exact ⟨⟨t.output, n, 0⟩, Cmd.leaf_iff.mpr ⟨τ, he, ho⟩, hn⟩

/-- One block writes its unary code directly to stack 0, last bit on top.
Stack 1 holds a single loop marker. -/
def blockBody : Cmd := .readBit 0 ;; .branch 0 .skip (.pop 1) .skip

def blockCmd : Cmd := .push 1 true ;; .loop 1 blockBody

def blocksCmd : ℕ → Cmd
  | 0 => .skip
  | d+1 => blockCmd ;; blocksCmd d

def bank (w f : List Bool) : Store := fun r =>
  if r = 0 then w else if r = 1 then f else []

theorem bank_push (w f : List Bool) (b : Bool) :
    Function.update (bank w f) 0 (b :: bank w f 0) = bank (b :: w) f := by
  funext r
  by_cases h : r = 0 <;> simp [Function.update, bank, h]

theorem block_loop (n : ℕ) (w : List Bool) :
    Cmd.Exec (.loop 1 blockBody) (bank w [true]) (unary n) (3*n+5) 0
      (bank ((unary n).reverse ++ w) []) := by
  induction n generalizing w with
  | zero =>
    have h : Cmd.Exec blockBody (bank w [true]) [false] 3 0 (bank (false :: w) []) := by
      refine Cmd.Exec.seq (v := []) (m := 2) (q := 0) (.readBit false) ?_
      rw [bank_push]
      have e : Function.update (bank (false :: w) [true]) 1
          ((bank (false :: w) [true] 1).tail) = bank (false :: w) [] := by
        funext r
        by_cases hr : r = 1 <;> simp [Function.update, bank, hr]
      exact .branch (e ▸ (Cmd.Exec.pop (σ := bank (false :: w) [true]) (r := 1)))
    exact .again (by simp [bank]) h (.done rfl)
  | succ n ih =>
    have h : Cmd.Exec blockBody (bank w [true]) [true] 2 0 (bank (true :: w) [true]) := by
      refine Cmd.Exec.seq (v := []) (m := 1) (q := 0) (.readBit true) ?_
      rw [bank_push]
      exact .branch .skip
    rw [unary_succ, List.reverse_cons, List.append_assoc, show 3*(n+1)+5 = 2+(3*n+5)+1 by omega]
    exact .again (by simp [bank]) h (ih (true :: w))

theorem block_exec (n : ℕ) (w : List Bool) :
    Cmd.Exec blockCmd (bank w []) (unary n) (3*n+6) 0
      (bank ((unary n).reverse ++ w) []) := by
  have e : Function.update (bank w []) 1 (true :: bank w [] 1) = bank w [true] := by
    funext r
    by_cases hr : r = 1 <;> simp [Function.update, bank, hr]
  rw [show 3*n+6 = 1+(3*n+5) by omega]
  refine Cmd.Exec.seq (v := unary n) (m := 3*n+5) (q := 0) .push ?_
  rw [e]
  exact block_loop n w

theorem blocks_exec (d : ℕ) {u : List Bool} {t : Trace (List ℕ)}
    (h : (blocks d).leaf u = some t) (w : List Bool) :
    u = t.output.flatMap unary ∧
    Cmd.Exec (blocksCmd d) (bank w []) u (3*t.output.sum + 6*d) 0
      (bank (u.reverse ++ w) []) := by
  induction d generalizing u t w with
  | zero =>
    simp only [blocks, nilRun] at h
    split_ifs at h with hu
    subst hu
    cases h
    exact ⟨rfl, .skip⟩
  | succ d ih =>
    obtain ⟨x, y, s, s', rfl, hx, hy, rfl⟩ := (Run.bind_leaf _).mp h
    obtain ⟨rfl, _⟩ := geo_leaf hx
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨eq, he⟩ := ih hv ((unary s.output).reverse ++ w)
    constructor
    · exact congrArg (unary s.output ++ ·) eq
    · simp only [List.sum_cons, List.reverse_append, List.append_assoc]
      rw [show 3*(s.output + v.output.sum) + 6*(d+1) =
        (3*s.output+6) + (3*v.output.sum+6*d) by omega]
      exact .seq (block_exec _ _) he

/-- Mean of the exact machine step count in blocks_exec. -/
theorem blocks_cmd_mean (d : ℕ) :
    (blocks d).weight (fun _ t => ((3*t.output.sum + 6*d : ℕ) : ℝ≥0∞)) = 9*d := by
  have eq : (fun (_ : List Bool) (t : Trace (List ℕ)) =>
      ((3*t.output.sum + 6*d : ℕ) : ℝ≥0∞)) =
      fun _ t => (t.output.sum : ℝ≥0∞) * 3 + 1 * (6*d : ℝ≥0∞) := by
    funext u t
    push_cast
    ring
  rw [eq, Run.weight_add, Run.weight_mul, Run.weight_mul, blocks_mean, blocks_total]
  ring

end EntropyFiber.Choice
