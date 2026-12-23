module
public import EntropyFiber.Exact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for ticket 35

* A concrete trial with one proposal and one fair bit meets `Contract` with `α = 1/2`; the
  retries then halt, give the exact law, 13 expected steps and 2 expected proposals.
* Writing the empty symbol on an empty fiber is Theorem A, directly and through `Case`.
* On a one-point fiber the target law is the point mass.
* Removing the proposal marker keeps the leaf with no proposal.
-/

@[expose] public section
namespace EntropyFiber.Test.Exact
open Cmd EntropyFiber.Exact
open scoped ENNReal
noncomputable section

def σ₀ : Store := fun i => if i = 1 then [true] else []
def τ₁ : Store := fun i => if i = 0 then [true] else []

def body : Cmd := propose ;; readBit 2 ;; branch 2 skip (pop 2) (pop 2 ;; pop 1 ;; push 0 true)

theorem exec_fail : Exec body σ₀ [false] 4 1 σ₀ := by
  have h := Exec.seq (Exec.propose (σ := σ₀)) (Exec.seq (Exec.readBit (r := 2) (σ := σ₀) false)
    (Exec.branch (r := 2) (e := skip) (z := pop 2) (o := (pop 2 ;; pop 1 ;; push 0 true))
      (σ := Function.update σ₀ 2 (false :: σ₀ 2)) (Exec.pop (r := 2))))
  unfold body
  convert h using 1 <;> try rfl
  funext i
  by_cases hi : i = 2 <;> simp [Function.update_apply, hi, σ₀]

theorem exec_succ : Exec body σ₀ [true] 6 1 τ₁ := by
  have h := Exec.seq (Exec.propose (σ := σ₀)) (Exec.seq (Exec.readBit (r := 2) (σ := σ₀) true)
    (Exec.branch (r := 2) (e := skip) (z := pop 2) (o := (pop 2 ;; pop 1 ;; push 0 true))
      (σ := Function.update σ₀ 2 (true :: σ₀ 2))
      (Exec.seq (Exec.pop (r := 2)) (Exec.seq (Exec.pop (r := 1)) (Exec.push (r := 0) (a := true))))))
  unfold body
  convert h using 1 <;> try rfl
  funext i
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · have : i = 0 := by omega
    subst this; simp [σ₀, τ₁]
  · simp [σ₀, τ₁]
  · by_cases h2 : i = 2
    · subst h2; simp [σ₀, τ₁]
    · have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [σ₀, τ₁, h0, h1, h2]

/-- Removing the proposal marker keeps the leaf and drops the proposal. -/
theorem unmark_fail : ∃ n ≤ 4, Exec (unmark body) σ₀ [false] n 0 σ₀ := exec_unmark exec_fail

/-- The two leaves of one trial. -/
theorem leaf_body {u : List Bool} {t : Trace Store} (h : (tree body σ₀).leaf u = some t) :
    (u = [false] ∧ t = ⟨σ₀, 4, 1⟩) ∨ (u = [true] ∧ t = ⟨τ₁, 6, 1⟩) := by
  have e := tree_leaf.mp h
  obtain ⟨u₁, u₂, n₁, n₂, p₁, p₂, τ, h₁, h₂, rfl, -, -⟩ := Exec.seq_iff.mp e
  cases h₁
  obtain ⟨u₃, u₄, n₃, n₄, p₃, p₄, τ', h₃, -, rfl, -, -⟩ := Exec.seq_iff.mp h₂
  cases h₃ with
  | readBit a =>
    cases a
    · obtain ⟨hu, hn, hp, ho⟩ := e.unique exec_fail (w := []) (w' := u₄) (by simp)
      left; refine ⟨by simpa using hu, ?_⟩
      cases t; simp_all
    · obtain ⟨hu, hn, hp, ho⟩ := e.unique exec_succ (w := []) (w' := u₄) (by simp)
      right; refine ⟨by simpa using hu, ?_⟩
      cases t; simp_all

theorem weight_body (g : List Bool → Trace Store → ℝ≥0∞) :
    (tree body σ₀).weight g = 2⁻¹ * g [false] ⟨σ₀, 4, 1⟩ + 2⁻¹ * g [true] ⟨τ₁, 6, 1⟩ := by
  have hf : (tree body σ₀).leaf [false] = some ⟨σ₀, 4, 1⟩ := tree_leaf.mpr exec_fail
  have hs : (tree body σ₀).leaf [true] = some ⟨τ₁, 6, 1⟩ := tree_leaf.mpr exec_succ
  rw [Run.weight, tsum_eq_sum (s := {[false], [true]})]
  · rw [Finset.sum_pair (by decide), hf, hs]
    simp [mul_comm]
  · intro u hu
    cases h : (tree body σ₀).leaf u with
    | none => rfl
    | some t =>
      rcases leaf_body h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hu

theorem half_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2⁻¹ * ENNReal.ofReal a + 2⁻¹ * ENNReal.ofReal b = ENNReal.ofReal ((a + b) / 2) := by
  rw [← mul_add, ← ENNReal.ofReal_add ha hb, div_eq_mul_inv, mul_comm,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- The concrete trial meets the contract with `α = 1/2` and the point mass on `Point 0`. -/
theorem contract : Contract (m := 0) 1 body σ₀ (1 / 2) (fun _ => 1) where
  guard := by simp [σ₀]
  halts := by
    rw [Run.mass, weight_body]
    simp [ENNReal.inv_two_add_inv_two]
  shape u t h := by
    rcases leaf_body h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp [τ₁])
  emits u t h e := by
    rcases leaf_body h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp [σ₀] at e
    · exact ⟨fun i => i.elim0, by simp [τ₁]; rfl⟩
  pos := by norm_num
  success := by
    refine (Run.event_iff _).mpr ⟨by norm_num, ?_⟩
    rw [Run.mass, weight_body]
    simp [σ₀, τ₁]
  law x := by
    have hx : τ₁ 0 = (out 0).enc (some x) := by simp [τ₁]; rfl
    have h1 : τ₁ 1 = [] := by simp [τ₁]
    rw [Run.mass, weight_body]
    simp [σ₀, hx, h1]
  nonneg _ := zero_le_one

theorem body_steps : (tree body σ₀).mean (fun _ t => (t.steps : ℝ)) 5 := by
  refine (Run.mean_iff _ fun _ _ => Nat.cast_nonneg _).mpr ⟨by norm_num, ?_⟩
  rw [weight_body, half_add _ _ (by norm_num) (by norm_num)]
  norm_num

theorem body_proposals : (tree body σ₀).mean (fun _ t => (t.proposals : ℝ)) 1 :=
  proposals_one contract.halts fun u t h => by
    rcases leaf_body h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- Retries: exact law, expected time `(5 + 1) / (1/2) + 1 = 13` and two proposals. -/
theorem retries :
    let R := Contract.record (m := 0) 1 body σ₀
    R.mean (fun _ _ => 1) 1 ∧ (∀ x, R.event (fun t => t.output = some x) 1) ∧
      R.mean (fun _ t => (t.steps : ℝ)) 13 ∧ R.mean (fun _ t => (t.proposals : ℝ)) 2 := by
  refine ⟨contract.record_total, fun x => contract.record_law x, ?_, ?_⟩
  · have := contract.record_steps body_steps
    norm_num at this
    exact this
  · have := contract.record_proposals body_proposals
    norm_num at this
    exact this

/-! ### Deterministic branches -/

def M1 : Model 1 1 := ⟨!![1], 0, fun i => by fin_cases i; rfl⟩

def bneg : RHS 1 := ![-1]

theorem empty_fiber : M1.fiber bneg = ∅ :=
  Model.fiber_empty_of_neg _ _ (by simp [Model.N, bneg, M1])

def unitW : RatWeights 1 := ⟨fun _ => 1, fun _ => by norm_num⟩

/-- Writing the empty symbol is Theorem A on an empty fiber. -/
theorem empty_theoremA :
    TheoremA M1 unitW ⟨Budget.unit, 0, 0⟩ bneg ((bitMachine 1 1).sample (push 0 false) bneg) := by
  have hR : ((bitMachine 1 1).sample (push 0 false) bneg).leaf [] = some ⟨none, 1, 0⟩ :=
    leaf_iff.mpr ⟨_, Exec.push, by simp; rfl⟩
  refine theoremA_of_det hR (Or.inl ⟨rfl, empty_fiber⟩) ?_ le_rfl
  have := M1.two_le_inputLength bneg
  simp only [Budget.soft_unit, Nat.cast_one]
  exact_mod_cast (by omega : 1 ≤ inputLength bneg)

/-- The same input through the certificate `Case`. -/
theorem empty_case :
    TheoremA M1 unitW ⟨Budget.unit, 0, 0⟩ bneg ((bitMachine 1 1).sample (push 0 false) bneg) := by
  have hR : ((bitMachine 1 1).sample (push 0 false) bneg).leaf [] = some ⟨none, 1, 0⟩ :=
    leaf_iff.mpr ⟨_, Exec.push, by simp; rfl⟩
  have := M1.two_le_inputLength bneg
  refine theoremA_of_case le_rfl (case_of_empty empty_fiber hR ?_)
  simp only [Budget.soft_unit, Nat.cast_one]
  exact_mod_cast (by omega : 1 ≤ inputLength bneg)

def b3 : RHS 1 := ![3]

theorem one_point : M1.fiber b3 = {![3]} := by
  ext x
  simp only [Model.mem_fiber, Model.feasible, Finset.mem_singleton]
  constructor
  · intro h
    have := congrFun h 0
    simp [M1, b3, Matrix.mulVec, dotProduct] at this
    funext i; fin_cases i; exact_mod_cast this
  · rintro rfl
    funext i; fin_cases i; simp [M1, b3, Matrix.mulVec, dotProduct]

theorem point_mass (hne : (M1.fiber b3).Nonempty) (x : Point 1) :
    M1.prob unitW.toReal b3 hne x = if x = ![3] then 1 else 0 :=
  prob_singleton _ one_point hne x

end
end EntropyFiber.Test.Exact

#print axioms EntropyFiber.Exact.out
#print axioms EntropyFiber.Exact.toRun_weight
#print axioms EntropyFiber.Exact.toRun_mass
#print axioms EntropyFiber.Exact.toRun_mean_iff
#print axioms EntropyFiber.Exact.Contract
#print axioms EntropyFiber.Exact.Contract.success_mass
#print axioms EntropyFiber.Exact.Contract.fail_mass
#print axioms EntropyFiber.Exact.Contract.fail_lt
#print axioms EntropyFiber.Exact.Contract.loop_halts
#print axioms EntropyFiber.Exact.Contract.loop_leaf
#print axioms EntropyFiber.Exact.Contract.loop_emits
#print axioms EntropyFiber.Exact.Contract.loop_law
#print axioms EntropyFiber.Exact.Contract.record
#print axioms EntropyFiber.Exact.Contract.decodes
#print axioms EntropyFiber.Exact.Contract.record_total
#print axioms EntropyFiber.Exact.Contract.record_some
#print axioms EntropyFiber.Exact.Contract.record_law
#print axioms EntropyFiber.Exact.Contract.record_steps
#print axioms EntropyFiber.Exact.Contract.record_proposals
#print axioms EntropyFiber.Exact.Contract.record_bits
#print axioms EntropyFiber.Exact.proposals_one
#print axioms EntropyFiber.Exact.Prefixed
#print axioms EntropyFiber.Exact.Prefixed.refl
#print axioms EntropyFiber.Exact.Prefixed.trans
#print axioms EntropyFiber.Exact.Prefixed.weight
#print axioms EntropyFiber.Exact.Prefixed.mean_iff
#print axioms EntropyFiber.Exact.Prefixed.total
#print axioms EntropyFiber.Exact.Prefixed.event
#print axioms EntropyFiber.Exact.Prefixed.leaf_output
#print axioms EntropyFiber.Exact.Prefixed.steps
#print axioms EntropyFiber.Exact.Prefixed.proposals
#print axioms EntropyFiber.Exact.Prefixed.bits
#print axioms EntropyFiber.Exact.prefixed_seq
#print axioms EntropyFiber.Exact.prefixed_branch
#print axioms EntropyFiber.Exact.prob_singleton
#print axioms EntropyFiber.Exact.theoremA_of_det
#print axioms EntropyFiber.Exact.theoremA_of_retry
#print axioms EntropyFiber.Exact.bits_of_retry
#print axioms EntropyFiber.Exact.law_of_div
#print axioms EntropyFiber.Exact.alpha_ge
#print axioms EntropyFiber.Exact.contract_of_ideal
#print axioms EntropyFiber.Exact.retry_costs_le
#print axioms EntropyFiber.Exact.budget_affine
#print axioms EntropyFiber.Exact.budget_finset
#print axioms EntropyFiber.Exact.const_finset
#print axioms EntropyFiber.Exact.Case
#print axioms EntropyFiber.Exact.theoremA_of_case
#print axioms EntropyFiber.Exact.theoremA_of_cases
#print axioms EntropyFiber.Exact.case_of_loss
#print axioms EntropyFiber.Exact.mean_of_weight_le
#print axioms EntropyFiber.Exact.prefixed_runs
#print axioms EntropyFiber.Exact.loss_bound
#print axioms EntropyFiber.Exact.contract_of_restart
#print axioms EntropyFiber.Exact.contract_of_billed
#print axioms EntropyFiber.Exact.case_of_implements
#print axioms EntropyFiber.Exact.case_of_trial
#print axioms EntropyFiber.Exact.fiber_singleton_of_dim_zero
#print axioms EntropyFiber.Exact.case_of_dim_zero
#print axioms EntropyFiber.Exact.case_of_empty
#print axioms EntropyFiber.Exact.unmark
#print axioms EntropyFiber.Exact.select_unmark
#print axioms EntropyFiber.Exact.exec_unmark
#print axioms EntropyFiber.Exact.load_length_le
#print axioms EntropyFiber.Exact.saveCmd
#print axioms EntropyFiber.Exact.savedStore
#print axioms EntropyFiber.Exact.saveCmd_runs
#print axioms EntropyFiber.Exact.clearCmd
#print axioms EntropyFiber.Exact.clearedStore
#print axioms EntropyFiber.Exact.clearCmd_runs
#print axioms EntropyFiber.Exact.graft_shift
#print axioms EntropyFiber.Exact.frame_exists
#print axioms EntropyFiber.Exact.Case.prefix
#print axioms EntropyFiber.Exact.sampler
#print axioms EntropyFiber.Exact.Frame
#print axioms EntropyFiber.Exact.frame_cases
#print axioms EntropyFiber.Exact.case_of_frame
#print axioms EntropyFiber.Exact.theoremA_of_frame
#print axioms EntropyFiber.Exact.trialOf
#print axioms EntropyFiber.Exact.trialOf_eq
#print axioms EntropyFiber.Exact.kOf
#print axioms EntropyFiber.Exact.retryOf
#print axioms EntropyFiber.Exact.startOf
#print axioms EntropyFiber.Exact.loss_nonneg
#print axioms EntropyFiber.Exact.case_of_start
#print axioms EntropyFiber.Exact.Prepares
#print axioms EntropyFiber.Exact.theoremA_of_prepares
#print axioms EntropyFiber.Exact.exec_update_out
#print axioms EntropyFiber.Exact.runs_update_out
#print axioms EntropyFiber.Exact.headBit
#print axioms EntropyFiber.Exact.signTree
#print axioms EntropyFiber.Exact.prefixed_signTree
#print axioms EntropyFiber.Exact.headBit_intBits
#print axioms EntropyFiber.Exact.sumE
#print axioms EntropyFiber.Exact.sumE_val
#print axioms EntropyFiber.Exact.sumE_vars
#print axioms EntropyFiber.Exact.linE
#print axioms EntropyFiber.Exact.bvec
#print axioms EntropyFiber.Exact.get_bvec
#print axioms EntropyFiber.Exact.linE_val
#print axioms EntropyFiber.Exact.linE_vars
#print axioms EntropyFiber.Exact.negE
#print axioms EntropyFiber.Exact.numMat
#print axioms EntropyFiber.Exact.numE
#print axioms EntropyFiber.Exact.resE
#print axioms EntropyFiber.Exact.numE_val
#print axioms EntropyFiber.Exact.resE_val
#print axioms EntropyFiber.Exact.gramPos
#print axioms EntropyFiber.Exact.signExprs
#print axioms EntropyFiber.Exact.signExprs_vars
#print axioms EntropyFiber.Exact.pattern
#print axioms EntropyFiber.Exact.sign_iff
#print axioms EntropyFiber.Exact.active_eq_of_pattern
#print axioms EntropyFiber.Exact.frame_bvec
#print axioms EntropyFiber.Exact.headBit_frame
#print axioms EntropyFiber.Exact.mem_regs_rename
#print axioms EntropyFiber.Exact.regs_saveCmd
#print axioms EntropyFiber.Exact.regs_clearCmd
#print axioms EntropyFiber.Exact.signProg
#print axioms EntropyFiber.Exact.pickSpan
#print axioms EntropyFiber.Exact.supportOf
#print axioms EntropyFiber.Exact.supportOf_pattern
#print axioms EntropyFiber.Exact.pick
#print axioms EntropyFiber.Exact.pick_exists
#print axioms EntropyFiber.Exact.zeroCmd
#print axioms EntropyFiber.Exact.zeroCmd_runs
#print axioms EntropyFiber.Exact.list_eq_singleton
#print axioms EntropyFiber.Exact.restCmd
#print axioms EntropyFiber.Exact.PrepSpec
#print axioms EntropyFiber.Exact.prepares_of_spec
#print axioms EntropyFiber.Exact.theoremA_of_prepSpec
#print axioms EntropyFiber.Exact.prepSpec_exists
#print axioms EntropyFiber.Exact.rest_zero
#print axioms EntropyFiber.Exact.degenerate_of_frame
#print axioms EntropyFiber.Exact.theoremA
#print axioms EntropyFiber.Exact.frame_of
#print axioms EntropyFiber.Exact.enc_length_eq
#print axioms EntropyFiber.Exact.frame_bound
#print axioms EntropyFiber.Test.Exact.σ₀
#print axioms EntropyFiber.Test.Exact.τ₁
#print axioms EntropyFiber.Test.Exact.body
#print axioms EntropyFiber.Test.Exact.exec_fail
#print axioms EntropyFiber.Test.Exact.exec_succ
#print axioms EntropyFiber.Test.Exact.unmark_fail
#print axioms EntropyFiber.Test.Exact.leaf_body
#print axioms EntropyFiber.Test.Exact.weight_body
#print axioms EntropyFiber.Test.Exact.half_add
#print axioms EntropyFiber.Test.Exact.contract
#print axioms EntropyFiber.Test.Exact.body_steps
#print axioms EntropyFiber.Test.Exact.body_proposals
#print axioms EntropyFiber.Test.Exact.retries
#print axioms EntropyFiber.Test.Exact.M1
#print axioms EntropyFiber.Test.Exact.bneg
#print axioms EntropyFiber.Test.Exact.empty_fiber
#print axioms EntropyFiber.Test.Exact.unitW
#print axioms EntropyFiber.Test.Exact.empty_theoremA
#print axioms EntropyFiber.Test.Exact.empty_case
#print axioms EntropyFiber.Test.Exact.b3
#print axioms EntropyFiber.Test.Exact.one_point
#print axioms EntropyFiber.Test.Exact.point_mass
