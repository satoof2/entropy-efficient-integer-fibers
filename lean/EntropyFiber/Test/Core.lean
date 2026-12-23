module

public import EntropyFiber.Core
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace EntropyFiber.Test
noncomputable section

-- Row-major order. Total, first row and first column determine both other margins.
def table : Model 3 4 where
  A := !![1,1,1,1; 1,1,0,0; 1,0,1,0]
  total := 0
  ones i := by fin_cases i <;> rfl

def b : RHS 3 := ![4,2,2]
def left : Point 4 := ![0,2,2,0]
def mid : Point 4 := ![1,1,1,1]
def right : Point 4 := ![2,0,0,2]
def unitW : Weights 4 := RatWeights.toReal ⟨fun _ => 1, fun _ => by norm_num⟩

theorem support : table.fiber b = {left, mid, right} := by
  ext x
  rw [Model.mem_fiber, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have ht := congrFun h 0
    have hr := congrFun h 1
    have hc := congrFun h 2
    simp [table, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at ht hr hc
    have cases : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
    rcases cases with h0 | h0 | h0
    · left; funext i; fin_cases i <;> simp [left] <;> omega
    · right; left; funext i; fin_cases i <;> simp [mid] <;> omega
    · right; right; funext i; fin_cases i <;> simp [right] <;> omega
  · rintro (rfl | rfl | rfl) <;> unfold Model.feasible <;> funext i <;> fin_cases i <;>
      norm_num [table, b, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, left, mid, right]

theorem inhabitedTable : (table.fiber b).Nonempty := by
  rw [support]
  exact ⟨left, by simp⟩

theorem distribution :
    table.prob unitW b inhabitedTable left = 1/6 ∧
    table.prob unitW b inhabitedTable mid = 4/6 ∧
    table.prob unitW b inhabitedTable right = 1/6 := by
  have lm : left ≠ mid := fun h => by have := congrFun h 0; simp [left, mid] at this
  have lr : left ≠ right := fun h => by have := congrFun h 0; simp [left, right] at this
  have mr : mid ≠ right := fun h => by have := congrFun h 0; simp [mid, right] at this
  simp [Model.prob, Model.mass, support, lm, lr, mr, Finset.sum_insert]
  norm_num [q, Fin.prod_univ_succ, unitW, RatWeights.toReal, left, mid, right, Nat.factorial]

theorem singleton {s m : ℕ} (M : Model s m) (w : Weights m) (c : RHS s)
    (x : Point m) (hs : M.fiber c = {x}) (hn : (M.fiber c).Nonempty) :
    M.prob w c hn x = 1 ∧ M.entropy w c hn = 0 := by
  have hp := M.sum_prob w c hn
  rw [hs, Finset.sum_singleton] at hp
  refine ⟨hp, ?_⟩
  unfold Model.entropy
  rw [hs, Finset.sum_singleton, hp]
  simp

end
end EntropyFiber.Test
