module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

namespace EntropyFiber

abbrev Point (m : ℕ) := Fin m → ℕ
abbrev RHS (s : ℕ) := Fin s → ℤ
/-- The empty symbol is none. A successful draw carries all counts. -/
abbrev Outcome (m : ℕ) := Option (Point m)

structure Model (s m : ℕ) where
  A : Matrix (Fin s) (Fin m) ℤ
  total : Fin s
  ones : ∀ i, A total i = 1

variable {s m : ℕ}

namespace Model
variable (M : Model s m) (b : RHS s)

def N := b M.total

def feasible (x : Point m) : Prop :=
  M.A.mulVec (fun i => (x i : ℤ)) = b

theorem sum_eq {x : Point m} (hx : M.feasible b x) :
    ∑ i, (x i : ℤ) = M.N b := by
  simpa [Matrix.mulVec, dotProduct, M.ones, N] using congrFun hx M.total

theorem cell_le {x : Point m} (hx : M.feasible b x) (i : Fin m) :
    (x i : ℤ) ≤ M.N b := by
  rw [← M.sum_eq b hx]
  exact Finset.single_le_sum (f := fun j => (x j : ℤ))
    (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ i)

def fiber : Finset (Point m) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range ((M.N b).toNat + 1))).filter
    (fun x => M.A.mulVec (fun i => (x i : ℤ)) = b)

@[simp] theorem mem_fiber {x : Point m} : x ∈ M.fiber b ↔ M.feasible b x := by
  rw [fiber, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
  intro i
  rw [Finset.mem_range]
  have := M.cell_le b hx i
  omega

theorem finite_fiber : {x | M.feasible b x}.Finite := by
  exact (M.fiber b).finite_toSet.subset (fun _ hx => (M.mem_fiber b).mpr hx)

theorem fiber_empty_of_neg (h : M.N b < 0) : M.fiber b = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [← M.sum_eq b ((M.mem_fiber b).mp hx)] at h
  exact (not_lt_of_ge (Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _))) h

end Model

abbrev Weights (m : ℕ) := {w : Fin m → ℝ // ∀ i, 0 < w i}
abbrev RatWeights (m : ℕ) := {w : Fin m → ℚ // ∀ i, 0 < w i}

noncomputable section

def RatWeights.toReal (w : RatWeights m) : Weights m :=
  ⟨fun i => (w.val i : ℝ), fun i => Rat.cast_pos_of_pos (w.property i)⟩

variable (w : Weights m)

def q (x : Point m) : ℝ := ∏ i, w.val i ^ x i / (x i).factorial

theorem q_pos (x : Point m) : 0 < q w x := by
  apply Finset.prod_pos
  intro i _
  exact div_pos (pow_pos (w.property i) _) (by exact_mod_cast Nat.factorial_pos (x i))

namespace Model
variable (M : Model s m) (b : RHS s)

def mass := ∑ x ∈ M.fiber b, q w x

variable (hne : (M.fiber b).Nonempty)

include hne in
theorem mass_pos : 0 < M.mass w b :=
  Finset.sum_pos (fun x _ => q_pos w x) hne

/-- Zero outside the fiber. The proof argument rules out the empty law. -/
def prob (_ : (M.fiber b).Nonempty) (x : Point m) : ℝ :=
  if x ∈ M.fiber b then q w x / M.mass w b else 0

theorem prob_pos {x : Point m} (hx : x ∈ M.fiber b) : 0 < M.prob w b hne x := by
  rw [prob, ite_eq_left hx]
  exact div_pos (q_pos w x) (M.mass_pos w b hne)

theorem sum_prob : ∑ x ∈ M.fiber b, M.prob w b hne x = 1 := by
  have eq : ∀ x ∈ M.fiber b, M.prob w b hne x = q w x / M.mass w b := fun x hx => ite_eq_left hx
  rw [Finset.sum_congr rfl eq, ← Finset.sum_div]
  exact div_self (M.mass_pos w b hne).ne'

def entropy (h : (M.fiber b).Nonempty) : ℝ :=
  ∑ x ∈ M.fiber b, M.prob w b h x * Real.logb 2 (1 / M.prob w b h x)

theorem entropy_bits : M.entropy w b hne =
    ∑ x ∈ M.fiber b, M.prob w b hne x * (Real.log (1 / M.prob w b hne x) / Real.log 2) :=
  rfl

end Model
end
end EntropyFiber
