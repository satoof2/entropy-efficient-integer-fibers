module

public import EntropyFiber.Multiply.Fast

@[expose] public section
namespace EntropyFiber.Multiply
open Cmd Stack

/-- The same logarithmic exponent suffices when each input may occupy n bits. -/
theorem soft_double (B : Budget) (n : ℕ) :
    B.soft (2*n) ≤ (B.scale (2^(B.degree+1)) (by positivity)).soft n := by
  have hlog : Real.log (2 + ((2*n : ℕ) : ℝ)) ≤ 2 * Real.log (2+n) := by
    have h : (2 : ℝ) + ((2*n : ℕ) : ℝ) ≤ (2 + (n : ℝ))^2 := by
      push_cast
      nlinarith
    have g := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at g
    norm_num at g ⊢
    exact g
  rw [Budget.soft_scale]
  unfold Budget.soft
  calc
    _ ≤ B.factor * ((2*n : ℕ) : ℝ) * (2*Real.log (2+n))^B.degree := by
      have := B.positive
      have : 0 ≤ Real.log (2 + ((2*n : ℕ) : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (2*n)])
      gcongr
    _ = _ := by push_cast; rw [mul_pow,pow_succ]; ring

noncomputable def nBitBudget := multiplyBudget.scale (2^(multiplyBudget.degree+1)) (by positivity)

theorem budget_degree : multiplyBudget.degree = 24 ∧ nBitBudget.degree = 24 := ⟨rfl,rfl⟩

theorem program_nbits (n : ℕ) (x y : ℤ)
    (hx : (intBits x).length ≤ n) (hy : (intBits y).length ≤ n) :
    ∃ T : ℕ, (T : ℝ) ≤ nBitBudget.soft n ∧
      Runs program (input (x,y)) T (bank (intBits (x*y),[])) := by
  obtain ⟨T,ht,run⟩ := program_soft x y
  have hw : width (x,y) ≤ 2*n := by simp only [width]; omega
  exact ⟨T, ht.trans ((multiplyBudget.soft_mono hw).trans (soft_double _ _)), run⟩

theorem program_rename {f : ℕ → ℕ} (hf : Function.Injective f) (κ : Store) (x y : ℤ) :
    Runs (program.rename f) (graft f (input (x,y)) κ) (timeBound (width (x,y)))
      (graft f (output (x,y)) κ) ∧
    ∀ r, (¬∃ i, f i = r) → graft f (output (x,y)) κ r = κ r :=
  ⟨(program_runs x y).rename hf κ, fun _ h => Function.extend_apply' _ _ _ h⟩

end EntropyFiber.Multiply
