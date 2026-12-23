module
public import EntropyFiber.Eliminate
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace EntropyFiber.Test
open MvPolynomial EntropyFiber.Eliminate

noncomputable section

/-- Section 9.6: a margin `b` multiplies the leading monomial `x₀x₁` and vanishes at `b = 0`. -/
def marginGens (b : ℚ) : List (MvPolynomial (Fin 2) ℚ) := [C b * X 0 * X 1 + X 0 - 1, X 1 - 1]

/-- The same parametric generators before substitution. -/
def marginFamily : List (MvPolynomial (Fin 2) (Polynomial ℚ)) :=
  [C Polynomial.X * X 0 * X 1 + X 0 - 1, X 1 - 1]

theorem marginGens_eq (b : ℚ) :
    marginGens b = marginFamily.map (map (Polynomial.evalRingHom b)) := by
  simp [marginGens, marginFamily]

/-- One number of steps serves every margin, including `b = 0`. -/
theorem margin_uniform : ∃ M : ℕ, ∀ b : ℚ,
    final MonomialOrder.lex (marginGens b) =
      (advance MonomialOrder.lex)^[M] (initial MonomialOrder.lex (marginGens b)) := by
  obtain ⟨M, U, h⟩ := exists_uniform_bound_map (MonomialOrder.lex : MonomialOrder (Fin 2))
    marginFamily
  exact ⟨M, fun b => by rw [marginGens_eq]; exact (h ℚ _).1⟩

/-- `(b + 1) x₀ - 1` lies in the ideal for every margin. -/
theorem margin_hyp (b : ℚ) : ∃ f : Polynomial ℚ, f ≠ 0 ∧
    Polynomial.aeval (X 0) f ∈ Ideal.span {x | x ∈ marginGens b} := by
  refine ⟨Polynomial.C (b + 1) * Polynomial.X - 1, fun h => ?_, ?_⟩
  · have := congrArg (Polynomial.eval 0) h
    simp at this
  · have h1 : C b * X 0 * X 1 + X 0 - 1 ∈ Ideal.span {x | x ∈ marginGens b} :=
      Ideal.subset_span (by simp [marginGens])
    have h2 : X 1 - 1 ∈ Ideal.span {x | x ∈ marginGens b} :=
      Ideal.subset_span (by simp [marginGens])
    have : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ) (Polynomial.C (b + 1) * Polynomial.X - 1) =
        (C b * X 0 * X 1 + X 0 - 1) - C b * X 0 * (X 1 - 1) := by
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one,
        MvPolynomial.algebraMap_eq, C_add]
      ring
    rw [this]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ h2)

/-- Every margin yields a nonzero eliminant in `x₀`. -/
theorem margin_eliminant (b : ℚ) : eliminantAt 0 (marginGens b) ≠ 0 :=
  eliminantAt_ne_zero (margin_hyp b)

/-- For `b ≠ -1` the common zero `(1 / (b + 1), 1)` is a root of positive degree. -/
theorem margin_root {b : ℚ} (hb : b + 1 ≠ 0) :
    Polynomial.aeval (1 / (b + 1)) (eliminantAt 0 (marginGens b)) = 0 ∧
      0 < (eliminantAt 0 (marginGens b)).natDegree := by
  have hz : ∀ g ∈ marginGens b, aeval ![1 / (b + 1), (1 : ℚ)] g = 0 := by
    intro g hg
    simp only [marginGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp only [map_sub, map_add, map_mul, aeval_C, aeval_X, map_one, Algebra.algebraMap_self,
        RingHom.id_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · simp
  exact ⟨by simpa using aeval_eliminantAt (margin_hyp b) hz,
    natDegree_eliminantAt_pos (margin_hyp b) hz⟩

/-- `x₀ - x₁, x₁² - 2`: the eliminant of `x₀` vanishes at `√2`. -/
def sqrtGens : List (MvPolynomial (Fin 2) ℚ) := [X 0 - X 1, X 1 ^ 2 - 2]

theorem sqrt_hyp : ∃ f : Polynomial ℚ, f ≠ 0 ∧
    Polynomial.aeval (X 0) f ∈ Ideal.span {x | x ∈ sqrtGens} := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (R := ℚ) (by norm_num : 0 < 2) 2, ?_⟩
  have h1 : X 0 - X 1 ∈ Ideal.span {x | x ∈ sqrtGens} := Ideal.subset_span (by simp [sqrtGens])
  have h2 : X 1 ^ 2 - 2 ∈ Ideal.span {x | x ∈ sqrtGens} := Ideal.subset_span (by simp [sqrtGens])
  have : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℚ)
      (Polynomial.X ^ 2 - Polynomial.C 2 : Polynomial ℚ) =
      (X 0 + X 1) * (X 0 - X 1) + (X 1 ^ 2 - 2) := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [show (C 2 : MvPolynomial (Fin 2) ℚ) = 2 from rfl]
    ring
  rw [this]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) h2

theorem sqrt_root : Polynomial.aeval (Real.sqrt 2) (eliminantAt 0 sqrtGens) = 0 ∧
    0 < (eliminantAt 0 sqrtGens).natDegree := by
  have hz : ∀ g ∈ sqrtGens, aeval ![Real.sqrt 2, Real.sqrt 2] g = 0 := by
    intro g hg
    simp only [sqrtGens, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp
    · norm_num [Real.sq_sqrt]
  exact ⟨by simpa using aeval_eliminantAt sqrt_hyp hz, natDegree_eliminantAt_pos sqrt_hyp hz⟩

end

end EntropyFiber.Test
