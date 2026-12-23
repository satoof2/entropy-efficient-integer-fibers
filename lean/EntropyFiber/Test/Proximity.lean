module
public import EntropyFiber.Proximity
public import EntropyFiber.Test.Fit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Test.Near
open Proximity Circuits

/-- One unit moved between the two cells is the only circuit up to sign. -/
theorem pair_max (n : ℕ) (hn : 0 < n) : CircuitMax (pairFace n hn) 1 := by
  refine ⟨fun g hg i => ?_, ![1,-1], ⟨pair_kernel.mpr (by decide), by decide, by decide,
    fun h hh h0 _ i hi => ?_⟩, 0, by decide⟩
  · have hk := pair_kernel.mp hg.1
    have hd : (g 0).natAbs ∣ 1 := by
      refine (Finset.dvd_gcd (s := Finset.univ) (f := fun i => (g i).natAbs) fun j _ => ?_).trans
        hg.2.2.1.dvd
      fin_cases j
      · simp
      · exact (by omega : (g 0).natAbs = (g 1).natAbs) ▸ dvd_rfl
    have := Nat.dvd_one.mp hd
    fin_cases i <;> simp <;> omega
  · have hk := pair_kernel.mp hh
    refine absurd (funext fun j => ?_) h0
    fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> omega

/-- Section 8.8 with r = 1 and weights (n,1): the point (n,0) is a mode. -/
theorem corner_mode (n : ℕ) (w : Weights 2) (hw : w.val = ![(n : ℝ), 1]) :
    IsMode pair w (tot n) ![n, 0] := by
  refine ⟨pair_mem.mpr (by simp), fun z hz => ?_⟩
  have hz := pair_mem.mp hz
  have h : n ^ z 0 * n.factorial ≤ n ^ n * ((z 0).factorial * (z 1).factorial) := by
    have h₁ : (z 0).factorial * n.descFactorial (z 1) = n.factorial := by
      have := Nat.factorial_mul_descFactorial (n := n) (k := z 1) (by omega)
      rwa [show n - z 1 = z 0 by omega] at this
    calc n ^ z 0 * n.factorial = n ^ z 0 * (z 0).factorial * n.descFactorial (z 1) := by
          rw [← h₁, mul_assoc]
      _ ≤ n ^ z 0 * (z 0).factorial * (n ^ z 1 * (z 1).factorial) :=
          Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
            (Nat.le_mul_of_pos_right _ (z 1).factorial_pos))
      _ = n ^ (z 0 + z 1) * ((z 0).factorial * (z 1).factorial) := by rw [pow_add]; ac_rfl
      _ = _ := by rw [hz]
  simp only [q, hw, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

/-- Here r C_I = 1 and the distance n/(n+1) exceeds any smaller radius for large n. -/
theorem sharp_radius (K : ℝ) (hK : K < 1) : ∃ (n : ℕ) (hn : 0 < n) (w : Weights 2),
    (pairFace n hn).dim * 1 = 1 ∧ CircuitMax (pairFace n hn) 1 ∧
    ∃ y, IsMode pair w (tot n) y ∧ K < |(y 0 : ℝ) - ((pairFace n hn).fit w).a 0| := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - K))
  have hK' : 0 < 1 - K := by linarith
  have hr : (0 : ℝ) < n := (div_pos one_pos hK').trans hn
  have hn0 : 0 < n := by exact_mod_cast hr
  let w : Weights 2 := ⟨![(n : ℝ), 1], fun i => by fin_cases i <;> simp [hn0]⟩
  refine ⟨n, hn0, w, by rw [pair_dim], pair_max n hn0, _, corner_mode n w rfl, ?_⟩
  have h := Fits.sharp n hn0 w rfl ((pairFace n hn0).fit w)
  change K < |(n : ℝ) - _|
  rw [h, abs_of_pos (by positivity), lt_div_iff₀ (by positivity)]
  have := (div_lt_iff₀ hK').mp hn
  linarith

/-- Distance equal to the radius already excludes a mode: weights one, total 2, point (2,0). -/
theorem boundary_excluded (w : Weights 2) (hw : w.val = ![1, 1]) :
    ¬IsMode pair w (tot 2) ![2, 0] := fun hy => by
  have h := proximity ((pairFace 2 two_pos).fit w) (pair_max 2 two_pos) hy 0
  rw [Fits.pair_fit, hw, pair_dim] at h
  norm_num at h

/-- A decreasing cell may give equality, so strictness must come from an increasing direction. -/
theorem up_equality : -((1 : ℕ) * Real.log (1 / 1 : ℝ)) = logTerm 1 (0 + 1) - logTerm 1 0 := by
  simp [logTerm]

/-- Zero dimension: every integer solution is the fit, without a mode hypothesis. -/
theorem rigid (w : Weights 3) : Fits.forcedFace.dim = 0 ∧
    ∀ y ∈ path.fiber ![2,0], ∀ i, (y i : ℝ) = (Fits.forcedFace.fit w).a i := by
  have h : Fits.forcedFace.dim = 0 := by
    by_contra h
    obtain ⟨g, hg⟩ := circuit_exists (Nat.pos_of_ne_zero h)
    have hI : Fits.forcedFace.I = {0} := forced.1
    have h1 : g 1 = 0 := hg.1.2 1 (by simp [hI])
    have h2 : g 2 = 0 := hg.1.2 2 (by simp [hI])
    have h0 := move_sum hg.1
    rw [Fin.sum_univ_three, h1, h2] at h0
    refine hg.2.1 (funext fun i => ?_)
    fin_cases i <;> simp_all
  exact ⟨h, fun y hy => (Fits.forcedFace.fit w).dim_zero h hy⟩

/-- Theorem C applies to irrational weights. -/
theorem irrational : TheoremC path ⟨![Real.sqrt 2, 1, Real.exp 1], fun i => by
    fin_cases i <;> simp [Real.exp_pos]⟩ := theoremC _ _

end EntropyFiber.Test.Near
