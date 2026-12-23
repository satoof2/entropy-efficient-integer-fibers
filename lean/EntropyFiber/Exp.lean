module

public import EntropyFiber.Contracts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace EntropyFiber.Exp

open Finset

/-! ## Precision schedule (Sections 13.11, 13.18, 13.19) -/

/-- Precision bits `b_* = p + K + 10` for the log and exponential approximations. -/
def logPrec (p K : ℕ) : ℕ := p + K + 10

/-- Taylor truncation order `n = 8 (b_* + 1)` for `exp(S)` when `-b_* < S ≤ 0`. -/
def taylorOrder (b : ℕ) : ℕ := 8 * (b + 1)

/-- Pre-rounding absolute error radius exponent `p + 9`. -/
def radPrec (p : ℕ) : ℕ := p + 9

/-- Dyadic grid spacing exponent `p + 7`. -/
def gridPrec (p : ℕ) : ℕ := p + 7

/-! ## Rational exponential approximation and common denominator (Section 13.18) -/

/-- Degree `n - 1` Taylor polynomial of `exp` evaluated at a rational `S`. -/
def taylorPoly (S : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, S ^ j / (j.factorial : ℚ)

/-- Certified rational exponential approximation for `S ≤ 0` with cutoff at `-b`. -/
def expApprox (S : ℚ) (b : ℕ) : ℚ :=
  if S ≤ -(b : ℚ) then 0 else taylorPoly S (taylorOrder b)

/-- Exponential approximation after projecting an arbitrary rational `S` onto `(-∞, 0]`. -/
def expApproxProj (S : ℚ) (b : ℕ) : ℚ :=
  expApprox (min S 0) b

/-- Explicit common denominator `(n - 1)! * B^(n - 1)` for `taylorPoly (A / B) n`. -/
def taylorDen (B n : ℕ) : ℕ :=
  (n - 1).factorial * B ^ (n - 1)

/-- Explicit integer numerator for `taylorPoly (A / B) n` over `taylorDen B n`. -/
def taylorNum (A : ℤ) (B n : ℕ) : ℤ :=
  ∑ j ∈ range n, A ^ j * (B : ℤ) ^ (n - 1 - j) * (((n - 1).factorial / j.factorial : ℕ) : ℤ)

theorem taylorOrder_pos (b : ℕ) : 1 ≤ taylorOrder b := by
  simp only [taylorOrder]; omega

theorem taylorPoly_zero {n : ℕ} (hn : 1 ≤ n) : taylorPoly 0 n = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [taylorPoly, sum_range_succ']
    have hsum : ∑ k ∈ range m, (0 : ℚ) ^ (k + 1) / ((k + 1).factorial : ℚ) = 0 :=
      sum_eq_zero fun k _ => by simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hsum]
    simp

theorem expApprox_of_le_neg {S : ℚ} {b : ℕ} (hS : S ≤ -(b : ℚ)) : expApprox S b = 0 := by
  simp [expApprox, ite_eq_left hS]

theorem expApprox_zero {b : ℕ} (hb : 1 ≤ b) : expApprox 0 b = 1 := by
  have hnot : ¬ ((0 : ℚ) ≤ -(b : ℚ)) := by
    have hpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith
  rw [expApprox, ite_eq_right hnot, taylorPoly_zero (taylorOrder_pos b)]

theorem expApproxProj_of_nonneg {S : ℚ} {b : ℕ} (hS : 0 ≤ S) (hb : 1 ≤ b) :
    expApproxProj S b = 1 := by
  rw [expApproxProj, min_eq_right hS, expApprox_zero hb]

theorem taylorDen_pos {B n : ℕ} (hB : 0 < B) : 0 < taylorDen B n :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hB)

theorem taylorPoly_eq_num_div_den {A : ℤ} {B n : ℕ} (hB : 0 < B) (hn : 1 ≤ n) :
    taylorPoly ((A : ℚ) / B) n = (taylorNum A B n : ℚ) / (taylorDen B n : ℚ) := by
  have hBq : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hDq : (taylorDen B n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (taylorDen_pos hB).ne'
  rw [taylorPoly, taylorNum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n - 1 := by
    have := mem_range.mp hj
    omega
  have hfac_dvd : j.factorial ∣ (n - 1).factorial := Nat.factorial_dvd_factorial hjle
  have hfac_cast : (((n - 1).factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) =
      ((n - 1).factorial : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hfac_dvd
  have hBpow : (B : ℚ) ^ (n - 1 - j) * (B : ℚ) ^ j = (B : ℚ) ^ (n - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hjle]
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [div_pow, div_div, eq_div_iff hDq, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (pow_ne_zero j hBq) hjf)]
  simp only [taylorDen, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  calc (A : ℚ) ^ j * (((n - 1).factorial : ℚ) * (B : ℚ) ^ (n - 1))
      = (A : ℚ) ^ j * ((((n - 1).factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ)) *
          ((B : ℚ) ^ (n - 1 - j) * (B : ℚ) ^ j) := by rw [hfac_cast, hBpow]; ring
    _ = (A : ℚ) ^ j * (B : ℚ) ^ (n - 1 - j) * (((n - 1).factorial / j.factorial : ℕ) : ℚ) *
          ((B : ℚ) ^ j * (j.factorial : ℚ)) := by ring

theorem taylorNum_natAbs_le (A : ℤ) (B n : ℕ) (hn : 1 ≤ n) :
    (taylorNum A B n).natAbs ≤ n * (max A.natAbs B) ^ (n - 1) * (n - 1).factorial := by
  have hterm : ∀ j ∈ range n,
      (A ^ j * (B : ℤ) ^ (n - 1 - j) * (((n - 1).factorial / j.factorial : ℕ) : ℤ)).natAbs ≤
        (max A.natAbs B) ^ (n - 1) * (n - 1).factorial := by
    intro j hj
    have hjle : j ≤ n - 1 := by
      have := mem_range.mp hj
      omega
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast,
      Int.natAbs_natCast]
    have h1 : A.natAbs ^ j ≤ (max A.natAbs B) ^ j := Nat.pow_le_pow_left (le_max_left _ _) j
    have h2 : B ^ (n - 1 - j) ≤ (max A.natAbs B) ^ (n - 1 - j) :=
      Nat.pow_le_pow_left (le_max_right _ _) _
    have h3 : (n - 1).factorial / j.factorial ≤ (n - 1).factorial := Nat.div_le_self _ _
    calc A.natAbs ^ j * B ^ (n - 1 - j) * ((n - 1).factorial / j.factorial)
        ≤ (max A.natAbs B) ^ j * (max A.natAbs B) ^ (n - 1 - j) * (n - 1).factorial :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (max A.natAbs B) ^ (n - 1) * (n - 1).factorial := by
          rw [← pow_add, Nat.add_sub_of_le hjle]
  calc (taylorNum A B n).natAbs
      ≤ ∑ j ∈ range n,
          (A ^ j * (B : ℤ) ^ (n - 1 - j) * (((n - 1).factorial / j.factorial : ℕ) : ℤ)).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _j ∈ range n, (max A.natAbs B) ^ (n - 1) * (n - 1).factorial := sum_le_sum hterm
    _ = n * ((max A.natAbs B) ^ (n - 1) * (n - 1).factorial) := by
        rw [sum_const, card_range, smul_eq_mul]
    _ = n * (max A.natAbs B) ^ (n - 1) * (n - 1).factorial := by ring

/-! ## Analytic error bounds for `exp` on `(-∞, 0]` (Section 13.18) -/

section Analytic

private noncomputable def expRem (n : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.exp (-x) - ∑ j ∈ range n, (-x) ^ j / (j.factorial : ℝ))

private theorem expRem_zero_at_zero (n : ℕ) : expRem (n + 1) 0 = 0 := by
  simp only [expRem, neg_zero, Real.exp_zero, sum_range_succ']
  have hsum : ∑ k ∈ range n, (0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hsum]
  simp

private theorem hasDerivAt_expRem (n : ℕ) (x : ℝ) :
    HasDerivAt (expRem (n + 1)) (expRem n x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ range (n + 1), (-t) ^ j / (j.factorial : ℝ))
      (∑ j ∈ range n, -((-x) ^ j / (j.factorial : ℝ))) x := by
    have hterm : ∀ j ∈ range (n + 1),
        HasDerivAt (fun t : ℝ => (-t) ^ j / (j.factorial : ℝ))
          (if j = 0 then 0 else -((-x) ^ (j - 1) / ((j - 1).factorial : ℝ))) x := by
      intro j _
      cases j with
      | zero =>
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
        exact hasDerivAt_const x (1 : ℝ)
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hp : HasDerivAt (fun t : ℝ => (-t) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (-x) ^ k * (-1)) x := by
          simpa using (hasDerivAt_neg x).fun_pow (k + 1)
        have hd := hp.div_const (((k + 1).factorial : ℕ) : ℝ)
        convert hd using 1
        have hk : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ k
        have hkne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [hk]
        field_simp [hkne]
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    rw [sum_range_succ']
    simp
  have hsub : HasDerivAt
      (fun t : ℝ => Real.exp (-t) - ∑ j ∈ range (n + 1), (-t) ^ j / (j.factorial : ℝ))
      (-Real.exp (-x) - ∑ j ∈ range n, -((-x) ^ j / (j.factorial : ℝ))) x :=
    h1.sub h2
  have hmul := hsub.const_mul ((-1 : ℝ) ^ (n + 1))
  have hval : ((-1 : ℝ) ^ (n + 1)) *
      (-Real.exp (-x) - ∑ j ∈ range n, -((-x) ^ j / (j.factorial : ℝ))) = expRem n x := by
    rw [expRem, sum_neg_distrib, sub_neg_eq_add, pow_succ]
    ring
  rw [hval] at hmul
  exact hmul

private theorem expRem_bounds {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 0 ≤ expRem n x ∧ expRem n x ≤ x ^ n / (n.factorial : ℝ)
  | 0 => by
    simp only [expRem, pow_zero, one_mul, range_zero, sum_empty, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  | n + 1 => by
    have hI : Convex ℝ (Set.Ici (0 : ℝ)) := convex_Ici 0
    have hlo : 0 ≤ expRem (n + 1) x := by
      have hmono : MonotoneOn (expRem (n + 1)) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg hI
          (fun t _ => (hasDerivAt_expRem n t).continuousAt.continuousWithinAt)
          (fun t _ => (hasDerivAt_expRem n t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hasDerivAt_expRem n t).deriv]
            exact (expRem_bounds (le_of_lt (by simpa [interior_Ici] using ht)) n).1)
      have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      rwa [expRem_zero_at_zero] at this
    have hhi : expRem (n + 1) x ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      let g : ℝ → ℝ := fun t => t ^ (n + 1) / ((n + 1).factorial : ℝ) - expRem (n + 1) t
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ n / (n.factorial : ℝ) - expRem n t) t := by
        intro t
        have hp : HasDerivAt (fun s : ℝ => s ^ (n + 1) / ((n + 1).factorial : ℝ))
            (t ^ n / (n.factorial : ℝ)) t := by
          have hd := (hasDerivAt_pow (n + 1) t).div_const (((n + 1).factorial : ℕ) : ℝ)
          rw [Nat.add_sub_cancel] at hd
          convert hd using 1
          have hk : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ n
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          rw [hk]
          field_simp [hne]
        exact hp.sub (hasDerivAt_expRem n t)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg hI
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hg_deriv t).deriv]
            have hle := (expRem_bounds (le_of_lt (by simpa [interior_Ici] using ht)) n).2
            linarith)
      have hg0 : g 0 = 0 := by
        simp [g, zero_pow (Nat.succ_ne_zero n), expRem_zero_at_zero]
      have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      rw [hg0] at this
      dsimp only [g] at this
      linarith
    exact ⟨hlo, hhi⟩

/-- Taylor remainder bound on `(-∞, 0]`: `|exp(S) - ∑_{j<n} S^j / j!| ≤ |S|^n / n!`. -/
theorem abs_exp_sub_taylor_le {S : ℝ} (hS : S ≤ 0) (n : ℕ) :
    |Real.exp S - ∑ j ∈ range n, S ^ j / (j.factorial : ℝ)| ≤ |S| ^ n / (n.factorial : ℝ) := by
  have hx : 0 ≤ -S := neg_nonneg.mpr hS
  obtain ⟨h0, h1⟩ := expRem_bounds hx n
  have heq : |Real.exp S - ∑ j ∈ range n, S ^ j / (j.factorial : ℝ)| = expRem n (-S) := by
    have hneg : -(-S) = S := neg_neg S
    have habs : |expRem n (-S)| = |Real.exp S - ∑ j ∈ range n, S ^ j / (j.factorial : ℝ)| := by
      simp only [expRem, hneg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_nonneg h0]
  rw [heq, abs_of_nonpos hS]
  exact h1

/-- Elementary factorial lower bound `n^n ≤ 4^n * n!` used to bound `(b/n)^n`. -/
theorem pow_le_four_pow_mul_factorial : ∀ n : ℕ, (n : ℝ) ^ n ≤ 4 ^ n * (n.factorial : ℝ)
  | 0 => by norm_num
  | n + 1 => by
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hstep : ((n + 1 : ℕ) : ℝ) ^ n ≤ 4 * (n : ℝ) ^ n := by
        have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
          have hle : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          have hnn : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
          calc (1 + 1 / (n : ℝ)) ^ n
              ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ hnn hle n
            _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp 1 := by congr 1; field_simp [hn0.ne']
        have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
          push_cast; field_simp [hn0.ne']
        have hpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ 4 := hdiv ▸ h1.trans he4
        rw [div_pow, div_le_iff₀ (pow_pos hn0 n)] at hpow
        exact hpow
      have ih := pow_le_four_pow_mul_factorial n
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ n
      calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
          = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by rw [pow_succ']
        _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * (n : ℝ) ^ n) := by gcongr
        _ ≤ ((n + 1 : ℕ) : ℝ) * (4 * (4 ^ n * (n.factorial : ℝ))) := by gcongr
        _ = 4 ^ (n + 1) * ((n + 1).factorial : ℝ) := by rw [hfac, pow_succ']; ring

theorem taylor_rem_le (b : ℕ) {S : ℝ} (hS0 : S ≤ 0) (hSb : -(b : ℝ) ≤ S) :
    |S| ^ taylorOrder b / ((taylorOrder b).factorial : ℝ) ≤ 1 / 2 ^ taylorOrder b := by
  set n := taylorOrder b
  have hSn : |S| ≤ (n : ℝ) / 8 := by
    rw [abs_of_nonpos hS0]
    have : (b : ℝ) ≤ (n : ℝ) / 8 := by
      simp only [n, taylorOrder]
      push_cast
      linarith
    linarith
  have hfac := pow_le_four_pow_mul_factorial n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_div_iff₀ hfac_pos (by positivity)]
  calc |S| ^ n * 2 ^ n
      ≤ ((n : ℝ) / 8) ^ n * 2 ^ n := by gcongr
    _ = (n : ℝ) ^ n / 4 ^ n := by
        rw [div_pow, ← mul_div_right_comm, show (8 : ℝ) ^ n = 4 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
        field_simp
    _ ≤ (4 ^ n * (n.factorial : ℝ)) / 4 ^ n := by gcongr
    _ = 1 * (n.factorial : ℝ) := by field_simp

theorem exp_neg_le_two_pow_inv (b : ℕ) : Real.exp (-(b : ℝ)) ≤ 1 / 2 ^ b := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ b ≤ (Real.exp 1) ^ b := pow_le_pow_left₀ (by norm_num) he2 b
  rw [← Real.exp_nat_mul, mul_one] at hpow
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

/-- Certified exponential error bound for `S ≤ 0`: `|exp(S) - expApprox S b| ≤ 2^(-b)`. -/
theorem abs_exp_sub_expApprox_le {S : ℚ} (hS : S ≤ 0) (b : ℕ) :
    |Real.exp (S : ℝ) - (expApprox S b : ℝ)| ≤ 1 / 2 ^ b := by
  by_cases hcut : S ≤ -(b : ℚ)
  · simp only [expApprox, ite_eq_left hcut, Rat.cast_zero, sub_zero, abs_of_pos (Real.exp_pos _)]
    have hSr : (S : ℝ) ≤ -(b : ℝ) := by exact_mod_cast hcut
    exact (Real.exp_le_exp.mpr hSr).trans (exp_neg_le_two_pow_inv b)
  · simp only [expApprox, ite_eq_right hcut]
    have hSr0 : (S : ℝ) ≤ 0 := by exact_mod_cast hS
    have hSrb : -(b : ℝ) ≤ (S : ℝ) := by
      have : -(b : ℚ) < S := lt_of_not_ge hcut
      exact_mod_cast this.le
    have hcast : (taylorPoly S (taylorOrder b) : ℝ) =
        ∑ j ∈ range (taylorOrder b), (S : ℝ) ^ j / (j.factorial : ℝ) := by
      simp [taylorPoly]
    rw [hcast]
    refine (abs_exp_sub_taylor_le hSr0 (taylorOrder b)).trans ?_
    refine (taylor_rem_le b hSr0 hSrb).trans ?_
    have hbn : b ≤ taylorOrder b := by simp only [taylorOrder]; omega
    have hpow : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ taylorOrder b :=
      pow_le_pow_right₀ (by norm_num) hbn
    exact one_div_le_one_div_of_le (by positivity) hpow

/-! ## Input error projection and exact factor scaling (Sections 13.11, 13.19) -/

theorem abs_exp_sub_exp_le {a c : ℝ} (ha : a ≤ 0) (hc : c ≤ 0) :
    |Real.exp a - Real.exp c| ≤ |a - c| := by
  wlog h : a ≤ c generalizing a c
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hc ha (le_of_not_ge h)
  have h1 := Real.add_one_le_exp (a - c)
  have h2 : Real.exp (a - c) * Real.exp c = Real.exp a := by rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp c ≤ 1 := Real.exp_le_one_iff.mpr hc
  have h4 := Real.exp_pos c
  rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h1 h4.le]

theorem abs_exp_min_sub_exp_le {L S δ : ℝ} (hL : L ≤ 0) (h : |S - L| ≤ δ) :
    |Real.exp (min S 0) - Real.exp L| ≤ δ := by
  refine (abs_exp_sub_exp_le (min_le_right _ _) hL).trans ?_
  rcases le_total S 0 with hs | hs
  · rwa [min_eq_left hs]
  · rw [min_eq_right hs, zero_sub, abs_neg, abs_of_nonpos hL]
    rw [abs_of_nonneg (by linarith)] at h
    linarith

/-- Total error of `expApproxProj S b` including input error `|S - L| ≤ 2^(-b)`. -/
theorem abs_expApproxProj_sub_exp_le {L : ℝ} {S : ℚ} {b : ℕ} (hL : L ≤ 0)
    (hS : |(S : ℝ) - L| ≤ 1 / 2 ^ b) :
    |(expApproxProj S b : ℝ) - Real.exp L| ≤ 2 / 2 ^ b := by
  have h1 : |(expApproxProj S b : ℝ) - Real.exp ((min S 0 : ℚ) : ℝ)| ≤ 1 / 2 ^ b := by
    rw [abs_sub_comm]
    exact abs_exp_sub_expApprox_le (min_le_right S 0) b
  have h2 : |Real.exp ((min S 0 : ℚ) : ℝ) - Real.exp L| ≤ 1 / 2 ^ b := by
    simpa [Rat.cast_min] using abs_exp_min_sub_exp_le hL hS
  calc |(expApproxProj S b : ℝ) - Real.exp L|
      = |((expApproxProj S b : ℝ) - Real.exp ((min S 0 : ℚ) : ℝ)) +
          (Real.exp ((min S 0 : ℚ) : ℝ) - Real.exp L)| := by ring_nf
    _ ≤ |(expApproxProj S b : ℝ) - Real.exp ((min S 0 : ℚ) : ℝ)| +
          |Real.exp ((min S 0 : ℚ) : ℝ) - Real.exp L| := abs_add_le _ _
    _ ≤ 1 / 2 ^ b + 1 / 2 ^ b := add_le_add h1 h2
    _ = 2 / 2 ^ b := by ring

end Analytic

/-- Rational approximation `P = 2^K * Ps * E` to `A_* = 2^K * Ps * exp(L_*)`. -/
def scaledApprox (p K : ℕ) (Ps S : ℚ) : ℚ :=
  (2 : ℚ) ^ K * Ps * expApproxProj S (logPrec p K)

/-- Absolute error after multiplying by exact factor `2^K * Ps`: at most `2^(-p-9)`. -/
theorem abs_scaledApprox_sub_le (p K : ℕ) {Ps S : ℚ} {L : ℝ}
    (hP0 : 0 ≤ Ps) (hP1 : Ps ≤ 1) (hL : L ≤ 0)
    (hS : |(S : ℝ) - L| ≤ 1 / 2 ^ logPrec p K) :
    |(scaledApprox p K Ps S : ℝ) - (2 : ℝ) ^ K * (Ps : ℝ) * Real.exp L| ≤
      1 / 2 ^ radPrec p := by
  have hE := abs_expApproxProj_sub_exp_le hL hS
  have hP0r : (0 : ℝ) ≤ (Ps : ℝ) := by exact_mod_cast hP0
  have hP1r : (Ps : ℝ) ≤ 1 := by exact_mod_cast hP1
  have hcast : (scaledApprox p K Ps S : ℝ) =
      (2 : ℝ) ^ K * (Ps : ℝ) * (expApproxProj S (logPrec p K) : ℝ) := by
    simp [scaledApprox]
  rw [hcast, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hpow : (2 : ℝ) ^ K * (2 / (2 : ℝ) ^ logPrec p K) = 1 / (2 : ℝ) ^ radPrec p := by
    simp only [logPrec, radPrec]
    rw [show p + K + 10 = K + (p + 9) + 1 by omega, pow_add, pow_add, pow_one]
    field_simp
  calc (2 : ℝ) ^ K * (Ps : ℝ) * |(expApproxProj S (logPrec p K) : ℝ) - Real.exp L|
      ≤ (2 : ℝ) ^ K * 1 * (2 / 2 ^ logPrec p K) := by gcongr
    _ = 1 / 2 ^ radPrec p := by rw [mul_one, hpow]

/-! ## Dyadic outward rounding and clipping to `[0, 1]` (Section 13.19) -/

/-- Round `q` down to the dyadic grid `2^(-g) * ℤ`. -/
def floorDyadic (q : ℚ) (g : ℕ) : ℚ :=
  (⌊q * (2 : ℚ) ^ g⌋ : ℚ) / (2 : ℚ) ^ g

/-- Round `q` up to the dyadic grid `2^(-g) * ℤ`. -/
def ceilDyadic (q : ℚ) (g : ℕ) : ℚ :=
  (⌈q * (2 : ℚ) ^ g⌉ : ℚ) / (2 : ℚ) ^ g

theorem floorDyadic_le (q : ℚ) (g : ℕ) : floorDyadic q g ≤ q := by
  rw [floorDyadic, div_le_iff₀ (by positivity)]
  exact Int.floor_le (q * (2 : ℚ) ^ g)

theorem lt_floorDyadic_add (q : ℚ) (g : ℕ) : q < floorDyadic q g + 1 / 2 ^ g := by
  rw [floorDyadic, ← add_div, lt_div_iff₀ (by positivity)]
  exact Int.lt_floor_add_one (q * (2 : ℚ) ^ g)

theorem le_ceilDyadic (q : ℚ) (g : ℕ) : q ≤ ceilDyadic q g := by
  rw [ceilDyadic, le_div_iff₀ (by positivity)]
  exact Int.le_ceil (q * (2 : ℚ) ^ g)

theorem ceilDyadic_sub_lt (q : ℚ) (g : ℕ) : ceilDyadic q g - 1 / 2 ^ g < q := by
  rw [ceilDyadic, ← sub_div, div_lt_iff₀ (by positivity)]
  linarith [Int.ceil_lt_add_one (q * (2 : ℚ) ^ g)]

/-- Signed integer division formula for `⌊q * 2^g⌋` (for bit-complexity implementation). -/
theorem floor_mul_two_pow_eq_ediv (q : ℚ) (g : ℕ) :
    ⌊q * (2 : ℚ) ^ g⌋ = (q.num * (2 : ℤ) ^ g) / (q.den : ℤ) := by
  have hd : (0 : ℤ) < (q.den : ℤ) := Nat.cast_pos.mpr q.pos
  have hdq : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  rw [Int.floor_eq_iff]
  have hmul : q * (2 : ℚ) ^ g = ((q.num * (2 : ℤ) ^ g : ℤ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  rw [hmul, le_div_iff₀ hdq, div_lt_iff₀ hdq]
  have h1 : (q.num * (2 : ℤ) ^ g) / (q.den : ℤ) * (q.den : ℤ) ≤ q.num * (2 : ℤ) ^ g := by
    have hdiv := Int.mul_ediv_add_emod (q.num * (2 : ℤ) ^ g) (q.den : ℤ)
    have hrem := Int.emod_nonneg (q.num * (2 : ℤ) ^ g) hd.ne'
    linarith
  have h2 : q.num * (2 : ℤ) ^ g < ((q.num * (2 : ℤ) ^ g) / (q.den : ℤ) + 1) * (q.den : ℤ) := by
    have hdiv := Int.mul_ediv_add_emod (q.num * (2 : ℤ) ^ g) (q.den : ℤ)
    have hrem := Int.emod_lt_of_pos (q.num * (2 : ℤ) ^ g) hd
    linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Signed integer division formula for `⌈q * 2^g⌉`. -/
theorem ceil_mul_two_pow_eq_neg_ediv (q : ℚ) (g : ℕ) :
    ⌈q * (2 : ℚ) ^ g⌉ = -((-q.num * (2 : ℤ) ^ g) / (q.den : ℤ)) := by
  have hneg : ⌈q * (2 : ℚ) ^ g⌉ = -⌊-(q * (2 : ℚ) ^ g)⌋ := by
    rw [Int.ceil_eq_iff]
    constructor
    · have := Int.lt_floor_add_one (-(q * (2 : ℚ) ^ g))
      push_cast; linarith
    · have := Int.floor_le (-(q * (2 : ℚ) ^ g))
      push_cast; linarith
  rw [hneg, show -(q * (2 : ℚ) ^ g) = (-q) * (2 : ℚ) ^ g by ring, floor_mul_two_pow_eq_ediv (-q) g]
  simp [Rat.neg_num, Rat.neg_den]

/-- Outward dyadic rounding of `[P - 2^(-p-9), P + 2^(-p-9)]` to the grid `2^(-p-7) * ℤ`. -/
def roundOutward (P : ℚ) (p : ℕ) : ℚ × ℚ :=
  (floorDyadic (P - 1 / 2 ^ radPrec p) (gridPrec p),
   ceilDyadic (P + 1 / 2 ^ radPrec p) (gridPrec p))

/-- Clip a rational interval `[lo, hi]` to `[0, 1]`. -/
def clipUnit (lo hi : ℚ) : ℚ × ℚ :=
  (max 0 lo, min 1 hi)

/-- Certified dyadic enclosure of `[P - 2^(-p-9), P + 2^(-p-9)] ∩ [0, 1]`. -/
def enclose (P : ℚ) (p : ℕ) : ℚ × ℚ :=
  let lu := roundOutward P p
  clipUnit lu.1 lu.2

/-- Full pipeline: project `S`, approximate `exp`, scale by `2^K * Ps`, round outward and clip. -/
def expEnclose (p K : ℕ) (Ps S : ℚ) : ℚ × ℚ :=
  enclose (scaledApprox p K Ps S) p

theorem roundOutward_width_lt (P : ℚ) (p : ℕ) :
    (roundOutward P p).2 - (roundOutward P p).1 < 1 / 2 ^ (p + 8) + 1 / 2 ^ (p + 6) := by
  have h1 := lt_floorDyadic_add (P - 1 / 2 ^ radPrec p) (gridPrec p)
  have h2 := ceilDyadic_sub_lt (P + 1 / 2 ^ radPrec p) (gridPrec p)
  have hr : (2 : ℚ) * (1 / 2 ^ radPrec p) = 1 / 2 ^ (p + 8) := by
    simp only [radPrec]
    rw [show p + 9 = (p + 8) + 1 by omega, pow_succ]
    ring
  have hg : (2 : ℚ) * (1 / 2 ^ gridPrec p) = 1 / 2 ^ (p + 6) := by
    simp only [gridPrec]
    rw [show p + 7 = (p + 6) + 1 by omega, pow_succ]
    ring
  dsimp only [roundOutward]
  linarith

theorem width_bound_lt (p : ℕ) :
    (1 / 2 ^ (p + 8) + 1 / 2 ^ (p + 6) : ℚ) < 1 / 2 ^ (p + 4) := by
  have hpos : (0 : ℚ) < 1 / 2 ^ (p + 8) := by positivity
  have h6 : (1 / 2 ^ (p + 6) : ℚ) = 4 * (1 / 2 ^ (p + 8)) := by
    rw [show p + 8 = (p + 6) + 2 by omega, pow_add]; ring
  have h4 : (1 / 2 ^ (p + 4) : ℚ) = 16 * (1 / 2 ^ (p + 8)) := by
    rw [show p + 8 = (p + 4) + 4 by omega, pow_add]; ring
  linarith

theorem roundOutward_spec {P : ℚ} {p : ℕ} {z : ℝ}
    (hP : |(P : ℝ) - z| ≤ 1 / 2 ^ radPrec p) :
    let lu := roundOutward P p
    (lu.1 : ℝ) ≤ z ∧ z ≤ (lu.2 : ℝ) ∧
    lu.2 - lu.1 < 1 / 2 ^ (p + 4) ∧
    (∃ a : ℤ, lu.1 = (a : ℚ) / 2 ^ gridPrec p) ∧
    (∃ b : ℤ, lu.2 = (b : ℚ) / 2 ^ gridPrec p) := by
  dsimp only
  have hlo_q : (roundOutward P p).1 ≤ P - 1 / 2 ^ radPrec p :=
    floorDyadic_le _ _
  have hhi_q : P + 1 / 2 ^ radPrec p ≤ (roundOutward P p).2 :=
    le_ceilDyadic _ _
  have hlo_r : ((roundOutward P p).1 : ℝ) ≤ (P : ℝ) - 1 / 2 ^ radPrec p := by
    have := Rat.cast_le (K := ℝ).mpr hlo_q
    push_cast at this
    exact this
  have hhi_r : (P : ℝ) + 1 / 2 ^ radPrec p ≤ ((roundOutward P p).2 : ℝ) := by
    have := Rat.cast_le (K := ℝ).mpr hhi_q
    push_cast at this
    exact this
  obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp hP
  refine ⟨by linarith, by linarith, (roundOutward_width_lt P p).trans (width_bound_lt p),
    ⟨⌊(P - 1 / 2 ^ radPrec p) * (2 : ℚ) ^ gridPrec p⌋, rfl⟩,
    ⟨⌈(P + 1 / 2 ^ radPrec p) * (2 : ℚ) ^ gridPrec p⌉, rfl⟩⟩

/-- Enclosure guarantee after clipping to `[0, 1]`. -/
theorem enclose_spec {P : ℚ} {p : ℕ} {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hP : |(P : ℝ) - z| ≤ 1 / 2 ^ radPrec p) :
    let lh := enclose P p
    0 ≤ lh.1 ∧ (lh.1 : ℝ) ≤ z ∧ z ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
    lh.2 - lh.1 ≤ 1 / 2 ^ (p + 4) ∧
    (∃ a : ℤ, lh.1 = (a : ℚ) / 2 ^ gridPrec p) ∧
    (∃ b : ℤ, lh.2 = (b : ℚ) / 2 ^ gridPrec p) := by
  obtain ⟨hl, hu, hw, ⟨a, ha⟩, ⟨b, hb⟩⟩ := roundOutward_spec hP
  dsimp only [enclose, clipUnit]
  refine ⟨le_max_left _ _, ?_, ?_, min_le_left _ _, ?_, ?_, ?_⟩
  · rw [Rat.cast_max, Rat.cast_zero]
    exact max_le hz0 hl
  · rw [Rat.cast_min, Rat.cast_one]
    exact le_min hz1 hu
  · have hclip : min 1 (roundOutward P p).2 - max 0 (roundOutward P p).1 ≤
        (roundOutward P p).2 - (roundOutward P p).1 :=
      sub_le_sub (min_le_right _ _) (le_max_right _ _)
    exact hclip.trans hw.le
  · rcases le_total 0 (roundOutward P p).1 with h | h
    · exact ⟨a, by rw [max_eq_right h, ha]⟩
    · exact ⟨0, by rw [max_eq_left h]; simp⟩
  · rcases le_total 1 (roundOutward P p).2 with h | h
    · refine ⟨(2 : ℤ) ^ gridPrec p, ?_⟩
      rw [min_eq_left h]
      push_cast
      have hne : ((2 : ℚ) ^ gridPrec p) ≠ 0 := by positivity
      exact (div_self hne).symm
    · exact ⟨b, by rw [min_eq_right h, hb]⟩

/-- End-to-end certified exponential and outward dyadic rounding guarantee (Sections 13.11, 13.18–13.19). -/
theorem expEnclose_spec (p K : ℕ) {Ps S : ℚ} {L : ℝ}
    (hP0 : 0 ≤ Ps) (hP1 : Ps ≤ 1) (hL : L ≤ 0)
    (hS : |(S : ℝ) - L| ≤ 1 / 2 ^ logPrec p K)
    (hA1 : (2 : ℝ) ^ K * (Ps : ℝ) * Real.exp L ≤ 1) :
    let lh := expEnclose p K Ps S
    let A := (2 : ℝ) ^ K * (Ps : ℝ) * Real.exp L
    0 ≤ lh.1 ∧ (lh.1 : ℝ) ≤ A ∧ A ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
    lh.2 - lh.1 ≤ 1 / 2 ^ (p + 4) ∧
    (∃ a : ℤ, lh.1 = (a : ℚ) / 2 ^ gridPrec p) ∧
    (∃ b : ℤ, lh.2 = (b : ℚ) / 2 ^ gridPrec p) := by
  have hA0 : 0 ≤ (2 : ℝ) ^ K * (Ps : ℝ) * Real.exp L := by
    have : (0 : ℝ) ≤ (Ps : ℝ) := by exact_mod_cast hP0
    positivity
  exact enclose_spec hA0 hA1 (abs_scaledApprox_sub_le p K hP0 hP1 hL hS)

end EntropyFiber.Exp
