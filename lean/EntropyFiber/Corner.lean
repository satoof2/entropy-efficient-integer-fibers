module

public import EntropyFiber.Shift
public import EntropyFiber.Series
public import EntropyFiber.Exp
public import EntropyFiber.Division
public import EntropyFiber.WidthCost
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Certified corner enclosure and bit cost (main.pdf, Chapter 13, Proposition 13.1)

For a fixed model `A`, fixed positive rational weights `w`, and a fixed `FanFamily A`,
this module combines:
- Chapter 11 (`EntropyFiber.Envelope`): domination `2^K R_j(k) ≤ 1`,
- Sections 13.2–13.11 (`EntropyFiber.Shift`): short/long split `R_j(k) = P_s exp(L_*)`,
- Sections 13.12–13.17 (`EntropyFiber.Series`): rational directional & cell series for `L_*`,
- Sections 13.18–13.19 (`EntropyFiber.Exp`): certified rational `exp`, scaling by `2^K P_s`,
  outward dyadic rounding on `2^(-p-7) ℤ`, and clipping to `[0, 1]`,
- Section 13.20 (`EntropyFiber.Division` / EXT-08 & `EntropyFiber.Machine`): bit-length bounds
  and `poly(v) soft(L + v)` bit-operation cost across all 9 stages of Table 13.1.

The main public theorem `FanFamily.corner_program_spec` connects the numerical
interval and its time guarantee to one fixed `Cmd.Exec`. The query supplies the
mode, coordinates, support, label and precision. The command computes the widths
and block depth, then returns two integer grid numerators. `programOracle` uses
the exact instruction count of this execution.

The separate `cornerOracle` and `FanFamily.corner_calls_spec` describe the cost
of the arithmetic calls in Table 13.1. The uniform program evaluates equivalent
finite sums by counted loops, including their data transfers and control flow.
-/

@[expose] public section

namespace EntropyFiber.Corner
open Finset
noncomputable section

variable {s m : ℕ}

/-! ## Section 13.4: Exact rational short-direction product `P_s` -/

/-- Exact rational factor for one cell with initial count `y`, rational weight `w`,
and signed short-direction change `Δ`. -/
def shortCellFactor (w : ℚ) (y : ℕ) (Δ : ℤ) : ℚ :=
  if 0 ≤ Δ then
    w ^ Δ.toNat / (∏ l ∈ range Δ.toNat, ((y + l + 1 : ℕ) : ℚ))
  else
    (∏ l ∈ range (-Δ).toNat, ((y - l : ℕ) : ℚ)) / w ^ (-Δ).toNat

private theorem factorial_add_eq_mul_prod (y a : ℕ) :
    (y + a).factorial = y.factorial * ∏ l ∈ range a, (y + l + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show y + (a + 1) = (y + a) + 1 by omega, Nat.factorial_succ, prod_range_succ, ih]
    ring

private theorem prod_sub_eq_prod_add (y a : ℕ) (ha : a ≤ y) :
    ∏ l ∈ range a, (y - l) = ∏ l ∈ range a, (y - a + l + 1) := by
  rw [← prod_range_reflect (fun l => y - l) a]
  refine prod_congr rfl fun l hl => ?_
  have hl' := mem_range.mp hl
  omega

/-- Cellwise exactness of `shortCellFactor` against the real factorial ratio. -/
theorem shortCellFactor_cast {w : ℚ} (hw : 0 < w) {y : ℕ} {Δ : ℤ}
    (hnn : 0 ≤ (y : ℤ) + Δ) :
    (shortCellFactor w y Δ : ℝ) =
      ((w : ℝ) ^ ((y : ℤ) + Δ).toNat / (((y : ℤ) + Δ).toNat.factorial : ℝ)) /
      ((w : ℝ) ^ y / (y.factorial : ℝ)) := by
  have hwr : (0 : ℝ) < (w : ℝ) := Rat.cast_pos_of_pos hw
  have hwf : (0 : ℝ) < (y.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos y
  unfold shortCellFactor
  split_ifs with hΔ
  · set a := Δ.toNat
    have heq : ((y : ℤ) + Δ).toNat = y + a := by omega
    rw [heq, factorial_add_eq_mul_prod y a]
    push_cast
    have hprod_pos : (0 : ℝ) < ∏ l ∈ range a, ((y : ℝ) + (l : ℝ) + 1) :=
      prod_pos fun l _ => by positivity
    rw [pow_add]
    field_simp [hwr.ne', hwf.ne', hprod_pos.ne']
  · set a := (-Δ).toNat
    have ha : a ≤ y := by omega
    have heq : ((y : ℤ) + Δ).toNat = y - a := by omega
    have hya : y - a + a = y := Nat.sub_add_cancel ha
    have hfac : y.factorial = (y - a).factorial * ∏ l ∈ range a, (y - l) := by
      rw [prod_sub_eq_prod_add y a ha, ← factorial_add_eq_mul_prod, hya]
    have hzf : (0 : ℝ) < ((y - a).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (y - a)
    rw [heq, hfac]
    have hcast : ∀ l ∈ range a, (((y - l : ℕ) : ℚ) : ℝ) = ((y - l : ℕ) : ℝ) := fun _ _ => by
      simp
    push_cast
    have hpow : (w : ℝ) ^ y = (w : ℝ) ^ (y - a) * (w : ℝ) ^ a := by rw [← pow_add, hya]
    rw [hpow]
    field_simp [hwr.ne', hzf.ne']

/-- Exact rational short-direction product `P_s = q(y') / q(y)` (Section 13.4). -/
def shortProduct {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (j : Fin G.count) (k : Point F.dim)
    (S : Finset (Fin F.dim)) : ℚ :=
  ∏ h : Fin m, shortCellFactor (w.val h) (y h) (Shift.part (G := G) j k S h)

theorem shortProduct_cast {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (j : Fin G.count) (k : Point F.dim)
    (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim)) :
    (shortProduct (G := G) w y j k S : ℝ) = G.rel w.toReal y j (Shift.keep S k) := by
  rw [Shift.rel_keep w.toReal j k hf S, q, q, ← prod_div_distrib, shortProduct]
  push_cast
  refine prod_congr rfl fun h _ => ?_
  have hnn := Shift.part_nonneg (G := G) j k hf S h
  simpa [Shift.base, RatWeights.toReal] using shortCellFactor_cast (w.property h) hnn

/-- Unreduced integer numerator of `shortCellFactor` for bit-length accounting. -/
def shortCellNum (w : ℚ) (y : ℕ) (Δ : ℤ) : ℕ :=
  if 0 ≤ Δ then
    w.num.natAbs ^ Δ.toNat
  else
    (∏ l ∈ range (-Δ).toNat, (y - l)) * w.den ^ (-Δ).toNat

/-- Unreduced positive integer denominator of `shortCellFactor` for bit-length accounting. -/
def shortCellDen (w : ℚ) (y : ℕ) (Δ : ℤ) : ℕ :=
  if 0 ≤ Δ then
    w.den ^ Δ.toNat * ∏ l ∈ range Δ.toNat, (y + l + 1)
  else
    w.num.natAbs ^ (-Δ).toNat

theorem shortCellDen_pos {w : ℚ} (hw : 0 < w) (y : ℕ) (Δ : ℤ) :
    0 < shortCellDen w y Δ := by
  unfold shortCellDen
  split_ifs
  · exact Nat.mul_pos (pow_pos w.pos _) (prod_pos fun _ _ => Nat.succ_pos _)
  · exact pow_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hw).ne') _

theorem shortCellFactor_eq_num_div_den {w : ℚ} (hw : 0 < w) (y : ℕ) (Δ : ℤ) :
    shortCellFactor w y Δ = (shortCellNum w y Δ : ℚ) / (shortCellDen w y Δ : ℚ) := by
  have hw_eq : w = (w.num.natAbs : ℚ) / (w.den : ℚ) := by
    have hnum : (w.num.natAbs : ℤ) = w.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hw).le
    conv_lhs => rw [← Rat.num_div_den w]
    rw [← hnum]
    simp
  unfold shortCellFactor shortCellNum shortCellDen
  split_ifs
  · conv_lhs => rw [hw_eq, div_pow, div_div]
    push_cast
    rfl
  · conv_lhs => rw [hw_eq, div_pow, div_div_eq_mul_div]
    push_cast
    rfl

/-! ## Section 13.7 & 13.12–13.17: Directional rational `Q'_i` and series `S_*` -/

/-- Exact directional rational `Q'_i = ∏_h (w_h / Y_h)^(g_h)` (Section 13.7). -/
def dirRat (w : RatWeights m) (Y : Point m) (g : Move m) : ℚ :=
  ∏ h : Fin m, (w.val h / (Y h : ℚ)) ^ (g h)

theorem dirRat_pos (w : RatWeights m) (Y : Point m) (g : Move m)
    (hY : ∀ h, g h ≠ 0 → 0 < Y h) :
    0 < dirRat w Y g := by
  unfold dirRat
  refine prod_pos fun h _ => ?_
  by_cases hg : g h = 0
  · simp [hg]
  · exact zpow_pos (div_pos (w.property h) (Nat.cast_pos.mpr (hY h hg))) _

theorem log_dirRat (w : RatWeights m) (Y : Point m) (g : Move m)
    (hY : ∀ h, g h ≠ 0 → 0 < Y h) :
    Real.log (dirRat w Y g : ℝ) = Shift.dlog w.toReal (fun h => (Y h : ℝ)) g := by
  have hcast : (dirRat w Y g : ℝ) = ∏ h : Fin m, (w.toReal.val h / (Y h : ℝ)) ^ (g h) := by
    unfold dirRat
    simp [RatWeights.toReal]
  rw [hcast, ← Shift.exp_dlog w.toReal (fun h hg => Nat.cast_pos.mpr (hY h hg)), Real.log_exp]

/-- Unreduced positive integer numerator of `dirRat w Y g` (Section 13.13). -/
def dirRatNum (w : RatWeights m) (Y : Point m) (g : Move m) : ℕ :=
  ∏ h : Fin m,
    if 0 ≤ g h then (w.val h).num.natAbs ^ (g h).toNat
    else ((w.val h).den * Y h) ^ (-g h).toNat

/-- Unreduced positive integer denominator of `dirRat w Y g` (Section 13.13). -/
def dirRatDen (w : RatWeights m) (Y : Point m) (g : Move m) : ℕ :=
  ∏ h : Fin m,
    if 0 ≤ g h then ((w.val h).den * Y h) ^ (g h).toNat
    else (w.val h).num.natAbs ^ (-g h).toNat

theorem dirRatNum_pos (w : RatWeights m) (Y : Point m) (g : Move m)
    (hY : ∀ h, g h ≠ 0 → 0 < Y h) :
    0 < dirRatNum w Y g := by
  unfold dirRatNum
  refine prod_pos fun h _ => ?_
  split_ifs with hg
  · exact pow_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr (w.property h)).ne') _
  · have hne : g h ≠ 0 := by omega
    exact pow_pos (Nat.mul_pos (w.val h).pos (hY h hne)) _

theorem dirRatDen_pos (w : RatWeights m) (Y : Point m) (g : Move m)
    (hY : ∀ h, g h ≠ 0 → 0 < Y h) :
    0 < dirRatDen w Y g := by
  unfold dirRatDen
  refine prod_pos fun h _ => ?_
  split_ifs with hg
  · by_cases h0 : g h = 0
    · simp [h0]
    · exact pow_pos (Nat.mul_pos (w.val h).pos (hY h h0)) _
  · exact pow_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr (w.property h)).ne') _

theorem dirRat_eq_num_div_den (w : RatWeights m) (Y : Point m) (g : Move m) :
    dirRat w Y g = (dirRatNum w Y g : ℚ) / (dirRatDen w Y g : ℚ) := by
  unfold dirRat dirRatNum dirRatDen
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun h _ => ?_
  have hw := w.property h
  have hw_eq : w.val h = ((w.val h).num.natAbs : ℚ) / ((w.val h).den : ℚ) := by
    have hnum : ((w.val h).num.natAbs : ℤ) = (w.val h).num :=
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hw).le
    conv_lhs => rw [← Rat.num_div_den (w.val h)]
    rw [← hnum]
    simp
  split_ifs with hg
  · have heq : g h = ((g h).toNat : ℤ) := (Int.toNat_of_nonneg hg).symm
    conv_lhs => rw [heq, zpow_natCast, hw_eq, div_div, div_pow]
  · have heq : g h = -((-g h).toNat : ℤ) := by omega
    conv_lhs => rw [heq, zpow_neg, zpow_natCast, hw_eq, div_div, div_pow, inv_div]

/-- Rational approximation `S_*` to the remaining log `L_*` using the truncation order
of Section 13.17 and the power-sum cell series of Sections 13.14–13.16. -/
def logSeriesApprox {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (Ge : ℕ)
    (j : Fin G.count) (k : Point F.dim) (p K : ℕ) : ℚ :=
  let v := p + K + 2
  let B := Shift.Bstar m F.dim Ge
  let S := Shift.shortSet (G := G) j y B v
  let Y := Shift.base (G := G) j k y S
  let H := Shift.part (G := G) j k Sᶜ
  let bStar := Exp.logPrec p K
  let T := Series.truncOrder bStar
    (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
  (∑ i ∈ Sᶜ, (k i : ℚ) * Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T) +
    ∑ h : Fin m, Series.cellCorrSeriesQ (Y h) (H h) T

/-- Section 13.17 error guarantee: `|S_* - L_*| ≤ 2^(-b_*)`. -/
theorem abs_logSeriesApprox_sub_rest_le {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) (p + K + 2)
    |(logSeriesApprox (G := G) w y Ge j k p K : ℝ) - Shift.rest (G := G) w.toReal j k y S| ≤
      1 / 2 ^ Exp.logPrec p K := by
  intro S
  set v := p + K + 2
  set B := Shift.Bstar m F.dim Ge
  set Y := Shift.base (G := G) j k y S
  set Hvec := Shift.part (G := G) j k Sᶜ
  set bStar := Exp.logPrec p K
  set T := Series.truncOrder bStar
    (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
  have hb := Shift.base_real (G := G) j k H.feasible S
  have hYfun : (fun h => (Y h : ℝ)) = fun h => (y h : ℝ) + Shift.part (G := G) j k S h :=
    funext hb
  have hYlong : ∀ i ∈ Sᶜ, ∀ h, G.ray j i h ≠ 0 → 0 < Y h := by
    intro i hi h hg
    obtain ⟨hY1, -, -⟩ := Shift.cell_bounds H ⟨i, mem_compl.mp hi, hg⟩
    have : (0 : ℝ) < (Y h : ℝ) := by rw [hb h]; linarith [Nat.cast_nonneg (α := ℝ) (y h)]
    exact_mod_cast this
  have hQpos : ∀ i ∈ Sᶜ, 0 < dirRat w Y (G.ray j i) := fun i hi =>
    dirRat_pos w Y (G.ray j i) (hYlong i hi)
  have hQlog_eq : ∀ i ∈ Sᶜ,
      Real.log (dirRat w Y (G.ray j i) : ℝ) =
        Shift.dlog w.toReal (fun h => (y h : ℝ) + Shift.part (G := G) j k S h) (G.ray j i) := by
    intro i hi
    rw [log_dirRat w Y (G.ray j i) (hYlong i hi), hYfun]
  have hQlog : ∀ i ∈ Sᶜ, |Real.log (dirRat w Y (G.ray j i) : ℝ)| ≤ 1 / 2 := fun i hi => by
    rw [hQlog_eq i hi]
    exact (Shift.long_bounds H (mem_compl.mp hi)).1
  have hklog : ∀ i ∈ Sᶜ,
      (k i : ℝ) * |Real.log (dirRat w Y (G.ray j i) : ℝ)| ≤
        ((Shift.D0 Ge * Shift.C2 m F.dim Ge : ℕ) : ℝ) * (v : ℝ) ^ 2 := by
    intro i hi
    rw [hQlog_eq i hi, Nat.cast_mul]
    exact (Shift.long_bounds H (mem_compl.mp hi)).2
  have touched : ∀ h, Hvec h ≠ 0 → ∃ i ∉ S, G.ray j i h ≠ 0 := by
    intro h hh
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hh
    exact ⟨i, mem_compl.mp hi, right_ne_zero_of_mul hne⟩
  have hYcell : ∀ h, Hvec h ≠ 0 → 0 < Y h := fun h hh => by
    obtain ⟨i, hi, hg⟩ := touched h hh
    exact hYlong i (mem_compl.mpr hi) h hg
  have hH4 : ∀ h, Hvec h ≠ 0 → 4 * |(Hvec h : ℝ)| ≤ (Y h : ℝ) := fun h hh => by
    obtain ⟨-, h4, -⟩ := Shift.cell_bounds H (touched h hh)
    rw [hb h]
    exact h4
  have hH2 : ∀ h, Hvec h ≠ 0 →
      (Hvec h : ℝ) ^ 2 / (Y h : ℝ) ≤ 2 * (Shift.C0 F.dim Ge : ℝ) ^ 2 * (v : ℝ) ^ 2 := by
    intro h hh
    obtain ⟨-, -, h2⟩ := Shift.cell_bounds H (touched h hh)
    have hYp : (0 : ℝ) < (Y h : ℝ) := Nat.cast_pos.mpr (hYcell h hh)
    rw [div_le_iff₀ hYp, hb h]
    linarith
  have hcard : Sᶜ.card ≤ F.dim := (card_le_univ _).trans (Fintype.card_fin F.dim).le
  have htot := Series.total_series_error Sᶜ hcard k (fun i => dirRat w Y (G.ray j i))
    hQpos hQlog hklog Y Hvec hYcell hH4 hH2 (le_refl T)
  have hLstar :
      ((∑ i ∈ Sᶜ, (k i : ℝ) * Real.log (dirRat w Y (G.ray j i) : ℝ)) +
        ∑ h : Fin m, Series.cellCorr (Y h) (Hvec h)) =
      Shift.rest (G := G) w.toReal j k y S := by
    unfold Shift.rest
    congr 1
    · rw [Shift.dlog_part, hYfun]
      refine sum_congr rfl fun i hi => ?_
      rw [hQlog_eq i hi]
  rw [hLstar] at htot
  rw [one_div]
  exact htot

/-! ## Sections 13.18–13.19: Certified dyadic interval for `2^K R_j(k)` -/

/-- Certified dyadic interval `[lo, hi] ⊆ [0, 1]` enclosing `2^K R_j(k)` with width
`≤ 2^(-p-4)`, returning `(0, 0)` whenever the corner is infeasible. -/
def cornerInterval {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (Ge : ℕ)
    (j : Fin G.count) (k : Point F.dim) (p K : ℕ) : ℚ × ℚ :=
  if ∀ h, 0 ≤ shifted (G := G) y j k h then
    let v := p + K + 2
    let B := Shift.Bstar m F.dim Ge
    let S := Shift.shortSet (G := G) j y B v
    let Ps := shortProduct (G := G) w y j k S
    let Sstar := logSeriesApprox (G := G) w y Ge j k p K
    Exp.expEnclose p K Ps Sstar
  else
    (0, 0)

/-- Correctness of `cornerInterval`: enclosure in `[0, 1]`, width `≤ 2^(-p-4)`,
exact `(0, 0)` on infeasible corners, and dyadic endpoints on `2^(-(p+7)) ℤ`. -/
theorem cornerInterval_spec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ}
    (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) (hy : IsMode A w.toReal b y)
    (c : Corner (Ray.widths G w.toReal y Ge)) :
    let lh := cornerInterval (G := G) w y Ge c.j c.k c.p c.K
    let x := shifted (G := G) y c.j c.k
    let z := (2 : ℝ) ^ c.K * ratio w.toReal y x
    0 ≤ lh.1 ∧ (lh.1 : ℝ) ≤ z ∧ z ≤ (lh.2 : ℝ) ∧ lh.2 ≤ 1 ∧
    lh.2 - lh.1 ≤ 1 / 2 ^ (c.p + 4) ∧
    ((∃ i, x i < 0) → lh.1 = 0 ∧ lh.2 = 0) ∧
    (∃ a : ℤ, lh.1 = (a : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
    (∃ b : ℤ, lh.2 = (b : ℚ) / 2 ^ Exp.gridPrec c.p) := by
  dsimp only
  by_cases hf : ∀ h, 0 ≤ shifted (G := G) y c.j c.k h
  · have hnoinf : ¬∃ i, shifted (G := G) y c.j c.k i < 0 := by push Not; exact hf
    set v := c.p + c.K + 2
    set B := Shift.Bstar m F.dim Ge
    set S := Shift.shortSet (G := G) c.j y B v
    set t : Point F.dim := fun i => c.k i / (Ray.widths G w.toReal y Ge).n c.j i
    have htk : ∀ i, c.k i < (Ray.widths G w.toReal y Ge).n c.j i * (t i + 1) := fun i => by
      have hn : 0 < (Ray.widths G w.toReal y Ge).n c.j i := by simp [Widths.n]
      exact Nat.lt_mul_div_succ (c.k i) hn
    have htv : ∑ i, t i + 1 ≤ v := by
      have hK : ∑ i, t i = c.K := rfl
      omega
    have hHyp : Shift.Hyp (G := G) w.toReal c.j c.k y Ge B v :=
      { mode := hy
        entry := fun i h => hG c.j i h
        cut := le_refl B
        one := by omega
        size := Shift.size_of_block w.toReal c.j c.k hy Ge t htk htv
        feasible := hf }
    obtain ⟨-, hsplit, hP0_r, hP1_r, -, hL0⟩ := Shift.rest_bounds hHyp
    have hPs_cast : (shortProduct (G := G) w y c.j c.k S : ℝ) =
        G.rel w.toReal y c.j (Shift.keep S c.k) :=
      shortProduct_cast w y c.j c.k hf S
    have hP0 : 0 ≤ shortProduct (G := G) w y c.j c.k S := by
      have : (0 : ℝ) ≤ (shortProduct (G := G) w y c.j c.k S : ℝ) := by rw [hPs_cast]; linarith
      exact_mod_cast this
    have hP1 : shortProduct (G := G) w y c.j c.k S ≤ 1 := by
      have : (shortProduct (G := G) w y c.j c.k S : ℝ) ≤ 1 := by rw [hPs_cast]; exact hP1_r
      exact_mod_cast this
    have hSerr := abs_logSeriesApprox_sub_rest_le hHyp
    have hdom := (widths_dominate hG hy).scaled c.j c.k
    have hblock : c.K = (Ray.widths G w.toReal y Ge).block c.j c.k := (Ray.widths G w.toReal y Ge).corner_block c
    have hz_eq : (2 : ℝ) ^ c.K * ratio w.toReal y (shifted (G := G) y c.j c.k) =
        (2 : ℝ) ^ c.K * (shortProduct (G := G) w y c.j c.k S : ℝ) *
          Real.exp (Shift.rest (G := G) w.toReal c.j c.k y S) := by
      have hrel : ratio w.toReal y (shifted (G := G) y c.j c.k) = G.rel w.toReal y c.j c.k := rfl
      rw [hrel, hsplit, hPs_cast, mul_assoc]
    have hA1 : (2 : ℝ) ^ c.K * (shortProduct (G := G) w y c.j c.k S : ℝ) *
        Real.exp (Shift.rest (G := G) w.toReal c.j c.k y S) ≤ 1 := by
      rw [← hz_eq]
      change (2 : ℝ) ^ c.K * G.rel w.toReal y c.j c.k ≤ 1
      rw [hblock]
      exact hdom.2
    have he := Exp.expEnclose_spec c.p c.K hP0 hP1 hL0 hSerr hA1
    have hlh : cornerInterval (G := G) w y Ge c.j c.k c.p c.K =
        Exp.expEnclose c.p c.K (shortProduct (G := G) w y c.j c.k S)
          (logSeriesApprox (G := G) w y Ge c.j c.k c.p c.K) := by
      unfold cornerInterval
      rw [ite_eq_left hf]
    rw [hlh, hz_eq]
    exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1,
      fun h => absurd h hnoinf, he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩
  · have hlh : cornerInterval (G := G) w y Ge c.j c.k c.p c.K = (0, 0) := by
      unfold cornerInterval
      rw [ite_eq_right hf]
    have hz0 : (2 : ℝ) ^ c.K * ratio w.toReal y (shifted (G := G) y c.j c.k) = 0 := by
      rw [ratio, ite_eq_right hf, mul_zero]
    rw [hlh, hz0]
    refine ⟨le_refl 0, by simp, by simp, by norm_num, by simp,
      fun _ => ⟨rfl, rfl⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

/-! ## Section 13.20: EXT-08 primitive arithmetic cost and Table 13.1 accounting -/

/-- Uniform single-operation budget covering all verified EXT-08 machine programs
(`Division.program`, `Fraction.mulProgram`, `Fraction.combineProgram`, `Fraction.divideProgram`,
`Fraction.gridProgram`) and linear-time bit operations (`Budget.unit`). -/
theorem ext08_arith_budget_exists :
    ∃ B : Budget,
      (∀ n : ℕ, (n : ℝ) ≤ B.soft n) ∧
      (∀ x : Division.Fraction, ∃ T : ℕ, (T : ℝ) ≤ B.soft x.bits ∧
        Cmd.Runs Division.program x.store T (Division.quotientStore x)) ∧
      (∀ p : Division.Fraction × Division.Fraction, ∃ T : ℕ,
        (T : ℝ) ≤ B.soft (Division.Fraction.pairLength p) ∧
        Cmd.Runs Division.Fraction.mulProgram (Division.Fraction.pairInput p) T
          (p.1.mul p.2).store) ∧
      (∀ (minus : Bool) (p : Division.Fraction × Division.Fraction), ∃ T : ℕ,
        (T : ℝ) ≤ B.soft (Division.Fraction.pairLength p) ∧
        Cmd.Runs (Division.Fraction.combineProgram minus) (Division.Fraction.pairInput p) T
          (if minus then p.1.sub p.2 else p.1.add p.2).store) ∧
      (∀ z : Division.Fraction.DivArgs, ∃ T : ℕ,
        (T : ℝ) ≤ B.soft (Division.Fraction.pairLength z.val) ∧
        Cmd.Runs Division.Fraction.divideProgram (Division.Fraction.pairInput z.val) T
          (z.val.1.divide z.val.2 z.property).store) ∧
      (∀ (up : Bool) (x : Division.Fraction) (k : ℕ) (σ : Cmd.Store),
        σ 0 = intBits x.num → σ 1 = intBits x.den → (σ 2).length = k →
        (∀ r, 3 ≤ r → σ r = []) →
        ∃ (T : ℕ) (τ : Cmd.Store),
          (T : ℝ) ≤ B.soft (Division.Fraction.gridLength x k) ∧
          Cmd.Runs (Division.Fraction.gridProgram up) σ T τ ∧
          τ 24 = intBits (if up then (x.upper k).num else (x.lower k).num) ∧
          τ 3 = intBits ((2 : ℤ) ^ k)) := by
  obtain ⟨Bdiv, hdiv⟩ := Division.program_soft
  obtain ⟨tmul, cmul, rmul⟩ := Cmd.affordable_iff.mp Division.Fraction.mulProgram_affordable
  obtain ⟨Bmul, hmul⟩ := cmul.to_soft (fun p => by
    simp only [Division.Fraction.pairLength, Division.Fraction.bits, length_intBits]; omega)
  obtain ⟨tadd, cadd, radd⟩ :=
    Cmd.affordable_iff.mp (Division.Fraction.combineProgram_affordable false)
  obtain ⟨Badd, hadd⟩ := cadd.to_soft (fun p => by
    simp only [Division.Fraction.pairLength, Division.Fraction.bits, length_intBits]; omega)
  obtain ⟨tsub, csub, rsub⟩ :=
    Cmd.affordable_iff.mp (Division.Fraction.combineProgram_affordable true)
  obtain ⟨Bsub, hsub⟩ := csub.to_soft (fun p => by
    simp only [Division.Fraction.pairLength, Division.Fraction.bits, length_intBits]; omega)
  obtain ⟨tq, cq, rq⟩ := Cmd.affordable_iff.mp Division.Fraction.divideProgram_affordable
  obtain ⟨Bq, hq⟩ := cq.to_soft (fun z => by
    simp only [Division.Fraction.pairLength, Division.Fraction.bits, length_intBits]; omega)
  obtain ⟨Bgrid, hgrid⟩ := Division.Fraction.gridProgram_soft
  let B1 := Budget.unit.join Bdiv
  let B2 := Bmul.join (Badd.join Bsub)
  let B3 := Bq.join Bgrid
  let B := B1.join (B2.join B3)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    calc (n : ℝ) = Budget.unit.soft n := (Budget.soft_unit n).symm
      _ ≤ B1.soft n := Budget.soft_le_join_left _ _ _
      _ ≤ B.soft n := Budget.soft_le_join_left _ _ _
  · intro x
    obtain ⟨T, hT, hr⟩ := hdiv x
    exact ⟨T, hT.trans ((Budget.soft_le_join_right _ _ _).trans (Budget.soft_le_join_left _ _ _)),
      hr⟩
  · intro p
    refine ⟨tmul p, (hmul p).trans ?_, rmul p⟩
    exact (Budget.soft_le_join_left _ _ _).trans
      ((Budget.soft_le_join_left _ _ _).trans (Budget.soft_le_join_right _ _ _))
  · intro minus p
    cases minus with
    | false =>
      refine ⟨tadd p, (hadd p).trans ?_, radd p⟩
      exact (Budget.soft_le_join_left _ _ _).trans
        ((Budget.soft_le_join_right _ _ _).trans
          ((Budget.soft_le_join_left _ _ _).trans (Budget.soft_le_join_right _ _ _)))
    | true =>
      refine ⟨tsub p, (hsub p).trans ?_, rsub p⟩
      exact (Budget.soft_le_join_right _ _ _).trans
        ((Budget.soft_le_join_right _ _ _).trans
          ((Budget.soft_le_join_left _ _ _).trans (Budget.soft_le_join_right _ _ _)))
  · intro z
    refine ⟨tq z, (hq z).trans ?_, rq z⟩
    exact (Budget.soft_le_join_left _ _ _).trans
      ((Budget.soft_le_join_right _ _ _).trans (Budget.soft_le_join_right _ _ _))
  · intro up x k σ h0 h1 h2 h3
    obtain ⟨T, τ, hT, hr, h24, h3'⟩ := hgrid up x k σ h0 h1 h2 h3
    exact ⟨T, τ, hT.trans ((Budget.soft_le_join_right _ _ _).trans
      ((Budget.soft_le_join_right _ _ _).trans (Budget.soft_le_join_right _ _ _))),
      hr, h24, h3'⟩

/-- Machine inputs contain several signed fields per operand width. -/
theorem packedBudget_exists :
    ∃ B : Budget, ∀ n : ℕ, 1 ≤ n → ext08_arith_budget_exists.choose.soft (8*n) ≤ B.soft n := by
  let I := {n : ℕ // 1 ≤ n}
  have h : PolySoft (fun i : I => i.val) (fun _ => 1)
      (fun i => ((8*i.val : ℕ) : ℝ)) := by
    refine ⟨0, Budget.unit.scale 8 (by norm_num), fun i => ?_⟩
    rw [Budget.soft_scale, Budget.soft_unit]
    push_cast
    linarith
  obtain ⟨B,hB⟩ := (h.soft_comp (fun _ => le_rfl) ext08_arith_budget_exists.choose).to_soft
    (fun i => i.property)
  exact ⟨B, fun n hn => hB ⟨n,hn⟩⟩

def arithBudget : Budget := packedBudget_exists.choose

/-- Bit-operation step charge for one EXT-08 arithmetic operation on operands of length `≤ b`. -/
def arithStepCost (b : ℕ) : ℕ := Nat.ceil (arithBudget.soft b)

theorem arithStepCost_le (b : ℕ) : (arithStepCost b : ℝ) ≤ arithBudget.soft b + 1 :=
  (Nat.ceil_lt_add_one (arithBudget.soft_nonneg b)).le

/-- Maximum bit-length of the fixed rational weights' numerators and denominators. -/
def weightBits (w : RatWeights m) : ℕ :=
  univ.sup (fun h : Fin m => max (w.val h).num.natAbs.size (w.val h).den.size) + 1

theorem weightBits_pos (w : RatWeights m) : 1 ≤ weightBits w := Nat.succ_pos _

theorem weight_num_size_le (w : RatWeights m) (h : Fin m) :
    (w.val h).num.natAbs.size ≤ weightBits w := by
  unfold weightBits
  have := le_sup (f := fun h : Fin m => max (w.val h).num.natAbs.size (w.val h).den.size)
    (mem_univ h)
  omega

theorem weight_den_size_le (w : RatWeights m) (h : Fin m) :
    (w.val h).den.size ≤ weightBits w := by
  unfold weightBits
  have := le_sup (f := fun h : Fin m => max (w.val h).num.natAbs.size (w.val h).den.size)
    (mem_univ h)
  omega

/-! ### Bit-length bounds for all 9 stages of Table 13.1 -/

private theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le_size h

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.size_le]
  calc a * b < 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (a.size + b.size) := (pow_add 2 _ _).symm

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have ha : a < 2 ^ max a.size b.size :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  omega

private theorem size_pow_le (a k : ℕ) : (a ^ k).size ≤ k * a.size + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 := size_mul_le (a ^ k) a
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : (a ^ k).size ≤ k * a.size := by
        clear ih h1
        induction k with
        | zero => omega
        | succ k' ih' =>
          rcases Nat.eq_zero_or_pos k' with rfl | hk'
          · simp
          · rw [pow_succ]
            have := size_mul_le (a ^ k') a
            have := ih' hk'
            linarith
      linarith

private theorem size_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i).size ≤ (∑ i ∈ s, (f i).size) + 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h1 := size_mul_le (f a) (∏ i ∈ s, f i)
    omega

private theorem size_le_self (n : ℕ) : n.size ≤ n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : Nat.bit b n = 0
    · simp [h]
    · rw [Nat.size_bit h]
      rcases b with _ | _ <;> simp [Nat.bit] at h ⊢ <;> omega

private theorem clog_two_le_size (n : ℕ) : Nat.clog 2 n ≤ n.size := by
  exact Nat.clog_le_of_le_pow (Nat.lt_size_self n).le

/-- Every feasible cell count `y h` has bit-length at most `inputLength b`. -/
theorem cell_size_le_inputLength {A : Model s m} {b : RHS s} {y : Point m}
    (hy : y ∈ A.fiber b) (h : Fin m) :
    (y h).size ≤ inputLength b := by
  have hle : (y h : ℤ) ≤ b A.total := A.cell_le b ((A.mem_fiber b).mp hy) h
  have hnat : y h ≤ (b A.total).natAbs := by omega
  have hsz : (y h).size ≤ (b A.total).natAbs.size := size_le_of_le hnat
  have hterm : 1 + max 1 (b A.total).natAbs.size ≤ inputLength b :=
    single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size) (fun _ _ => Nat.zero_le _)
      (mem_univ A.total)
  omega

theorem inputLength_pos {A : Model s m} (b : RHS s) : 1 ≤ inputLength b := by
  have hterm : 1 + max 1 (b A.total).natAbs.size ≤ inputLength b :=
    single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size) (fun _ _ => Nat.zero_le _)
      (mem_univ A.total)
  omega

/-- Maximum short-direction cell shift bound `C₀ * (8 * cc) * v²` (Section 13.4). -/
def shortDeltaBound (m d Ge v : ℕ) : ℕ :=
  Shift.C0 d Ge * (8 * Shift.cc m d Ge) * v ^ 2

theorem short_shift_natAbs_le {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (h : Fin m) :
    (Shift.part (G := G) j k (Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v) h).natAbs ≤
      shortDeltaBound m F.dim Ge v := by
  have hs := (Shift.short_bounds H).2 h
  have hsqrt : √((Shift.Bstar m F.dim Ge : ℕ) : ℝ) = ((8 * Shift.cc m F.dim Ge : ℕ) : ℝ) := by
    unfold Shift.Bstar
    push_cast
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hs
  have hcast :
      ((Shift.part (G := G) j k
        (Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v) h).natAbs : ℝ) ≤
      ((shortDeltaBound m F.dim Ge v : ℕ) : ℝ) := by
    unfold shortDeltaBound
    push_cast at hs ⊢
    exact hs
  exact_mod_cast hcast

/-- Truncation order used by the corner algorithm (Section 13.17). -/
def cornerTrunc (m d Ge p K : ℕ) : ℕ :=
  Series.truncOrder (Exp.logPrec p K)
    (Series.C4 m d (Shift.D0 Ge) (Shift.C0 d Ge) (Shift.C2 m d Ge)) (p + K + 2)

/-- Uniform upper bound on `cornerTrunc` linear in `v = p + K + 2`. -/
theorem cornerTrunc_le (m d Ge p K : ℕ) :
    cornerTrunc m d Ge p K ≤
      (p + K + 2) + 8 +
        (Series.C4 m d (Shift.D0 Ge) (Shift.C0 d Ge) (Shift.C2 m d Ge) + 1).size +
        2 * (p + K + 2) + 4 := by
  set v := p + K + 2
  set c4 := Series.C4 m d (Shift.D0 Ge) (Shift.C0 d Ge) (Shift.C2 m d Ge)
  have h1 := Series.truncOrder_le (Exp.logPrec p K) c4 v
  have h2 : Nat.clog 2 (max 1 (c4 * v ^ 2)) ≤ (max 1 (c4 * v ^ 2)).size := clog_two_le_size _
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1
  have hmax : max 1 (c4 * v ^ 2) ≤ (c4 + 1) * v ^ 2 :=
    max_le (by nlinarith) (Nat.mul_le_mul_right _ (Nat.le_succ c4))
  have h3 := size_le_of_le hmax
  have h4 := size_mul_le (c4 + 1) (v ^ 2)
  have h5 : (v ^ 2).size ≤ 2 * v.size + 1 := size_pow_le v 2
  have h6 : v.size ≤ v := size_le_self v
  have hlog : Exp.logPrec p K = v + 8 := by unfold Exp.logPrec; omega
  unfold cornerTrunc
  change Series.truncOrder (Exp.logPrec p K) c4 v ≤ v + 8 + (c4 + 1).size + 2 * v + 4
  omega

/-- Stage-by-stage bit-length and operation-count parameters for Table 13.1.
All 9 stages use explicit bounds in `(m, d, Ge, wB, L, v)` with `T = cornerTrunc` and
`nTaylor = Exp.taylorOrder (Exp.logPrec p K)`. -/
structure StageParams where
  ops : ℕ
  len : ℕ

/-- Stage 1 (Support test and displacement sums): `O(1)` ops on `O(L + v)` bits. -/
def stage1 (m d Ge L v : ℕ) : StageParams :=
  let baseLen := L + (Shift.D0 Ge + 1).size + Ge.size + d.size + v + 4
  { ops := m * (4 * d + 4) + 1, len := baseLen }

/-- Stage 2 (Short product `P_s`): `O(v²)` ops on `O(v² (L + v))` bits. -/
def stage2 (m d Ge wB L v : ℕ) : StageParams :=
  let Δ := shortDeltaBound m d Ge v
  let facLen := L + Δ.size + wB + 4
  { ops := m * (3 * Δ + 4) + 1, len := m * (Δ + 1) * facLen + 4 }

/-- Stage 3 (Directional rationals `Q'_i` and `z_i = (Q'_i - 1)/(Q'_i + 1)`):
`O(1)` ops on `O(L + v)` bits. -/
def stage3 (m d Ge wB L v : ℕ) : StageParams :=
  let yLen := L + (shortDeltaBound m d Ge v).size + 4
  let qLen := m * (Ge + 1) * (wB + yLen + 2) + 4
  { ops := d * (2 * m * (Ge + 1) + 4) + 1, len := qLen }

/-- Stage 4 (Directional series `dirNum` / `dirDenom`):
`O(v²)` ops on `O(v (L + v))` bits. -/
def stage4 (m d Ge wB L v T : ℕ) : StageParams :=
  let qLen := (stage3 m d Ge wB L v).len
  let dLen := (2 * T + 2) * qLen + (T + 2) * (2 * T + 2) + L + v + 8
  { ops := d * Series.dirOps T + d + 1 + (12*T+8), len := dLen }

/-- Stage 5 (Power sums `powerSumFast`):
`O(v²)` ops on `O(v (L + v))` bits. -/
def stage5 (m d Ge L v T : ℕ) : StageParams :=
  let hLen := (stage1 m d Ge L v).len
  { ops := m * Series.powerSumOps T + 1, len := (T + 1) * (hLen + 1) + 4 }

/-- Stage 6 (Cell correction sums `cellNum` / `cellDenom`):
`O(v²)` ops on `O(v (L + v))` bits. -/
def stage6 (m d Ge L v T : ℕ) : StageParams :=
  let yLen := L + (shortDeltaBound m d Ge v).size + 4
  { ops := m * Series.cellOps T + 1, len := (T + 1) * (T + yLen + 2) + 4 }

/-- Stage 7 (Log combination `S_*` over `d + m` groups):
`O(1)` ops on `O(v (L + v))` bits. -/
def stage7 (m d Ge wB L v T : ℕ) : StageParams :=
  let dLen := (stage4 m d Ge wB L v T).len
  let cLen := (stage6 m d Ge L v T).len
  { ops := 4 * (d + m) + 4, len := (d + 1) * dLen + (m + 1) * cLen + 8 }

/-- Stage 8 (Certified exponential Taylor polynomial of order `n = 8(b_* + 1)`):
`O(v²)` ops on `O(v² (L + v))` bits. -/
def stage8 (m d Ge wB L v T nTaylor : ℕ) : StageParams :=
  let sLen := (stage7 m d Ge wB L v T).len
  { ops := 5 * nTaylor + 4, len := nTaylor * (sLen + nTaylor + 4) + 8 }

/-- Stage 9 (Final scaling `2^K P_s E` and outward dyadic rounding on `2^(-(p+7)) ℤ`):
`O(1)` ops on `O(v² (L + v))` bits. -/
def stage9 (m d Ge wB L v T nTaylor p : ℕ) : StageParams :=
  let pLen := (stage2 m d Ge wB L v).len
  let eLen := (stage8 m d Ge wB L v T nTaylor).len
  { ops := 12, len := 2 * (pLen + eLen + v) + Exp.gridPrec p + 12 }

/-- Bit-operation step count charged to one stage using the verified EXT-08 arithmetic budget. -/
def stageSteps (st : StageParams) : ℕ :=
  st.ops * arithStepCost st.len

/-- Arithmetic call budget of the nine stages (Section 13.20, Table 13.1).
Infeasible corners stop after Stage 1 (support test); feasible corners charge all 9 stages. -/
def cornerSteps {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (Ge : ℕ)
    (j : Fin G.count) (k : Point F.dim) (p K : ℕ) : ℕ :=
  let L := inputLength b
  let v := p + K + 2
  let wB := weightBits w
  let st1 := stage1 m F.dim Ge L v
  if ∀ h, 0 ≤ shifted (G := G) y j k h then
    let T := cornerTrunc m F.dim Ge p K
    let nTaylor := Exp.taylorOrder (Exp.logPrec p K)
    stageSteps st1 +
    stageSteps (stage2 m F.dim Ge wB L v) +
    stageSteps (stage3 m F.dim Ge wB L v) +
    stageSteps (stage4 m F.dim Ge wB L v T) +
    stageSteps (stage5 m F.dim Ge L v T) +
    stageSteps (stage6 m F.dim Ge L v T) +
    stageSteps (stage7 m F.dim Ge wB L v T) +
    stageSteps (stage8 m F.dim Ge wB L v T nTaylor) +
    stageSteps (stage9 m F.dim Ge wB L v T nTaylor p)
  else
    stageSteps st1

/-! ### Verification that actual intermediate bit-lengths fit in each stage's `len` -/

/-- Stage 2 actual numerator and denominator of `shortCellFactor` fit within `(stage2 ...).len`. -/
theorem shortCell_size_le_stage2 {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) (h : Fin m) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Δ := Shift.part (G := G) j k S h
    (shortCellNum (w.val h) (y h) Δ).size ≤
      (shortDeltaBound m F.dim Ge v + 1) *
        (inputLength b + (shortDeltaBound m F.dim Ge v).size + weightBits w + 4) ∧
    (shortCellDen (w.val h) (y h) Δ).size ≤
      (shortDeltaBound m F.dim Ge v + 1) *
        (inputLength b + (shortDeltaBound m F.dim Ge v).size + weightBits w + 4) := by
  intro S Δ
  set D := shortDeltaBound m F.dim Ge v
  set L := inputLength b
  set wB := weightBits w
  have hΔ : Δ.natAbs ≤ D := short_shift_natAbs_le H h
  have hyL : (y h).size ≤ L := cell_size_le_inputLength H.mode.1 h
  have hwn : (w.val h).num.natAbs.size ≤ wB := weight_num_size_le w h
  have hwd : (w.val h).den.size ≤ wB := weight_den_size_le w h
  have hfac_add : ∀ l ∈ range Δ.toNat, (y h + l + 1).size ≤ L + D.size + 2 := by
    intro l hl
    have hl' : l < Δ.toNat := mem_range.mp hl
    have hle : y h + l + 1 ≤ y h + D := by omega
    have h1 := size_le_of_le hle
    have h2 := size_add_le (y h) D
    omega
  have hfac_sub : ∀ l ∈ range (-Δ).toNat, (y h - l).size ≤ L := fun l _ =>
    (size_le_of_le (Nat.sub_le _ _)).trans hyL
  constructor
  · unfold shortCellNum
    split_ifs with h0
    · have ha : Δ.toNat ≤ D := by omega
      have h1 := size_pow_le (w.val h).num.natAbs Δ.toNat
      have h2 : Δ.toNat * (w.val h).num.natAbs.size ≤ D * wB := Nat.mul_le_mul ha hwn
      nlinarith
    · have ha : (-Δ).toNat ≤ D := by omega
      have h1 := size_mul_le (∏ l ∈ range (-Δ).toNat, (y h - l)) ((w.val h).den ^ (-Δ).toNat)
      have h2 := size_prod_le (range (-Δ).toNat) (fun l => y h - l)
      have h3 : ∑ l ∈ range (-Δ).toNat, (y h - l).size ≤ (-Δ).toNat * L := by
        calc ∑ l ∈ range (-Δ).toNat, (y h - l).size
            ≤ ∑ _l ∈ range (-Δ).toNat, L := sum_le_sum fun l hl => hfac_sub l hl
          _ = (-Δ).toNat * L := by simp
      have h4 := size_pow_le (w.val h).den (-Δ).toNat
      have h5 : (-Δ).toNat * L ≤ D * L := Nat.mul_le_mul_right L ha
      have h6 : (-Δ).toNat * (w.val h).den.size ≤ D * wB := Nat.mul_le_mul ha hwd
      nlinarith
  · unfold shortCellDen
    split_ifs with h0
    · have ha : Δ.toNat ≤ D := by omega
      have h1 := size_mul_le ((w.val h).den ^ Δ.toNat) (∏ l ∈ range Δ.toNat, (y h + l + 1))
      have h2 := size_pow_le (w.val h).den Δ.toNat
      have h3 := size_prod_le (range Δ.toNat) (fun l => y h + l + 1)
      have h4 : ∑ l ∈ range Δ.toNat, (y h + l + 1).size ≤ Δ.toNat * (L + D.size + 2) := by
        calc ∑ l ∈ range Δ.toNat, (y h + l + 1).size
            ≤ ∑ _l ∈ range Δ.toNat, (L + D.size + 2) := sum_le_sum fun l hl => hfac_add l hl
          _ = Δ.toNat * (L + D.size + 2) := by simp
      have h5 : Δ.toNat * (w.val h).den.size ≤ D * wB := Nat.mul_le_mul ha hwd
      have h6 : Δ.toNat * (L + D.size + 2) ≤ D * (L + D.size + 2) :=
        Nat.mul_le_mul_right _ ha
      nlinarith
    · have ha : (-Δ).toNat ≤ D := by omega
      have h1 := size_pow_le (w.val h).num.natAbs (-Δ).toNat
      have h2 : (-Δ).toNat * (w.val h).num.natAbs.size ≤ D * wB := Nat.mul_le_mul ha hwn
      nlinarith

/-- Stage 3 actual numerator and denominator of `dirRat` fit within `(stage3 ...).len`. -/
theorem dirRat_parts_le_stage3 {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) (i : Fin F.dim) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    (dirRatNum w Y (G.ray j i)).size ≤
      (stage3 m F.dim Ge (weightBits w) (inputLength b) v).len ∧
    (dirRatDen w Y (G.ray j i)).size ≤
      (stage3 m F.dim Ge (weightBits w) (inputLength b) v).len := by
  intro S Y
  set D := shortDeltaBound m F.dim Ge v
  set L := inputLength b
  set wB := weightBits w
  have hYsize : ∀ h : Fin m, (Y h).size ≤ L + D.size + 2 := by
    intro h
    have hΔ := short_shift_natAbs_le H h
    have hyL := cell_size_le_inputLength H.mode.1 h
    have hle : Y h ≤ y h + D := by
      have hc : ((Y h : ℕ) : ℤ) = y h + Shift.part (G := G) j k S h :=
        Shift.base_cast (G := G) j k H.feasible S h
      have hΔ' : (Shift.part (G := G) j k S h).natAbs ≤ D := hΔ
      have habs : Shift.part (G := G) j k S h ≤ (D : ℤ) :=
        Int.le_natAbs.trans (by exact_mod_cast hΔ')
      clear_value Y S
      omega
    have h1 := size_le_of_le hle
    have h2 := size_add_le (y h) D
    omega
  have hnum : (dirRatNum w Y (G.ray j i)).size ≤ (stage3 m F.dim Ge wB L v).len := by
    unfold dirRatNum stage3
    have h1 := size_prod_le univ (fun h : Fin m =>
      if 0 ≤ G.ray j i h then (w.val h).num.natAbs ^ (G.ray j i h).toNat
      else ((w.val h).den * Y h) ^ (-G.ray j i h).toNat)
    have hterm : ∀ h : Fin m,
        (if 0 ≤ G.ray j i h then (w.val h).num.natAbs ^ (G.ray j i h).toNat
          else ((w.val h).den * Y h) ^ (-G.ray j i h).toNat).size ≤
        (Ge + 1) * (wB + (L + D.size + 4) + 2) := by
      intro h
      have hge := H.entry i h
      have hwn := weight_num_size_le w h
      have hwd := weight_den_size_le w h
      have hYh := hYsize h
      split_ifs with hg
      · have he : (G.ray j i h).toNat ≤ Ge := by omega
        have hp := size_pow_le (w.val h).num.natAbs (G.ray j i h).toNat
        have hm : (G.ray j i h).toNat * (w.val h).num.natAbs.size ≤ Ge * wB :=
          Nat.mul_le_mul he hwn
        nlinarith
      · have he : (-G.ray j i h).toNat ≤ Ge := by omega
        have hp := size_pow_le ((w.val h).den * Y h) (-G.ray j i h).toNat
        have hmul := size_mul_le (w.val h).den (Y h)
        have hm : (-G.ray j i h).toNat * ((w.val h).den * Y h).size ≤
            Ge * (wB + (L + D.size + 4)) := by
          refine Nat.mul_le_mul he (by omega)
        nlinarith
    have hsum : ∑ h : Fin m,
        (if 0 ≤ G.ray j i h then (w.val h).num.natAbs ^ (G.ray j i h).toNat
          else ((w.val h).den * Y h) ^ (-G.ray j i h).toNat).size ≤
        m * ((Ge + 1) * (wB + (L + D.size + 4) + 2)) := by
      calc _ ≤ ∑ _h : Fin m, (Ge + 1) * (wB + (L + D.size + 4) + 2) :=
            sum_le_sum fun h _ => hterm h
        _ = m * ((Ge + 1) * (wB + (L + D.size + 4) + 2)) := by simp
    dsimp only
    nlinarith
  have hden : (dirRatDen w Y (G.ray j i)).size ≤ (stage3 m F.dim Ge wB L v).len := by
    unfold dirRatDen stage3
    have h1 := size_prod_le univ (fun h : Fin m =>
      if 0 ≤ G.ray j i h then ((w.val h).den * Y h) ^ (G.ray j i h).toNat
      else (w.val h).num.natAbs ^ (-G.ray j i h).toNat)
    have hterm : ∀ h : Fin m,
        (if 0 ≤ G.ray j i h then ((w.val h).den * Y h) ^ (G.ray j i h).toNat
          else (w.val h).num.natAbs ^ (-G.ray j i h).toNat).size ≤
        (Ge + 1) * (wB + (L + D.size + 4) + 2) := by
      intro h
      have hge := H.entry i h
      have hwn := weight_num_size_le w h
      have hwd := weight_den_size_le w h
      have hYh := hYsize h
      split_ifs with hg
      · have he : (G.ray j i h).toNat ≤ Ge := by omega
        have hp := size_pow_le ((w.val h).den * Y h) (G.ray j i h).toNat
        have hmul := size_mul_le (w.val h).den (Y h)
        have hm : (G.ray j i h).toNat * ((w.val h).den * Y h).size ≤
            Ge * (wB + (L + D.size + 4)) := by
          refine Nat.mul_le_mul he (by omega)
        nlinarith
      · have he : (-G.ray j i h).toNat ≤ Ge := by omega
        have hp := size_pow_le (w.val h).num.natAbs (-G.ray j i h).toNat
        have hm : (-G.ray j i h).toNat * (w.val h).num.natAbs.size ≤ Ge * wB :=
          Nat.mul_le_mul he hwn
        nlinarith
    have hsum : ∑ h : Fin m,
        (if 0 ≤ G.ray j i h then ((w.val h).den * Y h) ^ (G.ray j i h).toNat
          else (w.val h).num.natAbs ^ (-G.ray j i h).toNat).size ≤
        m * ((Ge + 1) * (wB + (L + D.size + 4) + 2)) := by
      calc _ ≤ ∑ _h : Fin m, (Ge + 1) * (wB + (L + D.size + 4) + 2) :=
            sum_le_sum fun h _ => hterm h
        _ = m * ((Ge + 1) * (wB + (L + D.size + 4) + 2)) := by simp
    dsimp only
    nlinarith
  exact ⟨hnum, hden⟩

theorem dirRat_size_le_stage3 {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) (i : Fin F.dim) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    (dirRatNum w Y (G.ray j i)).size + (dirRatDen w Y (G.ray j i)).size ≤
      2 * (stage3 m F.dim Ge (weightBits w) (inputLength b) v).len := by
  have h := dirRat_parts_le_stage3 (w := w) H i
  dsimp only at h ⊢
  omega

theorem dirArg_size_le_stage4 {d Ge wB L v T B k : ℕ} {A : ℤ}
    (hab : A.natAbs ≤ B) (hb : B.size ≤ (stage3 m d Ge wB L v).len + 1)
    (hk : k.size ≤ L + v) :
    let r := (stage4 m d Ge wB L v T).len
    (k * (Series.dirNum A B T).natAbs).size ≤ r ∧ (Series.dirDenom B T).size ≤ r := by
  intro r
  have h1 := Series.dirNum_size_le hab T
  have h2 := Series.dirDenom_size_le B T
  have h3 := Series.size_mul_le k (Series.dirNum A B T).natAbs
  have h4 := Nat.mul_le_mul_left (2*T) hb
  have h5 := Nat.mul_le_mul_left T (size_le_self (2*T))
  have h6 := size_le_self (2*T)
  dsimp only [r, stage4]
  constructor <;> linarith

/-- Stage 4 includes the multiplication by the long coordinate. -/
theorem dir_size_le_stage4 {d Ge wB L v T P Q k : ℕ}
    (hp : P.size ≤ (stage3 m d Ge wB L v).len)
    (hq : Q.size ≤ (stage3 m d Ge wB L v).len) (hk : k.size ≤ L + v) :
    let A := (P : ℤ) - Q
    let B := P + Q
    let r := (stage4 m d Ge wB L v T).len
    (k * (Series.dirNum A B T).natAbs).size ≤ r ∧ (Series.dirDenom B T).size ≤ r := by
  intro A B r
  have hab : A.natAbs ≤ B := by unfold A B; omega
  have hb : B.size ≤ (stage3 m d Ge wB L v).len + 1 :=
    (Series.size_add_le P Q).trans (Nat.add_le_add_right (max_le hp hq) _)
  exact dirArg_size_le_stage4 hab hb hk

/-- The power, triangular sum and output of the power-sum recurrence. -/
theorem power_size_le_stage5 {d Ge L v T n l : ℕ}
    (hn : n.size ≤ (stage1 m d Ge L v).len) (hl : l ≤ T) :
    let r := (stage5 m d Ge L v T).len
    (Series.powerSum n l).size ≤ r ∧ ((n+1)^(l+1)).size ≤ r ∧
    (∑ j ∈ range l, (l+1).choose j * Series.powerSum n j).size ≤ r := by
  intro r
  obtain ⟨ha,hb,hc⟩ := Series.powerSum_intermediates_le n l T hl
  have h : ((n+1)^(T+1)).size ≤ r := by
    apply (Series.powerSum_bitLength_le n T).trans
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hn 1)).trans (Nat.le_add_right _ 4)
  exact ⟨(Nat.size_le_size ha).trans h, (Nat.size_le_size hb).trans h,
    (Nat.size_le_size hc).trans h⟩

theorem cell_size_le_stage6 {d Ge L v T Y : ℕ} {H : ℤ}
    (hy : Y.size ≤ L + (shortDeltaBound m d Ge v).size + 4) (hh : H.natAbs ≤ Y) :
    let r := (stage6 m d Ge L v T).len
    (Series.cellNum Y H T).natAbs.size ≤ r ∧ (Series.cellDenom Y T).size ≤ r := by
  dsimp only [stage6]
  have ht := size_le_self T
  constructor
  · apply (Series.cellNum_size_le hh T).trans
    linarith [Nat.mul_le_mul_left (T+1) ht, Nat.mul_le_mul_left (T+1) hy]
  · apply (Series.cellDenom_size_le Y T).trans
    linarith [Nat.mul_le_mul_left T ht, Nat.mul_le_mul_left T hy]

theorem combinedDenom_size_le_stage7 {d Ge wB L v T : ℕ}
    (I : Finset (Fin d)) (B : Fin d → ℕ) (Y : Fin m → ℕ) (H : Fin m → ℤ)
    (hd : ∀ i ∈ I, (Series.dirDenom (B i) T).size ≤ (stage4 m d Ge wB L v T).len)
    (hc : ∀ h, (if H h = 0 then 1 else Series.cellDenom (Y h) T).size ≤
      (stage6 m d Ge L v T).len) :
    (Series.combinedDenom I B Y H T).size ≤ (stage7 m d Ge wB L v T).len := by
  apply (Series.combinedDenom_size_le I B Y H T).trans
  have hi : I.card ≤ d := by simpa using I.card_le_univ
  have h1 := sum_le_sum hd
  have h2 := sum_le_sum (s := univ) (fun h _ => hc h)
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h1 h2
  dsimp only [stage7]
  linarith [Nat.mul_le_mul_right (stage4 m d Ge wB L v T).len hi]

theorem taylor_size_le_stage8 {d Ge wB L v T n B : ℕ} {A : ℤ} (hn : 1 ≤ n)
    (ha : A.natAbs.size ≤ (stage7 m d Ge wB L v T).len)
    (hb : B.size ≤ (stage7 m d Ge wB L v T).len) :
    let r := (stage8 m d Ge wB L v T n).len
    (Exp.taylorNum A B n).natAbs.size ≤ r ∧ (Exp.taylorDen B n).size ≤ r := by
  let M := max A.natAbs B
  have hm : M.size ≤ (stage7 m d Ge wB L v T).len := by
    unfold M
    cases max_choice A.natAbs B with
    | inl h => rwa [h]
    | inr h => rwa [h]
  have hf := Series.size_factorial_le (n-1)
  have hf' := Nat.mul_le_mul (Nat.sub_le n 1) ((size_le_self (n-1)).trans (Nat.sub_le n 1))
  have hx := Nat.mul_le_mul (Nat.sub_le n 1) hm
  have hy := Nat.mul_le_mul (Nat.sub_le n 1) hb
  dsimp only [stage8, Exp.taylorDen]
  constructor
  · apply (Nat.size_le_size (Exp.taylorNum_natAbs_le A B n hn)).trans
    apply (size_mul_le (n * M ^ (n-1)) (n-1).factorial).trans
    linarith [size_mul_le n (M ^ (n-1)), size_pow_le M (n-1), size_le_self n]
  · apply (size_mul_le (n-1).factorial (B ^ (n-1))).trans
    linarith [size_pow_le B (n-1)]

theorem scaled_size_le_stage9 {d Ge wB L v T n p K P E : ℕ}
    (hk : K ≤ v) (hp : P.size ≤ (stage2 m d Ge wB L v).len)
    (he : E.size ≤ (stage8 m d Ge wB L v T n).len) :
    (2 ^ Exp.gridPrec p * (2 ^ K * P * E)).size ≤ (stage9 m d Ge wB L v T n p).len := by
  have hpow (k : ℕ) : (2^k : ℕ).size ≤ k+1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.two_pow_pos k
    omega
  dsimp only [stage9]
  linarith [size_mul_le (2 ^ Exp.gridPrec p) (2 ^ K * P * E),
    size_mul_le (2 ^ K * P) E, size_mul_le (2 ^ K) P, hpow K, hpow (Exp.gridPrec p)]

/-- A partial shift is itself a feasible table, so its entries fit in the input length. -/
theorem base_mem {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {y : Point m} {j : Fin G.count} {k : Point F.dim}
    (hy : y ∈ A.fiber b) (hf : ∀ h, 0 ≤ shifted (G := G) y j k h)
    (S : Finset (Fin F.dim)) : Shift.base (G := G) j k y S ∈ A.fiber b := by
  have he : Shift.part (G := G) j k S = G.displacement j (Shift.keep S k) := by
    funext h
    simp [Shift.part, Fan.displacement, Shift.keep, sum_ite_mem]
  refine shift_mem (F := F) hy ?_ (Shift.part_nonneg (G := G) j k hf S)
  rw [he]
  exact G.displacement_kernel _ _

/-- Keeping a single ray gives two feasible tables differing by k_i g_i.
A nonzero component of the ray has absolute value at least one. -/
theorem coord_size_le_inputLength {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {y : Point m} {j : Fin G.count} {k : Point F.dim}
    (hy : y ∈ A.fiber b) (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (i : Fin F.dim) :
    (k i).size ≤ inputLength b := by
  obtain ⟨h, hg⟩ := Function.ne_iff.mp (Ray.ray_ne_zero G j i)
  change G.ray j i h ≠ 0 at hg
  let z := Shift.base (G := G) j k y {i}
  have hz : (z h : ℤ) = y h + (k i : ℤ) * G.ray j i h := by
    simpa [Shift.part] using Shift.base_cast (G := G) j k hf {i} h
  have ha : k i ≤ ((z h : ℤ) - y h).natAbs := by
    rw [show (z h : ℤ) - y h = (k i : ℤ) * G.ray j i h by omega,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hg)
  have h1 := cell_size_le_inputLength hy h
  have h2 : (z h).size ≤ inputLength b :=
    cell_size_le_inputLength (base_mem hy hf {i}) h
  rcases le_total (z h) (y h) with hl | hl
  · exact (Nat.size_le_size (show k i ≤ y h by omega)).trans h1
  · exact (Nat.size_le_size (show k i ≤ z h by omega)).trans h2

theorem corner_dir_sizes {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v)
    (i : Fin F.dim) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let P := dirRatNum w Y (G.ray j i)
    let Q := dirRatDen w Y (G.ray j i)
    let r := (stage4 m F.dim Ge (weightBits w) (inputLength b) v T).len
    (k i * (Series.dirNum ((P : ℤ) - Q) (P + Q) T).natAbs).size ≤ r ∧
      (Series.dirDenom (P + Q) T).size ≤ r := by
  obtain ⟨hp,hq⟩ := dirRat_parts_le_stage3 (w := w) H i
  exact dir_size_le_stage4 hp hq
    ((coord_size_le_inputLength H.mode.1 H.feasible i).trans (Nat.le_add_right _ v))

theorem corner_part_le_base {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (h : Fin m) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S h
    let D := Shift.part (G := G) j k Sᶜ h
    D.natAbs ≤ Y := by
  intro S Y D
  have hd : D.natAbs ≤ Y := by
    by_cases hz : D = 0
    · simp [hz]
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero hz
    have ht : ∃ i ∉ S, G.ray j i h ≠ 0 :=
      ⟨i, mem_compl.mp hi, right_ne_zero_of_mul hne⟩
    have hr : 4 * |(D : ℝ)| ≤ (Y : ℝ) := by
      rw [show (Y : ℝ) = _ from Shift.base_real (G := G) j k H.feasible S h]
      exact (Shift.cell_bounds H ht).2.1
    have hr' : |(D : ℝ)| ≤ (Y : ℝ) := by linarith [abs_nonneg (D : ℝ)]
    have hz' : |D| ≤ (Y : ℤ) := by exact_mod_cast hr'
    rw [← Int.natCast_natAbs] at hz'
    exact_mod_cast hz'
  exact hd

theorem corner_cell_sizes {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (h : Fin m) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S h
    let D := Shift.part (G := G) j k Sᶜ h
    let r := (stage6 m F.dim Ge (inputLength b) v T).len
    D.natAbs.size ≤ (stage1 m F.dim Ge (inputLength b) v).len ∧
    (Series.cellNum Y D T).natAbs.size ≤ r ∧ (Series.cellDenom Y T).size ≤ r := by
  intro S Y D r
  have hy : Y.size ≤ inputLength b :=
    cell_size_le_inputLength (base_mem H.mode.1 H.feasible S) h
  have hd : D.natAbs ≤ Y := corner_part_le_base H h
  constructor
  · apply (Nat.size_le_size hd).trans
    dsimp only [stage1]
    omega
  · exact cell_size_le_stage6 (by omega) hd

/-- Unreduced rational witness for an integer implementation. -/
def Fits (q : ℚ) (r : ℕ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), 0 < b ∧ q = (a : ℚ) / b ∧ a.natAbs.size ≤ r ∧ b.size ≤ r

theorem Fits.mono {q : ℚ} {r s : ℕ} (h : Fits q r) (hrs : r ≤ s) : Fits q s := by
  obtain ⟨a,b,hb,eq,ha,hb'⟩ := h
  exact ⟨a,b,hb,eq,ha.trans hrs,hb'.trans hrs⟩

theorem Fits.zero : Fits 0 1 := ⟨0,1,by decide,by simp,by decide,by decide⟩

theorem Fits.add {q p : ℚ} {r s : ℕ} (hq : Fits q r) (hp : Fits p s) :
    Fits (q + p) (r + s + 1) := by
  obtain ⟨a,b,hb,rfl,ha,hb'⟩ := hq
  obtain ⟨c,d,hd,rfl,hc,hd'⟩ := hp
  refine ⟨a*d + c*b,b*d,Nat.mul_pos hb hd,?_,?_,?_⟩
  · push_cast
    field_simp
  · apply (Nat.size_le_size (Int.natAbs_add_le _ _)).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    apply (size_add_le _ _).trans
    have := size_mul_le a.natAbs d
    have := size_mul_le c.natAbs b
    omega
  · have := size_mul_le b d
    omega

theorem Fits.sum {ι : Type*} (I : Finset ι) (f : ι → ℚ) {r : ℕ}
    (hf : ∀ i ∈ I, Fits (f i) r) :
    Fits (∑ i ∈ I, f i) (I.card * (r + 1) + 1) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Fits.zero
  | @insert i I hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi]
    exact ((hf i (by simp)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))).mono
      (by rw [Nat.add_mul]; omega)

theorem stage7_space {d Ge wB L v T : ℕ} (hd : d ≤ m)
    (I : Finset (Fin d)) :
    I.card * ((stage4 m d Ge wB L v T).len + 1) + 1 +
    (m * ((stage6 m d Ge L v T).len + 1) + 1) + 1 ≤ (stage7 m d Ge wB L v T).len := by
  have hi : I.card ≤ d := by simpa using I.card_le_univ
  have hm : m ≤ (stage3 m d Ge wB L v).len := by
    dsimp only [stage3]
    apply le_trans _ (Nat.le_add_right _ _)
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have h4 : 2*m ≤ (stage4 m d Ge wB L v T).len := by
    dsimp only [stage4]
    have := Nat.mul_le_mul (show 2 ≤ 2*T+2 by omega) hm
    omega
  simp only [stage7]
  linarith [Nat.mul_le_mul_right ((stage4 m d Ge wB L v T).len + 1) hi]

theorem fits_stage7 {d Ge wB L v T : ℕ} (hd : d ≤ m)
    (I : Finset (Fin d)) (f : Fin d → ℚ) (g : Fin m → ℚ)
    (hf : ∀ i ∈ I, Fits (f i) (stage4 m d Ge wB L v T).len)
    (hg : ∀ h, Fits (g h) (stage6 m d Ge L v T).len) :
    Fits ((∑ i ∈ I, f i) + ∑ h, g h) (stage7 m d Ge wB L v T).len := by
  apply ((Fits.sum I f hf).add (Fits.sum univ g (fun h _ => hg h))).mono
  simpa only [card_univ, Fintype.card_fin] using
    stage7_space (Ge := Ge) (wB := wB) (L := L) (v := v) (T := T) hd I

section ArithmeticRuns

open Division

private theorem packed_time {t n l : ℕ}
    (ht : (t : ℝ) ≤ ext08_arith_budget_exists.choose.soft l)
    (hn : 1 ≤ n) (hl : l ≤ 8*n) : t ≤ arithStepCost n := by
  have h : (t : ℝ) ≤ arithBudget.soft n :=
    ht.trans ((Budget.soft_mono _ hl).trans (packedBudget_exists.choose_spec n hn))
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem Fits.fraction {q : ℚ} {r : ℕ} (h : Fits q r) :
    ∃ x : Fraction, x.value = q ∧ x.width ≤ r := by
  obtain ⟨a,b,hb,he,ha,hb'⟩ := h
  exact ⟨⟨a,b,hb⟩,he.symm,max_le ha hb'⟩

private theorem pair_length {x y : Fraction} {n : ℕ} (hn : 2 ≤ n)
    (hx : x.width ≤ n) (hy : y.width ≤ n) : Fraction.pairLength (x,y) ≤ 8*n := by
  simp only [Fraction.pairLength,Fraction.bits,length_intBits,Int.natAbs_natCast]
  unfold Fraction.width at hx hy
  omega

theorem mul_runs {x y : Fraction} {n : ℕ} (hn : 2 ≤ n)
    (hx : x.width ≤ n) (hy : y.width ≤ n) :
    Cmd.Runs Fraction.mulProgram (Fraction.pairInput (x,y)) (arithStepCost n) (x.mul y).store := by
  obtain ⟨_,ht,hr⟩ := ext08_arith_budget_exists.choose_spec.2.2.1 (x,y)
  exact hr.mono (packed_time ht (by omega) (pair_length hn hx hy))

theorem combine_runs (minus : Bool) {x y : Fraction} {n : ℕ} (hn : 2 ≤ n)
    (hx : x.width ≤ n) (hy : y.width ≤ n) :
    Cmd.Runs (Fraction.combineProgram minus) (Fraction.pairInput (x,y)) (arithStepCost n)
      (if minus then x.sub y else x.add y).store := by
  obtain ⟨_,ht,hr⟩ := ext08_arith_budget_exists.choose_spec.2.2.2.1 minus (x,y)
  exact hr.mono (packed_time ht (by omega) (pair_length hn hx hy))

def gridStore (x : Fraction) (k : ℕ) : Cmd.Store
  | 0 => intBits x.num
  | 1 => intBits x.den
  | 2 => List.replicate k false
  | _ => []

theorem grid_runs (up : Bool) {x : Fraction} {n k : ℕ} (hn : 2 ≤ n)
    (hx : x.width ≤ n) (hk : k ≤ n) :
    ∃ τ, Cmd.Runs (Fraction.gridProgram up) (gridStore x k) (arithStepCost n) τ ∧
      τ 24 = intBits (if up then ⌈x.value * 2^k⌉ else ⌊x.value * 2^k⌋) ∧
      τ 3 = intBits ((2 : ℤ)^k) := by
  have hclear : ∀ r, 3 ≤ r → gridStore x k r = [] := by
    intro r hr
    match r with
    | 0 | 1 | 2 => omega
    | _+3 => rfl
  obtain ⟨t,τ,ht,hr,ho,hd⟩ := ext08_arith_budget_exists.choose_spec.2.2.2.2.2
    up x k (gridStore x k) rfl rfl (by simp [gridStore]) hclear
  refine ⟨τ,hr.mono (packed_time ht (by omega) (by unfold Fraction.gridLength; omega)),?_,hd⟩
  have he : x.value * 2^k = ((x.num * 2^k : ℤ) : ℚ) / x.den := by
    unfold Fraction.value
    push_cast
    ring
  rw [he, Rat.floor_intCast_div_natCast, Rat.ceil_intCast_div_natCast]
  exact ho


/-- Separate EXT-08 invocations. Input preparation between calls is excluded. -/
structure ArithCall where
  program : Cmd
  input : Cmd.Store
  output : Cmd.Store

inductive CallExec : List ArithCall → ℕ → Prop
  | nil : CallExec [] 0
  | cons {c : ArithCall} {cs : List ArithCall} {t s : ℕ}
      (run : Cmd.Exec c.program c.input [] t 0 c.output) (rest : CallExec cs s) :
      CallExec (c :: cs) (t+s)

theorem CallExec.append {cs ds : List ArithCall} {t u : ℕ}
    (h : CallExec cs t) (h' : CallExec ds u) : CallExec (cs ++ ds) (t+u) := by
  induction h with
  | nil => simpa using h'
  | cons hr _ ih =>
    rw [Nat.add_assoc]
    exact .cons hr ih

/-- Each binary operation takes the previous accumulator and one term as its operands. -/
inductive FractionTrace (op : Fraction → Fraction → Fraction) (cmd : Cmd) (n : ℕ) : Multiset ℚ → Fraction → List ArithCall → Fraction → Prop
  | nil (x : Fraction) (hx : x.width ≤ n) : FractionTrace op cmd n 0 x [] x
  | cons {terms : Multiset ℚ} {x y z : Fraction} {cs : List ArithCall}
      (hx : x.width ≤ n) (hy : y.width ≤ n)
      (tail : FractionTrace op cmd n terms (op x y) cs z) :
      FractionTrace op cmd n (y.value ::ₘ terms) x (⟨cmd, Fraction.pairInput (x,y),
        (op x y).store⟩ :: cs) z

theorem FractionTrace.append {op : Fraction → Fraction → Fraction} {cmd : Cmd} {n : ℕ} {x y z : Fraction} {cs ds : List ArithCall}
    {as bs : Multiset ℚ} (h : FractionTrace op cmd n as x cs y) (h' : FractionTrace op cmd n bs y ds z) :
    FractionTrace op cmd n (as + bs) x (cs ++ ds) z := by
  induction h with
  | nil => simpa using h'
  | cons hx hy _ ih =>
    rw [Multiset.cons_add]
    exact .cons hx hy (ih h')


abbrev AddTrace := FractionTrace Fraction.add (Fraction.combineProgram false)
abbrev MulTrace := FractionTrace Fraction.mul Fraction.mulProgram

theorem sum_exec {ι : Type*} (I : Finset ι) (f : ι → ℚ) {r n : ℕ}
    (hf : ∀ i ∈ I, Fits (f i) r) (hn : 2 ≤ n) (x : Fraction)
    (hw : x.width + I.card * (r+1) ≤ n) :
    ∃ (cs : List ArithCall) (t : ℕ) (z : Fraction),
      AddTrace n (I.val.map f) x cs z ∧ CallExec cs t ∧ cs.length = I.card ∧
      t ≤ I.card * arithStepCost n ∧ z.width ≤ x.width + I.card * (r+1) ∧
      z.value = x.value + ∑ i ∈ I, f i := by
  classical
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp only [card_empty,zero_mul,add_zero] at hw
    rw [Finset.empty_val, Multiset.map_zero]
    exact ⟨[],0,x,.nil x hw,.nil,by simp,by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul, one_mul] at hw
    obtain ⟨y,he,hy⟩ := (hf i (by simp)).fraction
    have ha := Fraction.add_width x y
    obtain ⟨s,hs,hr⟩ := combine_runs false (x := x) (y := y) hn (by omega) (by omega)
    obtain ⟨cs,t,z,htr,hc,hk,ht,hz,hv⟩ :=
      ih (fun j hj => hf j (mem_insert_of_mem hj)) (x.add y) (by omega)
    rw [card_insert_of_notMem hi, sum_insert hi, insert_val_of_notMem hi, Multiset.map_cons, ← he]
    refine ⟨_,s+t,z,.cons (x := x) (y := y) (by omega) (show y.width ≤ n by omega) htr,.cons hr hc,?_,?_,?_,?_⟩
    · simp [hk]
    · rw [Nat.add_mul,one_mul]; omega
    · rw [Nat.add_mul,one_mul]; omega
    · rw [hv,Fraction.add_value,add_assoc]

theorem prod_exec {ι : Type*} (I : Finset ι) (f : ι → ℚ) {r n : ℕ}
    (hf : ∀ i ∈ I, Fits (f i) r) (hn : 2 ≤ n) (x : Fraction)
    (hw : x.width + I.card * r ≤ n) :
    ∃ (cs : List ArithCall) (t : ℕ) (z : Fraction),
      MulTrace n (I.val.map f) x cs z ∧ CallExec cs t ∧ cs.length = I.card ∧
      t ≤ I.card * arithStepCost n ∧ z.width ≤ x.width + I.card * r ∧
      z.value = x.value * ∏ i ∈ I, f i := by
  classical
  induction I using Finset.induction_on generalizing x with
  | empty =>
    simp only [card_empty,zero_mul,add_zero] at hw
    rw [Finset.empty_val, Multiset.map_zero]
    exact ⟨[],0,x,.nil x hw,.nil,by simp,by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi, Nat.add_mul, one_mul] at hw
    obtain ⟨y,he,hy⟩ := (hf i (by simp)).fraction
    have ha := Fraction.mul_width x y
    obtain ⟨s,hs,hr⟩ := mul_runs (x := x) (y := y) hn (by omega) (by omega)
    obtain ⟨cs,t,z,htr,hc,hk,ht,hz,hv⟩ :=
      ih (fun j hj => hf j (mem_insert_of_mem hj)) (x.mul y) (by omega)
    rw [card_insert_of_notMem hi, prod_insert hi, insert_val_of_notMem hi, Multiset.map_cons, ← he]
    refine ⟨_,s+t,z,.cons (x := x) (y := y) (by omega) (show y.width ≤ n by omega) htr,.cons hr hc,?_,?_,?_,?_⟩
    · simp [hk]
    · rw [Nat.add_mul,one_mul]; omega
    · rw [Nat.add_mul,one_mul]; omega
    · rw [hv,Fraction.mul_value,mul_assoc]

/-- A fixed sequence of two multiplications per index. The first output is
the second input and the second output is the next accumulator. -/
def mulPairs {ι : Type*} (a b : ι → Fraction) :
    List ι → Fraction → List ArithCall × Fraction
  | [], x => ([],x)
  | i :: is, x =>
    let y := x.mul (a i)
    let z := y.mul (b i)
    let rest := mulPairs a b is z
    (⟨Fraction.mulProgram,Fraction.pairInput (x,a i),y.store⟩ ::
     ⟨Fraction.mulProgram,Fraction.pairInput (y,b i),z.store⟩ :: rest.1,rest.2)

theorem mulPairs_exec {ι : Type*} (a b : ι → Fraction) (is : List ι) (x : Fraction)
    {r n : ℕ} (hn : 2 ≤ n) (h : ∀ i ∈ is, (a i).width + (b i).width ≤ r)
    (hw : x.width + is.length * r ≤ n) :
    let out := mulPairs a b is x
    ∃ t, CallExec out.1 t ∧ out.1.length = 2 * is.length ∧
      t ≤ 2 * is.length * arithStepCost n ∧ out.2.width ≤ x.width + is.length * r ∧
      out.2.value = x.value * (is.map (fun i => (a i).value * (b i).value)).prod := by
  induction is generalizing x with
  | nil => exact ⟨0,.nil,rfl,by simp,by simp [mulPairs],by simp [mulPairs]⟩
  | cons i is ih =>
    have hi := h i (by simp)
    rw [List.length_cons, Nat.add_mul, one_mul] at hw
    let y := x.mul (a i)
    let z := y.mul (b i)
    have hy : y.width ≤ x.width + (a i).width := Fraction.mul_width _ _
    have hz : z.width ≤ y.width + (b i).width := Fraction.mul_width _ _
    obtain ⟨u,hu,ru⟩ := mul_runs (x := x) (y := a i) hn (by omega) (by omega)
    obtain ⟨v,hv,rv⟩ := mul_runs (x := y) (y := b i) hn (by omega) (by omega)
    obtain ⟨t,ht,hl,hc,ho,he⟩ := ih z (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by omega)
    refine ⟨u+(v+t),.cons ru (.cons rv ht),?_,?_,?_,?_⟩
    · change (mulPairs a b is z).1.length + 1 + 1 = _
      rw [hl,List.length_cons]; omega
    · rw [List.length_cons,Nat.mul_add,Nat.add_mul]; omega
    · apply ho.trans
      rw [List.length_cons,Nat.add_mul,one_mul]; omega
    · change (mulPairs a b is z).2.value = _
      rw [he,List.map_cons,List.prod_cons]
      simp only [z,y,Fraction.mul_value,mul_assoc]

/-- One weight or reciprocal weight per unit of displacement. -/
def weightStep (w : RatWeights m) (h : Fin m) (d : ℤ) : Fraction :=
  let x : Fraction := ⟨(w.val h).num,(w.val h).den,(w.val h).pos⟩
  if 0 ≤ d then x else x.inv (Rat.num_pos.mpr (w.property h)).ne'

def countStep (y : ℕ) (d : ℤ) (l : ℕ) : Fraction :=
  if 0 ≤ d then ⟨1,y+l+1,Nat.succ_pos _⟩ else ⟨↑(y-l),1,by decide⟩

theorem weightStep_width (w : RatWeights m) (h : Fin m) (d : ℤ) :
    (weightStep w h d).width ≤ weightBits w := by
  have ha := weight_num_size_le w h
  have hb := weight_den_size_le w h
  unfold weightStep
  dsimp only
  split
  · exact max_le ha hb
  · simp only [Fraction.inv,Fraction.width]
    split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> exact max_le hb ha

theorem countStep_width {y L D l : ℕ} (d : ℤ) (hy : y.size ≤ L) (hl : l < D) :
    (countStep y d l).width ≤ L + D.size + 2 := by
  have h1 := size_le_of_le (show y+l+1 ≤ y+D by omega)
  have h2 := size_add_le y D
  have h3 := size_le_of_le (Nat.sub_le y l)
  have h4 : Nat.size 1 = 1 := by decide
  unfold countStep
  split <;> simp only [Fraction.width,Int.natAbs_one,Int.natAbs_natCast] <;> omega

theorem shortCellFactor_steps (w : RatWeights m) (h : Fin m) (y : ℕ) (d : ℤ) :
    (∏ l ∈ range d.natAbs, (weightStep w h d).value * (countStep y d l).value) =
      shortCellFactor (w.val h) y d := by
  rw [prod_mul_distrib,prod_const,card_range]
  by_cases hd : 0 ≤ d
  · rw [show d.natAbs = d.toNat by omega]
    simp only [weightStep,countStep,shortCellFactor,ite_eq_left hd,Fraction.value,
      Rat.num_div_den,Int.cast_one,one_div,prod_inv_distrib]
    rw [div_eq_mul_inv]
  · rw [show d.natAbs = (-d).toNat by omega]
    simp only [weightStep,countStep,shortCellFactor,ite_eq_right hd,Fraction.inv_value]
    simp only [Fraction.value,Rat.num_div_den,Int.cast_natCast,Nat.cast_one,div_one,inv_pow]
    rw [div_eq_mul_inv,mul_comm]

/-- All unit moves, retaining cell and offset even for repeated weights. -/
def unitMoves (d : Move m) : Finset (Σ _ : Fin m, ℕ) :=
  univ.sigma (fun h => range (d h).natAbs)

theorem unitMoves_card (d : Move m) :
    (unitMoves d).card = ∑ h, (d h).natAbs := by
  simp only [unitMoves,card_sigma,card_range]

theorem unitMoves_bound {d : Move m} {D : ℕ} (hd : ∀ h, (d h).natAbs ≤ D) :
    (unitMoves d).card ≤ m * D := by
  rw [unitMoves_card]
  simpa using sum_le_sum (s := univ) (fun h _ => hd h)

def shortCalls (w : RatWeights m) (y : Point m) (d : Move m) :=
  mulPairs (fun i : (Σ _ : Fin m, ℕ) => weightStep w i.1 (d i.1))
    (fun i => countStep (y i.1) (d i.1) i.2) (unitMoves d).toList ⟨1,1,by decide⟩

theorem corner_stage2_reserved {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let d := Shift.part (G := G) j k S
    let st := stage2 m F.dim Ge (weightBits w) (inputLength b) v
    let out := shortCalls w y d
    ∃ t, CallExec out.1 t ∧ out.1.length = 2 * ∑ h, (d h).natAbs ∧
      t + (4*m+1 + m*shortDeltaBound m F.dim Ge v)*arithStepCost st.len ≤ stageSteps st ∧ out.2.width ≤ st.len ∧
      out.2.value = shortProduct (G := G) w y j k S := by
  intro S d st out
  let D := shortDeltaBound m F.dim Ge v
  let r := inputLength b + D.size + weightBits w + 4
  let x : Fraction := ⟨1,1,by decide⟩
  let a := fun i : (Σ _ : Fin m, ℕ) => weightStep w i.1 (d i.1)
  let c := fun i : (Σ _ : Fin m, ℕ) => countStep (y i.1) (d i.1) i.2
  have hd : ∀ h, (d h).natAbs ≤ D := fun h => short_shift_natAbs_le H h
  have hm := unitMoves_bound hd
  have hn : 2 ≤ st.len := by dsimp only [st,stage2]; omega
  have hw : x.width + (unitMoves d).toList.length * r ≤ st.len := by
    rw [length_toList,show x.width = 1 by decide]
    change 1 + _ ≤ m * (D+1) * r + 4
    have hlen : (unitMoves d).card * r ≤ m * (D+1) * r :=
      Nat.mul_le_mul_right r (hm.trans (Nat.mul_le_mul_left m (Nat.le_succ D)))
    omega
  have h : ∀ i ∈ (unitMoves d).toList, (a i).width + (c i).width ≤ r := by
    intro i hi
    simp only [mem_toList,unitMoves,mem_sigma,mem_range] at hi
    have hl := hi.2
    have h1 := countStep_width (d i.1) (cell_size_le_inputLength H.mode.1 i.1)
      (lt_of_lt_of_le hl (hd i.1))
    apply (Nat.add_le_add (weightStep_width w i.1 (d i.1)) h1).trans
    dsimp only [r]
    omega
  obtain ⟨t,ht,hk,hc,hz,he⟩ := mulPairs_exec a c _ x hn h hw
  refine ⟨t,ht,?_,(Nat.add_le_add hc (le_refl _)).trans ?_,hz.trans hw,?_⟩
  · rw [← unitMoves_card,← length_toList]
    exact hk
  · rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rw [length_toList]
    change 2 * _ + (4*m+1 + m*D) ≤ m * (3*D+4) + 1
    rw [Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm m 3,Nat.mul_assoc]
    omega
  · change (mulPairs a c (unitMoves d).toList x).2.value = _
    rw [he,show x.value = 1 by simp [x,Fraction.value],one_mul,prod_map_toList]
    unfold unitMoves
    rw [prod_sigma]
    exact prod_congr rfl (fun h _ => shortCellFactor_steps w h (y h) (d h))

theorem corner_stage2_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let d := Shift.part (G := G) j k S
    let st := stage2 m F.dim Ge (weightBits w) (inputLength b) v
    let out := shortCalls w y d
    ∃ t, CallExec out.1 t ∧ out.1.length = 2 * ∑ h, (d h).natAbs ∧
      t ≤ stageSteps st ∧ out.2.width ≤ st.len ∧
      out.2.value = shortProduct (G := G) w y j k S := by
  obtain ⟨t,r,l,h,wid,e⟩ := corner_stage2_reserved (w := w) H
  exact ⟨t,r,l,(Nat.le_add_right _ _).trans h,wid,e⟩

/-! ### Stage 3: directional products and the transformed arguments -/

/-- The base count is fixed throughout the directional product. Zero
counts outside the support of the ray generate no calls. -/
def rayCount (Y : ℕ) (d : ℤ) : Fraction :=
  if 0 ≤ d then ⟨1,max 1 Y,by omega⟩ else ⟨↑Y,1,by decide⟩

theorem rayCount_width {Y L : ℕ} (hy : Y.size ≤ L) (d : ℤ) :
    (rayCount Y d).width ≤ L+1 := by
  have h1 : Nat.size 1 = 1 := by decide
  unfold rayCount
  split <;> simp only [Fraction.width,Int.natAbs_natCast,Int.natAbs_one]
  · rcases max_choice 1 Y with h | h <;> rw [h] <;> omega
  · omega

theorem dirRat_steps (w : RatWeights m) (h : Fin m) (Y : ℕ) (d : ℤ)
    (hy : d ≠ 0 → 0 < Y) :
    (∏ _l ∈ range d.natAbs, (weightStep w h d).value * (rayCount Y d).value) =
      (w.val h / (Y : ℚ)) ^ d := by
  rw [prod_const,card_range]
  by_cases hz : d = 0
  · simp [hz]
  by_cases hd : 0 ≤ d
  · conv_rhs => rw [show d = (d.natAbs : ℤ) by omega,zpow_natCast]
    simp only [weightStep,rayCount,ite_eq_left hd,Fraction.value,Rat.num_div_den,
      max_eq_right (show 1 ≤ Y from hy hz),Int.cast_one,one_div]
    rw [div_eq_mul_inv]
  · conv_rhs => rw [show d = -(d.natAbs : ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow,inv_div]
    simp only [weightStep,rayCount,ite_eq_right hd,Fraction.inv_value]
    simp only [Fraction.value,Rat.num_div_den,Int.cast_natCast,Nat.cast_one,div_one]
    rw [div_eq_mul_inv,mul_comm]

def rayProduct (w : RatWeights m) (Y : Point m) (g : Move m) :=
  mulPairs (fun i : (Σ _ : Fin m, ℕ) => weightStep w i.1 (g i.1))
    (fun i => rayCount (Y i.1) (g i.1)) (unitMoves g).toList ⟨1,1,by decide⟩

theorem rayProduct_exec {d Ge L v : ℕ} (w : RatWeights m) (Y : Point m) (g : Move m)
    (hy : ∀ h, (Y h).size ≤ L) (hp : ∀ h, g h ≠ 0 → 0 < Y h)
    (hg : ∀ h, (g h).natAbs ≤ Ge) :
    let n := (stage3 m d Ge (weightBits w) L v).len
    let out := rayProduct w Y g
    ∃ t, CallExec out.1 t ∧ out.1.length = 2 * (unitMoves g).card ∧
      t ≤ 2 * (unitMoves g).card * arithStepCost n ∧ out.2.width + 2 ≤ n ∧
      out.2.value = dirRat w Y g := by
  intro n out
  let x : Fraction := ⟨1,1,by decide⟩
  let a := fun i : (Σ _ : Fin m, ℕ) => weightStep w i.1 (g i.1)
  let c := fun i : (Σ _ : Fin m, ℕ) => rayCount (Y i.1) (g i.1)
  let r := weightBits w + (L + (shortDeltaBound m d Ge v).size + 4) + 2
  have hn : 2 ≤ n := by dsimp only [n,stage3]; omega
  have hw : x.width + (unitMoves g).toList.length * r + 2 ≤ n := by
    rw [length_toList,show x.width = 1 by decide]
    change 1 + _ + 2 ≤ m * (Ge+1) * r + 4
    have hlen : (unitMoves g).card * r ≤ m * (Ge+1) * r :=
      Nat.mul_le_mul_right r ((unitMoves_bound hg).trans (Nat.mul_le_mul_left m (Nat.le_succ Ge)))
    omega
  have h : ∀ i ∈ (unitMoves g).toList, (a i).width + (c i).width ≤ r := by
    intro i _
    apply (Nat.add_le_add (weightStep_width w i.1 (g i.1)) (rayCount_width (hy i.1) (g i.1))).trans
    dsimp only [r]
    omega
  obtain ⟨t,ht,hk,hc,hz,he⟩ := mulPairs_exec a c _ x hn h (by omega)
  refine ⟨t,ht,?_,?_,(Nat.add_le_add_right hz 2).trans hw,?_⟩
  · rw [← length_toList]; exact hk
  · rw [← length_toList]; exact hc
  · change (mulPairs a c (unitMoves g).toList x).2.value = _
    rw [he,show x.value = 1 by simp [x,Fraction.value],one_mul,prod_map_toList]
    unfold unitMoves
    rw [prod_sigma]
    exact prod_congr rfl (fun h _ => dirRat_steps w h (Y h) (g h) (hp h))

/-- The two fractions share a denominator. Only their numerators are
needed as the integer pair for the next stage. -/
def argCalls (x : Fraction) : List ArithCall :=
  let u : Fraction := ⟨1,1,by decide⟩
  [⟨Fraction.combineProgram true,Fraction.pairInput (x,u),(x.sub u).store⟩,
   ⟨Fraction.combineProgram false,Fraction.pairInput (x,u),(x.add u).store⟩]

def argNum (x : Fraction) := (x.sub ⟨1,1,by decide⟩).num
def argDen (x : Fraction) := (x.add ⟨1,1,by decide⟩).num

theorem argCalls_exec {x : Fraction} {n : ℕ} (hx : 0 < x.value) (hw : x.width + 2 ≤ n) :
    ∃ t, CallExec (argCalls x) t ∧ t ≤ 2 * arithStepCost n ∧
      0 < argDen x ∧ (argNum x).natAbs ≤ (argDen x).natAbs ∧
      (argDen x).natAbs.size ≤ n ∧
      (argNum x : ℚ) / (argDen x : ℚ) = Series.dirArgQ x.value := by
  let u : Fraction := ⟨1,1,by decide⟩
  have hu : u.width = 1 := by decide
  have hn : 2 ≤ n := by omega
  obtain ⟨t,ht,rt⟩ := combine_runs true (x := x) (y := u) hn (by omega) (by omega)
  obtain ⟨s,hs,rs⟩ := combine_runs false (x := x) (y := u) hn (by omega) (by omega)
  have hp : 0 < (x.den : ℚ) := Nat.cast_pos.mpr x.positive
  have hpos : 0 < x.num := by
    have h' := (lt_div_iff₀ hp).mp hx
    rw [zero_mul] at h'
    exact_mod_cast h'
  have ha : argNum x = x.num - x.den := by simp [argNum,Fraction.sub,Fraction.neg,Fraction.add,sub_eq_add_neg]
  have hb : argDen x = x.num + x.den := by simp [argDen,Fraction.add]
  refine ⟨t+(s+0),.cons rt (.cons rs .nil),by omega,by omega,by omega,?_,?_⟩
  · have h := Fraction.add_width x u
    exact (le_max_left _ _).trans (h.trans (by omega))
  · rw [ha,hb]
    unfold Series.dirArgQ Fraction.value
    push_cast
    field_simp

/-- Sum the actual execution times of an indexed family of calls. -/
theorem CallExec.flatMap_bound {ι : Type*} (is : List ι) (f : ι → List ArithCall)
    (ops : ι → ℕ) {c : ℕ}
    (hf : ∀ i ∈ is, ∃ t, CallExec (f i) t ∧ (f i).length = ops i ∧ t ≤ ops i * c) :
    ∃ t, CallExec (is.flatMap f) t ∧ (is.flatMap f).length = (is.map ops).sum ∧
      t ≤ (is.map ops).sum * c := by
  induction is with
  | nil => exact ⟨0,.nil,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨t,ht,hl,hc⟩ := hf i (by simp)
    obtain ⟨u,hu,hk,hd⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,Nat.add_mul]
    exact ⟨_,ht.append hu,congrArg₂ (· + ·) hl hk,Nat.add_le_add hc hd⟩

def directionCalls (w : RatWeights m) (Y : Point m) (g : Move m) :=
  let out := rayProduct w Y g
  out.1 ++ argCalls out.2

def directionOps (g : Move m) := 2 * (unitMoves g).card + 2

/-- The integer pair used by the directional series is read from the two
combine outputs. Its denominator is positive, so natAbs preserves it. -/
def DirectionSpec (w : RatWeights m) (Y : Point m) (g : Move m) (n : ℕ) : Prop :=
  let x := (rayProduct w Y g).2
  let A := argNum x
  let B := (argDen x).natAbs
  x.value = dirRat w Y g ∧ 0 < B ∧ A.natAbs ≤ B ∧ B.size ≤ n ∧
    (A : ℚ) / B = Series.dirArgQ (dirRat w Y g)

theorem direction_exec {d Ge L v : ℕ} (w : RatWeights m) (Y : Point m) (g : Move m)
    (hy : ∀ h, (Y h).size ≤ L) (hp : ∀ h, g h ≠ 0 → 0 < Y h)
    (hg : ∀ h, (g h).natAbs ≤ Ge) :
    let n := (stage3 m d Ge (weightBits w) L v).len
    let cs := directionCalls w Y g
    DirectionSpec w Y g n ∧
      ∃ t, CallExec cs t ∧ cs.length = directionOps g ∧
        t ≤ directionOps g * arithStepCost n := by
  intro n cs
  obtain ⟨t,ht,hl,hc,hw,he⟩ := rayProduct_exec (d := d) (v := v) w Y g hy hp hg
  have hx := dirRat_pos w Y g hp
  rw [← he] at hx
  obtain ⟨u,hu,hb,hpos,ha,hsize,hq⟩ := argCalls_exec hx hw
  constructor
  · refine ⟨he,Int.natAbs_pos.mpr hpos.ne',ha,hsize,?_⟩
    rw [← he,← hq,← Int.cast_natCast,Int.natCast_natAbs,abs_of_pos hpos]
  · refine ⟨_,ht.append hu,?_,?_⟩
    · simp only [cs,directionCalls,List.length_append,hl,argCalls,List.length_cons,
        List.length_nil,directionOps]
    · rw [directionOps,Nat.add_mul]
      exact Nat.add_le_add hc hb

theorem corner_stage3_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let st := stage3 m F.dim Ge (weightBits w) (inputLength b) v
    let cs := Sᶜ.toList.flatMap (fun i => directionCalls w Y (G.ray j i))
    (∀ i ∈ Sᶜ, DirectionSpec w Y (G.ray j i) st.len) ∧
      ∃ t, CallExec cs t ∧ cs.length = ∑ i ∈ Sᶜ, directionOps (G.ray j i) ∧
        cs.length ≤ st.ops ∧ t ≤ stageSteps st := by
  intro S Y st cs
  have hy : ∀ h, (Y h).size ≤ inputLength b :=
    cell_size_le_inputLength (base_mem H.mode.1 H.feasible S)
  have hp : ∀ i ∈ Sᶜ, ∀ h, G.ray j i h ≠ 0 → 0 < Y h := by
    intro i hi h hg
    obtain ⟨hY1, -, -⟩ := Shift.cell_bounds H ⟨i, mem_compl.mp hi, hg⟩
    have : (0 : ℝ) < (Y h : ℝ) := by
      rw [show (Y h : ℝ) = _ from Shift.base_real (G := G) j k H.feasible S h]
      linarith [Nat.cast_nonneg (α := ℝ) (y h)]
    exact_mod_cast this
  have run := fun i hi => direction_exec (d := F.dim) (v := v) w Y (G.ray j i)
    hy (hp i hi) (H.entry i)
  refine ⟨fun i hi => (run i hi).1,?_⟩
  obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound Sᶜ.toList
    (fun i => directionCalls w Y (G.ray j i)) (fun i => directionOps (G.ray j i))
    (c := arithStepCost st.len) (fun i hi => (run i (mem_toList.mp hi)).2)
  rw [sum_map_toList] at hl hc
  have hsum : (∑ i ∈ Sᶜ, directionOps (G.ray j i)) ≤ st.ops := by
    have hi : Sᶜ.card ≤ F.dim := by simpa using Sᶜ.card_le_univ
    calc
      _ ≤ ∑ _i ∈ Sᶜ, (2*m*(Ge+1)+4) := by
        apply sum_le_sum
        intro i _
        have := unitMoves_bound (H.entry i)
        unfold directionOps
        rw [Nat.mul_add,Nat.mul_assoc]
        omega
      _ ≤ st.ops := by
        rw [sum_const,smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hi).trans (Nat.le_add_right _ 1)
  exact ⟨t,ht,hl,hl.le.trans hsum,hc.trans (Nat.mul_le_mul_right _ hsum)⟩

/-! ### Reverse evaluation of rational polynomials (stages 4 and 8) -/

def natFrac (n : ℕ) : Fraction := ⟨n,1,by decide⟩
def reciprocalSucc (j : ℕ) : Fraction := ⟨1,j+1,by omega⟩

theorem natFrac_value (n : ℕ) : (natFrac n).value = n := by
  simp [natFrac,Fraction.value]

theorem reciprocalSucc_value (j : ℕ) : (reciprocalSucc j).value = 1 / ((j+1 : ℕ) : ℚ) := by
  simp [reciprocalSucc,Fraction.value]

theorem reciprocalSucc_width (j : ℕ) : (reciprocalSucc j).width ≤ j+1 := by
  exact max_le (le_trans (show (1 : ℤ).natAbs.size ≤ 1 by decide) (by omega))
    (size_le_self (j+1))

def mulCall (x y : Fraction) : ArithCall :=
  ⟨Fraction.mulProgram,Fraction.pairInput (x,y),(x.mul y).store⟩

def addCall (x y : Fraction) : ArithCall :=
  ⟨Fraction.combineProgram false,Fraction.pairInput (x,y),(x.add y).store⟩

/-! ### Stage 1: support is tested before assuming feasibility. -/

theorem corner_coord_bound {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge : ℕ} (hy : IsMode A w b y)
    (c : Corner (Ray.widths G w y Ge)) (i : Fin F.dim) :
    c.k i ≤ Shift.D0 Ge * (c.p + c.K + 2) * ((b A.total).natAbs + 1) := by
  let v := c.p + c.K + 2
  let t := fun i => c.k i / (Ray.widths G w y Ge).n c.j i
  have htk : ∀ i, c.k i < (Ray.widths G w y Ge).n c.j i * (t i + 1) :=
    fun i => Nat.lt_mul_div_succ _ (by simp [Widths.n])
  have htv : ∑ i, t i + 1 ≤ v := by
    have : ∑ i, t i = c.K := rfl
    dsimp only [v]
    omega
  have hs := Shift.size_of_block w c.j c.k hy Ge t htk htv i
  obtain ⟨h,_,he⟩ := Ray.minCount_mem y (Ray.ray_ne_zero G c.j i)
  rw [← he] at hs
  have hcell : (y h : ℤ) ≤ b A.total := A.cell_le b ((A.mem_fiber b).mp hy.1) h
  have hyb : y h + 1 ≤ (b A.total).natAbs + 1 := by omega
  have hsqrt : Real.sqrt ((y h + 1 : ℕ) : ℝ) ≤ (((b A.total).natAbs + 1 : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have : ((y h + 1 : ℕ) : ℝ) ≤ (((b A.total).natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hyb
    push_cast at *
    nlinarith [Nat.cast_nonneg (α := ℝ) (b A.total).natAbs]
  have h := hs.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  change c.k i ≤ Shift.D0 Ge * v * _
  exact_mod_cast h

theorem stage1_space {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge : ℕ} (hy : IsMode A w b y)
    (c : Corner (Ray.widths G w y Ge)) (h : Fin m) :
    let v := c.p + c.K + 2
    let K := Shift.D0 Ge * v * ((b A.total).natAbs + 1)
    let n := (stage1 m F.dim Ge (inputLength b) v).len
    K.size ≤ n ∧ Ge.size ≤ n ∧ (y h + F.dim * (K * Ge)).size ≤ n := by
  intro v K n
  let B := (b A.total).natAbs
  have hb : 1 + max 1 B.size ≤ inputLength b :=
    single_le_sum (f := fun i => 1 + max 1 (b i).natAbs.size) (fun _ _ => Nat.zero_le _)
      (mem_univ A.total)
  have h1 := size_add_le B 1
  have h2 := size_mul_le (Shift.D0 Ge) v
  have h3 : K.size ≤ (Shift.D0 Ge * v).size + (B+1).size := size_mul_le _ _
  have h4 : (Shift.D0 Ge).size ≤ (Shift.D0 Ge + 1).size := Nat.size_le_size (Nat.le_succ _)
  have h5 := size_le_self v
  have h6 := size_mul_le K Ge
  have h7 := size_mul_le F.dim (K*Ge)
  have h8 := size_add_le (y h) (F.dim * (K*Ge))
  have h9 := cell_size_le_inputLength hy.1 h
  have : Nat.size 1 = 1 := by decide
  dsimp only [n,stage1]
  omega

def signedFrac (a : ℤ) : Fraction := ⟨a,1,by decide⟩

private theorem signed_width {a : ℤ} {n : ℕ} (hn : 2 ≤ n) (ha : a.natAbs.size ≤ n) :
    (signedFrac a).width ≤ n :=
  max_le ha ((show Nat.size 1 ≤ 2 by decide).trans hn)

/-- A row starts at y and adds one signed product per ray. -/
def supportRow {d : ℕ} (y : ℕ) (k : Point d) (g : Move d) :
    List (Fin d) → List ArithCall × ℤ
  | [] => ([],y)
  | i :: is =>
    let tail := supportRow y k g is
    let p := (k i : ℤ) * g i
    (tail.1 ++ [mulCall (signedFrac (k i)) (signedFrac (g i)),
      addCall (signedFrac tail.2) (signedFrac p)],tail.2+p)

theorem supportRow_value {d : ℕ} (y : ℕ) (k : Point d) (g : Move d) (is : List (Fin d)) :
    (supportRow y k g is).2 = y + (is.map (fun i => (k i : ℤ)*g i)).sum := by
  induction is with
  | nil => simp [supportRow]
  | cons i is ih =>
    simp only [supportRow,List.map_cons,List.sum_cons,ih]
    omega

theorem supportRow_exec {d y K Ge n : ℕ} {k : Point d} {g : Move d}
    (hk : ∀ i, k i ≤ K) (hg : ∀ i, (g i).natAbs ≤ Ge)
    (hn : 2 ≤ n) (hK : K.size ≤ n) (hG : Ge.size ≤ n)
    (hw : (y + d * (K*Ge)).size ≤ n) (is : List (Fin d)) (hd : is.length ≤ d) :
    let out := supportRow y k g is
    ∃ t, CallExec out.1 t ∧ out.1.length = 2*is.length ∧
      t ≤ 2*is.length*arithStepCost n ∧ out.2.natAbs ≤ y + is.length*(K*Ge) := by
  induction is with
  | nil => exact ⟨0,.nil,rfl,by simp,by simp [supportRow]⟩
  | cons i is ih =>
    rw [List.length_cons] at hd
    obtain ⟨t,ht,hl,hc,hx⟩ := ih (by omega)
    let x := (supportRow y k g is).2
    let p := (k i : ℤ)*g i
    have hp : p.natAbs ≤ K*Ge := by
      unfold p
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (hk i) (hg i)
    have hlarge := Nat.mul_le_mul_right (K*Ge) hd
    rw [Nat.succ_mul] at hlarge
    have hs {z : ℤ} (hz : z.natAbs ≤ y + d*(K*Ge)) : (signedFrac z).width ≤ n :=
      signed_width hn ((Nat.size_le_size hz).trans hw)
    have ha : (signedFrac (k i)).width ≤ n := by
      apply signed_width hn
      rw [Int.natAbs_natCast]
      exact (Nat.size_le_size (hk i)).trans hK
    have hb := signed_width hn ((Nat.size_le_size (hg i)).trans hG)
    change x.natAbs ≤ _ at hx
    obtain ⟨s,hs',rs⟩ := mul_runs hn ha hb
    obtain ⟨u,hu,ru⟩ := combine_runs false hn (hs (z := x) (by omega)) (hs (z := p) (by omega))
    have htail : CallExec [mulCall (signedFrac (k i)) (signedFrac (g i)),
        addCall (signedFrac x) (signedFrac p)] (s+(u+0)) := .cons rs (.cons ru .nil)
    refine ⟨_,ht.append htail,?_,?_,?_⟩
    · simp only [supportRow,List.length_append,List.length_cons,List.length_nil,hl]
      omega
    · rw [List.length_cons,Nat.mul_succ,Nat.add_mul]; omega
    · apply (Int.natAbs_add_le x p).trans
      rw [List.length_cons,Nat.succ_mul]
      omega

/-- Signed numerators in registers 1 through m, with register 0 reserved for the answer. -/
def signStore (x : Move m) : Cmd.Store
  | 0 => []
  | r+1 => if h : r < m then intBits (x ⟨r,h⟩) else []

def signScan : List (Fin m) → Cmd
  | [] => .push 0 true
  | i :: is => .branch (i.val+1) (.push 0 false) (signScan is) (.push 0 false)

theorem signScan_runs (x : Move m) (is : List (Fin m)) :
    Cmd.Runs (signScan is) (signStore x) (is.length+1)
      (Function.update (signStore x) 0 [is.all (fun i => decide (0 ≤ x i))]) := by
  induction is with
  | nil => exact .push
  | cons i is ih =>
    rw [signScan,List.length_cons]
    apply Cmd.Runs.branch
    have hi : signStore x (i.val+1) = intBits (x i) := by simp [signStore]
    rw [hi]
    by_cases h : x i < 0
    · simp only [Cmd.select,intBits,decide_eq_true h,List.all_cons,
        decide_eq_false (not_le.mpr h),Bool.false_and]
      exact Cmd.Runs.push.mono (by omega)
    · simp only [Cmd.select,intBits,decide_eq_false h,List.all_cons,
        decide_eq_true (le_of_not_gt h),Bool.true_and]
      exact ih

def signCall (x : Move m) : ArithCall :=
  ⟨signScan (univ : Finset (Fin m)).toList,signStore x,
    Function.update (signStore x) 0 [decide (∀ i, 0 ≤ x i)]⟩

theorem signCall_exec (x : Move m) :
    ∃ t, CallExec [signCall x] t ∧ t ≤ m+1 := by
  have h := signScan_runs x (univ : Finset (Fin m)).toList
  have he : (univ : Finset (Fin m)).toList.all (fun i => decide (0 ≤ x i)) =
      decide (∀ i, 0 ≤ x i) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [length_toList,card_univ,Fintype.card_fin,he] at h
  obtain ⟨t,ht,hr⟩ := h
  exact ⟨t+0,.cons hr .nil,by omega⟩

def supportRows {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (y : Point m) (j : Fin G.count) (k : Point F.dim) (h : Fin m) :=
  supportRow (y h) k (fun i => G.ray j i h) univ.toList

theorem supportRows_value {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (y : Point m) (j : Fin G.count) (k : Point F.dim) :
    (fun h => (supportRows (G := G) y j k h).2) = shifted (G := G) y j k := by
  funext h
  rw [supportRows,supportRow_value,sum_map_toList]
  rfl

def supportCalls {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (y : Point m) (j : Fin G.count) (k : Point F.dim) :=
  let rows := supportRows (G := G) y j k
  (univ : Finset (Fin m)).toList.flatMap (fun h => (rows h).1) ++
    [signCall (fun h => (rows h).2)]

theorem arithStepCost_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ arithStepCost n :=
  packed_time (ext08_arith_budget_exists.choose_spec.1 1) hn (by omega)

theorem corner_stage1_reserved {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge : ℕ} (hy : IsMode A w b y)
    (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) (c : Corner (Ray.widths G w y Ge)) :
    let st := stage1 m F.dim Ge (inputLength b) (c.p+c.K+2)
    let cs := supportCalls (G := G) y c.j c.k
    let x := shifted (G := G) y c.j c.k
    ∃ t, CallExec cs t ∧ cs.length = m * (2*F.dim) + 1 ∧ t + (m*(2*F.dim+1)+2*m)*arithStepCost st.len ≤ stageSteps st ∧
      cs.getLast? = some (signCall x) ∧ (signCall x).output 0 = [decide (∀ i, 0 ≤ x i)] := by
  intro st cs x
  let rows := supportRows (G := G) y c.j c.k
  have hn : 2 ≤ st.len := by dsimp only [st,stage1]; omega
  obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
    (fun h => (rows h).1) (fun _ => 2*F.dim) (c := arithStepCost st.len) (by
      intro h _
      obtain ⟨hK,hGe,hw⟩ := stage1_space hy c h
      obtain ⟨s,hs,hk,hu,_⟩ := supportRow_exec (corner_coord_bound hy c)
        (fun i => hG c.j i h) hn hK hGe hw univ.toList (by simp)
      rw [length_toList,card_univ,Fintype.card_fin] at hk hu
      exact ⟨s,hs,hk,hu⟩)
  rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl hc
  obtain ⟨u,hu,hb⟩ := signCall_exec x
  have he : cs = (univ : Finset (Fin m)).toList.flatMap (fun h => (rows h).1) ++
      [signCall x] := by
    dsimp only [cs,supportCalls]
    rw [supportRows_value]
  rw [he]
  refine ⟨_,ht.append hu,by rw [List.length_append,hl]; rfl,?_,by simp,?_⟩
  · have hp := arithStepCost_pos (n := st.len) (by omega)
    have ha := Nat.mul_le_mul_left (m+1) hp
    change _ ≤ (m * (4*F.dim+4)+1) * arithStepCost st.len
    have he : m * (4*F.dim+4)+1 = m*(2*F.dim) + (m+1) + (m*(2*F.dim+1)+2*m) := by ring
    rw [he,Nat.add_mul (m*(2*F.dim) + (m+1)),Nat.add_mul (m*(2*F.dim))]
    exact Nat.add_le_add (Nat.add_le_add hc (hb.trans (by simpa using ha))) le_rfl
  · simp [signCall]

theorem corner_stage1_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge : ℕ} (hy : IsMode A w b y)
    (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) (c : Corner (Ray.widths G w y Ge)) :
    let st := stage1 m F.dim Ge (inputLength b) (c.p+c.K+2)
    let cs := supportCalls (G := G) y c.j c.k
    let x := shifted (G := G) y c.j c.k
    ∃ t, CallExec cs t ∧ cs.length = m * (2*F.dim) + 1 ∧ t ≤ stageSteps st ∧
      cs.getLast? = some (signCall x) ∧ (signCall x).output 0 = [decide (∀ i, 0 ≤ x i)] := by
  obtain ⟨t,r,l,h,e,f⟩ := corner_stage1_reserved hy hG c
  exact ⟨t,r,l,(Nat.le_add_right _ _).trans h,e,f⟩

/-! ### Displacements after classifying the directions -/

def displacementRow {d : ℕ} (y : ℕ) (k : Point d) (g : Move d) (S : Finset (Fin d)) :=
  let a := supportRow 0 k g S.toList
  let b := supportRow 0 k g Sᶜ.toList
  (a.1 ++ b.1 ++ [addCall (signedFrac y) (signedFrac a.2)], a.2, b.2, (y : ℤ)+a.2)

theorem displacementRow_value {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {y : Point m} {j : Fin G.count} {k : Point F.dim}
    (hf : ∀ h, 0 ≤ shifted (G := G) y j k h) (S : Finset (Fin F.dim)) (h : Fin m) :
    (displacementRow (y h) k (fun i => G.ray j i h) S).2 =
      (Shift.part (G := G) j k S h, Shift.part (G := G) j k Sᶜ h,
        (Shift.base (G := G) j k y S h : ℤ)) := by
  rw [Shift.base_cast (G := G) j k hf S h]
  simp only [displacementRow,supportRow_value,sum_map_toList,Nat.cast_zero,
    zero_add,Shift.part]

theorem displacementRow_exec {d y K Ge n : ℕ} {k : Point d} {g : Move d}
    (hk : ∀ i, k i ≤ K) (hg : ∀ i, (g i).natAbs ≤ Ge)
    (hn : 2 ≤ n) (hK : K.size ≤ n) (hG : Ge.size ≤ n)
    (hw : (y + d * (K*Ge)).size ≤ n) (S : Finset (Fin d)) :
    let cs := (displacementRow y k g S).1
    ∃ t, CallExec cs t ∧ cs.length = 2*d+1 ∧ t ≤ (2*d+1)*arithStepCost n := by
  intro cs
  have hcard : S.toList.length + Sᶜ.toList.length = d := by
    rw [length_toList,length_toList,card_add_card_compl,Fintype.card_fin]
  have hw0 : (0 + d*(K*Ge)).size ≤ n :=
    (Nat.size_le_size (Nat.add_le_add_right (Nat.zero_le y) _)).trans hw
  obtain ⟨t,rt,lt,ht,ha⟩ := supportRow_exec hk hg hn hK hG hw0 S.toList (by omega)
  obtain ⟨u,ru,lu,hu,_⟩ := supportRow_exec hk hg hn hK hG hw0 Sᶜ.toList (by omega)
  have hy : (signedFrac y).width ≤ n := by
    apply signed_width hn
    rw [Int.natAbs_natCast]
    exact (Nat.size_le_size (Nat.le_add_right _ _)).trans hw
  have hs := signed_width hn ((Nat.size_le_size (ha.trans (Nat.add_le_add
    (Nat.zero_le y) (Nat.mul_le_mul_right _ (by omega : S.toList.length ≤ d))))).trans hw)
  obtain ⟨v,hv,rv⟩ := combine_runs false hn hy hs
  have r : CallExec [addCall (signedFrac y) (signedFrac (supportRow 0 k g S.toList).2)]
      (v+0) := .cons rv .nil
  refine ⟨_,(rt.append ru).append r,?_,?_⟩
  · simp only [cs,displacementRow,List.length_append,lt,lu,List.length_cons,List.length_nil]
    omega
  · have he : 2*d+1 = 2*S.toList.length + 2*Sᶜ.toList.length + 1 := by omega
    rw [he,Nat.add_mul,Nat.add_mul,one_mul]
    omega

def displacementCalls {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (y : Point m) (j : Fin G.count) (k : Point F.dim) (S : Finset (Fin F.dim)) :=
  (univ : Finset (Fin m)).toList.flatMap fun h =>
    (displacementRow (y h) k (fun i => G.ray j i h) S).1

theorem corner_displacement_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge : ℕ} (hy : IsMode A w b y)
    (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) (c : Corner (Ray.widths G w y Ge))
    (S : Finset (Fin F.dim)) :
    let st := stage1 m F.dim Ge (inputLength b) (c.p+c.K+2)
    let cs := displacementCalls (G := G) y c.j c.k S
    ∃ t, CallExec cs t ∧ cs.length = m*(2*F.dim+1) ∧
      t ≤ m*(2*F.dim+1)*arithStepCost st.len := by
  intro st cs
  have hn : 2 ≤ st.len := by dsimp only [st,stage1]; omega
  obtain ⟨t,rt,hl,ht⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
    (fun h => (displacementRow (y h) c.k (fun i => G.ray c.j i h) S).1)
    (fun _ => 2*F.dim+1) (c := arithStepCost st.len) (by
      intro h _
      obtain ⟨hK,hGe,hw⟩ := stage1_space hy c h
      exact displacementRow_exec (corner_coord_bound hy c) (fun i => hG c.j i h) hn hK hGe hw S)
  rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl ht
  exact ⟨t,rt,hl,ht⟩

/-! ### Stage 5: the triangular power-sum recurrence -/

def CallBound (n : ℕ) (c : ArithCall) : Prop :=
  Cmd.Runs c.program c.input (arithStepCost n) c.output

theorem calls_exec {n : ℕ} (cs : List ArithCall) (h : ∀ c ∈ cs, CallBound n c) :
    ∃ t, CallExec cs t ∧ t ≤ cs.length * arithStepCost n := by
  induction cs with
  | nil => exact ⟨0,.nil,Nat.zero_le _⟩
  | cons c cs ih =>
    obtain ⟨s,hs,hr⟩ := h c (by simp)
    obtain ⟨t,ht,hu⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨_,.cons hr ht,?_⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

def natAddCall (a b : ℕ) : ArithCall :=
  ⟨Fraction.combineProgram false,Fraction.pairInput (natFrac a,natFrac b),(natFrac (a+b)).store⟩

def natSubCall (a b : ℕ) : ArithCall :=
  ⟨Fraction.combineProgram true,Fraction.pairInput (natFrac a,natFrac b),(natFrac (a-b)).store⟩

def natMulCall (a b : ℕ) : ArithCall :=
  ⟨Fraction.mulProgram,Fraction.pairInput (natFrac a,natFrac b),(natFrac (a*b)).store⟩

private theorem natFrac_width {a r : ℕ} (hr : 2 ≤ r) (ha : a.size ≤ r) :
    (natFrac a).width ≤ r := by
  simp only [natFrac,Fraction.width,Int.natAbs_natCast]
  exact max_le ha ((show Nat.size 1 ≤ 2 by decide).trans hr)

theorem natAdd_bound {a b r : ℕ} (hr : 2 ≤ r) (ha : a.size ≤ r) (hb : b.size ≤ r) :
    CallBound r (natAddCall a b) := by
  have h := combine_runs false hr (natFrac_width hr ha) (natFrac_width hr hb)
  have he : (natFrac a).add (natFrac b) = natFrac (a+b) := by
    simp [natFrac,Fraction.add]
  exact h.congr (congrArg Fraction.store he)

theorem natSub_bound {a b r : ℕ} (hr : 2 ≤ r) (ha : a.size ≤ r) (hb : b.size ≤ r)
    (hle : b ≤ a) : CallBound r (natSubCall a b) := by
  have h := combine_runs true hr (natFrac_width hr ha) (natFrac_width hr hb)
  have he : (natFrac a).sub (natFrac b) = natFrac (a-b) := by
    simp [natFrac,Fraction.sub,Fraction.neg,Fraction.add,Nat.cast_sub hle,sub_eq_add_neg]
  exact h.congr (congrArg Fraction.store he)

theorem natMul_bound {a b r : ℕ} (hr : 2 ≤ r) (ha : a.size ≤ r) (hb : b.size ≤ r) :
    CallBound r (natMulCall a b) := by
  have h := mul_runs hr (natFrac_width hr ha) (natFrac_width hr hb)
  have he : (natFrac a).mul (natFrac b) = natFrac (a*b) := by
    simp [natFrac,Fraction.mul]
  exact h.congr (congrArg Fraction.store he)

/-- The output is specified independently of the division algorithm. -/
def exactDivCall (a d q : ℕ) : ArithCall :=
  ⟨Division.program,(⟨a,d+1,by omega⟩ : Fraction).store,pairStore (intBits q) (intBits 0)⟩

theorem exactDiv_bound {a d q r : ℕ} (hr : 2 ≤ r) (ha : a.size ≤ r) (hd : (d+1).size ≤ r)
    (he : a = (d+1)*q) : CallBound r (exactDivCall a d q) := by
  let x : Fraction := ⟨a,d+1,by omega⟩
  obtain ⟨t,ht,h⟩ := ext08_arith_budget_exists.choose_spec.2.1 x
  have hb : x.bits ≤ 8*r := by
    simp only [x,Fraction.bits,length_intBits,Int.natAbs_natCast]
    omega
  have hq : (a : ℤ) = ((d+1 : ℕ) : ℤ)*q := by exact_mod_cast he
  have hp : ((d+1 : ℕ) : ℤ) ≠ 0 := by positivity
  have ho : quotientStore x = pairStore (intBits q) (intBits 0) := by
    simp only [quotientStore,x,hq,Int.mul_ediv_cancel_left _ hp,Int.mul_emod_right]
  exact (h.mono (packed_time ht (by omega) hb)).congr ho

def dotTerm (n l j : ℕ) := (l+1).choose j * Series.powerSum n j
def dotSum (n l j : ℕ) := ∑ i ∈ range j, dotTerm n l i

/-- Degree l uses the first l previously computed sums. Pascal row l+1
has l interior entries, with both endpoint ones supplied by the encoding. -/
def pascalCall (l j : ℕ) := natAddCall (l.choose j) (l.choose (j+1))

def dotCalls (n l j : ℕ) : List ArithCall :=
  [natMulCall ((l+1).choose j) (Series.powerSum n j),natAddCall (dotSum n l j) (dotTerm n l j)]

def powerRow (n l : ℕ) : List ArithCall :=
  let p := (n+1)^(l+1)
  let s := dotSum n l l
  (List.range l).map (pascalCall l) ++
  [natMulCall ((n+1)^l) (n+1)] ++
  (List.range l).flatMap (dotCalls n l) ++
  [natSubCall p 1,natSubCall (p-1) s,exactDivCall (p-1-s) l (Series.powerSum n l)]

theorem powerRow_length (n l : ℕ) : (powerRow n l).length = 3*l+4 := by
  have h : ∀ is : List ℕ, (is.flatMap (dotCalls n l)).length = 2*is.length := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp only [dotCalls,List.length_cons,List.length_nil]
      omega
  simp only [powerRow,List.length_append,List.length_map,List.length_range,h,List.length_cons,
    List.length_nil]
  omega

theorem dotSum_succ (n l j : ℕ) : dotSum n l (j+1) = dotSum n l j + dotTerm n l j :=
  sum_range_succ _ _

theorem powerRow_bound {n l T r : ℕ} (hl : l ≤ T)
    (hr : (T+1)*(n.size+1)+4 ≤ r) : ∀ c ∈ powerRow n l, CallBound r c := by
  have ht : T+1 ≤ (T+1)*(n.size+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hr' : 2 ≤ r := by omega
  have hc (j : ℕ) : ((l+1).choose j).size ≤ r := by
    apply (Nat.size_le_size (Series.choose_le_two_pow l j)).trans
    rw [Nat.size_le]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hpas (j : ℕ) : CallBound r (pascalCall l j) := by
    have h := hc (j+1)
    rw [Nat.choose_succ_succ'] at h
    apply natAdd_bound hr'
    · exact (Nat.size_le_size (show l.choose j ≤ l.choose j + l.choose (j+1) by omega)).trans h
    · exact (Nat.size_le_size (show l.choose (j+1) ≤ l.choose j + l.choose (j+1) by omega)).trans h
  let M := (n+1)^(T+1)
  have hm : M.size ≤ r := (Series.powerSum_bitLength_le n T).trans (by omega)
  have fit {x : ℕ} (hx : x ≤ M) : x.size ≤ r := (Nat.size_le_size hx).trans hm
  have hp : (n+1)^(l+1) ≤ M := (Series.powerSum_intermediates_le n l T hl).2.1
  have hs : dotSum n l l ≤ M := (Series.powerSum_intermediates_le n l T hl).2.2
  have hi : (n+1)^(l+1) = 1 + (dotSum n l l + (l+1)*Series.powerSum n l) := by
    rw [Series.powerSum_binomial_identity,sum_range_succ,Nat.choose_succ_self_right]
    rfl
  have hd (j : ℕ) (hj : j < l) : ∀ c ∈ dotCalls n l j, CallBound r c := by
    have hsum : dotSum n l (j+1) ≤ M := by
      apply le_trans _ hs
      exact sum_le_sum_of_subset (range_mono hj)
    rw [dotSum_succ] at hsum
    have hpow := (Series.powerSum_intermediates_le n j T (by omega)).1
    simp only [dotCalls,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl)
    · exact natMul_bound hr' (hc j) (fit hpow)
    · exact natAdd_bound hr' (fit (by omega)) (fit (by omega))
  have hpow : (n+1)^l ≤ M := (Nat.pow_le_pow_right (by omega : 0 < n+1) (Nat.le_succ l)).trans hp
  have hbase : n+1 ≤ M := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := n+1) (by omega)
      (show 1 ≤ T+1 by omega)
  have hden : (l+1).size ≤ r := (size_le_self _).trans (by omega)
  intro c h
  simp only [powerRow,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((⟨j,_,rfl⟩ | rfl) | ⟨j,hj,hj'⟩) | (rfl | rfl | rfl)
  · exact hpas j
  · exact natMul_bound hr' (fit hpow) (fit hbase)
  · exact hd j hj c hj'
  · exact natSub_bound hr' (fit hp) (by exact (size_le_self 1).trans (by omega)) (by omega)
  · exact natSub_bound hr' (fit (by omega)) (fit hs) (by omega)
  · exact exactDiv_bound hr' (fit (by omega)) hden (Series.powerSum_recurrence_mul n l).symm

def powerCalls (n T : ℕ) := (List.range T).flatMap (fun i => powerRow n (i+1))

theorem powerCalls_exec {n T r : ℕ} (hr : (T+1)*(n.size+1)+4 ≤ r) :
    ∃ t, CallExec (powerCalls n T) t ∧ (powerCalls n T).length = Series.powerSumOps T ∧
      t ≤ Series.powerSumOps T * arithStepCost r := by
  obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound (List.range T) (fun i => powerRow n (i+1))
    (fun i => 3*(i+1)+4) (c := arithStepCost r) (by
      intro i hi
      have hi' : i < T := List.mem_range.mp hi
      obtain ⟨s,hs,hb⟩ := calls_exec (powerRow n (i+1)) (powerRow_bound hi' hr)
      rw [powerRow_length] at hb
      exact ⟨s,hs,powerRow_length _ _,hb⟩)
  have he : ((List.range T).map (fun i => 3*(i+1)+4)).sum = Series.powerSumOps T := by
    unfold Series.powerSumOps
    clear hr ht hl hc
    induction T with
    | zero => simp
    | succ T ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  rw [he] at hl hc
  exact ⟨t,ht,hl,hc⟩

def powerCount (H : ℤ) := if 0 < H then H.toNat else (-H).toNat - 1

theorem powerCount_le (H : ℤ) : powerCount H ≤ H.natAbs := by
  unfold powerCount
  split <;> omega

theorem corner_stage5_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let D := Shift.part (G := G) j k Sᶜ
    let st := stage5 m F.dim Ge (inputLength b) v T
    let cs := (univ : Finset (Fin m)).toList.flatMap (fun h => powerCalls (powerCount (D h)) T)
    ∃ t, CallExec cs t ∧ cs.length = m * Series.powerSumOps T ∧
      cs.length ≤ st.ops ∧ t ≤ stageSteps st := by
  intro S D st cs
  have hn (h : Fin m) : (powerCount (D h)).size ≤ (stage1 m F.dim Ge (inputLength b) v).len :=
    (Nat.size_le_size (powerCount_le _)).trans (corner_cell_sizes H h T).1
  obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
    (fun h => powerCalls (powerCount (D h)) T) (fun _ => Series.powerSumOps T)
    (c := arithStepCost st.len) (by
      intro h _
      apply powerCalls_exec
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hn h) 1)) 4)
  rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl hc
  have ho : m * Series.powerSumOps T ≤ st.ops := Nat.le_add_right _ 1
  exact ⟨t,ht,hl,hl.le.trans ho,hc.trans (Nat.mul_le_mul_right _ ho)⟩

/-! ### Stage 6: cell corrections from the triangular sums -/

def cellCoeff (H : ℤ) (j : ℕ) : Fraction :=
  let sign : ℤ := if 0 < H then (-1)^(j+1) else -1
  ⟨sign * (Series.powerSum (powerCount H) (j+1) : ℤ),j+1,by omega⟩

def cellInv (Y : ℕ) : Fraction := ⟨1,max 1 Y,by omega⟩

def cellCalls (Y : ℕ) (H : ℤ) : ℕ → ℕ → List ArithCall × Fraction
  | _,0 => ([],natFrac 0)
  | j,t+1 =>
    let prev := cellCalls Y H (j+1) t
    let a := cellCoeff H j
    let z := prev.2.add a
    (prev.1 ++ [addCall prev.2 a,mulCall z (cellInv Y)],z.mul (cellInv Y))

theorem cellCalls_sum (Y : ℕ) (H : ℤ) (j t : ℕ) :
    (cellCalls Y H j t).2.value =
      ∑ i ∈ range t, (cellCoeff H (j+i)).value / ((max 1 Y : ℕ) : ℚ)^(i+1) := by
  induction t generalizing j with
  | zero => simp [cellCalls,natFrac_value]
  | succ t ih =>
    have hi : (cellInv Y).value = 1 / ((max 1 Y : ℕ) : ℚ) := by simp [cellInv,Fraction.value]
    rw [cellCalls]
    dsimp only
    rw [Fraction.mul_value,Fraction.add_value,ih,hi,add_mul,sum_mul,sum_range_succ']
    simp only [Nat.add_zero,Nat.zero_add,pow_one,mul_one_div]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show j+1+i = j+(i+1) by omega,div_div,← pow_succ]

theorem cellCalls_value {Y : ℕ} {H : ℤ} (hd : H.natAbs ≤ Y) (T : ℕ) :
    (cellCalls Y H 0 T).2.value = Series.cellCorrSeriesQ Y H T := by
  rw [cellCalls_sum]
  by_cases hz : H = 0
  · simp [hz,cellCoeff,powerCount,Fraction.value]
  have hy : 1 ≤ Y := by omega
  rw [max_eq_right hy,Series.cellCorrSeriesQ]
  split
  · rename_i hp
    refine sum_congr rfl fun i _ => ?_
    simp only [cellCoeff,powerCount,ite_eq_left hp,Fraction.value,Nat.zero_add,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,Nat.cast_add,
      Nat.cast_one,div_div]
  · rename_i hp
    rw [ite_eq_left (show H < 0 by omega),← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [cellCoeff,powerCount,ite_eq_right hp,Fraction.value,Nat.zero_add,
      Int.cast_neg,Int.cast_natCast,Nat.cast_add,Nat.cast_one,div_div,neg_one_mul,neg_div]

theorem cellCoeff_size {Y : ℕ} {H : ℤ} (hd : H.natAbs ≤ Y) (j : ℕ) :
    (cellCoeff H j).num.natAbs.size ≤ (j+2)*Y.size := by
  have hs : (if 0 < H then (-1 : ℤ)^(j+1) else -1).natAbs = 1 := by
    split <;> simp
  simp only [cellCoeff,Int.natAbs_mul,hs,one_mul,Int.natAbs_natCast]
  apply (Nat.size_le_size ((Series.powerSum_le (powerCount H) (j+1)).trans
    (Nat.pow_le_pow_left ((powerCount_le H).trans hd) _))).trans
  exact Series.size_pow_le_of_pos (by omega)

/-! ### Coefficient tables -/

/-- Start at one and advance by one or two. -/
def denomCall (step : ℕ) : ℕ → ArithCall
  | 0 => natAddCall 0 1
  | j+1 => natAddCall (step*j+1) step

def denomCalls (step count : ℕ) := (List.range count).map (denomCall step)

theorem denom_output (step j : ℕ) :
    (denomCall step j).output = (natFrac (step*j+1)).store := by
  cases j with
  | zero => simp [denomCall,natAddCall]
  | succ i =>
    change (natFrac (step*i+1+step)).store = _
    rw [show step*i+1+step = step*(i+1)+1 by rw [Nat.mul_succ]; omega]

theorem denom_table (step count : ℕ) :
    (denomCalls step count).map ArithCall.output =
      (List.range count).map (fun j => (natFrac (step*j+1)).store) := by
  simp [denomCalls,List.map_map,Function.comp_def,denom_output]

theorem denom_exec {step count n : ℕ} (hs : step ≤ 2) (hn : 2*count+2 ≤ n) :
    ∃ t, CallExec (denomCalls step count) t ∧ t ≤ count*arithStepCost n := by
  have fit (z : ℕ) (hz : z ≤ n) := (size_le_self z).trans hz
  obtain ⟨t,r,h⟩ := calls_exec (denomCalls step count) (n := n) (by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    cases j with
    | zero => exact natAdd_bound (by omega) (fit 0 (by omega)) (fit 1 (by omega))
    | succ i =>
      have := Nat.mul_le_mul_right i hs
      exact natAdd_bound (by omega) (fit (step*i+1) (by omega)) (fit step (by omega)))
  exact ⟨t,r,by simpa [denomCalls] using h⟩

theorem series_denominators (H : ℤ) (j : ℕ) :
    (denomCall 2 j).output 0 = intBits (reciprocalSucc (2*j)).den ∧
    (denomCall 1 j).output 0 = intBits (cellCoeff H j).den ∧
    (denomCall 1 j).output 0 = intBits (reciprocalSucc j).den := by
  rw [denom_output,denom_output,one_mul]
  exact ⟨rfl,rfl,rfl⟩

/-- Positive moves alternate signs, all other moves use a constant minus one. -/
def coeffSign (H : ℤ) (j : ℕ) : ℤ := if 0 < H then (-1)^(j+1) else -1

def signFactor (H : ℤ) (j : ℕ) : ℤ := if 0 < H then (-1)^j else 1

def numeratorCalls (H : ℤ) (j : ℕ) :=
  [mulCall (signedFrac (signFactor H j)) (signedFrac (-1)),
   mulCall (signedFrac (coeffSign H j)) (natFrac (Series.powerSum (powerCount H) (j+1)))]

theorem signFactor_next (H : ℤ) (j : ℕ) :
    signFactor H (j+1) = if 0 < H then coeffSign H j else 1 := by
  by_cases h : 0 < H <;> simp [signFactor,coeffSign,h]

theorem numerator_outputs (H : ℤ) (j : ℕ) :
    (numeratorCalls H j).map (fun c => c.output 0) =
      [intBits (coeffSign H j),intBits (cellCoeff H j).num] := by
  have he : signFactor H j * (-1) = coeffSign H j := by
    unfold signFactor coeffSign
    split <;> simp [pow_succ]
  change [intBits (signFactor H j * (-1)),
    intBits (coeffSign H j * (Series.powerSum (powerCount H) (j+1) : ℤ))] = _
  rw [he]
  rfl

def cellNumerators (H : ℤ) (T : ℕ) := (List.range T).flatMap (numeratorCalls H)

theorem cellNumerators_exec {Y L T : ℕ} {H : ℤ} (hd : H.natAbs ≤ Y) (hy : Y.size ≤ L) :
    let n := (T+1)*(T+L+2)+4
    ∃ t, CallExec (cellNumerators H T) t ∧ (cellNumerators H T).length = 2*T ∧
      t ≤ 2*T*arithStepCost n := by
  intro n
  have hn : 2 ≤ n := by unfold n; omega
  have small {a : ℤ} (h : a.natAbs = 1) : (signedFrac a).width ≤ n :=
    signed_width hn (by rw [h]; exact (size_le_self 1).trans (by omega))
  obtain ⟨t,r,l,h⟩ := CallExec.flatMap_bound (List.range T) (numeratorCalls H)
    (fun _ => 2) (c := arithStepCost n) (by
      intro j hj
      rw [List.mem_range] at hj
      have ha : (signFactor H j).natAbs = 1 := by unfold signFactor; split <;> simp
      have hb : (coeffSign H j).natAbs = 1 := by unfold coeffSign; split <;> simp
      have hw : (Series.powerSum (powerCount H) (j+1)).size ≤ n := by
        have hs := cellCoeff_size hd j
        change (coeffSign H j * (Series.powerSum (powerCount H) (j+1) : ℤ)).natAbs.size ≤ _ at hs
        rw [Int.natAbs_mul,hb,one_mul,Int.natAbs_natCast] at hs
        exact hs.trans ((Nat.mul_le_mul (by omega : j+2 ≤ T+1)
          (by omega : Y.size ≤ T+L+2)).trans (Nat.le_add_right _ 4))
      obtain ⟨a,ha',ra⟩ := mul_runs hn (small ha) (small (a := -1) (by decide))
      obtain ⟨b,hb',rb⟩ := mul_runs hn (small hb) (natFrac_width hn hw)
      exact ⟨a+(b+0),.cons ra (.cons rb .nil),rfl,by omega⟩)
  have hl : ((List.range T).map (fun _ => 2 : ℕ → ℕ)).sum = 2*T := by
    simp [List.map_const',Nat.mul_comm]
  rw [hl] at l h
  exact ⟨_,r,l,h⟩

private theorem add_num_size (x a : Fraction) :
    (x.add a).num.natAbs.size ≤
      max (x.num.natAbs.size + a.den.size) (a.num.natAbs.size + x.den.size) + 1 := by
  unfold Fraction.add
  dsimp only
  apply (Nat.size_le_size (Int.natAbs_add_le _ _)).trans
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  apply (size_add_le _ _).trans
  exact Nat.add_le_add_right (max_le_max (size_mul_le _ _) (size_mul_le _ _)) 1

/-- The large power sum is multiplied by the previous denominator, never by
the previous numerator. This keeps the storage linear in the truncation order. -/
theorem cellCalls_exec {Y L T : ℕ} {H : ℤ} (hd : H.natAbs ≤ Y)
    (hy : Y.size ≤ L) (hL : 1 ≤ L) (j t : ℕ) (hjt : j+t ≤ T) :
    let r := (T+1)*(T+L+2)+4
    let out := cellCalls Y H j t
    ∃ u, CallExec out.1 u ∧ out.1.length = 2*t ∧ u ≤ 2*t*arithStepCost r ∧
      out.2.num.natAbs.size ≤ (j+t+1)*L + t*(T+1)+2 ∧
      out.2.den.size ≤ t*(T+L)+1 := by
  induction t generalizing j with
  | zero =>
    refine ⟨0,.nil,by simp [cellCalls],by simp,?_,?_⟩
    · simp [cellCalls,natFrac]
    · simp only [cellCalls,natFrac,Nat.zero_mul,zero_add]; decide
  | succ t ih =>
    intro r out
    obtain ⟨s,hs,hl,hc,hnum,hden⟩ := ih (j+1) (by omega)
    let x := (cellCalls Y H (j+1) t).2
    let a := cellCoeff H j
    let z := x.add a
    change x.num.natAbs.size ≤ _ at hnum
    change x.den.size ≤ _ at hden
    have han : a.num.natAbs.size ≤ (j+2)*L :=
      (cellCoeff_size hd j).trans (Nat.mul_le_mul_left _ hy)
    have had : a.den.size ≤ T := (size_le_self (j+1)).trans (by omega)
    have hzn : z.num.natAbs.size ≤ (j+t+1+1)*L + (t+1)*(T+1)+2 := by
      apply (add_num_size x a).trans
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hnum han hden ⊢
      omega
    have hzd : z.den.size ≤ t*(T+L)+1+T :=
      (size_mul_le x.den a.den).trans (Nat.add_le_add hden had)
    have hib : (cellInv Y).den.size ≤ L := by
      change (max 1 Y).size ≤ L
      rcases max_choice 1 Y with h | h
      · rw [h]; exact (show Nat.size 1 ≤ 1 by decide).trans hL
      · rwa [h]
    have hr : 2 ≤ r := by dsimp only [r]; omega
    have hlim : (j+t+1+1)*L + (t+1)*(T+1)+2 ≤ r := by
      dsimp only [r]
      linarith [Nat.mul_le_mul_right L (show j+t+1+1 ≤ T+1 by omega),
        Nat.mul_le_mul_right (T+1) (show t+1 ≤ T by omega)]
    have hlim' : (t+1)*(T+L)+1 ≤ r := by
      dsimp only [r]
      linarith [Nat.mul_le_mul_right (T+L) (show t+1 ≤ T by omega)]
    have hx : x.width ≤ r := by
      apply max_le
      · apply hnum.trans
        apply le_trans _ hlim
        linarith
      · apply hden.trans
        apply le_trans _ hlim'
        rw [Nat.succ_mul]; omega
    have ha : a.width ≤ r := by
      apply max_le
      · apply han.trans
        apply le_trans _ hlim
        exact (Nat.mul_le_mul_right L (by omega : j+2 ≤ j+t+1+1)).trans (by omega)
      · dsimp only [r]; nlinarith
    have hz : z.width ≤ r := by
      apply max_le (hzn.trans hlim)
      apply hzd.trans
      apply le_trans _ hlim'
      rw [Nat.succ_mul]; omega
    have hInv : (cellInv Y).width ≤ r := by
      apply max_le ((show (1 : ℤ).natAbs.size ≤ 2 by decide).trans hr)
      apply hib.trans
      dsimp only [r]; nlinarith
    obtain ⟨s1,h1,r1⟩ := combine_runs false hr hx ha
    obtain ⟨s2,h2,r2⟩ := mul_runs hr hz hInv
    have htail : CallExec [addCall x a,mulCall z (cellInv Y)] (s1+(s2+0)) :=
      .cons r1 (.cons r2 .nil)
    refine ⟨_,hs.append htail,?_,?_,?_,?_⟩
    · simp only [out,cellCalls,List.length_append,List.length_cons,List.length_nil,hl]
      omega
    · change s ≤ 2*t*arithStepCost r at hc
      rw [Nat.mul_succ,Nat.add_mul]; omega
    · change (z.num * (1 : ℤ)).natAbs.size ≤ _
      rw [mul_one,show j+t.succ+1 = j+t+1+1 by omega]
      exact hzn
    · apply (size_mul_le z.den (cellInv Y).den).trans
      rw [Nat.succ_mul]
      omega

theorem corner_stage6_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let D := Shift.part (G := G) j k Sᶜ
    let st := stage6 m F.dim Ge (inputLength b) v T
    let out := fun h => cellCalls (Y h) (D h) 0 T
    let cs := (univ : Finset (Fin m)).toList.flatMap (fun h => (out h).1)
    (∀ h, (out h).2.width ≤ st.len ∧ (out h).2.value = Series.cellCorrSeriesQ (Y h) (D h) T) ∧
      ∃ t, CallExec cs t ∧ cs.length = m * (2*T) ∧ cs.length ≤ st.ops ∧ t ≤ stageSteps st := by
  intro S Y D st out cs
  let L := inputLength b + (shortDeltaBound m F.dim Ge v).size + 4
  have hy (h : Fin m) : (Y h).size ≤ L := by
    have h0 : (Y h).size ≤ inputLength b :=
      cell_size_le_inputLength (base_mem H.mode.1 H.feasible S) h
    dsimp only [L]
    omega
  have hd (h : Fin m) : (D h).natAbs ≤ Y h := corner_part_le_base H h
  have run := fun h => cellCalls_exec (hd h) (hy h) (by dsimp only [L]; omega)
    0 T (T := T) (by omega)
  constructor
  · intro h
    obtain ⟨_,_,_,_,hn,hb⟩ := run h
    refine ⟨max_le (hn.trans ?_) (hb.trans ?_),cellCalls_value (hd h) T⟩
    all_goals
      change _ ≤ (T+1)*(T+L+2)+4
      linarith
  · obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
      (fun h => (out h).1) (fun _ => 2*T) (c := arithStepCost st.len) (by
        intro h _
        obtain ⟨s,hs,hk,hu,_⟩ := run h
        exact ⟨s,hs,hk,hu⟩)
    rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl hc
    have ho : m * (2*T) ≤ st.ops :=
      (Nat.mul_le_mul_left m (show 2*T ≤ Series.cellOps T by unfold Series.cellOps; omega)).trans
        (Nat.le_add_right _ 1)
    exact ⟨t,ht,hl,hl.le.trans ho,hc.trans (Nat.mul_le_mul_right _ ho)⟩

theorem corner_stage6_coeff_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let D := Shift.part (G := G) j k Sᶜ
    let st := stage6 m F.dim Ge (inputLength b) v T
    let out := fun h => cellCalls (Y h) (D h) 0 T
    let cs := (univ : Finset (Fin m)).toList.flatMap (fun h => cellNumerators (D h) T ++ (out h).1)
    (∀ h, (out h).2.width ≤ st.len ∧ (out h).2.value = Series.cellCorrSeriesQ (Y h) (D h) T) ∧
      ∃ t, CallExec cs t ∧ cs.length = m * (4*T) ∧ cs.length ≤ st.ops ∧ t ≤ stageSteps st := by
  intro S Y D st out cs
  let L := inputLength b + (shortDeltaBound m F.dim Ge v).size + 4
  have hy (h : Fin m) : (Y h).size ≤ L := by
    have h0 : (Y h).size ≤ inputLength b :=
      cell_size_le_inputLength (base_mem H.mode.1 H.feasible S) h
    dsimp only [L]
    omega
  have hd (h : Fin m) : (D h).natAbs ≤ Y h := corner_part_le_base H h
  have run := fun h => cellCalls_exec (hd h) (hy h) (by dsimp only [L]; omega)
    0 T (T := T) (by omega)
  constructor
  · intro h
    obtain ⟨_,_,_,_,hn,hb⟩ := run h
    refine ⟨max_le (hn.trans ?_) (hb.trans ?_),cellCalls_value (hd h) T⟩
    all_goals
      change _ ≤ (T+1)*(T+L+2)+4
      linarith
  · obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
      (fun h => cellNumerators (D h) T ++ (out h).1) (fun _ => 4*T) (c := arithStepCost st.len) (by
        intro h _
        obtain ⟨s,hs,hk,hu,_⟩ := run h
        obtain ⟨u,ru,lu,tu⟩ := cellNumerators_exec (T := T) (hd h) (hy h)
        refine ⟨_,ru.append hs,?_,(Nat.add_le_add tu hu).trans ?_⟩
        · rw [List.length_append,lu,hk]; omega
        · rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (by omega))
    rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at hl hc
    have ho : m * (4*T) ≤ st.ops :=
      (Nat.mul_le_mul_left m (show 4*T ≤ Series.cellOps T by unfold Series.cellOps; omega)).trans
        (Nat.le_add_right _ 1)
    exact ⟨t,ht,hl,hl.le.trans ho,hc.trans (Nat.mul_le_mul_right _ ho)⟩

/-- The two multipliers are kept separate to avoid precomputing powers.
Each step replaces the accumulator by (acc * a) * b(j) + c(j). -/
def hornerCalls (a : Fraction) (b c : ℕ → Fraction) :
    ℕ → ℕ → List ArithCall × Fraction
  | _, 0 => ([],natFrac 0)
  | j, t+1 =>
    let tail := hornerCalls a b c (j+1) t
    let x := tail.2
    let y := x.mul a
    let z := y.mul (b j)
    (tail.1 ++ [mulCall x a,mulCall y (b j),addCall z (c j)],z.add (c j))

theorem horner_exec (a : Fraction) (b c : ℕ → Fraction) {n r : ℕ}
    (hn : 2 ≤ n) (j t : ℕ)
    (hw : ∀ i, j ≤ i → i < j+t → a.width + (b i).width + (c i).width + 1 ≤ r)
    (hspace : 1 + t*r ≤ n) :
    let out := hornerCalls a b c j t
    ∃ s, CallExec out.1 s ∧ out.1.length = 3*t ∧
      s ≤ 3*t*arithStepCost n ∧ out.2.width ≤ 1 + t*r := by
  induction t generalizing j with
  | zero =>
    exact ⟨0,.nil,by simp [hornerCalls],by simp,by simp only [hornerCalls,Nat.zero_mul,add_zero]; decide⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hspace
    have h := hw j le_rfl (by omega)
    obtain ⟨s,hs,hl,hc,hx⟩ := ih (j+1) (fun i hi hi' => hw i (by omega) (by omega)) (by omega)
    let x := (hornerCalls a b c (j+1) t).2
    let y := x.mul a
    let z := y.mul (b j)
    change x.width ≤ _ at hx
    have hy : y.width ≤ x.width + a.width := Fraction.mul_width _ _
    have hz : z.width ≤ y.width + (b j).width := Fraction.mul_width _ _
    have hout := Fraction.add_width z (c j)
    obtain ⟨s1,h1,r1⟩ := mul_runs (x := x) (y := a) hn (by omega) (by omega)
    obtain ⟨s2,h2,r2⟩ := mul_runs (x := y) (y := b j) hn (by omega) (by omega)
    obtain ⟨s3,h3,r3⟩ := combine_runs false (x := z) (y := c j) hn (by omega) (by omega)
    have hr : CallExec [mulCall x a,mulCall y (b j),addCall z (c j)] (s1+(s2+(s3+0))) :=
      .cons r1 (.cons r2 (.cons r3 .nil))
    refine ⟨_,hs.append hr,?_,?_,?_⟩
    · simp only [hornerCalls,List.length_append,List.length_cons,List.length_nil,hl]
      omega
    · rw [Nat.mul_succ,Nat.add_mul]; omega
    · change (z.add (c j)).width ≤ _
      rw [Nat.succ_mul]; omega

def oddHorner (z : Fraction) (j t : ℕ) :=
  hornerCalls z (fun _ => z) (fun i => reciprocalSucc (2*i)) j t

theorem oddHorner_value (z : Fraction) (j t : ℕ) :
    (oddHorner z j t).2.value =
      ∑ l ∈ range t, z.value ^ (2*l) / ((2*(j+l)+1 : ℕ) : ℚ) := by
  induction t generalizing j with
  | zero => simp [oddHorner,hornerCalls,natFrac_value]
  | succ t ih =>
    change ((((oddHorner z (j+1) t).2.mul z).mul z).add (reciprocalSucc (2*j))).value = _
    rw [Fraction.add_value,Fraction.mul_value,Fraction.mul_value,ih,reciprocalSucc_value,
      sum_range_succ',sum_mul,sum_mul]
    simp only [Nat.add_zero,Nat.mul_zero,pow_zero]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [show j+1+l = j+(l+1) by omega, Nat.mul_succ,pow_add]
    ring

def scaleOdd (x z : Fraction) (k : ℕ) : List ArithCall × Fraction :=
  let y := x.mul z
  let u := y.mul (natFrac 2)
  ([mulCall x z,mulCall y (natFrac 2),mulCall u (natFrac k)],u.mul (natFrac k))

def seriesCalls (z : Fraction) (k T : ℕ) : List ArithCall × Fraction :=
  let p := oddHorner z 0 T
  let q := scaleOdd p.2 z k
  (p.1 ++ q.1,q.2)

theorem seriesCalls_value (z : Fraction) (k T : ℕ) :
    (seriesCalls z k T).2.value = k * Series.dirSeriesQ z.value T := by
  simp only [seriesCalls,scaleOdd,Fraction.mul_value,natFrac_value,oddHorner_value,
    Series.dirSeriesQ,Nat.zero_add]
  rw [sum_mul]
  have he : (∑ l ∈ range T, z.value ^ (2*l) / ((2*l+1 : ℕ) : ℚ) * z.value) =
      ∑ l ∈ range T, z.value ^ (2*l+1) / (2*l+1 : ℚ) := by
    refine sum_congr rfl fun l _ => ?_
    push_cast
    rw [pow_succ]
    ring
  rw [he]
  push_cast
  ring

theorem scaleOdd_exec (x z : Fraction) (k : ℕ) {n : ℕ}
    (hw : x.width + z.width + 2 + (k.size + 1) ≤ n) :
    let out := scaleOdd x z k
    ∃ t, CallExec out.1 t ∧ t ≤ 3 * arithStepCost n ∧ out.2.width ≤ n := by
  let y := x.mul z
  let u := y.mul (natFrac 2)
  have h2 : (natFrac 2).width = 2 := by decide
  have hk : (natFrac k).width ≤ k.size + 1 := by
    simp only [natFrac,Fraction.width,Int.natAbs_natCast]
    have : Nat.size 1 = 1 := by decide
    omega
  have hy : y.width ≤ x.width + z.width := Fraction.mul_width _ _
  have hu : u.width ≤ y.width + (natFrac 2).width := Fraction.mul_width _ _
  have hn : 2 ≤ n := by omega
  obtain ⟨s1,h1,r1⟩ := mul_runs (x := x) (y := z) hn (by omega) (by omega)
  obtain ⟨s2,h2',r2⟩ := mul_runs (x := y) (y := natFrac 2) hn (by omega) (by omega)
  obtain ⟨s3,h3,r3⟩ := mul_runs (x := u) (y := natFrac k) hn (by omega) (by omega)
  exact ⟨s1+(s2+(s3+0)),.cons r1 (.cons r2 (.cons r3 .nil)),by omega,
    (Fraction.mul_width u (natFrac k)).trans (by omega)⟩

theorem seriesCalls_exec {d Ge wB L v T k : ℕ} {z : Fraction}
    (hz : z.width ≤ (stage3 m d Ge wB L v).len) (hk : k.size ≤ L) :
    let n := (stage4 m d Ge wB L v T).len
    let out := seriesCalls z k T
    ∃ t, CallExec out.1 t ∧ out.1.length = 3*T+3 ∧
      t ≤ (3*T+3)*arithStepCost n ∧ out.2.width ≤ n := by
  intro n out
  let q := (stage3 m d Ge wB L v).len
  let r := 2*q + 2*T + 1
  have hspace : 1 + T*r + q + 2 + (L+1) ≤ n := by
    dsimp only [n,stage4,r,q]
    linarith
  have hn : 2 ≤ n := by omega
  have hw (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+T) :
      z.width + z.width + (reciprocalSucc (2*i)).width + 1 ≤ r := by
    have := reciprocalSucc_width (2*i)
    dsimp only [r,q]
    omega
  obtain ⟨u,hu,hl,hc,hx⟩ := horner_exec z (fun _ => z) (fun i => reciprocalSucc (2*i))
    hn 0 T hw (by omega)
  let x := (oddHorner z 0 T).2
  change x.width ≤ _ at hx
  change z.width ≤ q at hz
  obtain ⟨s,hs,ht,ho⟩ := scaleOdd_exec x z k (n := n) (by omega)
  refine ⟨_,hu.append hs,?_,?_,ho⟩
  · simp only [out,seriesCalls,scaleOdd,List.length_append,List.length_cons,List.length_nil,
      oddHorner,hl]
  · rw [Nat.add_mul]
    exact Nat.add_le_add hc ht

/-- The fallback denominator is unreachable on supported long rays. -/
def seriesInput (w : RatWeights m) (Y : Point m) (g : Move m) : Fraction :=
  let x := (rayProduct w Y g).2
  ⟨argNum x,max 1 (argDen x).natAbs,by omega⟩

theorem DirectionSpec.input {w : RatWeights m} {Y : Point m} {g : Move m} {n : ℕ}
    (h : DirectionSpec w Y g n) :
    (seriesInput w Y g).width ≤ n ∧
    (seriesInput w Y g).value = Series.dirArgQ (dirRat w Y g) := by
  obtain ⟨_,hb,hab,hsize,he⟩ := h
  unfold seriesInput
  dsimp only [Fraction.width,Fraction.value]
  rw [max_eq_right (show 1 ≤ (argDen (rayProduct w Y g).2).natAbs from hb)]
  exact ⟨max_le ((Nat.size_le_size hab).trans hsize) hsize,he⟩

theorem corner_stage4_reserved {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let st := stage4 m F.dim Ge (weightBits w) (inputLength b) v T
    let out := fun i => seriesCalls (seriesInput w Y (G.ray j i)) (k i) T
    let cs := Sᶜ.toList.flatMap (fun i => (out i).1)
    (∀ i ∈ Sᶜ, (out i).2.width ≤ st.len ∧
      (out i).2.value = (k i : ℚ) * Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T) ∧
    ∃ t, CallExec cs t ∧ cs.length = Sᶜ.card * (3*T+3) ∧
      cs.length ≤ st.ops ∧ (12*T+8)*arithStepCost st.len + t ≤ stageSteps st := by
  intro S Y st out cs
  have hs := (corner_stage3_exec (w := w) H).1
  have run := fun i hi => seriesCalls_exec (T := T) (hs i hi).input.1
    (coord_size_le_inputLength H.mode.1 H.feasible i)
  constructor
  · intro i hi
    obtain ⟨_,_,_,_,hw⟩ := run i hi
    refine ⟨hw,?_⟩
    dsimp only [out]
    rw [seriesCalls_value,(hs i hi).input.2]
  · obtain ⟨t,ht,hl,hc⟩ := CallExec.flatMap_bound Sᶜ.toList (fun i => (out i).1)
      (fun _ => 3*T+3) (c := arithStepCost st.len) (by
        intro i hi
        obtain ⟨s,hr,hk,hu,_⟩ := run i (mem_toList.mp hi)
        exact ⟨s,hr,hk,hu⟩)
    rw [sum_map_toList,sum_const,smul_eq_mul] at hl hc
    have hi : Sᶜ.card ≤ F.dim := by simpa using Sᶜ.card_le_univ
    have hops : Sᶜ.card * (3*T+3) ≤ F.dim * Series.dirOps T + F.dim + 1 := by
      have h : 3*T+3 ≤ Series.dirOps T + 1 := by unfold Series.dirOps; omega
      apply (Nat.mul_le_mul hi h).trans
      rw [Nat.mul_add,Nat.mul_one]
      omega
    refine ⟨_,ht,hl,hl.le.trans (hops.trans (Nat.le_add_right _ (12*T+8))),?_⟩
    unfold stageSteps
    change _ ≤ (F.dim * Series.dirOps T + F.dim + 1 + (12*T+8))*arithStepCost st.len
    rw [Nat.add_mul (F.dim * Series.dirOps T + F.dim + 1),
      Nat.add_comm ((12*T+8)*arithStepCost st.len)]
    exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ hops)) le_rfl

theorem corner_stage4_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) (T : ℕ) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let st := stage4 m F.dim Ge (weightBits w) (inputLength b) v T
    let out := fun i => seriesCalls (seriesInput w Y (G.ray j i)) (k i) T
    let cs := Sᶜ.toList.flatMap (fun i => (out i).1)
    (∀ i ∈ Sᶜ, (out i).2.width ≤ st.len ∧
      (out i).2.value = (k i : ℚ) * Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T) ∧
    ∃ t, CallExec cs t ∧ cs.length = Sᶜ.card * (3*T+3) ∧
      cs.length ≤ st.ops ∧ t ≤ stageSteps st := by
  obtain ⟨a,t,r,l,h,hc⟩ := corner_stage4_reserved (w := w) H T
  exact ⟨a,t,r,l,h,(Nat.le_add_left _ _).trans hc⟩

theorem corner_stage2_product_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let st := stage2 m F.dim Ge (weightBits w) (inputLength b) v
    let f := fun h => shortCellFactor (w.val h) (y h) (Shift.part (G := G) j k S h)
    ∃ (cs : List ArithCall) (t : ℕ) (z : Fraction),
      MulTrace st.len ((univ : Finset (Fin m)).val.map f) ⟨1,1,by decide⟩ cs z ∧
      CallExec cs t ∧ cs.length = m ∧ t ≤ stageSteps st ∧
      z.width ≤ st.len ∧ z.value = shortProduct (G := G) w y j k S := by
  intro S st f
  let D := shortDeltaBound m F.dim Ge v
  let r := (D+1)*(inputLength b + D.size + weightBits w + 4)
  let x : Fraction := ⟨1,1,by decide⟩
  have hx : x.width = 1 := by decide
  have hn : 2 ≤ st.len := by dsimp only [st,stage2]; omega
  have hw : x.width + (univ : Finset (Fin m)).card * r ≤ st.len := by
    simp only [hx,card_univ,Fintype.card_fin,r,D,st,stage2,Nat.mul_assoc]
    omega
  have hf : ∀ h ∈ (univ : Finset (Fin m)), Fits (f h) r := by
    intro h _
    dsimp only [f]
    obtain ⟨ha,hb⟩ := shortCell_size_le_stage2 (w := w) H h
    refine ⟨(shortCellNum (w.val h) (y h) (Shift.part (G := G) j k S h) : ℤ),_,
      shortCellDen_pos (w.property h) _ _,?_,?_,hb⟩
    · rw [Int.cast_natCast, shortCellFactor_eq_num_div_den (w.property h)]
    · rw [Int.natAbs_natCast]
      exact ha
  obtain ⟨cs,t,z,htr,hc,hk,ht,hz,hv⟩ := prod_exec univ f hf hn x hw
  simp only [card_univ,Fintype.card_fin] at hk ht
  refine ⟨cs,t,z,htr,hc,hk,ht.trans ?_,hz.trans hw,?_⟩
  · have hm : m ≤ st.ops := by
      dsimp only [st,stage2]
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_right _ _)
    exact Nat.mul_le_mul_right _ hm
  · rw [hv,show x.value = 1 by simp [x,Fraction.value],one_mul]
    rfl

def Stage7Exec (q : ℚ) (st : StageParams) (count : ℕ) (terms : Multiset ℚ) : Prop :=
  ∃ (cs : List ArithCall) (t : ℕ) (z : Fraction),
    AddTrace st.len terms ⟨0,1,by decide⟩ cs z ∧ CallExec cs t ∧ cs.length = count ∧
    t ≤ stageSteps st ∧ z.width ≤ st.len ∧ z.value = q

theorem stage7_exec {d Ge wB L v T : ℕ} (hd : d ≤ m)
    (I : Finset (Fin d)) (f : Fin d → ℚ) (g : Fin m → ℚ)
    (hf : ∀ i ∈ I, Fits (f i) (stage4 m d Ge wB L v T).len)
    (hg : ∀ h, Fits (g h) (stage6 m d Ge L v T).len) :
    Stage7Exec ((∑ i ∈ I, f i) + ∑ h, g h) (stage7 m d Ge wB L v T) (I.card + m)
      (I.val.map f + (univ : Finset (Fin m)).val.map g) := by
  let st := stage7 m d Ge wB L v T
  let x : Fraction := ⟨0,1,by decide⟩
  have hx : x.width = 1 := by decide
  have hn : 2 ≤ st.len := by dsimp only [st,stage7]; omega
  have hi : I.card ≤ d := by simpa using I.card_le_univ
  have hw : x.width + I.card * ((stage4 m d Ge wB L v T).len + 1) +
      m * ((stage6 m d Ge L v T).len + 1) ≤ st.len := by
    have := stage7_space (Ge := Ge) (wB := wB) (L := L) (v := v) (T := T) hd I
    dsimp only [st] at *
    omega
  obtain ⟨cs,t,y,h1,h2,h3,h4,h5,h6⟩ := sum_exec I f hf hn x (by omega)
  obtain ⟨ds,u,z,k1,k2,k3,k4,k5,k6⟩ :=
    sum_exec univ g (fun i _ => hg i) hn y (by rw [card_univ,Fintype.card_fin]; omega)
  simp only [card_univ,Fintype.card_fin] at k3 k4 k5
  refine ⟨_,_,z,h1.append k1,h2.append k2,by simp [h3,k3],?_,?_,?_⟩
  · apply (Nat.add_le_add h4 k4).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (show I.card + m ≤ st.ops by dsimp only [st,stage7]; omega)
  · change z.width ≤ st.len
    omega
  · rw [k6,h6,show x.value = 0 by simp [x,Fraction.value],zero_add]

theorem corner_stage7_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let v := p + K + 2
    let T := Series.truncOrder (Exp.logPrec p K)
      (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let D := Shift.part (G := G) j k Sᶜ
    Stage7Exec (logSeriesApprox (G := G) w y Ge j k p K)
      (stage7 m F.dim Ge (weightBits w) (inputLength b) v T)
      (Sᶜ.card + m)
      (Sᶜ.val.map (fun i => (k i : ℚ) *
        Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T) +
        (univ : Finset (Fin m)).val.map (fun h => Series.cellCorrSeriesQ (Y h) (D h) T)) := by
  intro v T S Y D
  apply stage7_exec F.dim_le Sᶜ
    (fun i => (k i : ℚ) * Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T)
    (fun h => Series.cellCorrSeriesQ (Y h) (D h) T)
  · intro i hi
    let z := (seriesCalls (seriesInput w Y (G.ray j i)) (k i) T).2
    obtain ⟨hw,he⟩ := (corner_stage4_exec (w := w) H T).1 i hi
    exact ⟨z.num,z.den,z.positive,he.symm,(max_le_iff.mp hw).1,(max_le_iff.mp hw).2⟩
  · intro h
    let z := (cellCalls (Y h) (D h) 0 T).2
    obtain ⟨hw,he⟩ := (corner_stage6_exec H T).1 h
    exact ⟨z.num,z.den,z.positive,he.symm,(max_le_iff.mp hw).1,(max_le_iff.mp hw).2⟩

theorem logSeriesApprox_fits {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let v := p + K + 2
    let T := Series.truncOrder (Exp.logPrec p K)
      (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
    Fits (logSeriesApprox (G := G) w y Ge j k p K)
      (stage7 m F.dim Ge (weightBits w) (inputLength b) v T).len := by
  intro v T
  obtain ⟨_,_,z,_,_,_,_,hz,he⟩ := corner_stage7_exec (w := w) (p := p) (K := K) H
  exact ⟨z.num,z.den,z.positive,he.symm,(max_le_iff.mp hz).1,(max_le_iff.mp hz).2⟩

/-! ### Stage 8: Taylor evaluation with the same reverse recurrence -/

def expHorner (x : Fraction) (j t : ℕ) :=
  hornerCalls x reciprocalSucc (fun _ => natFrac 1) j t

/-- Multiplying by the prefix avoids division by the argument at zero. -/
theorem expHorner_prefix (x : Fraction) (j t : ℕ) :
    (expHorner x j t).2.value * (x.value ^ j / (j.factorial : ℚ)) =
      ∑ i ∈ range t, x.value ^ (j+i) / ((j+i).factorial : ℚ) := by
  induction t generalizing j with
  | zero => simp [expHorner,hornerCalls,natFrac_value]
  | succ t ih =>
    change ((((expHorner x (j+1) t).2.mul x).mul (reciprocalSucc j)).add (natFrac 1)).value *
      _ = _
    rw [Fraction.add_value,Fraction.mul_value,Fraction.mul_value,reciprocalSucc_value,
      natFrac_value,add_mul,sum_range_succ']
    simp only [Nat.cast_one,one_mul,Nat.add_zero]
    congr 1
    have h := ih (j+1)
    rw [show (∑ i ∈ range t, x.value ^ (j+(i+1)) / ((j+(i+1)).factorial : ℚ)) =
        ∑ i ∈ range t, x.value ^ (j+1+i) / ((j+1+i).factorial : ℚ) from
      sum_congr rfl (fun i _ => by rw [show j+(i+1) = j+1+i by omega]), ← h,
      Nat.factorial_succ,pow_succ,Nat.cast_mul]
    ring

theorem expHorner_value (x : Fraction) (n : ℕ) :
    (expHorner x 0 n).2.value = Exp.taylorPoly x.value n := by
  simpa [Exp.taylorPoly] using expHorner_prefix x 0 n

def projectFrac (x : Fraction) := if x.value ≤ 0 then x else natFrac 0

theorem projectFrac_value (x : Fraction) : (projectFrac x).value = min x.value 0 := by
  unfold projectFrac
  split
  · exact (min_eq_left ‹_›).symm
  · rw [natFrac_value,Nat.cast_zero,min_eq_right (by linarith)]

/-! ### Comparison and conditional output for stages 8 and 9 -/

/-- Register 0 contains the signed numerator of y-x. Select register 1
when x ≤ y, including equality, and register 2 otherwise. -/
def selectBits : Cmd :=
  .branch 0 .skip (Cmd.copy 1 3 4) (Cmd.copy 2 3 4)

def selectStore (x y : Fraction) (yes no : List Bool) : Cmd.Store
  | 0 => intBits (y.sub x).num
  | 1 => yes
  | 2 => no
  | _ => []

def selectCall (x y : Fraction) (yes no : List Bool) : ArithCall :=
  let σ := selectStore x y yes no
  ⟨selectBits,σ,Function.update σ 3 (if x.value ≤ y.value then yes else no)⟩

def diffCall (x y : Fraction) : ArithCall :=
  ⟨Fraction.combineProgram true,Fraction.pairInput (y,x),(y.sub x).store⟩

theorem diffCall_sign (x y : Fraction) : (y.sub x).num < 0 ↔ ¬ x.value ≤ y.value := by
  have hp : (0 : ℚ) < (y.sub x).den := Nat.cast_pos.mpr (y.sub x).positive
  have he : (y.sub x).value < 0 ↔ (y.sub x).num < 0 := by
    unfold Fraction.value
    rw [div_lt_iff₀ hp,zero_mul]
    exact_mod_cast Iff.rfl
  rw [← he,Fraction.sub_value,sub_neg,not_le]

theorem selectCall_output (x y : Fraction) (yes no : List Bool) :
    (selectCall x y yes no).output 3 = if x.value ≤ y.value then yes else no := by
  simp [selectCall]

theorem arithStepCost_linear {n : ℕ} (hn : 1 ≤ n) : 8*n ≤ arithStepCost n :=
  packed_time (ext08_arith_budget_exists.choose_spec.1 _) hn le_rfl

/-! ### Short direction tests with a shared threshold -/

def testRow (y : Point m) (g : Move m) (q : ℕ) : Move m :=
  fun h => if g h = 0 then 0 else ((natFrac (y h)).sub (natFrac q)).num

theorem testRow_nonneg (y : Point m) (g : Move m) (q : ℕ) (hg : g ≠ 0) :
    (∀ h, 0 ≤ testRow y g q h) ↔ q < Ray.minCount y g := by
  have neg (h : Fin m) (hh : g h ≠ 0) : testRow y g q h < 0 ↔ y h < q := by
    rw [testRow,ite_eq_right hh,diffCall_sign,natFrac_value,natFrac_value,not_le,Nat.cast_lt]
  constructor
  · intro ha
    obtain ⟨h,hh,he⟩ := Ray.minCount_mem y hg
    have := mt (neg h hh).mpr (not_lt.mpr (ha h))
    omega
  · intro hq h
    by_cases hh : g h = 0
    · simp [testRow,hh]
    apply le_of_not_gt
    rw [neg h hh]
    have := Ray.minCount_le (y := y) hh
    omega

/-- A false flag denotes a short direction. Zero entries of the fixed ray are masked. -/
theorem short_flag {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (y : Point m) (j : Fin G.count) (i : Fin F.dim) (B v : ℕ) :
    (signCall (testRow y (G.ray j i) (B*v^2))).output 0 =
      [decide (i ∉ Shift.shortSet (G := G) j y B v)] := by
  simp [signCall,testRow_nonneg y _ _ (Ray.ray_ne_zero G j i),Shift.shortSet,not_le]

def classifyCalls {d : ℕ} (y : Point m) (rays : Fin d → Move m) (B v : ℕ) :=
  if d = 0 then [] else
    let q := B*v^2
    [mulCall (natFrac v) (natFrac v),mulCall (natFrac B) (natFrac (v^2))] ++
    (univ : Finset (Fin m)).toList.flatMap (fun h => [diffCall (natFrac q) (natFrac (y h))]) ++
    (univ : Finset (Fin d)).toList.flatMap (fun i => [signCall (testRow y (rays i) q)])

theorem classify_exec {d n B v : ℕ} {y : Point m} (rays : Fin d → Move m)
    (hn : 2 ≤ n) (hy : ∀ h, (y h).size ≤ n)
    (hv : v.size ≤ n) (hs : (v^2).size ≤ n) (hb : B.size ≤ n) (hq : (B*v^2).size ≤ n) :
    ∃ t, CallExec (classifyCalls y rays B v) t ∧
      t ≤ (2+m)*arithStepCost n + d*(m+1) := by
  unfold classifyCalls
  split
  · exact ⟨0,.nil,Nat.zero_le _⟩
  have fit {a : ℕ} (h : a.size ≤ n) : (natFrac a).width ≤ n :=
    signed_width hn (by simpa using h)
  obtain ⟨t,ht,rt⟩ := mul_runs hn (fit hv) (fit hv)
  obtain ⟨u,hu,ru⟩ := mul_runs hn (fit hb) (fit hs)
  have r : CallExec [mulCall (natFrac v) (natFrac v),mulCall (natFrac B) (natFrac (v^2))]
      (t+(u+0)) := .cons rt (.cons ru .nil)
  obtain ⟨a,ra,_,ha⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
    (fun h => [diffCall (natFrac (B*v^2)) (natFrac (y h))]) (fun _ => 1)
    (c := arithStepCost n) (by
      intro h _
      obtain ⟨s,hc,rc⟩ := combine_runs true hn (fit (hy h)) (fit hq)
      exact ⟨s+0,.cons rc .nil,rfl,by simpa using hc⟩)
  obtain ⟨b,rb,_,ha'⟩ := CallExec.flatMap_bound (univ : Finset (Fin d)).toList
    (fun i => [signCall (testRow y (rays i) (B*v^2))]) (fun _ => 1) (c := m+1) (by
      intro i _
      obtain ⟨s,hc,rc⟩ := signCall_exec (testRow y (rays i) (B*v^2))
      exact ⟨s,hc,rfl,by simpa using rc⟩)
  rw [sum_map_toList,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at ha ha'
  refine ⟨_,(r.append ra).append rb,?_⟩
  rw [Nat.add_mul]
  omega

theorem corner_classify_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let st := stage2 m F.dim Ge (weightBits w) (inputLength b) v
    ∃ t, CallExec (classifyCalls y (G.ray j) (Shift.Bstar m F.dim Ge) v) t ∧
      t ≤ (4*m+1)*arithStepCost st.len := by
  intro st
  by_cases hd : F.dim = 0
  · refine ⟨0,?_,Nat.zero_le _⟩
    rw [classifyCalls,ite_eq_left hd]
    exact .nil
  let i : Fin F.dim := ⟨0,by omega⟩
  obtain ⟨h,hh⟩ := Function.ne_iff.mp (Ray.ray_ne_zero G j i)
  change G.ray j i h ≠ 0 at hh
  have hm : 1 ≤ m := Nat.zero_lt_of_lt h.isLt
  have hG : 1 ≤ Ge := le_trans (Int.natAbs_pos.mpr hh) (H.entry i h)
  let C := 8 * Shift.cc m F.dim Ge
  let D := shortDeltaBound m F.dim Ge v
  have hv := H.one
  have hc : 1 ≤ C := by unfold C Shift.cc; omega
  have hd0 : F.dim ≤ Shift.C0 F.dim Ge := by
    unfold Shift.C0
    exact (Nat.le_mul_of_pos_right _ hG).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hd1 : 1 ≤ Shift.C0 F.dim Ge := by omega
  have hv2 : v ≤ v^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hv
  have hDC : C ≤ D :=
    (Nat.le_mul_of_pos_left C hd1).trans (Nat.le_mul_of_pos_right _ (hv.trans hv2))
  have hDv : v^2 ≤ D := Nat.le_mul_of_pos_left _ (Nat.mul_pos hd1 hc)
  have hDd : F.dim ≤ D := hd0.trans ((Nat.le_mul_of_pos_right _ hc).trans
    (Nat.le_mul_of_pos_right _ (hv.trans hv2)))
  have space : (D+1)*4 ≤ st.len := by
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hm)
      (show 4 ≤ inputLength b + D.size + weightBits w + 4 by omega)).trans (Nat.le_add_right _ 4)
  have L : inputLength b ≤ st.len := by
    have hlen := Nat.le_mul_of_pos_left (inputLength b + D.size + weightBits w + 4)
      (Nat.mul_pos hm (Nat.succ_pos D))
    change _ ≤ m*(D+1)*(inputLength b + D.size + weightBits w + 4)+4
    exact le_trans (by omega) (hlen.trans (Nat.le_add_right _ 4))
  have hB : (C^2).size ≤ 2*D := by
    rw [sq]
    exact (size_mul_le C C).trans (by have := size_le_self C; omega)
  have hq : (C^2*v^2).size ≤ st.len :=
    (size_mul_le _ _).trans (by have := size_le_self (v^2); omega)
  obtain ⟨t,r,ht⟩ := classify_exec (n := st.len) (y := y) (B := C^2) (v := v)
    (G.ray j) (by omega) (fun h => (cell_size_le_inputLength H.mode.1 h).trans L)
    ((size_le_self v).trans (by omega)) ((size_le_self _).trans (by omega)) (by omega) hq
  have hcost := arithStepCost_linear (n := st.len) (by omega)
  have hscan : F.dim*(m+1) ≤ arithStepCost st.len * m + arithStepCost st.len := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨t,r,ht.trans ?_⟩
  rw [Nat.mul_comm (arithStepCost st.len) m] at hscan
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] -- distribute the stage allowance
  have := Nat.le_mul_of_pos_left (arithStepCost st.len) hm
  omega

theorem selectCall_runs (x y : Fraction) {yes no : List Bool} {n : ℕ} (hn : 4 ≤ n)
    (hy : yes.length ≤ n+2) (hno : no.length ≤ n+2) :
    let c := selectCall x y yes no
    Cmd.Runs c.program c.input (2 * arithStepCost n) c.output := by
  let σ := selectStore x y yes no
  have hb := arithStepCost_linear (n := n) (by omega)
  change Cmd.Runs selectBits σ _ (Function.update σ 3 (if x.value ≤ y.value then yes else no))
  by_cases h : x.value ≤ y.value
  · have hc := Cmd.copy_runs (a := 1) (b := 3) (t := 4) (by decide) (by decide)
      (by decide) σ rfl
    have hz : ¬ (y.sub x).num < 0 := fun ht => (diffCall_sign x y).mp ht h
    rw [ite_eq_left h]
    apply Cmd.Runs.mono (S := 9 * yes.length + 2 + 1) _ (by omega)
    apply Cmd.Runs.branch
    simp only [show σ 0 = intBits (y.sub x).num from rfl,intBits,decide_eq_false hz,Cmd.select]
    simpa only [show σ 1 = yes from rfl,show σ 3 = [] from rfl,List.append_nil] using hc
  · have hc := Cmd.copy_runs (a := 2) (b := 3) (t := 4) (by decide) (by decide)
      (by decide) σ rfl
    have hz := (diffCall_sign x y).mpr h
    rw [ite_eq_right h]
    apply Cmd.Runs.mono (S := 9 * no.length + 2 + 1) _ (by omega)
    apply Cmd.Runs.branch
    simp only [show σ 0 = intBits (y.sub x).num from rfl,intBits,decide_eq_true hz,Cmd.select]
    simpa only [show σ 2 = no from rfl,show σ 3 = [] from rfl,List.append_nil] using hc

theorem select_exec {x y : Fraction} {yes no : List Bool} {n : ℕ} (hn : 4 ≤ n)
    (hx : x.width ≤ n) (hy : y.width ≤ n)
    (ha : yes.length ≤ n+2) (hb : no.length ≤ n+2) :
    ∃ t, CallExec [diffCall x y,selectCall x y yes no] t ∧ t ≤ 3 * arithStepCost n := by
  obtain ⟨s,hs,rs⟩ := combine_runs true (by omega : 2 ≤ n) hy hx
  obtain ⟨t,ht,rt⟩ := selectCall_runs x y hn ha hb
  exact ⟨s+(t+0),.cons rs (.cons rt .nil),by omega⟩

/-! ### Inputs derived from the two displacements -/

/-- Positive moves use consecutive increments starting at y.
Negative moves use offsets from the original count. -/
def factorCall (y : ℕ) (d : ℤ) (l : ℕ) :=
  if 0 ≤ d then natAddCall (y+l) 1 else natSubCall y l

theorem factor_output (y : ℕ) (d : ℤ) (l : ℕ) :
    (factorCall y d l).output 0 =
      if 0 ≤ d then intBits (countStep y d l).den else intBits (countStep y d l).num := by
  unfold factorCall countStep
  split <;> rfl

def factorCalls (y : Point m) (d : Move m) :=
  (univ : Finset (Fin m)).toList.flatMap fun h =>
    (List.range (d h).natAbs).map (factorCall (y h) (d h))

theorem corner_factor_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let d := Shift.part (G := G) j k S
    let D := shortDeltaBound m F.dim Ge v
    let st := stage2 m F.dim Ge (weightBits w) (inputLength b) v
    ∃ t, CallExec (factorCalls y d) t ∧ t ≤ m*D*arithStepCost st.len := by
  intro S d D st
  have hd : ∀ h, (d h).natAbs ≤ D := fun h => short_shift_natAbs_le H h
  obtain ⟨t,r,_,ht⟩ := CallExec.flatMap_bound (univ : Finset (Fin m)).toList
    (fun h => (List.range (d h).natAbs).map (factorCall (y h) (d h)))
    (fun h => (d h).natAbs) (c := arithStepCost st.len) (by
      intro h _
      have hn : 2 ≤ st.len := by dsimp only [st,stage2]; omega
      have hs : inputLength b + D.size + weightBits w + 4 ≤ st.len :=
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_of_lt h.isLt)
          (Nat.succ_pos D))).trans (Nat.le_add_right _ 4)
      have hy := cell_size_le_inputLength H.mode.1 h
      obtain ⟨u,a,ha⟩ := calls_exec (n := st.len)
        ((List.range (d h).natAbs).map (factorCall (y h) (d h))) (by
          intro c hc
          obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hl
          have hw := Nat.size_le_size (hl.le.trans (hd h))
          have hp : 0 ≤ (y h : ℤ) + d h := Shift.part_nonneg (G := G) j k H.feasible S h
          unfold factorCall
          split
          · exact natAdd_bound hn ((size_add_le _ _).trans (by omega))
              ((size_le_self 1).trans (by omega))
          · exact natSub_bound hn (by omega) (by omega) (by omega))
      simp only [List.length_map,List.length_range] at ha
      exact ⟨_,a,by simp,ha⟩)
  rw [sum_map_toList,← unitMoves_card] at ht
  exact ⟨_,r,ht.trans (Nat.mul_le_mul_right _ (unitMoves_bound hd))⟩

def upperOffset (H : ℤ) : ℕ := if 0 ≤ H then 0 else 1

/-- The only input is the signed displacement in register zero. -/
def displacementStore (H : ℤ) : Cmd.Store := fun r => if r = 0 then intBits H else []

/-- Replace the sign by zero and install the two unit denominators and offset. -/
def prepareUpper (neg : Bool) : Cmd :=
  .pop 0 ;; .push 0 false ;; .push 1 true ;; .push 1 false ;;
  .push 2 neg ;; .push 2 false ;; .push 3 true ;; .push 3 false

def upperProgram : Cmd :=
  .branch 0 .skip (prepareUpper false) (prepareUpper true) ;; Fraction.combineProgram true

def upperCallInput (H : ℤ) : ArithCall :=
  ⟨upperProgram,displacementStore H,(natFrac (powerCount H)).store⟩

private theorem prepareUpper_runs (H : ℤ) (neg : Bool) :
    Cmd.Runs (prepareUpper neg) (displacementStore H) 8
      (Fraction.pairInput (natFrac H.natAbs,natFrac (if neg then 1 else 0))) := by
  unfold prepareUpper
  apply Cmd.Runs.congr (Cmd.Runs.pop.seq (Cmd.Runs.push.seq (Cmd.Runs.push.seq
    (Cmd.Runs.push.seq (Cmd.Runs.push.seq (Cmd.Runs.push.seq (Cmd.Runs.push.seq
      Cmd.Runs.push)))))))
  funext r
  rcases r with _|_|_|_|r
  · have hz : |H|.natAbs = H.natAbs := by rw [← Int.natCast_natAbs,Int.natAbs_natCast]
    simp [displacementStore,Fraction.pairInput,Fraction.store,pairStore,natFrac,intBits,hz]
  · change [false,true] = intBits 1
    decide
  · cases neg
    · rfl
    · change [false,true] = intBits 1
      decide
  · change [false,true] = intBits 1
    decide
  · simp [Function.update,displacementStore,Fraction.pairInput,Fraction.store,pairStore]

theorem upperProgram_runs {n : ℕ} {H : ℤ} (hn : 4 ≤ n) (hh : H.natAbs.size ≤ n) :
    Cmd.Runs upperProgram (displacementStore H) (9 + arithStepCost n)
      (natFrac (powerCount H)).store := by
  have prep : Cmd.Runs (.branch 0 .skip (prepareUpper false) (prepareUpper true))
      (displacementStore H) 9 (Fraction.pairInput (natFrac H.natAbs,natFrac (upperOffset H))) := by
    apply Cmd.Runs.branch
    by_cases h : 0 ≤ H
    · have he : ¬ H < 0 := not_lt.mpr h
      simp only [displacementStore,ite_true,intBits,decide_eq_false he,Cmd.select,
        upperOffset,ite_eq_left h]
      exact prepareUpper_runs H false
    · simp only [displacementStore,ite_true,intBits,decide_eq_true (lt_of_not_ge h),Cmd.select,
        upperOffset,ite_eq_right h]
      exact prepareUpper_runs H true
  have ho : upperOffset H ≤ 1 := by unfold upperOffset; split <;> omega
  have he : H.natAbs - upperOffset H = powerCount H := by
    unfold upperOffset powerCount
    split_ifs <;> omega
  have sub := natSub_bound (by omega : 2 ≤ n) hh ((size_le_self _).trans (ho.trans (by omega)))
    (by unfold upperOffset; split <;> omega)
  change Cmd.Runs (Fraction.combineProgram true) _ _ (natFrac (H.natAbs - upperOffset H)).store at sub
  rw [he] at sub
  exact prep.seq sub

theorem upper_result (H : ℤ) :
    (upperCallInput H).output 0 = intBits (powerCount H) := rfl

/-- The least significant digit is zero for both zero and positive even counts.
Only the single digit zero is replaced. -/
def fixZero : Cmd :=
  .branch 1 .skip
    (.pop 1 ;; .branch 1 (.push 1 true) (.push 1 false) (.push 1 false)) .skip

private theorem popDen (b : Bool) (xs : List Bool) :
    Cmd.Runs (.pop 1) (pairStore [] (b::xs)) 1 (pairStore [] xs) := by
  apply Cmd.Runs.pop.congr
  funext r
  by_cases h : r = 1
  · subst r; rfl
  · simp [Function.update,h,pairStore]

private theorem pushDen (b : Bool) (xs : List Bool) :
    Cmd.Runs (.push 1 b) (pairStore [] xs) 1 (pairStore [] (b::xs)) := by
  apply Cmd.Runs.push.congr
  funext r
  by_cases h : r = 1
  · subst r; rfl
  · simp [Function.update,h,pairStore]

theorem fixZero_runs (xs : List Bool) :
    Cmd.Runs fixZero (pairStore [] xs) 4
      (pairStore [] (if xs = [false] then [true] else xs)) := by
  apply Cmd.Runs.branch
  cases xs with
  | nil => exact Cmd.Runs.skip.mono (by decide)
  | cons b xs =>
    cases b with
    | true => exact Cmd.Runs.skip.mono (by decide)
    | false =>
      apply (popDen false xs).seq (T := 2)
      apply Cmd.Runs.branch
      cases xs with
      | nil => exact pushDen true []
      | cons b ys => cases b <;> exact pushDen false _

/-- Input Y is in register one. The output already has the layout of a fraction. -/
def cellInvProgram : Cmd :=
  .pop 1 ;; fixZero ;; .push 1 false ;; .push 0 true ;; .push 0 false

theorem cellInv_runs (Y : ℕ) :
    Cmd.Runs cellInvProgram (pairStore [] (intBits Y)) 8 (cellInv Y).store := by
  have he : (if natBits Y = [false] then [true] else natBits Y) = natBits (max 1 Y) := by
    by_cases hy : Y = 0
    · subst Y; decide
    have hn : natBits Y ≠ [false] := by
      intro h
      have hv := value_natBits Y
      rw [h] at hv
      exact hy hv.symm
    rw [ite_eq_right hn,max_eq_right (by omega)]
  have bits (n : ℕ) : intBits (n : ℤ) = false :: natBits n := by
    simp [intBits]
  have h := fixZero_runs (natBits Y)
  rw [he] at h
  rw [bits]
  unfold cellInvProgram
  apply (popDen false (natBits Y)).seq (T := 7)
  apply h.seq (T := 3)
  apply (pushDen false _).seq (T := 2)
  apply Cmd.Runs.congr (Cmd.Runs.push.seq Cmd.Runs.push)
  funext r
  cases r with
  | zero =>
    change [false,true] = intBits 1
    decide
  | succ r => simp [cellInv,Fraction.store,Function.update,pairStore,← bits]

def cellInvCall (Y : ℕ) : ArithCall :=
  ⟨cellInvProgram,pairStore [] (intBits Y),(cellInv Y).store⟩

def baseInputs (Y : ℕ) (H : ℤ) := [cellInvCall Y,upperCallInput H]

theorem base_outputs (Y : ℕ) (H : ℤ) :
    (cellInvCall Y).output 1 = intBits (max 1 Y : ℕ) ∧
    (upperCallInput H).output 0 = intBits (powerCount H) := ⟨rfl,rfl⟩

theorem baseInputs_exec {Y n : ℕ} {H : ℤ} (hn : 4 ≤ n) (hh : H.natAbs.size ≤ n) :
    ∃ t, CallExec (baseInputs Y H) t ∧ t ≤ 2*arithStepCost n := by
  obtain ⟨s,hs,rs⟩ := cellInv_runs Y
  obtain ⟨u,hu,ru⟩ := upperProgram_runs hn hh
  have := arithStepCost_linear (n := n) (by omega)
  exact ⟨s+(u+0),.cons rs (.cons ru .nil),by omega⟩

def allBaseInputs (Y : Point m) (D : Move m) :=
  (univ : Finset (Fin m)).toList.flatMap (fun h => baseInputs (Y h) (D h))

theorem corner_base_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : Weights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let D := Shift.part (G := G) j k Sᶜ
    let st := stage1 m F.dim Ge (inputLength b) v
    ∃ t, CallExec (allBaseInputs Y D) t ∧ t ≤ 2*m*arithStepCost st.len := by
  intro S Y D st
  have run (is : List (Fin m)) :
      ∃ t, CallExec (is.flatMap (fun h => baseInputs (Y h) (D h))) t ∧
        t ≤ 2*is.length*arithStepCost st.len := by
    induction is with
    | nil => exact ⟨0,.nil,Nat.zero_le _⟩
    | cons h is ih =>
      obtain ⟨s,a,ha⟩ := baseInputs_exec (Y := Y h) (H := D h) (n := st.len)
        (by dsimp only [st,stage1]; omega)
        (corner_cell_sizes H h 0).1
      obtain ⟨t,r,ht⟩ := ih
      refine ⟨_,a.append r,?_⟩
      rw [List.length_cons,Nat.mul_succ,Nat.add_mul]
      omega
  simpa only [length_toList,card_univ,Fintype.card_fin,allBaseInputs] using run univ.toList

private theorem bits_fit {x : Fraction} {n : ℕ} (hx : x.width ≤ n) :
    (intBits x.num).length ≤ n+2 ∧ (intBits x.den).length ≤ n+2 := by
  unfold Fraction.width at hx
  simp only [length_intBits,Int.natAbs_natCast]
  omega

def cutoffFrac (b : ℕ) := signedFrac (-(b : ℤ))

theorem cutoffFrac_value (b : ℕ) : (cutoffFrac b).value = -(b : ℚ) := by
  simp [cutoffFrac,signedFrac,Fraction.value]

def projectCalls (x : Fraction) :=
  let z := natFrac 0
  [diffCall x z,selectCall x z (intBits x.num) (intBits z.num),
    selectCall x z (intBits x.den) (intBits z.den)]

def cutoffCalls (x : Fraction) (b : ℕ) :=
  [diffCall x (cutoffFrac b),selectCall x (cutoffFrac b) [true] [false]]

theorem project_outputs (x : Fraction) :
    let z := natFrac 0
    (selectCall x z (intBits x.num) (intBits z.num)).output 3 = intBits (projectFrac x).num ∧
    (selectCall x z (intBits x.den) (intBits z.den)).output 3 = intBits (projectFrac x).den := by
  intro z
  rw [selectCall_output,selectCall_output,show z.value = 0 by simp [z,natFrac_value]]
  unfold projectFrac
  split <;> exact ⟨rfl,rfl⟩

theorem cutoff_output (x : Fraction) (b : ℕ) :
    (selectCall x (cutoffFrac b) [true] [false]).output 3 = [decide (x.value ≤ -(b : ℚ))] := by
  rw [selectCall_output,cutoffFrac_value]
  split <;> simp_all

theorem expChecks_exec {x : Fraction} {n b : ℕ} (hn : 4 ≤ n)
    (hx : x.width ≤ n) (hb : b ≤ n) :
    ∃ t, CallExec (projectCalls x ++ cutoffCalls (projectFrac x) b) t ∧
      t ≤ 8 * arithStepCost n := by
  let z := natFrac 0
  have hz : z.width ≤ n := (show z.width ≤ 4 by decide).trans hn
  have hp : (projectFrac x).width ≤ n := by
    unfold projectFrac
    split
    · exact hx
    · exact hz
  have hc : (cutoffFrac b).width ≤ n := by
    apply signed_width (by omega)
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact (size_le_self b).trans hb
  obtain ⟨s,hs,rs⟩ := combine_runs true (by omega : 2 ≤ n) hz hx
  obtain ⟨u,hu,ru⟩ := selectCall_runs x z hn (bits_fit hx).1 (bits_fit hz).1
  obtain ⟨v,hv,rv⟩ := selectCall_runs x z hn (bits_fit hx).2 (bits_fit hz).2
  have h : CallExec (projectCalls x) (s+(u+(v+0))) := .cons rs (.cons ru (.cons rv .nil))
  obtain ⟨t,ht,ht'⟩ := select_exec hn hp hc (yes := [true]) (no := [false])
    (by simp) (by simp)
  exact ⟨_,h.append ht,by omega⟩

/-- The cutoff and projection select the arithmetic calls. The comparison
and register setup costs are separate from the Taylor multiplications and additions. -/
def expCalls (x : Fraction) (b : ℕ) : List ArithCall × Fraction :=
  if (projectFrac x).value ≤ -(b : ℚ) then ([],natFrac 0)
  else expHorner (projectFrac x) 0 (Exp.taylorOrder b)

theorem stage8_core_exec {d Ge wB L v T : ℕ} {x : Fraction}
    (hx : x.width ≤ (stage7 m d Ge wB L v T).len) (b : ℕ) :
    let st := stage8 m d Ge wB L v T (Exp.taylorOrder b)
    let out := expCalls x b
    ∃ t, CallExec out.1 t ∧ out.1.length ≤ st.ops ∧ t ≤ 3 * Exp.taylorOrder b * arithStepCost st.len ∧
      out.2.width ≤ st.len ∧ out.2.value = Exp.expApproxProj x.value b := by
  intro st out
  let N := Exp.taylorOrder b
  let R := (stage7 m d Ge wB L v T).len
  have hp : (projectFrac x).width ≤ R := by
    unfold projectFrac
    split
    · exact hx
    · rw [show (natFrac 0).width = 1 by decide]
      dsimp only [R,stage7]
      omega
  have hn : 2 ≤ st.len := by dsimp only [st,stage8]; omega
  have hspace : 1 + N * (R+N+4) ≤ st.len := by
    change 1 + _ ≤ N * (R+N+4) + 8
    omega
  have hw (i : ℕ) (_ : 0 ≤ i) (hi : i < 0+N) :
      (projectFrac x).width + (reciprocalSucc i).width + (natFrac 1).width + 1 ≤ R+N+4 := by
    rw [show (natFrac 1).width = 1 by decide]
    have := reciprocalSucc_width i
    omega
  dsimp only [out,expCalls,Exp.expApproxProj,Exp.expApprox]
  rw [← projectFrac_value]
  split
  · exact ⟨0,.nil,Nat.zero_le _,Nat.zero_le _,
      (show (natFrac 0).width ≤ 2 by decide).trans hn,by simp [natFrac_value]⟩
  · obtain ⟨t,ht,hl,hc,hz⟩ := horner_exec (projectFrac x) reciprocalSucc
      (fun _ => natFrac 1) hn 0 N hw hspace
    have hops : 3*N ≤ st.ops := by change 3*N ≤ 5*N+4; omega
    exact ⟨t,ht,hl.le.trans hops,hc,
      hz.trans hspace,expHorner_value _ _⟩

theorem stage8_exec {d Ge wB L v T : ℕ} {x : Fraction}
    (hx : x.width ≤ (stage7 m d Ge wB L v T).len) (b : ℕ) :
    let st := stage8 m d Ge wB L v T (Exp.taylorOrder b)
    let out := expCalls x b
    ∃ t, CallExec out.1 t ∧ out.1.length ≤ st.ops ∧ t ≤ stageSteps st ∧
      out.2.width ≤ st.len ∧ out.2.value = Exp.expApproxProj x.value b := by
  intro st out
  obtain ⟨t,r,l,h,w,e⟩ := stage8_core_exec hx b
  exact ⟨t,r,l,h.trans (Nat.mul_le_mul_right _ (show 3 * Exp.taylorOrder b ≤ st.ops by
    dsimp only [st,stage8]; omega)),w,e⟩

def checkedExpCalls (x : Fraction) (b : ℕ) :=
  (projectCalls x ++ cutoffCalls (projectFrac x) b) ++ (expCalls x b).1

/-! ### Precision parameters and dyadic factors -/

/-- Doubling from one, with one addition for each new exponent. -/
def doublingCalls : ℕ → List ArithCall
  | 0 => []
  | k+1 => doublingCalls k ++ [natAddCall (2^k) (2^k)]

theorem doubling_last (k : ℕ) :
    (doublingCalls (k+1)).getLast?.map ArithCall.output =
      some (natFrac (2^(k+1))).store := by
  simp [doublingCalls,natAddCall,pow_succ,mul_two]

private theorem dyadic_size (k : ℕ) : (2^k : ℕ).size ≤ k+1 := by
  rw [Nat.size_le,pow_succ]
  have := Nat.two_pow_pos k
  omega

/-! ### Truncation order for the logarithmic series -/

def orderTest (q i : ℕ) :=
  [diffCall (natFrac q) (natFrac (2^i)),selectCall (natFrac q) (natFrac (2^i)) [true] [false]]

theorem order_flag (q i : ℕ) :
    (selectCall (natFrac q) (natFrac (2^i)) [true] [false]).output 3 =
      [decide (Nat.clog 2 (max 1 q) ≤ i)] := by
  simp only [selectCall_output,natFrac_value,Nat.cast_le]
  have hp : 1 ≤ (2 : ℕ)^i := Nat.two_pow_pos i
  simp only [Nat.clog_le_iff_le_pow one_lt_two,max_le_iff,hp,true_and]
  split <;> simp_all

def orderRounds (q : ℕ) : ℕ → List ArithCall
  | 0 => orderTest q 0
  | i+1 => orderRounds q i ++ [natAddCall (2^i) (2^i),natAddCall i 1] ++ orderTest q (i+1)

theorem orderRounds_exec {q n : ℕ} (hn : 4 ≤ n) (hq : q.size ≤ n)
    (i : ℕ) (hi : i+1 ≤ n) :
    ∃ t, CallExec (orderRounds q i) t ∧ t ≤ (5*i+3)*arithStepCost n := by
  have hn' : 2 ≤ n := by omega
  have test (j : ℕ) (hj : j+1 ≤ n) :
      ∃ t, CallExec (orderTest q j) t ∧ t ≤ 3*arithStepCost n :=
    select_exec hn (natFrac_width hn' hq) (natFrac_width hn' ((dyadic_size j).trans hj))
      (yes := [true]) (no := [false]) (by simp) (by simp)
  induction i with
  | zero => exact test 0 hi
  | succ i ih =>
    obtain ⟨t,r,h⟩ := ih (by omega)
    obtain ⟨u,a,ha⟩ := test (i+1) hi
    have hw := (dyadic_size i).trans (by omega : i+1 ≤ n)
    obtain ⟨x,hx,rx⟩ := natAdd_bound hn' hw hw
    obtain ⟨y,hy,ry⟩ := natAdd_bound hn' ((size_le_self i).trans (by omega))
      ((size_le_self 1).trans (by omega))
    have b : CallExec [natAddCall (2^i) (2^i),natAddCall i 1] (x+(y+0)) :=
      .cons rx (.cons ry .nil)
    refine ⟨_,(r.append b).append a,?_⟩
    rw [show 5*(i+1)+3 = (5*i+3)+5 by omega,Nat.add_mul]
    omega

def halfCall (a : ℕ) : ArithCall :=
  let x : Fraction := ⟨a,2,by decide⟩
  ⟨Division.program,x.store,quotientStore x⟩

theorem half_bound {a n : ℕ} (hn : 2 ≤ n) (ha : a.size ≤ n) : CallBound n (halfCall a) := by
  let x : Fraction := ⟨a,2,by decide⟩
  obtain ⟨_,ht,h⟩ := ext08_arith_budget_exists.choose_spec.2.1 x
  have hb : x.bits ≤ 8*n := by
    simp only [x,Fraction.bits,length_intBits,Int.natAbs_natCast]
    have : Nat.size 2 = 2 := by decide
    omega
  exact h.mono (packed_time ht (by omega) hb)

/-- Register 3 holds the unprocessed digits. Registers 0–2 implement the
binary counter, leaving its scratch registers empty after every increment. -/
private def bitCounter (a : ℕ) (xs : List Bool) : Cmd.Store :=
  Multiply.incStore (fun r => if r = 3 then xs else []) (natBits a) [] []

def countLoop : Cmd := .loop 3 (.pop 3 ;; Multiply.incrementMachine)

private theorem countLoop_runs (xs : List Bool) (a n : ℕ) (ha : a + xs.length ≤ n) :
    Cmd.Runs countLoop (bitCounter a xs) (xs.length * (8*n+10)+1)
      (bitCounter (a+xs.length) []) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,add_zero]
    exact Cmd.Runs.done (r := 3) (σ := bitCounter a []) rfl
  | cons b xs ih =>
    have p : Cmd.Runs (.pop 3) (bitCounter a (b :: xs)) 1 (bitCounter a xs) := by
      apply Cmd.Runs.pop.congr
      funext r
      by_cases hr : r = 3
      · subst r; rfl
      · simp only [Function.update_of_ne hr,bitCounter,Multiply.incStore,ite_eq_right hr]
    have inc := Multiply.incrementMachine_runs (fun r => if r = 3 then xs else []) (natBits a)
    rw [increment_natBits] at inc
    have h := Cmd.Runs.again (r := 3) (show bitCounter a (b::xs) 3 ≠ [] from List.cons_ne_nil _ _)
      (p.seq inc) (ih (a+1) (by simp only [List.length_cons] at ha; omega))
    rw [List.length_cons,Nat.succ_mul,show a + (xs.length + 1) = a + 1 + xs.length by omega]
    apply h.mono
    have hb := size_le_self a
    rw [length_natBits]
    simp only [List.length_cons] at ha
    omega

private theorem leadingOne (a : ℕ) (ha : a ≠ 0) :
    ∃ xs, a.bits.reverse = true :: xs := by
  induction a using Nat.binaryRec' with
  | zero => contradiction
  | bit b a h ih =>
    rw [Nat.bits_append_bit _ _ h,List.reverse_cons]
    by_cases h0 : a = 0
    · subst a; rw [h rfl]; exact ⟨[],rfl⟩
    obtain ⟨xs,hx⟩ := ih h0
    exact ⟨xs ++ [b], by rw [hx,List.cons_append]⟩

def countDigits : Cmd := .branch 3 .skip (.pop 3) countLoop

private theorem countDigits_runs {a n : ℕ} (ha : a.size ≤ n) :
    Cmd.Runs countDigits (bitCounter 0 (natBits a).reverse) (a.size * (8*n+10)+2)
      (bitCounter a.size []) := by
  unfold countDigits
  rw [show ∀ j : ℕ, j+2 = (j+1)+1 by intro j; omega]
  apply Cmd.Runs.branch
  by_cases h : a = 0
  · subst a
    simp only [Nat.size_zero,zero_mul,zero_add]
    change Cmd.Runs (.pop 3) (bitCounter 0 [false]) 1 (bitCounter 0 [])
    apply Cmd.Runs.pop.congr
    funext r
    by_cases hr : r = 3
    · subst r; rfl
    · simp only [Function.update_of_ne hr,bitCounter,Multiply.incStore,ite_eq_right hr]
  obtain ⟨xs,hx⟩ := leadingOne a h
  have he : (natBits a).reverse = true :: xs := by simp [natBits,h,hx]
  have hl : (true :: xs).length = a.size := by rw [← hx,List.length_reverse,Nat.size_eq_bits_len]
  rw [he]
  have hh := countLoop_runs (true::xs) 0 n (by rw [hl]; omega)
  rw [hl,zero_add] at hh
  exact hh

def sizeInit : Cmd :=
  (.pop 0 ;; .pop 1 ;; .pop 1) ;; Cmd.drain 0 3 ;; .push 0 false

private theorem sizeInit_runs (a : ℕ) :
    Cmd.Runs sizeInit (natFrac a).store (4*(natBits a).length+5)
      (bitCounter 0 (natBits a).reverse) := by
  have hp : Cmd.Runs (.pop 0 ;; .pop 1 ;; .pop 1) (natFrac a).store 3
      (pairStore (natBits a) []) := by
    apply (Cmd.Runs.pop.seq (Cmd.Runs.pop.seq Cmd.Runs.pop)).congr
    funext r
    rcases r with _|_|r
    · simp [natFrac,Fraction.store,pairStore,intBits]
    · change (intBits 1).tail.tail = []
      decide
    · simp [Function.update,Fraction.store,pairStore]
  have hd := Cmd.drain_runs (a := 0) (b := 3) (by decide) (pairStore (natBits a) [])
  apply ((hp.seq (hd.seq (Cmd.Runs.push (r := 0) (a := false)))).mono ?_).congr
  · funext r
    rcases r with _|_|_|_|r
    · rfl
    · rfl
    · rfl
    · change (natBits a).reverse ++ [] = (natBits a).reverse
      exact List.append_nil _
    · simp [Function.update,pairStore,bitCounter,Multiply.incStore]
  · simp only [pairStore,ite_true]
    omega

/-- Reverse the unsigned part so zero can be recognized from the first digit.
After the loop restore the sign and a unit denominator. -/
def sizeProgram : Cmd :=
  sizeInit ;; countDigits ;; .push 0 false ;; .push 1 true ;; .push 1 false

theorem sizeProgram_runs {a n : ℕ} (hn : 1 ≤ n) (ha : a.size ≤ n) :
    Cmd.Runs sizeProgram (natFrac a).store (a.size*(8*n+10)+4*n+10)
      (natFrac a.size).store := by
  have h := (sizeInit_runs a).seq ((countDigits_runs ha).seq
    ((Cmd.Runs.push (r := 0) (a := false)).seq
      ((Cmd.Runs.push (r := 1) (a := true)).seq (Cmd.Runs.push (r := 1) (a := false)))))
  apply (h.mono ?_).congr
  · funext r
    rcases r with _|_|_|_|r
    · simp [bitCounter,natFrac,Fraction.store,pairStore,intBits]
      apply decide_eq_false
      omega
    · change [false,true] = intBits 1
      decide
    · rfl
    · rfl
    · simp [Function.update,bitCounter,Multiply.incStore,Fraction.store,pairStore]
  · rw [length_natBits]
    omega

private theorem swapPairStore (x y : List Bool) :
    Cmd.graft (Equiv.swap 0 1) (pairStore x y) (fun _ => []) = pairStore y x := by
  funext r
  obtain ⟨r,rfl⟩ := (Equiv.swap (0 : ℕ) 1).surjective r
  rw [Cmd.graft_apply (Equiv.swap _ _).injective]
  rcases r with _|_|r
  · rw [Equiv.swap_apply_left]; rfl
  · rw [Equiv.swap_apply_right]; rfl
  · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [pairStore]

def atLeastOne : Cmd :=
  (.pop 1 ;; .pop 1) ;; cellInvProgram.rename (Equiv.swap 0 1)

private theorem atLeastOne_runs (q : ℕ) :
    Cmd.Runs atLeastOne (natFrac q).store 10 (natFrac (max 1 q)).store := by
  have hp : Cmd.Runs (.pop 1 ;; .pop 1) (natFrac q).store 2 (pairStore (intBits q) []) := by
    apply (Cmd.Runs.pop.seq Cmd.Runs.pop).congr
    funext r
    rcases r with _|_|r
    · rfl
    · change (intBits 1).tail.tail = []
      decide
    · simp [Function.update,Fraction.store,pairStore]
  have h := (cellInv_runs q).rename (Equiv.swap (0 : ℕ) 1).injective (fun _ => [])
  unfold cellInv Fraction.store at h
  rw [swapPairStore,swapPairStore] at h
  exact hp.seq h

def appendOne : Cmd :=
  .push 2 true ;; .push 2 false ;; .push 3 true ;; .push 3 false

private theorem appendOne_runs (q : ℕ) :
    Cmd.Runs appendOne (natFrac q).store 4 (Fraction.pairInput (natFrac q,natFrac 1)) := by
  apply (Cmd.Runs.push.seq (Cmd.Runs.push.seq (Cmd.Runs.push.seq Cmd.Runs.push))).congr
  funext r
  rcases r with _|_|_|_|r
  · rfl
  · rfl
  · change [false,true] = intBits ((1 : ℕ) : ℤ)
    decide
  · change [false,true] = intBits 1
    decide
  · simp [Function.update,Fraction.pairInput,Fraction.store,pairStore]

theorem size_pred_eq_clog (q : ℕ) : (q-1).size = Nat.clog 2 (max 1 q) := by
  have h (i : ℕ) : (q-1).size ≤ i ↔ Nat.clog 2 (max 1 q) ≤ i := by
    rw [Nat.size_le,Nat.clog_le_iff_le_pow one_lt_two]
    have := Nat.two_pow_pos i
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

/-- The guard of the counting loop inspects the remaining digits.
The command has no parameter for either the input or the iteration count. -/
def orderLogProgram : Cmd :=
  atLeastOne ;; appendOne ;; Fraction.combineProgram true ;; sizeProgram

theorem orderLogProgram_runs {q n : ℕ} (hn : 4 ≤ n) (hq : q.size ≤ n) :
    let j := Nat.clog 2 (max 1 q)
    Cmd.Runs orderLogProgram (natFrac q).store ((2*j+3)*arithStepCost n)
      (natFrac j).store := by
  have hs : (max 1 q).size ≤ n := by
    rcases le_total q 1 with h|h
    · rw [max_eq_left h,Nat.size_one]; omega
    · rwa [max_eq_right h]
  have sub : Cmd.Runs (Fraction.combineProgram true)
      (Fraction.pairInput (natFrac (max 1 q),natFrac 1)) (arithStepCost n)
      (natFrac (q-1)).store := by
    have h := natSub_bound (by omega : 2 ≤ n) hs
      (by rw [Nat.size_one]; omega : Nat.size 1 ≤ n) (le_max_left 1 q)
    unfold natSubCall at h
    rw [show max 1 q - 1 = q - 1 by omega] at h
    exact h
  have hc := sizeProgram_runs (by omega : 1 ≤ n)
    ((Nat.size_le_size (Nat.sub_le q 1)).trans hq)
  dsimp only
  rw [← size_pred_eq_clog]
  apply ((atLeastOne_runs q).seq ((appendOne_runs _).seq (sub.seq hc))).mono
  have h := arithStepCost_linear (n := n) (by omega)
  have he := Nat.mul_le_mul_left (q-1).size (show 8*n+10 ≤ 2*arithStepCost n by omega)
  rw [Nat.add_mul,Nat.mul_comm 2 (q-1).size]
  rw [← Nat.mul_assoc] at he
  omega

/-- Keep a live fraction in the first two registers of a caller. -/
def withFraction (x : Fraction) (σ : Cmd.Store) : Cmd.Store :=
  fun r => if r < 2 then x.store r else σ (r-2)

def pastFraction (c : Cmd) : Cmd := c.rename (fun r => 2+r)

theorem pastFraction_runs {c : Cmd} {σ τ : Cmd.Store} {t : ℕ} (x : Fraction)
    (h : Cmd.Runs c σ t τ) :
    Cmd.Runs (pastFraction c) (withFraction x σ) t (withFraction x τ) := by
  have hg (ρ : Cmd.Store) :
      Cmd.graft (fun r => 2+r) ρ x.store = withFraction x ρ := by
    funext r
    rw [graft_block]
    rfl
  have hh := h.rename (f := fun r => 2+r) (fun _ _ => Nat.add_left_cancel) x.store
  rw [hg,hg] at hh
  exact hh

def squareNat : Cmd :=
  (Cmd.copy 0 2 4 ;; .push 3 true ;; .push 3 false) ;; Fraction.mulProgram

private theorem squareNat_runs {v n : ℕ} (hn : 4 ≤ n) (hv : v.size ≤ n) :
    Cmd.Runs squareNat (natFrac v).store (3*arithStepCost n) (natFrac (v^2)).store := by
  have hp : Cmd.Runs (Cmd.copy 0 2 4 ;; .push 3 true ;; .push 3 false) (natFrac v).store
      (9*(intBits v).length+4) (Fraction.pairInput (natFrac v,natFrac v)) := by
    have h := Cmd.copy_runs (a := 0) (b := 2) (t := 4) (by decide) (by decide)
      (by decide) (natFrac v).store rfl
    apply ((h.seq (Cmd.Runs.push.seq Cmd.Runs.push)).mono ?_).congr
    · funext r
      rcases r with _|_|_|_|r
      · rfl
      · rfl
      · change intBits (v : ℤ) ++ [] = intBits (v : ℤ)
        exact List.append_nil _
      · change [false,true] = intBits 1
        decide
      · simp [Function.update,Fraction.pairInput,Fraction.store,pairStore]
    · change 9*(intBits v).length + 2 + (1+1) ≤ 9*(intBits v).length + 4
      omega
  have hm : Cmd.Runs Fraction.mulProgram (Fraction.pairInput (natFrac v,natFrac v))
      (arithStepCost n) (natFrac (v*v)).store := natMul_bound (by omega) hv hv
  rw [sq]
  apply (hp.seq hm).mono
  rw [length_intBits,Int.natAbs_natCast]
  have := arithStepCost_linear (n := n) (by omega)
  omega

def halfNat : Cmd :=
  (.pop 1 ;; .push 1 false ;; .push 1 false) ;; Division.program ;;
    (.pop 1 ;; .pop 1 ;; .push 1 true ;; .push 1 false)

private theorem halfNat_runs {a n : ℕ} (hn : 2 ≤ n) (ha : a.size ≤ n) :
    Cmd.Runs halfNat (natFrac a).store (arithStepCost n + 7) (natFrac (a/2)).store := by
  let x : Fraction := ⟨a,2,by decide⟩
  have pre : Cmd.Runs (.pop 1 ;; .push 1 false ;; .push 1 false) (natFrac a).store 3 x.store := by
    apply (Cmd.Runs.pop.seq (Cmd.Runs.push.seq Cmd.Runs.push)).congr
    funext r
    rcases r with _|_|r
    · rfl
    · change false :: false :: (intBits 1).tail = intBits ((2 : ℕ) : ℤ)
      decide
    · simp [Function.update,Fraction.store,pairStore]
  have div : Cmd.Runs Division.program x.store (arithStepCost n) (quotientStore x) :=
    half_bound hn ha
  have post : Cmd.Runs (.pop 1 ;; .pop 1 ;; .push 1 true ;; .push 1 false)
      (quotientStore x) 4 (natFrac (a/2)).store := by
    apply (Cmd.Runs.pop.seq (Cmd.Runs.pop.seq (Cmd.Runs.push.seq Cmd.Runs.push))).congr
    funext r
    rcases r with _|_|r
    · change intBits ((a : ℤ) / ((2 : ℕ) : ℤ)) = intBits ((a/2 : ℕ) : ℤ)
      rw [Int.natCast_ediv]
    · change false :: true :: (intBits ((a : ℤ) % 2)).tail.tail = intBits 1
      have hr : (a : ℤ) % 2 = 0 ∨ (a : ℤ) % 2 = 1 := by omega
      rcases hr with h|h <;> rw [h] <;> decide
    · simp [Function.update,quotientStore,Fraction.store,pairStore]
  exact (pre.seq (div.seq post)).mono (by omega)

/-- Inputs in order are b, C and v. Each occurs only once. -/
def orderInput (b C v : ℕ) : Cmd.Store :=
  withFraction (natFrac b) (Fraction.pairInput (natFrac C,natFrac v))

/-- Compute the truncation order in one run, including the terminating test
and the movement of intermediate values. -/
def orderProgram : Cmd :=
  pastFraction (pastFraction squareNat ;; Fraction.mulProgram ;; orderLogProgram) ;;
    Fraction.combineProgram false ;; appendOne ;; Fraction.combineProgram false ;; halfNat

theorem orderProgram_runs {b C v n : ℕ} (hv : 1 ≤ v) (hvB : v ≤ b)
    (hn : 4*Series.truncOrder b C v + 4 ≤ n) :
    let T := Series.truncOrder b C v
    Cmd.Runs orderProgram (orderInput b C v) ((10*T+8)*arithStepCost n)
      (natFrac T).store := by
  let q := C*v^2
  let j := Nat.clog 2 (max 1 q)
  let T := Series.truncOrder b C v
  have ht : T = (b+j+1)/2 := max_eq_right (by omega : 1 ≤ (b+j+1)/2)
  have hn4 : 4 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have fit (z : ℕ) (hz : z ≤ n) := (size_le_self z).trans hz
  have hq : q ≤ 2^j := (le_max_right 1 q).trans (Nat.le_pow_clog one_lt_two _)
  have hs : q.size ≤ n := (Nat.size_le_size hq).trans (by rw [Nat.size_pow]; omega)
  have hc : C.size ≤ n := (Nat.size_le_size (Nat.le_mul_of_pos_right C
    (Nat.one_le_pow 2 v hv))).trans hs
  have hv2 : (v^2).size ≤ n := by
    rw [sq]
    exact (size_mul_le v v).trans (by have := size_le_self v; omega)
  have hw := fit v (by omega)
  have sqr := pastFraction_runs (natFrac C) (squareNat_runs hn4 hw)
  have mul : Cmd.Runs Fraction.mulProgram (withFraction (natFrac C) (natFrac (v^2)).store)
      (arithStepCost n) (natFrac q).store := natMul_bound hn2 hc hv2
  have lg := pastFraction_runs (natFrac b) (sqr.seq (mul.seq (orderLogProgram_runs hn4 hs)))
  have add : Cmd.Runs (Fraction.combineProgram false) (withFraction (natFrac b) (natFrac j).store)
      (arithStepCost n) (natFrac (b+j)).store :=
    natAdd_bound hn2 (fit b (by omega)) (fit j (by omega))
  have add1 : Cmd.Runs (Fraction.combineProgram false) (Fraction.pairInput (natFrac (b+j),natFrac 1))
      (arithStepCost n) (natFrac (b+j+1)).store :=
    natAdd_bound hn2 (fit (b+j) (by omega)) (fit 1 (by omega))
  have half := halfNat_runs hn2 (fit (b+j+1) (by omega))
  rw [← ht] at half
  apply (lg.seq (add.seq ((appendOne_runs _).seq (add1.seq half)))).mono
  have hcost := arithStepCost_linear (n := n) (by omega)
  have lim := Nat.mul_le_mul_right (arithStepCost n) (show 2*j+3+8 ≤ 10*T+8 by omega)
  rw [Nat.add_mul] at lim
  change 3*arithStepCost n + (arithStepCost n + (2*j+3)*arithStepCost n) +
    (arithStepCost n + (4 + (arithStepCost n + (arithStepCost n + 7)))) ≤ (10*T+8)*arithStepCost n
  omega

/-- A single call starts from the three operands, with no precomputed loop bound. -/
def orderCalls (b C v : ℕ) : List ArithCall :=
  let j := Nat.clog 2 (max 1 (C*v^2))
  [⟨orderProgram,orderInput b C v,(natFrac ((b+j+1)/2)).store⟩]

theorem order_output (b C v : ℕ) (hb : 2 ≤ b) :
    (orderCalls b C v).getLast?.map (fun c => c.output 0) =
      some (intBits (Series.truncOrder b C v)) := by
  let j := Nat.clog 2 (max 1 (C*v^2))
  have he : Series.truncOrder b C v = (b+j+1)/2 :=
    max_eq_right (by omega : 1 ≤ (b+j+1)/2)
  rw [he]
  rfl

theorem order_exec {b C v n : ℕ} (hv : 1 ≤ v) (hvB : v ≤ b)
    (hn : 4*Series.truncOrder b C v + 4 ≤ n) :
    ∃ t, CallExec (orderCalls b C v) t ∧
      t ≤ (10*Series.truncOrder b C v+8)*arithStepCost n := by
  obtain ⟨t,ht,hr⟩ := orderProgram_runs hv hvB hn
  let j := Nat.clog 2 (max 1 (C*v^2))
  have he : Series.truncOrder b C v = (b+j+1)/2 :=
    max_eq_right (by omega : 1 ≤ (b+j+1)/2)
  rw [he] at hr
  exact ⟨t+0,.cons hr .nil,by simpa using ht⟩

def truncCalls (m d Ge p K : ℕ) :=
  orderCalls (Exp.logPrec p K)
    (Series.C4 m d (Shift.D0 Ge) (Shift.C0 d Ge) (Shift.C2 m d Ge)) (p+K+2)

theorem trunc_output (m d Ge p K : ℕ) :
    (truncCalls m d Ge p K).getLast?.map (fun c => c.output 0) =
      some (intBits (cornerTrunc m d Ge p K)) :=
  order_output _ _ _ (by unfold Exp.logPrec; omega)

theorem trunc_exec (m d Ge wB L p K : ℕ) :
    let T := cornerTrunc m d Ge p K
    let st := stage4 m d Ge wB L (p+K+2) T
    ∃ t, CallExec (truncCalls m d Ge p K) t ∧ t ≤ (10*T+8)*arithStepCost st.len := by
  intro T st
  have hn : 4*T+4 ≤ st.len := by
    have := Nat.mul_le_mul_right (2*T+2) (show 2 ≤ T+2 by omega)
    dsimp only [st,stage4]
    omega
  exact order_exec (b := Exp.logPrec p K) (v := p+K+2)
    (C := Series.C4 m d (Shift.D0 Ge) (Shift.C0 d Ge) (Shift.C2 m d Ge))
    (by omega) (by unfold Exp.logPrec; omega) hn

def seriesSetup (m d Ge p K : ℕ) :=
  let T := cornerTrunc m d Ge p K
  truncCalls m d Ge p K ++ denomCalls 2 T ++ denomCalls 1 T

theorem seriesSetup_exec (m d Ge wB L p K : ℕ) :
    let T := cornerTrunc m d Ge p K
    let st := stage4 m d Ge wB L (p+K+2) T
    ∃ t, CallExec (seriesSetup m d Ge p K) t ∧ t ≤ (12*T+8)*arithStepCost st.len := by
  intro T st
  have hn : 2*T+2 ≤ st.len := by
    have := Nat.mul_le_mul_right (2*T+2) (show 1 ≤ T+2 by omega)
    dsimp only [st,stage4]
    omega
  obtain ⟨s,r,h⟩ := trunc_exec m d Ge wB L p K
  obtain ⟨u,a,ha⟩ := denom_exec (step := 2) (by decide) hn
  obtain ⟨v,b,hb⟩ := denom_exec (step := 1) (by decide) hn
  refine ⟨_,(r.append a).append b,(Nat.add_le_add (Nat.add_le_add h ha) hb).trans ?_⟩
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (show 10*T+8+T+T ≤ 12*T+8 by omega)

theorem doubling_exec {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n) :
    ∃ t, CallExec (doublingCalls k) t ∧ t ≤ k * arithStepCost n := by
  induction k with
  | zero => exact ⟨0,.nil,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨t,r,h⟩ := ih (by omega)
    have hw := (dyadic_size k).trans hk
    obtain ⟨u,hu,ru⟩ := natAdd_bound hn hw hw
    have a : CallExec [natAddCall (2^k) (2^k)] (u+0) := .cons ru .nil
    exact ⟨_,r.append a,by rw [Nat.succ_mul]; omega⟩

def precisionCalls (p K : ℕ) :=
  let b := Exp.logPrec p K
  [natAddCall p K, natAddCall (p+K) 2, natAddCall (p+K) 10,
    natAddCall b 1, natMulCall 8 (b+1), natAddCall p 9, natAddCall p 7]

theorem precision_outputs (p K : ℕ) :
    (precisionCalls p K).map ArithCall.output =
      [p+K,p+K+2,Exp.logPrec p K,Exp.logPrec p K+1,Exp.taylorOrder (Exp.logPrec p K),
        Exp.radPrec p,Exp.gridPrec p].map (fun a => (natFrac a).store) := rfl

def precisionSetup (p K : ℕ) :=
  precisionCalls p K ++ doublingCalls K ++ doublingCalls (Exp.radPrec p)

theorem precision_exec {p K n : ℕ} (hn : p+K+11 ≤ n) :
    ∃ t, CallExec (precisionSetup p K) t ∧
      t ≤ (7+K+Exp.radPrec p)*arithStepCost n := by
  have hn' : 2 ≤ n := by omega
  have fit (a : ℕ) (h : a ≤ n) := (size_le_self a).trans h
  obtain ⟨t,r,h⟩ := calls_exec (n := n) (precisionCalls p K) (by
    intro c hc
    simp only [precisionCalls,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      first | apply natAdd_bound hn' | apply natMul_bound hn'
    all_goals apply fit; (try unfold Exp.logPrec); omega)
  change t ≤ 7*arithStepCost n at h
  obtain ⟨u,a,ha⟩ := doubling_exec hn' K (by omega)
  obtain ⟨s,b,hb⟩ := doubling_exec hn' (Exp.radPrec p) (by unfold Exp.radPrec; omega)
  refine ⟨_,(r.append a).append b,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add h ha) hb

def radiusFrac (p : ℕ) : Fraction := ⟨1,2^Exp.radPrec p,by positivity⟩

theorem dyadic_factors (p K : ℕ) :
    (natFrac (2^K)).value = (2 : ℚ)^K ∧ (natFrac (2^K)).width ≤ K+1 ∧
    (radiusFrac p).value = 1 / 2^Exp.radPrec p ∧ (radiusFrac p).width ≤ Exp.radPrec p+1 := by
  refine ⟨by simp [natFrac_value],?_,by simp [radiusFrac,Fraction.value],?_⟩
  · simp only [natFrac,Fraction.width,Int.natAbs_natCast]
    exact max_le (dyadic_size K) ((size_le_self 1).trans (by omega))
  · exact max_le ((show (1 : ℤ).natAbs.size ≤ 1 by decide).trans (by omega))
      (dyadic_size _)

theorem stage8_checked_exec {d Ge wB L v T : ℕ} {x : Fraction}
    (hx : x.width ≤ (stage7 m d Ge wB L v T).len) (b : ℕ) :
    let st := stage8 m d Ge wB L v T (Exp.taylorOrder b)
    let out := expCalls x b
    ∃ t, CallExec (checkedExpCalls x b) t ∧ t ≤ stageSteps st ∧
      out.2.width ≤ st.len ∧ out.2.value = Exp.expApproxProj x.value b := by
  intro st out
  let N := Exp.taylorOrder b
  let R := (stage7 m d Ge wB L v T).len
  have hN : b + 8 ≤ N := by unfold N Exp.taylorOrder; omega
  have hs : R + N + 4 ≤ st.len := by
    change _ ≤ N * (R + N + 4) + 8
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < N)).trans (by omega)
  change x.width ≤ R at hx
  obtain ⟨u,ru,hu⟩ := expChecks_exec (b := b) (n := st.len) (x := x)
    (by omega) (by omega) (by omega)
  obtain ⟨t,r,_,h,w,e⟩ := stage8_core_exec hx b
  refine ⟨_,ru.append r,(Nat.add_le_add hu h).trans ?_,w,e⟩
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (show 8 + 3*N ≤ 5*N+4 by omega)

theorem stage8_precision_exec {d Ge wB L v T p K : ℕ} {x : Fraction}
    (hx : x.width ≤ (stage7 m d Ge wB L v T).len) :
    let b := Exp.logPrec p K
    let st := stage8 m d Ge wB L v T (Exp.taylorOrder b)
    let out := expCalls x b
    ∃ s t, CallExec (precisionSetup p K) s ∧ CallExec (checkedExpCalls x b) t ∧
      s+t ≤ stageSteps st ∧ out.2.width ≤ st.len ∧
      out.2.value = Exp.expApproxProj x.value b := by
  intro b st out
  let N := Exp.taylorOrder b
  let R := (stage7 m d Ge wB L v T).len
  have hN : N = 8*(p+K+10+1) := rfl
  have hs : R + N + 4 ≤ st.len := by
    change _ ≤ N * (R + N + 4) + 8
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < N)).trans (by omega)
  change x.width ≤ R at hx
  obtain ⟨s,rs,hs'⟩ := precision_exec (p := p) (K := K) (n := st.len) (by omega)
  obtain ⟨u,ru,hu⟩ := expChecks_exec (b := b) (n := st.len) (x := x)
    (by omega) (by omega) (by unfold b Exp.logPrec; omega)
  obtain ⟨t,r,_,h,w,e⟩ := stage8_core_exec hx b
  refine ⟨_,_,rs,ru.append r,(Nat.add_le_add hs' (Nat.add_le_add hu h)).trans ?_,w,e⟩
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (show 7+K+Exp.radPrec p+(8+3*N) ≤ 5*N+4 by
    unfold Exp.radPrec; omega)

def expSetup (p K : ℕ) :=
  precisionSetup p K ++ denomCalls 1 (Exp.taylorOrder (Exp.logPrec p K))

theorem stage8_coeff_exec {d Ge wB L v T p K : ℕ} {x : Fraction}
    (hx : x.width ≤ (stage7 m d Ge wB L v T).len) :
    let b := Exp.logPrec p K
    let st := stage8 m d Ge wB L v T (Exp.taylorOrder b)
    let out := expCalls x b
    ∃ s t, CallExec (expSetup p K) s ∧ CallExec (checkedExpCalls x b) t ∧
      s+t ≤ stageSteps st ∧ out.2.width ≤ st.len ∧
      out.2.value = Exp.expApproxProj x.value b := by
  intro b st out
  let N := Exp.taylorOrder b
  let R := (stage7 m d Ge wB L v T).len
  have hN : N = 8*(p+K+10+1) := rfl
  have hs : R + N + 4 ≤ st.len := by
    change _ ≤ N * (R + N + 4) + 8
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < N)).trans (by omega)
  change x.width ≤ R at hx
  obtain ⟨s,rs,hs'⟩ := precision_exec (p := p) (K := K) (n := st.len) (by omega)
  obtain ⟨u,ru,hu⟩ := expChecks_exec (b := b) (n := st.len) (x := x)
    (by omega) (by omega) (by unfold b Exp.logPrec; omega)
  obtain ⟨t,r,_,h,w,e⟩ := stage8_core_exec hx b
  have hn : 2*N+2 ≤ st.len := by
    have hm := Nat.mul_le_mul_left N (show 2 ≤ R+N+4 by omega)
    change _ ≤ N*(R+N+4)+8
    omega
  obtain ⟨_,rd,hd⟩ := denom_exec (step := 1) (by decide) hn
  refine ⟨_,_,rs.append rd,ru.append r,
    (Nat.add_le_add (Nat.add_le_add hs' hd) (Nat.add_le_add hu h)).trans ?_,w,e⟩
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (show 7+K+Exp.radPrec p+N+(8+3*N) ≤ 5*N+4 by
    unfold Exp.radPrec; omega)

end ArithmeticRuns

theorem Fits.expApproxProj {d Ge wB L v T : ℕ} {q : ℚ}
    (h : Fits q (stage7 m d Ge wB L v T).len) (b : ℕ) :
    Fits (Exp.expApproxProj q b) (stage8 m d Ge wB L v T (Exp.taylorOrder b)).len := by
  obtain ⟨x,he,hx⟩ := h.fraction
  obtain ⟨_,_,_,_,hw,hv⟩ := stage8_exec hx b
  rw [he] at hv
  let z := (expCalls x b).2
  exact ⟨z.num,z.den,z.positive,hv.symm,(max_le_iff.mp hw).1,(max_le_iff.mp hw).2⟩

theorem Fits.mul {q p : ℚ} {r s : ℕ} (hq : Fits q r) (hp : Fits p s) :
    Fits (q * p) (r + s) := by
  obtain ⟨a,b,hb,rfl,ha,hb'⟩ := hq
  obtain ⟨c,d,hd,rfl,hc,hd'⟩ := hp
  refine ⟨a*c,b*d,Nat.mul_pos hb hd,?_,?_,(size_mul_le b d).trans (Nat.add_le_add hb' hd')⟩
  · push_cast
    rw [div_mul_div_comm]
  · rw [Int.natAbs_mul]
    exact (size_mul_le _ _).trans (Nat.add_le_add ha hc)

theorem Fits.prod {ι : Type*} (I : Finset ι) (f : ι → ℚ) {r : ℕ}
    (hf : ∀ i ∈ I, Fits (f i) r) :
    Fits (∏ i ∈ I, f i) (I.card * r + 1) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, zero_mul, zero_add]
    exact ⟨1,1,by decide,by simp,by decide,by decide⟩
  | @insert i I hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    exact ((hf i (by simp)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))).mono
      (by rw [Nat.add_mul]; omega)

theorem shortProduct_fits {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge v : ℕ} {j : Fin G.count} {k : Point F.dim}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) v) :
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    Fits (shortProduct (G := G) w y j k S)
      (stage2 m F.dim Ge (weightBits w) (inputLength b) v).len := by
  intro S
  let z := (shortCalls w y (Shift.part (G := G) j k S)).2
  obtain ⟨_,_,_,_,hz,he⟩ := corner_stage2_exec (w := w) H
  exact ⟨z.num,z.den,z.positive,he.symm,(max_le_iff.mp hz).1,(max_le_iff.mp hz).2⟩

theorem Fits.powTwo (k : ℕ) : Fits (2^k) (k+1) := by
  refine ⟨((2^k : ℕ) : ℤ),1,by decide,by simp,?_,?_⟩
  · rw [Int.natAbs_natCast, Nat.size_le, pow_succ]
    have := Nat.two_pow_pos k
    omega
  · exact (show Nat.size 1 ≤ 1 by decide).trans (by omega)

/-- Moving the grid multiplier inside the radius term leaves exactly 1/4. -/
theorem Fits.roundInputs {P : ℚ} {r : ℕ} (hp : Fits P r) (p : ℕ) :
    Fits ((P - 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) (r + Exp.gridPrec p + 5) ∧
    Fits ((P + 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) (r + Exp.gridPrec p + 5) := by
  have he : (1 / 2 ^ Exp.radPrec p : ℚ) * 2 ^ Exp.gridPrec p = 1/4 := by
    rw [show Exp.radPrec p = Exp.gridPrec p + 2 by rfl, pow_add]
    field_simp
    ring
  have hn : Fits (-(1/4)) 3 := ⟨-1,4,by decide,by norm_num,by decide,by decide⟩
  have hu : Fits (1/4) 3 := ⟨1,4,by decide,by norm_num,by decide,by decide⟩
  have h := hp.mul (Fits.powTwo (Exp.gridPrec p))
  rw [sub_mul, add_mul, he, sub_eq_add_neg]
  exact ⟨(h.add hn).mono (by omega), (h.add hu).mono (by omega)⟩

theorem corner_round_inputs {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let v := p + K + 2
    let T := Series.truncOrder (Exp.logPrec p K)
      (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let P := Exp.scaledApprox p K (shortProduct (G := G) w y j k S)
      (logSeriesApprox (G := G) w y Ge j k p K)
    let r := (stage9 m F.dim Ge (weightBits w) (inputLength b) v T
      (Exp.taylorOrder (Exp.logPrec p K)) p).len
    Fits ((P - 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) r ∧
    Fits ((P + 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) r := by
  intro v T S P r
  have hs := shortProduct_fits (w := w) H
  have hl := logSeriesApprox_fits (w := w) (p := p) (K := K) H
  have he := hl.expApproxProj (Exp.logPrec p K)
  have h := (((Fits.powTwo K).mul hs).mul he).roundInputs p
  refine ⟨h.1.mono ?_, h.2.mono ?_⟩ <;> dsimp only [r,stage9,T,v] <;> omega

theorem Fits.round_size {q : ℚ} {r : ℕ} (h : Fits q r) :
    ⌊q⌋.natAbs.size ≤ r ∧ ⌈q⌉.natAbs.size ≤ r := by
  obtain ⟨a,b,hb,rfl,ha,_⟩ := h
  have hu : |(a : ℚ) / b| ≤ (a.natAbs : ℚ) := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) b)]
    have he : (a.natAbs : ℚ) = |(a : ℚ)| := by simp
    rw [he]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hb)
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have h1 := Int.floor_mono hl
  have h2 := Int.ceil_mono hr
  have h3 := Int.floor_le_ceil ((a : ℚ) / b)
  simp only [Int.floor_neg, Int.ceil_natCast] at h1 h2
  exact ⟨(Nat.size_le_size (show ⌊(a : ℚ) / b⌋.natAbs ≤ a.natAbs by omega)).trans ha,
    (Nat.size_le_size (show ⌈(a : ℚ) / b⌉.natAbs ≤ a.natAbs by omega)).trans ha⟩

theorem enclose_fits {P : ℚ} {p r : ℕ} (hg : Exp.gridPrec p + 1 ≤ r)
    (hl : Fits ((P - 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) r)
    (hu : Fits ((P + 1 / 2 ^ Exp.radPrec p) * 2 ^ Exp.gridPrec p) r) :
    Fits (Exp.enclose P p).1 r ∧ Fits (Exp.enclose P p).2 r := by
  have hd : (2 ^ Exp.gridPrec p : ℕ).size ≤ r := by
    apply le_trans _ hg
    rw [Nat.size_le, pow_succ]
    have := Nat.two_pow_pos (Exp.gridPrec p)
    omega
  have hdiv (a : ℤ) (ha : a.natAbs.size ≤ r) :
      Fits ((a : ℚ) / 2 ^ Exp.gridPrec p) r :=
    ⟨a,2 ^ Exp.gridPrec p,by positivity,by push_cast; rfl,ha,hd⟩
  dsimp only [Exp.enclose,Exp.clipUnit,Exp.roundOutward]
  constructor
  · rcases max_choice (0 : ℚ) (Exp.floorDyadic (P - 1 / 2 ^ Exp.radPrec p) (Exp.gridPrec p))
      with h | h
    · rw [h]
      exact Fits.zero.mono (by omega)
    · rw [h]
      exact hdiv _ hl.round_size.1
  · rcases min_choice (1 : ℚ) (Exp.ceilDyadic (P + 1 / 2 ^ Exp.radPrec p) (Exp.gridPrec p))
      with h | h
    · rw [h]
      exact (show Fits 1 1 from ⟨1,1,by decide,by simp,by decide,by decide⟩).mono (by omega)
    · rw [h]
      exact hdiv _ hu.round_size.2

theorem cornerInterval_fits {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let v := p + K + 2
    let T := Series.truncOrder (Exp.logPrec p K)
      (Series.C4 m F.dim (Shift.D0 Ge) (Shift.C0 F.dim Ge) (Shift.C2 m F.dim Ge)) v
    let r := (stage9 m F.dim Ge (weightBits w) (inputLength b) v T
      (Exp.taylorOrder (Exp.logPrec p K)) p).len
    let I := cornerInterval (G := G) w y Ge j k p K
    Fits I.1 r ∧ Fits I.2 r := by
  intro v T r I
  have h := corner_round_inputs (w := w) (p := p) (K := K) H
  dsimp only [I,cornerInterval]
  rw [ite_eq_left H.feasible]
  exact enclose_fits (by dsimp only [r,stage9]; omega) h.1 h.2

section ArithmeticRuns
open Division

def lowerCall (l : ℤ) :=
  selectCall (signedFrac 0) (signedFrac l) (intBits l) (intBits 0)

def upperCall (h D : ℤ) :=
  selectCall (signedFrac h) (signedFrac D) (intBits h) (intBits D)

def clipCalls (l h : ℤ) (g : ℕ) :=
  let D := (2 : ℤ)^g
  [diffCall (signedFrac 0) (signedFrac l),lowerCall l] ++
    [diffCall (signedFrac h) (signedFrac D),upperCall h D]

theorem clip_outputs (l h D : ℤ) :
    (lowerCall l).output 3 = intBits (max 0 l) ∧
    (upperCall h D).output 3 = intBits (min h D) := by
  unfold lowerCall upperCall
  rw [selectCall_output,selectCall_output]
  simp only [signedFrac,Fraction.value,Nat.cast_one,div_one,Int.cast_le]
  constructor
  · split
    · rw [max_eq_right ‹_›]
    · rw [max_eq_left (le_of_not_ge ‹_›)]
  · split
    · rw [min_eq_left ‹_›]
    · rw [min_eq_right (le_of_not_ge ‹_›)]

theorem clip_value (l h : ℤ) (g : ℕ) :
    Exp.clipUnit ((l : ℚ)/2^g) ((h : ℚ)/2^g) =
      (((max 0 l : ℤ) : ℚ)/2^g,((min h (2^g) : ℤ) : ℚ)/2^g) := by
  have hp : (0 : ℚ) < 2^g := by positivity
  unfold Exp.clipUnit
  push_cast
  rw [← max_div_div_right hp.le,← min_div_div_right hp.le,zero_div,div_self hp.ne',min_comm]

theorem clip_exec {l h : ℤ} {g n : ℕ} (hn : 4 ≤ n) (hg : g+1 ≤ n)
    (hl : l.natAbs.size ≤ n) (hh : h.natAbs.size ≤ n) :
    ∃ t, CallExec (clipCalls l h g) t ∧ t ≤ 6 * arithStepCost n := by
  let D := (2 : ℤ)^g
  have hd : D.natAbs.size ≤ n := by
    unfold D
    rw [Int.natAbs_pow]
    change (2^g : ℕ).size ≤ n
    apply le_trans _ hg
    rw [Nat.size_le,pow_succ]
    have := Nat.two_pow_pos g
    omega
  have hn' : 2 ≤ n := by omega
  have wz := signed_width hn' (a := 0) ((show (0 : ℤ).natAbs.size ≤ 2 by decide).trans hn')
  have wl := signed_width hn' hl
  have wh := signed_width hn' hh
  have wd := signed_width hn' hd
  obtain ⟨t,r,ht⟩ := select_exec hn wz wl (bits_fit wl).1 (bits_fit wz).1
  obtain ⟨s,q,hs⟩ := select_exec hn wh wd (bits_fit wh).1 (bits_fit wd).1
  exact ⟨_,r.append q,by omega⟩

/-- The multiplication results are the next operands, and the two sums feed the grids. -/
def finalCalls (u x e a : Fraction) (g : ℕ) (lo hi : Cmd.Store) : List ArithCall :=
  let z := u.mul x
  let P := z.mul e
  [⟨Fraction.mulProgram, Fraction.pairInput (u,x), z.store⟩,
   ⟨Fraction.mulProgram, Fraction.pairInput (z,e), P.store⟩,
   ⟨Fraction.combineProgram true, Fraction.pairInput (P,a), (P.sub a).store⟩,
   ⟨Fraction.combineProgram false, Fraction.pairInput (P,a), (P.add a).store⟩,
   ⟨Fraction.gridProgram false, gridStore (P.sub a) g, lo⟩,
   ⟨Fraction.gridProgram true, gridStore (P.add a) g, hi⟩]

theorem finalCalls_exec {u x e a : Fraction} {g n : ℕ} (hn : 2 ≤ n) (hg : g ≤ n)
    (hw : u.width + x.width + e.width + a.width + 1 ≤ n) :
    let P := u.value * x.value * e.value
    ∃ lo hi t, CallExec (finalCalls u x e a g lo hi) t ∧ t ≤ 6 * arithStepCost n ∧
      lo 24 = intBits ⌊(P - a.value) * 2^g⌋ ∧ hi 24 = intBits ⌈(P + a.value) * 2^g⌉ ∧
      lo 3 = intBits ((2 : ℤ)^g) ∧ hi 3 = intBits ((2 : ℤ)^g) := by
  intro P
  let z := u.mul x
  let q := z.mul e
  have hz : z.width ≤ u.width + x.width := Fraction.mul_width _ _
  have hq : q.width ≤ z.width + e.width := Fraction.mul_width _ _
  have hs := Fraction.sub_width q a
  have ha := Fraction.add_width q a
  obtain ⟨t1,h1,r1⟩ := mul_runs (x := u) (y := x) hn (by omega) (by omega)
  obtain ⟨t2,h2,r2⟩ := mul_runs (x := z) (y := e) hn (by omega) (by omega)
  obtain ⟨t3,h3,r3⟩ := combine_runs true (x := q) (y := a) hn (by omega) (by omega)
  obtain ⟨t4,h4,r4⟩ := combine_runs false (x := q) (y := a) hn (by omega) (by omega)
  obtain ⟨lo,⟨t5,h5,r5⟩,hl,dl⟩ := grid_runs false (x := q.sub a) hn (by omega) hg
  obtain ⟨hi,⟨t6,h6,r6⟩,hu,du⟩ := grid_runs true (x := q.add a) hn (by omega) hg
  refine ⟨lo,hi,t1+(t2+(t3+(t4+(t5+(t6+0))))),?_,by omega,?_,?_,dl,du⟩
  · exact .cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons r5 (.cons r6 .nil)))))
  · simpa only [q,z,P,Fraction.sub_value,Fraction.mul_value,Bool.false_eq_true,ite_false] using hl
  · simpa only [q,z,P,Fraction.add_value,Fraction.mul_value,ite_true] using hu

/-- Six actual EXT-08 executions for a feasible corner. The two output pairs
encode the endpoints before clipping. The cost excludes preparing the stores. -/
theorem corner_stage9_exec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ} {j : Fin G.count} {k : Point F.dim} {p K : ℕ}
    (H : Shift.Hyp (G := G) w.toReal j k y Ge (Shift.Bstar m F.dim Ge) (p + K + 2)) :
    let v := p + K + 2
    let T := cornerTrunc m F.dim Ge p K
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Ps := shortProduct (G := G) w y j k S
    let L := logSeriesApprox (G := G) w y Ge j k p K
    let st := stage9 m F.dim Ge (weightBits w) (inputLength b) v T
      (Exp.taylorOrder (Exp.logPrec p K)) p
    let g := Exp.gridPrec p
    ∃ (u x e a : Fraction) (lo hi : Cmd.Store) (t : ℕ) (l h : ℤ),
      u.value = 2^K ∧ x.value = Ps ∧ e.value = Exp.expApproxProj L (Exp.logPrec p K) ∧
      a.value = 1 / 2 ^ Exp.radPrec p ∧
      CallExec (finalCalls u x e a g lo hi) t ∧ t ≤ stageSteps st ∧
      lo 24 = intBits l ∧ hi 24 = intBits h ∧
      lo 3 = intBits ((2 : ℤ)^g) ∧ hi 3 = intBits ((2 : ℤ)^g) ∧
      cornerInterval (G := G) w y Ge j k p K =
        Exp.clipUnit ((l : ℚ) / 2^g) ((h : ℚ) / 2^g) := by
  intro v T S Ps L st g
  obtain ⟨u,hu,wu⟩ := (Fits.powTwo K).fraction
  obtain ⟨x,hx,wx⟩ := (shortProduct_fits (w := w) H).fraction
  obtain ⟨_,_,acc,_,_,_,_,hacc,hval⟩ := corner_stage7_exec (w := w) (p := p) (K := K) H
  let e := (expCalls acc (Exp.logPrec p K)).2
  obtain ⟨_,_,_,_,we,he⟩ := stage8_exec hacc (Exp.logPrec p K)
  rw [hval] at he
  change e.width ≤ _ at we
  have rad : Fits (1 / 2 ^ Exp.radPrec p) (Exp.radPrec p + 1) := by
    refine ⟨1,2 ^ Exp.radPrec p,by positivity,by simp,?_,?_⟩
    · exact (show (1 : ℤ).natAbs.size ≤ 1 by decide).trans (by omega)
    · rw [Nat.size_le,pow_succ]
      have := Nat.two_pow_pos (Exp.radPrec p)
      omega
  obtain ⟨a,ha,wa⟩ := rad.fraction
  have hw : u.width + x.width + e.width + a.width + 1 ≤ st.len := by
    dsimp only [st,stage9,T,cornerTrunc,v,Exp.gridPrec]
    unfold Exp.radPrec at wa
    omega
  have hn : 2 ≤ st.len := by dsimp only [st,stage9]; omega
  have hg : g ≤ st.len := by dsimp only [st,stage9,g]; omega
  obtain ⟨lo,hi,t,hr,ht,ho,hp,dl,du⟩ := finalCalls_exec hn hg hw
  rw [hu,hx,he,ha] at ho hp
  refine ⟨u,x,e,a,lo,hi,t,_,_,hu,hx,he,ha,hr,ht.trans ?_,ho,hp,dl,du,?_⟩
  · exact Nat.mul_le_mul_right _ (show 6 ≤ st.ops by dsimp only [st,stage9]; decide)
  · rw [cornerInterval,ite_eq_left H.feasible]
    rfl

/-! ### Combined cost of the separately prepared calls -/

/-- An ordered list of EXT-08 invocations and the stage-1 sign test.
The budget counts the instructions inside each invocation. -/
def CallsWithin (cs : List ArithCall) (budget : ℕ) : Prop :=
  ∃ t, CallExec cs t ∧ t ≤ budget

theorem CallsWithin.append {xs ys : List ArithCall} {u v : ℕ}
    (hx : CallsWithin xs u) (hy : CallsWithin ys v) : CallsWithin (xs ++ ys) (u+v) := by
  obtain ⟨s,hs,h1⟩ := hx
  obtain ⟨t,ht,h2⟩ := hy
  exact ⟨_,hs.append ht,Nat.add_le_add h1 h2⟩

theorem CallExec.within {cs : List ArithCall} {t u : ℕ}
    (h : CallExec cs t) (ht : t ≤ u) : CallsWithin cs u := ⟨_,h,ht⟩

/-- From the support test through the clipped grid endpoints. The register layout for
each individual call is part of the trace. Moving data between calls
and controlling the loops are excluded. -/
def CornerCalls {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (Ge : ℕ) (j : Fin G.count) (k : Point F.dim)
    (p K budget : ℕ) : Prop :=
  let first := supportCalls (G := G) y j k
  let x := shifted (G := G) y j k
  let result := cornerInterval (G := G) w y Ge j k p K
  if ∀ h, 0 ≤ x h then
    let v := p+K+2
    let T := cornerTrunc m F.dim Ge p K
    let S := Shift.shortSet (G := G) j y (Shift.Bstar m F.dim Ge) v
    let Y := Shift.base (G := G) j k y S
    let D := Shift.part (G := G) j k Sᶜ
    let short := shortCalls w y (Shift.part (G := G) j k S)
    let cells := (univ : Finset (Fin m)).toList
    let dirs := Sᶜ.toList
    let firstSix := (first ++ expSetup p K) ++ (classifyCalls y (G.ray j) (Shift.Bstar m F.dim Ge) v ++
      (displacementCalls (G := G) y j k S ++ allBaseInputs Y D) ++
      (factorCalls y (Shift.part (G := G) j k S) ++ short.1)) ++
      dirs.flatMap (fun i => directionCalls w Y (G.ray j i)) ++
      (seriesSetup m F.dim Ge p K ++
        dirs.flatMap (fun i => (seriesCalls (seriesInput w Y (G.ray j i)) (k i) T).1)) ++
      cells.flatMap (fun h => powerCalls (powerCount (D h)) T) ++
      cells.flatMap (fun h => cellNumerators (D h) T ++ (cellCalls (Y h) (D h) 0 T).1)
    let terms := Sᶜ.val.map (fun i => (k i : ℚ) *
        Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (G.ray j i))) T) +
        (univ : Finset (Fin m)).val.map (fun h => Series.cellCorrSeriesQ (Y h) (D h) T)
    let g := Exp.gridPrec p
    ∃ (cs : List ArithCall) (acc u a : Fraction) (lo hi : Cmd.Store) (l h : ℤ),
      let e := expCalls acc (Exp.logPrec p K)
      AddTrace (stage7 m F.dim Ge (weightBits w) (inputLength b) v T).len
        terms ⟨0,1,by decide⟩ cs acc ∧
      acc.value = logSeriesApprox (G := G) w y Ge j k p K ∧
      u = natFrac (2^K) ∧ a = radiusFrac p ∧
      u.value = 2^K ∧ a.value = 1 / 2^Exp.radPrec p ∧
      CallsWithin (firstSix ++ cs ++ checkedExpCalls acc (Exp.logPrec p K) ++
        (finalCalls u short.2 e.2 a g lo hi ++ clipCalls l h g)) budget ∧
      lo 24 = intBits l ∧ hi 24 = intBits h ∧
      lo 3 = intBits ((2 : ℤ)^g) ∧ hi 3 = intBits ((2 : ℤ)^g) ∧
      ((lowerCall l).output 3 = intBits (max 0 l) ∧
       (upperCall h (2^g)).output 3 = intBits (min h (2^g))) ∧
      result = (((max 0 l : ℤ) : ℚ)/2^g,((min h (2^g) : ℤ) : ℚ)/2^g)
  else
    CallsWithin first budget ∧ (signCall x).output 0 = [false] ∧ result = (0,0)

private theorem charge_precision {a b c d e f g s t z : ℕ}
    (hz : z ≤ a+s+b+c+d+e+f) (ht : s+t ≤ g) :
    z+t ≤ a+b+c+d+e+f+g := by omega

theorem corner_calls_within {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    {w : RatWeights m} {y : Point m} {Ge : ℕ}
    (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) (hy : IsMode A w.toReal b y)
    (c : Corner (Ray.widths G w.toReal y Ge)) :
    CornerCalls (G := G) w y Ge c.j c.k c.p c.K
      (cornerSteps (G := G) w y Ge c.j c.k c.p c.K) := by
  obtain ⟨t1,r1,_,h1,_,hsign⟩ := corner_stage1_reserved hy hG c
  dsimp only [CornerCalls,cornerSteps]
  by_cases hf : ∀ h, 0 ≤ shifted (G := G) y c.j c.k h
  · rw [ite_eq_left hf,ite_eq_left hf]
    let v := c.p+c.K+2
    let T := cornerTrunc m F.dim Ge c.p c.K
    let S := Shift.shortSet (G := G) c.j y (Shift.Bstar m F.dim Ge) v
    let blocks := fun i => c.k i / (Ray.widths G w.toReal y Ge).n c.j i
    have hk : ∀ i, c.k i < (Ray.widths G w.toReal y Ge).n c.j i * (blocks i+1) :=
      fun i => Nat.lt_mul_div_succ _ (by simp [Widths.n])
    have hv : ∑ i, blocks i + 1 ≤ v := by
      have : ∑ i, blocks i = c.K := rfl
      dsimp only [v]
      omega
    have H : Shift.Hyp (G := G) w.toReal c.j c.k y Ge (Shift.Bstar m F.dim Ge) v :=
      ⟨hy,hG c.j,le_rfl,by dsimp only [v]; omega,
        Shift.size_of_block w.toReal c.j c.k hy Ge blocks hk hv,hf⟩
    obtain ⟨td,rd,_,hd⟩ := corner_displacement_exec hy hG c S
    obtain ⟨t2,r2,_,h2,wx,hx⟩ := corner_stage2_reserved (w := w) H
    obtain ⟨tc,rclass,hclass⟩ := corner_classify_exec (w := w) H
    obtain ⟨tf,rf,hfactors⟩ := corner_factor_exec (w := w) H
    obtain ⟨tb,rb,hbase⟩ := corner_base_exec H
    have hprep := Nat.add_le_add hclass hfactors
    rw [← Nat.add_mul] at hprep
    have time2 := (Nat.add_le_add (le_refl t2) hprep).trans h2
    have hinit := Nat.add_le_add hd hbase
    rw [← Nat.add_mul] at hinit
    have time1 := (Nat.add_le_add (le_refl t1) hinit).trans h1
    have time12 := Nat.add_le_add time1 time2
    rw [show t1+(td+tb)+(t2+(tc+tf)) = t1+(tc+(td+tb)+(tf+t2)) by omega] at time12
    obtain ⟨_,r3,_,_,h3⟩ := (corner_stage3_exec (w := w) H).2
    obtain ⟨t4,r4,_,_,h4⟩ := (corner_stage4_reserved (w := w) H T).2
    obtain ⟨_,rt,ht⟩ := seriesSetup_exec m F.dim Ge (weightBits w) (inputLength b) c.p c.K
    have stageFour := (rt.append r4).within ((Nat.add_le_add ht (le_refl t4)).trans h4)
    obtain ⟨_,r5,_,_,h5⟩ := corner_stage5_exec H T
    obtain ⟨_,r6,_,_,h6⟩ := (corner_stage6_coeff_exec H T).2
    obtain ⟨cs,_,acc,trace,r7,_,h7,wa,ha⟩ :=
      corner_stage7_exec (w := w) (p := c.p) (K := c.K) H
    obtain ⟨ts,t8,rs,r8,h8,we,he⟩ := stage8_coeff_exec (p := c.p) (K := c.K) wa
    have ht12 := Nat.add_le_add time12 (le_refl ts)
    rw [show t1+(tc+(td+tb)+(tf+t2))+ts = t1+ts+(tc+(td+tb)+(tf+t2)) by omega] at ht12
    have firstTwo := ((r1.append rs).append ((rclass.append (rd.append rb)).append (rf.append r2))).within ht12
    rw [ha] at he
    let x := (shortCalls w y (Shift.part (G := G) c.j c.k S)).2
    let e := (expCalls acc (Exp.logPrec c.p c.K)).2
    change x.width ≤ _ at wx
    dsimp only [v] at wx
    change e.width ≤ _ at we
    let u := natFrac (2^c.K)
    let a := radiusFrac c.p
    obtain ⟨hu,wu,hr,wr⟩ := dyadic_factors c.p c.K
    change u.value = _ at hu
    change u.width ≤ _ at wu
    change a.value = _ at hr
    change a.width ≤ _ at wr
    let st := stage9 m F.dim Ge (weightBits w) (inputLength b) v T
      (Exp.taylorOrder (Exp.logPrec c.p c.K)) c.p
    have hw : u.width + x.width + e.width + a.width + 1 ≤ st.len := by
      dsimp only [st,stage9,T,cornerTrunc,v,Exp.gridPrec]
      unfold Exp.radPrec at wr
      omega
    have hn : 2 ≤ st.len := by dsimp only [st,stage9]; omega
    have hg : Exp.gridPrec c.p ≤ st.len := by dsimp only [st,stage9]; omega
    obtain ⟨lo,hi,t,r9,ht,ho,hp,dl,du⟩ := finalCalls_exec hn hg hw
    have bounds := corner_round_inputs (w := w) (p := c.p) (K := c.K) H
    obtain ⟨s,rc,hc⟩ := clip_exec (n := st.len) (g := Exp.gridPrec c.p)
      (by dsimp only [st,stage9]; omega) (by dsimp only [st,stage9]; omega)
      bounds.1.round_size.1 bounds.2.round_size.2
    have h9 : t+s ≤ stageSteps st := (Nat.add_le_add ht hc).trans (by
      change 6 * arithStepCost st.len + 6 * arithStepCost st.len ≤ 12 * arithStepCost st.len
      omega)
    change x.value = _ at hx
    change e.value = _ at he
    rw [hu,hx,he,hr] at ho hp
    refine ⟨cs,acc,u,a,lo,hi,_,_,trace,ha,rfl,rfl,hu,hr,?_,ho,hp,dl,du,clip_outputs _ _ _,?_⟩
    · have pre := ((((firstTwo.append (r3.within h3)).append
        stageFour).append (r5.within h5)).append (r6.within h6)).append (r7.within h7)
      obtain ⟨z,rz,hz⟩ := pre
      exact ⟨_,(rz.append r8).append (r9.append rc),Nat.add_le_add (charge_precision hz h8) h9⟩
    · rw [cornerInterval,ite_eq_left hf]
      exact clip_value _ _ _
  · rw [ite_eq_right hf,ite_eq_right hf]
    refine ⟨r1.within ((Nat.le_add_right _ _).trans h1),?_,?_⟩
    · simpa only [decide_eq_false hf] using hsign
    · rw [cornerInterval,ite_eq_right hf]

end ArithmeticRuns
/-! ## Certified oracle and uniform `PolySoft` bound (Proposition 13.1) -/

/-- Interval with the separate arithmetic-call budget. For the full machine cost use `programOracle`. -/
def cornerOracle {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (y : Point m) (Ge : ℕ)
    (c : Corner (Ray.widths G w.toReal y Ge)) : IntervalResult :=
  let lh := cornerInterval (G := G) w y Ge c.j c.k c.p c.K
  { lo := lh.1
    hi := lh.2
    steps := cornerSteps (G := G) w y Ge c.j c.k c.p c.K }

theorem arithStepCost_mono {a b : ℕ} (h : a ≤ b) : arithStepCost a ≤ arithStepCost b :=
  Nat.ceil_mono (arithBudget.soft_mono h)

/-- Bit-length constant of Table 13.1 (Section 13.20), uniform over faces of dimension `d ≤ m`:
every stage works on integers of length `≤ cornerKmax m Ge wB * v² (L + v)`. -/
def cornerKmax (m GeMax wBMax : ℕ) : ℕ :=
  let cDelta : ℕ := Shift.C0 m GeMax * (8 * Shift.cc m m GeMax) + 1
  let c4Max : ℕ :=
    Series.C4 m m (Shift.D0 GeMax) (Shift.C0 m GeMax) (Shift.C2 m m GeMax)
  let cT : ℕ := (c4Max + 1).size + 16
  let K1 : ℕ := (Shift.D0 GeMax + 1).size + GeMax.size + m.size + 6
  let K2 : ℕ := (m + 1) * (cDelta + 1) * (cDelta.size + wBMax + 8) + 4
  let K3 : ℕ := m * (GeMax + 1) * (wBMax + cDelta.size + 10) + 4
  let K4 : ℕ := (2 * cT + 2) * K3 + (cT + 2) * (2 * cT + 2) + 10
  let K5 : ℕ := (cT + 1) * (K1 + 3) + 4
  let K6 : ℕ := (cT + 1) * (cT + cDelta.size + 10) + 4
  let K7 : ℕ := (m + 1) * K4 + (m + 1) * K6 + 8
  let K8 : ℕ := 80 * (K7 + 84) + 8
  let K9 : ℕ := 2 * (K2 + K8 + 1) + 20
  max (K1 + 2) (max K2 (max K3 (max K4 (max K5 (max K6 (max K7 (max K8 K9))))))) + 1

/-- Operation-count constant of Table 13.1 (Section 13.20): at most `cornerCops m Ge * v²`
arithmetic operations over all nine stages. -/
def cornerCops (m GeMax : ℕ) : ℕ :=
  let cDelta : ℕ := Shift.C0 m GeMax * (8 * Shift.cc m m GeMax) + 1
  let c4Max : ℕ :=
    Series.C4 m m (Shift.D0 GeMax) (Shift.C0 m GeMax) (Shift.C2 m m GeMax)
  let cT : ℕ := (c4Max + 1).size + 16
  (m * (4 * m + 4) + 1) +
  (m * (3 * cDelta + 4) + 1) +
  (m * (2 * m * (GeMax + 1) + 4) + 1) +
  (m * (6 * cT ^ 2 + 4 * cT + 2) + m + 1 + (12*cT+8)) +
  (m * (4 * cT ^ 2 + 4 * cT) + 1) +
  (m * (4 * cT ^ 2 + 10 * cT + 2) + 1) +
  (4 * (m + m) + 4) +
  404 +
  12

/-- Stage lengths of Table 13.1 (Section 13.20): each is `O(v² (L + v))`. -/
theorem cornerStage_len (m GeMax wBMax d L p K : ℕ) (hd : d ≤ m) (hp : 1 ≤ p) :
    let v := p + K + 2
    let T := cornerTrunc m d GeMax p K
    let nTaylor := Exp.taylorOrder (Exp.logPrec p K)
    let M := cornerKmax m GeMax wBMax * v ^ 2 * (L + v)
    (stage1 m d GeMax L v).len ≤ M ∧
    (stage2 m d GeMax wBMax L v).len ≤ M ∧
    (stage3 m d GeMax wBMax L v).len ≤ M ∧
    (stage4 m d GeMax wBMax L v T).len ≤ M ∧
    (stage5 m d GeMax L v T).len ≤ M ∧
    (stage6 m d GeMax L v T).len ≤ M ∧
    (stage7 m d GeMax wBMax L v T).len ≤ M ∧
    (stage8 m d GeMax wBMax L v T nTaylor).len ≤ M ∧
    (stage9 m d GeMax wBMax L v T nTaylor p).len ≤ M := by
  let cDelta : ℕ := Shift.C0 m GeMax * (8 * Shift.cc m m GeMax) + 1
  let c4Max : ℕ :=
    Series.C4 m m (Shift.D0 GeMax) (Shift.C0 m GeMax) (Shift.C2 m m GeMax)
  let cT : ℕ := (c4Max + 1).size + 16
  let K1 : ℕ := (Shift.D0 GeMax + 1).size + GeMax.size + m.size + 6
  let K2 : ℕ := (m + 1) * (cDelta + 1) * (cDelta.size + wBMax + 8) + 4
  let K3 : ℕ := m * (GeMax + 1) * (wBMax + cDelta.size + 10) + 4
  let K4 : ℕ := (2 * cT + 2) * K3 + (cT + 2) * (2 * cT + 2) + 10
  let K5 : ℕ := (cT + 1) * (K1 + 3) + 4
  let K6 : ℕ := (cT + 1) * (cT + cDelta.size + 10) + 4
  let K7 : ℕ := (m + 1) * K4 + (m + 1) * K6 + 8
  let K8 : ℕ := 80 * (K7 + 84) + 8
  let K9 : ℕ := 2 * (K2 + K8 + 1) + 20
  let Kmax : ℕ := max (K1 + 2) (max K2 (max K3 (max K4 (max K5 (max K6 (max K7 (max K8 K9))))))) + 1
  have hKs : K1 + 2 ≤ Kmax ∧ K2 ≤ Kmax ∧ K3 ≤ Kmax ∧ K4 ≤ Kmax ∧ K5 ≤ Kmax ∧
      K6 ≤ Kmax ∧ K7 ≤ Kmax ∧ K8 ≤ Kmax ∧ K9 ≤ Kmax := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Nat.le_succ_of_le <;>
      simp only [le_max_iff, le_refl, true_or, or_true]
  have hK1 : K1 = (Shift.D0 GeMax + 1).size + GeMax.size + m.size + 6 := rfl
  have hK2 : K2 = (m + 1) * (cDelta + 1) * (cDelta.size + wBMax + 8) + 4 := rfl
  have hK3 : K3 = m * (GeMax + 1) * (wBMax + cDelta.size + 10) + 4 := rfl
  have hK4 : K4 = (2 * cT + 2) * K3 + (cT + 2) * (2 * cT + 2) + 10 := rfl
  have hK5 : K5 = (cT + 1) * (K1 + 3) + 4 := rfl
  have hK6 : K6 = (cT + 1) * (cT + cDelta.size + 10) + 4 := rfl
  have hK7 : K7 = (m + 1) * K4 + (m + 1) * K6 + 8 := rfl
  have hK8 : K8 = 80 * (K7 + 84) + 8 := rfl
  have hK9 : K9 = 2 * (K2 + K8 + 1) + 20 := rfl
  have hKeq : cornerKmax m GeMax wBMax = Kmax := rfl
  clear_value Kmax K9 K8 K7 K6 K5 K4 K3 K2 K1
  intro v T nTaylor M'
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1
  have hv_sq : v ≤ v ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left v hv1
  have hLv1 : 1 ≤ L + v := by omega
  have hvl : v ≤ L + v := Nat.le_add_left _ _
  have hC0 : Shift.C0 d GeMax ≤ Shift.C0 m GeMax := by
    unfold Shift.C0; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
  have hC2 : Shift.C2 m d GeMax ≤ Shift.C2 m m GeMax := by unfold Shift.C2; gcongr
  have hcc : Shift.cc m d GeMax ≤ Shift.cc m m GeMax := by unfold Shift.cc; omega
  have hDelta : shortDeltaBound m d GeMax v ≤ cDelta * v ^ 2 := by
    unfold shortDeltaBound
    have : Shift.C0 d GeMax * (8 * Shift.cc m d GeMax) ≤ cDelta :=
      Nat.le_succ_of_le (Nat.mul_le_mul hC0 (Nat.mul_le_mul_left 8 hcc))
    exact Nat.mul_le_mul_right _ this
  have hDeltaSz : (shortDeltaBound m d GeMax v).size ≤ cDelta.size + 2 * v + 1 := by
    have h1 := size_le_of_le hDelta
    have h2 := size_mul_le cDelta (v ^ 2)
    have h3 := size_pow_le v 2
    have h4 := size_le_self v
    omega
  have hC4 : Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax) (Shift.C2 m d GeMax) ≤ c4Max := by
    have h1 : 2 * d * Shift.D0 GeMax * Shift.C2 m d GeMax ≤
        2 * m * Shift.D0 GeMax * Shift.C2 m m GeMax := by gcongr
    have h2 : 4 * m * Shift.C0 d GeMax ^ 2 ≤ 4 * m * Shift.C0 m GeMax ^ 2 := by gcongr
    exact Nat.add_le_add h1 h2
  have hT : T ≤ cT * v := by
    have htr : T ≤ v + 8 +
        (Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax) (Shift.C2 m d GeMax) + 1).size +
        2 * v + 4 := cornerTrunc_le m d GeMax p K
    have hsz := size_le_of_le (Nat.add_le_add_right hC4 1)
    have hcT : cT = (c4Max + 1).size + 16 := rfl
    clear_value T cT c4Max v
    generalize (c4Max + 1).size = A at hsz hcT
    generalize (Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax)
      (Shift.C2 m d GeMax) + 1).size = A' at htr hsz
    subst hcT
    have hAv : A ≤ A * v := Nat.le_mul_of_pos_right A hv1
    have hexp : (A + 16) * v = A * v + 16 * v := by ring
    omega
  have hT2 : T ^ 2 ≤ cT ^ 2 * v ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hT 2
  have hn : nTaylor ≤ 80 * v := by
    dsimp [nTaylor, Exp.taylorOrder, Exp.logPrec, v]; omega
  -- Per-stage length bounds
  have hL1 : (stage1 m d GeMax L v).len ≤ (K1 + 2) * (L + v) := by
    have hds : d.size ≤ m.size := size_le_of_le hd
    have h1 : (stage1 m d GeMax L v).len ≤ L + v + K1 := by dsimp only [stage1]; omega
    have h2 : K1 ≤ K1 * (L + v) := Nat.le_mul_of_pos_right K1 hLv1
    calc (stage1 m d GeMax L v).len ≤ (L + v) + K1 := h1
      _ ≤ (L + v) + K1 * (L + v) := Nat.add_le_add_left h2 _
      _ = (K1 + 1) * (L + v) := by ring
      _ ≤ (K1 + 2) * (L + v) := Nat.mul_le_mul_right _ (by omega)
  have hL2 : (stage2 m d GeMax wBMax L v).len ≤ K2 * v ^ 2 * (L + v) := by
    have hfac1 : L + (shortDeltaBound m d GeMax v).size + wBMax + 4 ≤
        L + (cDelta.size + 2 * v + 1) + wBMax + 4 := by omega
    have hfac : L + (shortDeltaBound m d GeMax v).size + wBMax + 4 ≤
        (cDelta.size + wBMax + 8) * (L + v) := by
      have hconst : cDelta.size + wBMax + 5 ≤ (cDelta.size + wBMax + 5) * (L + v) :=
        Nat.le_mul_of_pos_right _ hLv1
      calc L + (shortDeltaBound m d GeMax v).size + wBMax + 4
          ≤ 2 * (L + v) + (cDelta.size + wBMax + 5) := by omega
        _ ≤ 2 * (L + v) + (cDelta.size + wBMax + 5) * (L + v) := Nat.add_le_add_left hconst _
        _ = (cDelta.size + wBMax + 7) * (L + v) := by ring
        _ ≤ (cDelta.size + wBMax + 8) * (L + v) := Nat.mul_le_mul_right _ (by omega)
    have hD1 : shortDeltaBound m d GeMax v + 1 ≤ (cDelta + 1) * v ^ 2 := by
      calc shortDeltaBound m d GeMax v + 1 ≤ cDelta * v ^ 2 + 1 := Nat.add_le_add_right hDelta 1
        _ ≤ cDelta * v ^ 2 + v ^ 2 := Nat.add_le_add_left hv2 _
        _ = (cDelta + 1) * v ^ 2 := by ring
    have hmul : m * (shortDeltaBound m d GeMax v + 1) *
        (L + (shortDeltaBound m d GeMax v).size + wBMax + 4) ≤
        m * ((cDelta + 1) * v ^ 2) * ((cDelta.size + wBMax + 8) * (L + v)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m hD1) hfac
    have h4 : 4 ≤ 4 * v ^ 2 * (L + v) := by
      have : 1 ≤ v ^ 2 * (L + v) := Nat.mul_pos hv2 hLv1
      rw [mul_assoc]; omega
    calc (stage2 m d GeMax wBMax L v).len
        ≤ m * ((cDelta + 1) * v ^ 2) * ((cDelta.size + wBMax + 8) * (L + v)) + 4 :=
          Nat.add_le_add_right hmul 4
      _ ≤ m * (cDelta + 1) * (cDelta.size + wBMax + 8) * v ^ 2 * (L + v) +
          4 * v ^ 2 * (L + v) := by
          have heq : m * ((cDelta + 1) * v ^ 2) * ((cDelta.size + wBMax + 8) * (L + v)) =
              m * (cDelta + 1) * (cDelta.size + wBMax + 8) * v ^ 2 * (L + v) := by ring
          rw [heq]; exact Nat.add_le_add_left h4 _
      _ = (m * (cDelta + 1) * (cDelta.size + wBMax + 8) + 4) * v ^ 2 * (L + v) := by ring
      _ ≤ K2 * v ^ 2 * (L + v) := by
          have hm1 : m * (cDelta + 1) ≤ (m + 1) * (cDelta + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_succ m)
          have hk : m * (cDelta + 1) * (cDelta.size + wBMax + 8) + 4 ≤ K2 :=
            hK2 ▸ Nat.add_le_add_right (Nat.mul_le_mul_right _ hm1) 4
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  have hL3 : (stage3 m d GeMax wBMax L v).len ≤ K3 * (L + v) := by
    have h1 : wBMax + (L + (shortDeltaBound m d GeMax v).size + 4) + 2 ≤
        (wBMax + cDelta.size + 10) * (L + v) := by
      have hc : wBMax + cDelta.size + 7 ≤ (wBMax + cDelta.size + 7) * (L + v) :=
        Nat.le_mul_of_pos_right _ hLv1
      calc wBMax + (L + (shortDeltaBound m d GeMax v).size + 4) + 2
          ≤ 2 * (L + v) + (wBMax + cDelta.size + 7) := by omega
        _ ≤ 2 * (L + v) + (wBMax + cDelta.size + 7) * (L + v) := Nat.add_le_add_left hc _
        _ = (wBMax + cDelta.size + 9) * (L + v) := by ring
        _ ≤ (wBMax + cDelta.size + 10) * (L + v) := Nat.mul_le_mul_right _ (by omega)
    have h2 := Nat.mul_le_mul_left (m * (GeMax + 1)) h1
    have h4 : 4 ≤ 4 * (L + v) := Nat.le_mul_of_pos_right 4 hLv1
    calc (stage3 m d GeMax wBMax L v).len
        ≤ m * (GeMax + 1) * ((wBMax + cDelta.size + 10) * (L + v)) + 4 :=
          Nat.add_le_add_right h2 4
      _ ≤ m * (GeMax + 1) * (wBMax + cDelta.size + 10) * (L + v) + 4 * (L + v) := by
          rw [show m * (GeMax + 1) * (wBMax + cDelta.size + 10) * (L + v) =
            m * (GeMax + 1) * ((wBMax + cDelta.size + 10) * (L + v)) by ring]
          exact Nat.add_le_add_left h4 _
      _ = K3 * (L + v) := by rw [hK3]; ring
  have hL4 : (stage4 m d GeMax wBMax L v T).len ≤ K4 * v * (L + v) := by
    have h2T : 2 * T + 2 ≤ (2 * cT + 2) * v := by
      calc 2 * T + 2 ≤ 2 * (cT * v) + 2 * v := by omega
        _ = (2 * cT + 2) * v := by ring
    have hT2' : T + 2 ≤ (cT + 2) * v := by
      calc T + 2 ≤ cT * v + 2 * v := by omega
        _ = (cT + 2) * v := by ring
    have h1 : (2 * T + 2) * (stage3 m d GeMax wBMax L v).len ≤
        (2 * cT + 2) * v * (K3 * (L + v)) := Nat.mul_le_mul h2T hL3
    have h2a : (T + 2) * (2 * T + 2) ≤ ((cT + 2) * v) * ((2 * cT + 2) * v) :=
      Nat.mul_le_mul hT2' h2T
    have h2b : ((cT + 2) * v) * ((2 * cT + 2) * v) ≤
        (cT + 2) * (2 * cT + 2) * v * (L + v) := by
      have heq : ((cT + 2) * v) * ((2 * cT + 2) * v) =
          ((cT + 2) * (2 * cT + 2) * v) * v := by ring
      rw [heq]; exact Nat.mul_le_mul_left _ hvl
    have h3 : L + v + 8 ≤ 10 * v * (L + v) := by
      have hvLv : L + v ≤ v * (L + v) := Nat.le_mul_of_pos_left _ hv1
      have h8 : 8 ≤ 8 * (v * (L + v)) := Nat.le_mul_of_pos_right 8 (Nat.mul_pos hv1 hLv1)
      linarith
    calc (stage4 m d GeMax wBMax L v T).len
        ≤ (2 * cT + 2) * v * (K3 * (L + v)) +
          (cT + 2) * (2 * cT + 2) * v * (L + v) + 10 * v * (L + v) := by
          dsimp [stage4]; linarith
      _ = K4 * v * (L + v) := by rw [hK4]; ring
  have hL5 : (stage5 m d GeMax L v T).len ≤ K5 * v * (L + v) := by
    have hT1 : T + 1 ≤ (cT + 1) * v := by
      calc T + 1 ≤ cT * v + v := by omega
        _ = (cT + 1) * v := by ring
    have h1 : (stage1 m d GeMax L v).len + 1 ≤ (K1 + 3) * (L + v) := by
      calc (stage1 m d GeMax L v).len + 1 ≤ (K1 + 2) * (L + v) + (L + v) := by omega
        _ = (K1 + 3) * (L + v) := by ring
    have hmul := Nat.mul_le_mul hT1 h1
    have h4 : 4 ≤ 4 * v * (L + v) := by
      have : 1 ≤ v * (L + v) := Nat.mul_pos hv1 hLv1
      rw [mul_assoc]; omega
    calc (stage5 m d GeMax L v T).len
        ≤ (cT + 1) * v * ((K1 + 3) * (L + v)) + 4 := Nat.add_le_add_right hmul 4
      _ ≤ (cT + 1) * (K1 + 3) * v * (L + v) + 4 * v * (L + v) := by
          have heq : (cT + 1) * v * ((K1 + 3) * (L + v)) =
              (cT + 1) * (K1 + 3) * v * (L + v) := by ring
          rw [heq]; exact Nat.add_le_add_left h4 _
      _ = K5 * v * (L + v) := by rw [hK5]; ring
  have hL6 : (stage6 m d GeMax L v T).len ≤ K6 * v * (L + v) := by
    have hT1 : T + 1 ≤ (cT + 1) * v := by
      calc T + 1 ≤ cT * v + v := by omega
        _ = (cT + 1) * v := by ring
    have h1 : T + (L + (shortDeltaBound m d GeMax v).size + 4) + 2 ≤
        (cT + cDelta.size + 10) * (L + v) := by
      have hTv : T ≤ cT * (L + v) := hT.trans (Nat.mul_le_mul_left cT hvl)
      have hc : cDelta.size + 7 ≤ (cDelta.size + 7) * (L + v) :=
        Nat.le_mul_of_pos_right _ hLv1
      calc T + (L + (shortDeltaBound m d GeMax v).size + 4) + 2
          ≤ cT * (L + v) + 2 * (L + v) + (cDelta.size + 7) := by omega
        _ ≤ cT * (L + v) + 2 * (L + v) + (cDelta.size + 7) * (L + v) := Nat.add_le_add_left hc _
        _ = (cT + cDelta.size + 9) * (L + v) := by ring
        _ ≤ (cT + cDelta.size + 10) * (L + v) := Nat.mul_le_mul_right _ (by omega)
    have hmul := Nat.mul_le_mul hT1 h1
    have h4 : 4 ≤ 4 * v * (L + v) := by
      have : 1 ≤ v * (L + v) := Nat.mul_pos hv1 hLv1
      rw [mul_assoc]; omega
    calc (stage6 m d GeMax L v T).len
        ≤ (cT + 1) * v * ((cT + cDelta.size + 10) * (L + v)) + 4 := Nat.add_le_add_right hmul 4
      _ ≤ (cT + 1) * (cT + cDelta.size + 10) * v * (L + v) + 4 * v * (L + v) := by
          have heq : (cT + 1) * v * ((cT + cDelta.size + 10) * (L + v)) =
              (cT + 1) * (cT + cDelta.size + 10) * v * (L + v) := by ring
          rw [heq]; exact Nat.add_le_add_left h4 _
      _ = K6 * v * (L + v) := by rw [hK6]; ring
  have hL7 : (stage7 m d GeMax wBMax L v T).len ≤ K7 * v * (L + v) := by
    have hm4 := Nat.mul_le_mul (Nat.add_le_add_right hd 1) hL4
    have hm6 := Nat.mul_le_mul_left (m + 1) hL6
    have h8 : 8 ≤ 8 * v * (L + v) := by
      have : 1 ≤ v * (L + v) := Nat.mul_pos hv1 hLv1
      rw [mul_assoc]; omega
    calc (stage7 m d GeMax wBMax L v T).len
        ≤ (m + 1) * (K4 * v * (L + v)) + (m + 1) * (K6 * v * (L + v)) + 8 * v * (L + v) := by
          dsimp [stage7]; linarith
      _ = K7 * v * (L + v) := by rw [hK7]; ring
  have hL8 : (stage8 m d GeMax wBMax L v T nTaylor).len ≤ K8 * v ^ 2 * (L + v) := by
    have h1 : (stage7 m d GeMax wBMax L v T).len + nTaylor + 4 ≤
        (K7 + 84) * v * (L + v) := by
      have hn' : nTaylor ≤ 80 * v * (L + v) :=
        hn.trans (Nat.le_mul_of_pos_right _ hLv1)
      have h4 : 4 ≤ 4 * v * (L + v) := by
        have : 1 ≤ v * (L + v) := Nat.mul_pos hv1 hLv1
        rw [mul_assoc]; omega
      calc (stage7 m d GeMax wBMax L v T).len + nTaylor + 4
          ≤ K7 * v * (L + v) + 80 * v * (L + v) + 4 * v * (L + v) :=
            Nat.add_le_add (Nat.add_le_add hL7 hn') h4
        _ = (K7 + 84) * v * (L + v) := by ring
    have hmul := Nat.mul_le_mul hn h1
    have h8 : 8 ≤ 8 * v ^ 2 * (L + v) := by
      have : 1 ≤ v ^ 2 * (L + v) := Nat.mul_pos hv2 hLv1
      rw [mul_assoc]; omega
    calc (stage8 m d GeMax wBMax L v T nTaylor).len
        ≤ (80 * v) * ((K7 + 84) * v * (L + v)) + 8 := Nat.add_le_add_right hmul 8
      _ ≤ 80 * (K7 + 84) * v ^ 2 * (L + v) + 8 * v ^ 2 * (L + v) := by
          have heq : (80 * v) * ((K7 + 84) * v * (L + v)) =
              80 * (K7 + 84) * v ^ 2 * (L + v) := by ring
          rw [heq]; exact Nat.add_le_add_left h8 _
      _ = K8 * v ^ 2 * (L + v) := by rw [hK8]; ring
  have hL9 : (stage9 m d GeMax wBMax L v T nTaylor p).len ≤ K9 * v ^ 2 * (L + v) := by
    have hgp : Exp.gridPrec p ≤ v + 5 := by dsimp [Exp.gridPrec, v]; omega
    have hvl2 : v ≤ v ^ 2 * (L + v) := hv_sq.trans (Nat.le_mul_of_pos_right _ hLv1)
    have h17 : 17 ≤ 17 * (v ^ 2 * (L + v)) := Nat.le_mul_of_pos_right 17 (Nat.mul_pos hv2 hLv1)
    calc (stage9 m d GeMax wBMax L v T nTaylor p).len
        ≤ 2 * (K2 * v ^ 2 * (L + v) + K8 * v ^ 2 * (L + v) + v ^ 2 * (L + v)) +
            (v ^ 2 * (L + v) + 17 * (v ^ 2 * (L + v))) := by
          dsimp only [stage9]
          have hv5 : v + 5 ≤ v ^ 2 * (L + v) + 5 := Nat.add_le_add_right hvl2 5
          linarith only [hL2, hL8, hvl2, hgp, hv5, h17]
      _ = (2 * (K2 + K8 + 1) + 18) * v ^ 2 * (L + v) := by ring
      _ ≤ K9 * v ^ 2 * (L + v) := by
          have hk : 2 * (K2 + K8 + 1) + 18 ≤ K9 := by rw [hK9]; omega
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  -- Lift every stage length to M := Kmax * v^2 * (L + v)
  set M := Kmax * v ^ 2 * (L + v)
  have hM_of_1 : ∀ k, k ≤ Kmax → k * (L + v) ≤ M := fun k hk => by
    have h1 : k * (L + v) ≤ Kmax * (L + v) := Nat.mul_le_mul_right _ hk
    have h2 : Kmax * (L + v) ≤ Kmax * v ^ 2 * (L + v) :=
      Nat.mul_le_mul_right (L + v) (Nat.le_mul_of_pos_right Kmax hv2)
    exact h1.trans h2
  have hM_of_v : ∀ k, k ≤ Kmax → k * v * (L + v) ≤ M := fun k hk => by
    have h1 : k * v ≤ Kmax * v ^ 2 := Nat.mul_le_mul hk hv_sq
    exact Nat.mul_le_mul_right (L + v) h1
  have hM_of_v2 : ∀ k, k ≤ Kmax → k * v ^ 2 * (L + v) ≤ M := fun k hk =>
    Nat.mul_le_mul_right (L + v) (Nat.mul_le_mul_right (v ^ 2) hk)
  have hM1 : (stage1 m d GeMax L v).len ≤ M := hL1.trans (hM_of_1 _ hKs.1)
  have hM2 : (stage2 m d GeMax wBMax L v).len ≤ M := hL2.trans (hM_of_v2 _ hKs.2.1)
  have hM3 : (stage3 m d GeMax wBMax L v).len ≤ M := hL3.trans (hM_of_1 _ hKs.2.2.1)
  have hM4 : (stage4 m d GeMax wBMax L v T).len ≤ M := hL4.trans (hM_of_v _ hKs.2.2.2.1)
  have hM5 : (stage5 m d GeMax L v T).len ≤ M := hL5.trans (hM_of_v _ hKs.2.2.2.2.1)
  have hM6 : (stage6 m d GeMax L v T).len ≤ M := hL6.trans (hM_of_v _ hKs.2.2.2.2.2.1)
  have hM7 : (stage7 m d GeMax wBMax L v T).len ≤ M := hL7.trans (hM_of_v _ hKs.2.2.2.2.2.2.1)
  have hM8 : (stage8 m d GeMax wBMax L v T nTaylor).len ≤ M := hL8.trans (hM_of_v2 _ hKs.2.2.2.2.2.2.2.1)
  have hM9 : (stage9 m d GeMax wBMax L v T nTaylor p).len ≤ M := hL9.trans (hM_of_v2 _ hKs.2.2.2.2.2.2.2.2)
  simp only [M', hKeq]
  exact ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9⟩

/-- Operation counts of Table 13.1 (Section 13.20): `O(v²)` in total. -/
theorem cornerStage_ops (m GeMax wBMax d L p K : ℕ) (hd : d ≤ m) (hp : 1 ≤ p) :
    let v := p + K + 2
    let T := cornerTrunc m d GeMax p K
    let nTaylor := Exp.taylorOrder (Exp.logPrec p K)
    (stage1 m d GeMax L v).ops +
    (stage2 m d GeMax wBMax L v).ops +
    (stage3 m d GeMax wBMax L v).ops +
    (stage4 m d GeMax wBMax L v T).ops +
    (stage5 m d GeMax L v T).ops +
    (stage6 m d GeMax L v T).ops +
    (stage7 m d GeMax wBMax L v T).ops +
    (stage8 m d GeMax wBMax L v T nTaylor).ops +
    (stage9 m d GeMax wBMax L v T nTaylor p).ops ≤
    cornerCops m GeMax * v ^ 2 := by
  let cDelta : ℕ := Shift.C0 m GeMax * (8 * Shift.cc m m GeMax) + 1
  let c4Max : ℕ :=
    Series.C4 m m (Shift.D0 GeMax) (Shift.C0 m GeMax) (Shift.C2 m m GeMax)
  let cT : ℕ := (c4Max + 1).size + 16
  let Cops : ℕ :=
    (m * (4 * m + 4) + 1) +
    (m * (3 * cDelta + 4) + 1) +
    (m * (2 * m * (GeMax + 1) + 4) + 1) +
    (m * (6 * cT ^ 2 + 4 * cT + 2) + m + 1 + (12*cT+8)) +
    (m * (4 * cT ^ 2 + 4 * cT) + 1) +
    (m * (4 * cT ^ 2 + 10 * cT + 2) + 1) +
    (4 * (m + m) + 4) +
    404 +
    12
  intro v T nTaylor
  have hv1 : 1 ≤ v := by dsimp [v]; omega
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow 2 v hv1
  have hv_sq : v ≤ v ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left v hv1
  have hLv1 : 1 ≤ L + v := by omega
  have hvl : v ≤ L + v := Nat.le_add_left _ _
  have hC0 : Shift.C0 d GeMax ≤ Shift.C0 m GeMax := by
    unfold Shift.C0; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
  have hC2 : Shift.C2 m d GeMax ≤ Shift.C2 m m GeMax := by unfold Shift.C2; gcongr
  have hcc : Shift.cc m d GeMax ≤ Shift.cc m m GeMax := by unfold Shift.cc; omega
  have hDelta : shortDeltaBound m d GeMax v ≤ cDelta * v ^ 2 := by
    unfold shortDeltaBound
    have : Shift.C0 d GeMax * (8 * Shift.cc m d GeMax) ≤ cDelta :=
      Nat.le_succ_of_le (Nat.mul_le_mul hC0 (Nat.mul_le_mul_left 8 hcc))
    exact Nat.mul_le_mul_right _ this
  have hDeltaSz : (shortDeltaBound m d GeMax v).size ≤ cDelta.size + 2 * v + 1 := by
    have h1 := size_le_of_le hDelta
    have h2 := size_mul_le cDelta (v ^ 2)
    have h3 := size_pow_le v 2
    have h4 := size_le_self v
    omega
  have hC4 : Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax) (Shift.C2 m d GeMax) ≤ c4Max := by
    have h1 : 2 * d * Shift.D0 GeMax * Shift.C2 m d GeMax ≤
        2 * m * Shift.D0 GeMax * Shift.C2 m m GeMax := by gcongr
    have h2 : 4 * m * Shift.C0 d GeMax ^ 2 ≤ 4 * m * Shift.C0 m GeMax ^ 2 := by gcongr
    exact Nat.add_le_add h1 h2
  have hT : T ≤ cT * v := by
    have htr : T ≤ v + 8 +
        (Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax) (Shift.C2 m d GeMax) + 1).size +
        2 * v + 4 := cornerTrunc_le m d GeMax p K
    have hsz := size_le_of_le (Nat.add_le_add_right hC4 1)
    have hcT : cT = (c4Max + 1).size + 16 := rfl
    clear_value T cT c4Max v
    generalize (c4Max + 1).size = A at hsz hcT
    generalize (Series.C4 m d (Shift.D0 GeMax) (Shift.C0 d GeMax)
      (Shift.C2 m d GeMax) + 1).size = A' at htr hsz
    subst hcT
    have hAv : A ≤ A * v := Nat.le_mul_of_pos_right A hv1
    have hexp : (A + 16) * v = A * v + 16 * v := by ring
    omega
  have hT2 : T ^ 2 ≤ cT ^ 2 * v ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left hT 2
  have hn : nTaylor ≤ 80 * v := by
    dsimp [nTaylor, Exp.taylorOrder, Exp.logPrec, v]; omega
  -- Per-stage op bounds (all ≤ const * v^2)
  have hO1 : (stage1 m d GeMax L v).ops ≤ (m * (4 * m + 4) + 1) * v ^ 2 := by
    have h1 : m * (4 * d + 4) + 1 ≤ m * (4 * m + 4) + 1 := by gcongr
    exact h1.trans (Nat.le_mul_of_pos_right _ hv2)
  have hO2 : (stage2 m d GeMax wBMax L v).ops ≤ (m * (3 * cDelta + 4) + 1) * v ^ 2 := by
    have h1 : 3 * shortDeltaBound m d GeMax v + 4 ≤ (3 * cDelta + 4) * v ^ 2 := by
      calc 3 * shortDeltaBound m d GeMax v + 4
          ≤ 3 * (cDelta * v ^ 2) + 4 * v ^ 2 := by omega
        _ = (3 * cDelta + 4) * v ^ 2 := by ring
    have h2 := Nat.mul_le_mul_left m h1
    calc (stage2 m d GeMax wBMax L v).ops
        ≤ m * ((3 * cDelta + 4) * v ^ 2) + v ^ 2 := by dsimp [stage2]; omega
      _ = (m * (3 * cDelta + 4) + 1) * v ^ 2 := by ring
  have hO3 : (stage3 m d GeMax wBMax L v).ops ≤
      (m * (2 * m * (GeMax + 1) + 4) + 1) * v ^ 2 := by
    have h1 : d * (2 * m * (GeMax + 1) + 4) + 1 ≤ m * (2 * m * (GeMax + 1) + 4) + 1 := by
      gcongr
    exact h1.trans (Nat.le_mul_of_pos_right _ hv2)
  have hO4 : (stage4 m d GeMax wBMax L v T).ops ≤
      (m * (6 * cT ^ 2 + 4 * cT + 2) + m + 1 + (12*cT+8)) * v ^ 2 := by
    have hTv : T ≤ cT * v ^ 2 := hT.trans (Nat.mul_le_mul_left cT hv_sq)
    have hdir : Series.dirOps T ≤ (6 * cT ^ 2 + 4 * cT + 2) * v ^ 2 := by
      unfold Series.dirOps
      calc 6 * T ^ 2 + 4 * T + 2
          ≤ 6 * (cT ^ 2 * v ^ 2) + 4 * (cT * v ^ 2) + 2 * v ^ 2 := by omega
        _ = (6 * cT ^ 2 + 4 * cT + 2) * v ^ 2 := by ring
    have hmul := Nat.mul_le_mul hd hdir
    have hm1 : d + 1 ≤ (m + 1) * v ^ 2 := (Nat.add_le_add_right hd 1).trans
      (Nat.le_mul_of_pos_right _ hv2)
    calc (stage4 m d GeMax wBMax L v T).ops
        ≤ m * ((6 * cT ^ 2 + 4 * cT + 2) * v ^ 2) + (m + 1) * v ^ 2 +
            (12*(cT*v^2)+8*v^2) := by
          dsimp [stage4]; omega
      _ = (m * (6 * cT ^ 2 + 4 * cT + 2) + m + 1 + (12*cT+8)) * v ^ 2 := by ring
  have hO5 : (stage5 m d GeMax L v T).ops ≤ (m * (4 * cT ^ 2 + 4 * cT) + 1) * v ^ 2 := by
    have hpo := Series.powerSumOps_le T
    have hTv : T ≤ cT * v ^ 2 := hT.trans (Nat.mul_le_mul_left cT hv_sq)
    have h1 : Series.powerSumOps T ≤ (4 * cT ^ 2 + 4 * cT) * v ^ 2 := by
      calc Series.powerSumOps T ≤ 4 * T ^ 2 + 4 * T := hpo
        _ ≤ 4 * (cT ^ 2 * v ^ 2) + 4 * (cT * v ^ 2) := by omega
        _ = (4 * cT ^ 2 + 4 * cT) * v ^ 2 := by ring
    have hmul := Nat.mul_le_mul_left m h1
    calc (stage5 m d GeMax L v T).ops
        ≤ m * ((4 * cT ^ 2 + 4 * cT) * v ^ 2) + v ^ 2 := by dsimp [stage5]; omega
      _ = (m * (4 * cT ^ 2 + 4 * cT) + 1) * v ^ 2 := by ring
  have hO6 : (stage6 m d GeMax L v T).ops ≤ (m * (4 * cT ^ 2 + 10 * cT + 2) + 1) * v ^ 2 := by
    have hco := Series.cellOps_le T
    have hTv : T ≤ cT * v ^ 2 := hT.trans (Nat.mul_le_mul_left cT hv_sq)
    have h1 : Series.cellOps T ≤ (4 * cT ^ 2 + 10 * cT + 2) * v ^ 2 := by
      calc Series.cellOps T ≤ 4 * T ^ 2 + 10 * T + 2 := hco
        _ ≤ 4 * (cT ^ 2 * v ^ 2) + 10 * (cT * v ^ 2) + 2 * v ^ 2 := by omega
        _ = (4 * cT ^ 2 + 10 * cT + 2) * v ^ 2 := by ring
    have hmul := Nat.mul_le_mul_left m h1
    calc (stage6 m d GeMax L v T).ops
        ≤ m * ((4 * cT ^ 2 + 10 * cT + 2) * v ^ 2) + v ^ 2 := by dsimp [stage6]; omega
      _ = (m * (4 * cT ^ 2 + 10 * cT + 2) + 1) * v ^ 2 := by ring
  have hO7 : (stage7 m d GeMax wBMax L v T).ops ≤ (4 * (m + m) + 4) * v ^ 2 := by
    have h1 : 4 * (d + m) + 4 ≤ 4 * (m + m) + 4 := by omega
    exact h1.trans (Nat.le_mul_of_pos_right _ hv2)
  have hO8 : (stage8 m d GeMax wBMax L v T nTaylor).ops ≤ 404 * v ^ 2 := by
    have h1 : 5 * nTaylor + 4 ≤ 404 * v := by omega
    exact h1.trans (Nat.mul_le_mul_left 404 hv_sq)
  have hO9 : (stage9 m d GeMax wBMax L v T nTaylor p).ops ≤ 12 * v ^ 2 :=
    Nat.le_mul_of_pos_right 12 hv2
  have hsum :
      (stage1 m d GeMax L v).ops +
      (stage2 m d GeMax wBMax L v).ops +
      (stage3 m d GeMax wBMax L v).ops +
      (stage4 m d GeMax wBMax L v T).ops +
      (stage5 m d GeMax L v T).ops +
      (stage6 m d GeMax L v T).ops +
      (stage7 m d GeMax wBMax L v T).ops +
      (stage8 m d GeMax wBMax L v T nTaylor).ops +
      (stage9 m d GeMax wBMax L v T nTaylor p).ops ≤ Cops * v ^ 2 := by
    dsimp [Cops]; linarith
  have hCeq : cornerCops m GeMax = Cops := rfl
  rw [hCeq]
  exact hsum

/-- All 9 stages of Table 13.1 have `O(v²)` operations and `O(v² (L + v))` bit-length,
yielding a uniform `poly(v) soft(L + v)` bound (Section 13.20). -/
theorem cornerSteps_polySoft_uniform (m GeMax wBMax : ℕ) :
    ∃ (deg : ℕ) (B : Budget), ∀ (d L p K : ℕ), d ≤ m → 1 ≤ p →
      let v := p + K + 2
      let T := cornerTrunc m d GeMax p K
      let nTaylor := Exp.taylorOrder (Exp.logPrec p K)
      ((stageSteps (stage1 m d GeMax L v) +
        stageSteps (stage2 m d GeMax wBMax L v) +
        stageSteps (stage3 m d GeMax wBMax L v) +
        stageSteps (stage4 m d GeMax wBMax L v T) +
        stageSteps (stage5 m d GeMax L v T) +
        stageSteps (stage6 m d GeMax L v T) +
        stageSteps (stage7 m d GeMax wBMax L v T) +
        stageSteps (stage8 m d GeMax wBMax L v T nTaylor) +
        stageSteps (stage9 m d GeMax wBMax L v T nTaylor p) : ℕ) : ℝ) ≤
      (v : ℝ) ^ deg * B.soft (L + v) := by
  have hStageBounds : ∀ (d L p K : ℕ), d ≤ m → 1 ≤ p →
      let v := p + K + 2
      let T := cornerTrunc m d GeMax p K
      let nTaylor := Exp.taylorOrder (Exp.logPrec p K)
      stageSteps (stage1 m d GeMax L v) +
      stageSteps (stage2 m d GeMax wBMax L v) +
      stageSteps (stage3 m d GeMax wBMax L v) +
      stageSteps (stage4 m d GeMax wBMax L v T) +
      stageSteps (stage5 m d GeMax L v T) +
      stageSteps (stage6 m d GeMax L v T) +
      stageSteps (stage7 m d GeMax wBMax L v T) +
      stageSteps (stage8 m d GeMax wBMax L v T nTaylor) +
      stageSteps (stage9 m d GeMax wBMax L v T nTaylor p) ≤
      (cornerCops m GeMax * v ^ 2) * arithStepCost (cornerKmax m GeMax wBMax * v ^ 2 * (L + v)) := by
    intro d L p K hd hp v T nTaylor
    obtain ⟨hM1, hM2, hM3, hM4, hM5, hM6, hM7, hM8, hM9⟩ :=
      cornerStage_len m GeMax wBMax d L p K hd hp
    have hsum :
        (stage1 m d GeMax L v).ops +
        (stage2 m d GeMax wBMax L v).ops +
        (stage3 m d GeMax wBMax L v).ops +
        (stage4 m d GeMax wBMax L v T).ops +
        (stage5 m d GeMax L v T).ops +
        (stage6 m d GeMax L v T).ops +
        (stage7 m d GeMax wBMax L v T).ops +
        (stage8 m d GeMax wBMax L v T nTaylor).ops +
        (stage9 m d GeMax wBMax L v T nTaylor p).ops ≤
        cornerCops m GeMax * v ^ 2 := cornerStage_ops m GeMax wBMax d L p K hd hp
    set M := cornerKmax m GeMax wBMax * v ^ 2 * (L + v)
    have e1 : stageSteps (stage1 m d GeMax L v) ≤ (stage1 m d GeMax L v).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM1)
    have e2 : stageSteps (stage2 m d GeMax wBMax L v) ≤ (stage2 m d GeMax wBMax L v).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM2)
    have e3 : stageSteps (stage3 m d GeMax wBMax L v) ≤ (stage3 m d GeMax wBMax L v).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM3)
    have e4 : stageSteps (stage4 m d GeMax wBMax L v T) ≤ (stage4 m d GeMax wBMax L v T).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM4)
    have e5 : stageSteps (stage5 m d GeMax L v T) ≤ (stage5 m d GeMax L v T).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM5)
    have e6 : stageSteps (stage6 m d GeMax L v T) ≤ (stage6 m d GeMax L v T).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM6)
    have e7 : stageSteps (stage7 m d GeMax wBMax L v T) ≤ (stage7 m d GeMax wBMax L v T).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM7)
    have e8 : stageSteps (stage8 m d GeMax wBMax L v T nTaylor) ≤ (stage8 m d GeMax wBMax L v T nTaylor).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM8)
    have e9 : stageSteps (stage9 m d GeMax wBMax L v T nTaylor p) ≤ (stage9 m d GeMax wBMax L v T nTaylor p).ops * arithStepCost M :=
      Nat.mul_le_mul_left _ (arithStepCost_mono hM9)
    have hsum' := Nat.mul_le_mul_right (arithStepCost M) hsum
    linarith
  -- Now apply PolySoft once to `((cornerCops m GeMax) * v^2) * arithStepCost ((cornerKmax m GeMax wBMax) * v^2 * (L + v))`
  let ι := ℕ × ℕ × ℕ
  let LOf : ι → ℕ := fun q => q.1
  let vOf : ι → ℕ := fun q => q.2.1 + q.2.2 + 2
  have hv : ∀ q : ι, 1 ≤ vOf q := fun q => by dsimp [vOf]; omega
  have hKmax : (0 : ℝ) < ((cornerKmax m GeMax wBMax) : ℝ) := by
    have : 0 < cornerKmax m GeMax wBMax := by unfold cornerKmax; exact Nat.succ_pos _
    exact_mod_cast this
  have hlen_ps : PolySoft LOf vOf (fun q => (((cornerKmax m GeMax wBMax) * (vOf q) ^ 2 * (LOf q + vOf q) : ℕ) : ℝ)) := by
    refine ⟨2, Budget.unit.scale ((cornerKmax m GeMax wBMax) : ℝ) hKmax, fun q => ?_⟩
    rw [Budget.soft_scale, Budget.soft_unit]
    push_cast
    ring_nf
    exact le_refl _
  have hsoft := hlen_ps.soft_comp hv arithBudget
  have hcost : PolySoft LOf vOf
      (fun q => (arithStepCost ((cornerKmax m GeMax wBMax) * (vOf q) ^ 2 * (LOf q + vOf q)) : ℝ)) :=
    (hsoft.add hv (PolySoft.const hv 1)).of_le (fun q => arithStepCost_le _)
  have htot : PolySoft LOf vOf
      (fun q => ((((cornerCops m GeMax) * (vOf q) ^ 2) * arithStepCost ((cornerKmax m GeMax wBMax) * (vOf q) ^ 2 * (LOf q + vOf q)) : ℕ) : ℝ)) := by
    have hmul := hcost.mul_poly (K := fun q => ((cornerCops m GeMax) : ℝ) * ((vOf q : ℕ) : ℝ) ^ 2)
      ((cornerCops m GeMax) : ℝ) 2 (fun q => ⟨by positivity, le_refl _⟩)
    exact hmul.of_le (fun q => le_of_eq (by push_cast; ring))
  obtain ⟨deg, B, hB⟩ := htot
  refine ⟨deg, B, fun d L p K hd hp => ?_⟩
  have h1 : ((stageSteps (stage1 m d GeMax L (p + K + 2)) +
      stageSteps (stage2 m d GeMax wBMax L (p + K + 2)) +
      stageSteps (stage3 m d GeMax wBMax L (p + K + 2)) +
      stageSteps (stage4 m d GeMax wBMax L (p + K + 2) (cornerTrunc m d GeMax p K)) +
      stageSteps (stage5 m d GeMax L (p + K + 2) (cornerTrunc m d GeMax p K)) +
      stageSteps (stage6 m d GeMax L (p + K + 2) (cornerTrunc m d GeMax p K)) +
      stageSteps (stage7 m d GeMax wBMax L (p + K + 2) (cornerTrunc m d GeMax p K)) +
      stageSteps (stage8 m d GeMax wBMax L (p + K + 2) (cornerTrunc m d GeMax p K)
        (Exp.taylorOrder (Exp.logPrec p K))) +
      stageSteps (stage9 m d GeMax wBMax L (p + K + 2) (cornerTrunc m d GeMax p K)
        (Exp.taylorOrder (Exp.logPrec p K)) p) : ℕ) : ℝ) ≤
      ((((cornerCops m GeMax) * (p + K + 2) ^ 2) * arithStepCost ((cornerKmax m GeMax wBMax) * (p + K + 2) ^ 2 * (L + (p + K + 2))) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hStageBounds d L p K hd hp)
  exact h1.trans (hB (L, p, K))

/-- Uniform arithmetic budget for a fixed model `A`, fixed positive rational weights `w`,
and fixed `FanFamily A` (Proposition 13.1 / Ticket 30):
a single exponent `deg` and budget `B` work uniformly for all right-hand sides `b`,
faces `F`, modes `y`, and corners `c`, satisfying `CornerSpec` and dyadic endpointness. -/
theorem FanFamily.corner_spec {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (_ : IsMode A w.toReal b y)
        (c : Corner (T.widths w.toReal F y)),
        let r := cornerOracle (G := T.fan F) w y T.entry c
        CornerSpec (G := T.fan F) (W := T.widths w.toReal F y) w.toReal y B deg c r ∧
        (∃ a : ℤ, r.lo = (a : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
        (∃ b' : ℤ, r.hi = (b' : ℚ) / 2 ^ Exp.gridPrec c.p) := by
  obtain ⟨deg, B, hcost⟩ := cornerSteps_polySoft_uniform m T.entry (weightBits w)
  refine ⟨deg, B, fun {b} F {y} hy c => ?_⟩
  have hint := cornerInterval_spec (G := T.fan F) (T.entry_le F) hy c
  have hsteps :
      ((cornerOracle (G := T.fan F) w y T.entry c).steps : ℝ) ≤
        ((c.p + c.K + 2 : ℕ) : ℝ) ^ deg * B.soft (inputLength b + (c.p + c.K + 2)) := by
    have hbound := hcost F.dim (inputLength b) c.p c.K F.dim_le c.positive
    unfold cornerOracle cornerSteps
    dsimp only
    split_ifs with hf
    · exact hbound
    · refine le_trans ?_ hbound
      exact_mod_cast (show stageSteps (stage1 m F.dim T.entry (inputLength b) (c.p + c.K + 2)) ≤
        _ by omega)
  refine ⟨⟨hint.1, hint.2.1, hint.2.2.1, hint.2.2.2.1, hint.2.2.2.2.1, hint.2.2.2.2.2.1,
    hsteps⟩, hint.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2⟩

/-- Single-fan corollary of `corner_spec` for a fixed `(F, G, Ge)` (convenient for unit tests
and local callers). -/
theorem cornerOracle_spec {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
    (w : RatWeights m) (Ge : ℕ) (hG : ∀ j i h, (G.ray j i h).natAbs ≤ Ge) :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {y : Point m} (_ : IsMode A w.toReal b y)
        (c : Corner (Ray.widths G w.toReal y Ge)),
        let r := cornerOracle (G := G) w y Ge c
        CornerSpec (G := G) (W := Ray.widths G w.toReal y Ge) w.toReal y B deg c r ∧
        (∃ a : ℤ, r.lo = (a : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
        (∃ b' : ℤ, r.hi = (b' : ℚ) / 2 ^ Exp.gridPrec c.p) := by
  obtain ⟨deg, B, hcost⟩ := cornerSteps_polySoft_uniform m Ge (weightBits w)
  refine ⟨deg, B, fun {y} hy c => ?_⟩
  have hint := cornerInterval_spec (G := G) hG hy c
  have hsteps :
      ((cornerOracle (G := G) w y Ge c).steps : ℝ) ≤
        ((c.p + c.K + 2 : ℕ) : ℝ) ^ deg * B.soft (inputLength b + (c.p + c.K + 2)) := by
    have hbound := hcost F.dim (inputLength b) c.p c.K F.dim_le c.positive
    unfold cornerOracle cornerSteps
    dsimp only
    split_ifs with hf
    · exact hbound
    · refine le_trans ?_ hbound
      exact_mod_cast (show stageSteps (stage1 m F.dim Ge (inputLength b) (c.p + c.K + 2)) ≤
        _ by omega)
  refine ⟨⟨hint.1, hint.2.1, hint.2.2.1, hint.2.2.2.1, hint.2.2.2.2.1, hint.2.2.2.2.2.1,
    hsteps⟩, hint.2.2.2.2.2.2.1, hint.2.2.2.2.2.2.2⟩

/-- Uniform interval guarantee together with the instruction bound for the
arithmetic calls. This does not charge inter-call data movement. -/
theorem FanFamily.corner_calls_spec {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (_ : IsMode A w.toReal b y)
        (c : Corner (T.widths w.toReal F y)),
        let r := cornerOracle (G := T.fan F) w y T.entry c
        CornerSpec (G := T.fan F) (W := T.widths w.toReal F y) w.toReal y B deg c r ∧
        CornerCalls (G := T.fan F) w y T.entry c.j c.k c.p c.K r.steps ∧
        (∃ a : ℤ, r.lo = (a : ℚ) / 2 ^ Exp.gridPrec c.p) ∧
        (∃ b' : ℤ, r.hi = (b' : ℚ) / 2 ^ Exp.gridPrec c.p) := by
  obtain ⟨deg,B,h⟩ := FanFamily.corner_spec T w
  refine ⟨deg,B,fun {b} F {y} hy c => ?_⟩
  obtain ⟨hs,hl,hu⟩ := h F hy c
  exact ⟨hs,corner_calls_within (w := w) (T.entry_le F) hy c,hl,hu⟩

/-!
## Register operations for the uniform corner program

A context records the input prefix and the two size parameters. A computed integer
extends that prefix by exactly one signed word. In particular, the next command starts
with the actual output of the preceding command and all later stacks empty.
-/

namespace Eval
open Cmd Division Function

structure Ctx (ι : Type) where
  L : ι → ℕ
  v : ι → ℕ
  pos : ∀ i, 1 ≤ v i
  next : ℕ
  store : ι → Store
  free : ∀ i r, next ≤ r → store i r = []

variable {ι κ : Type} {Γ : Ctx ι} {x y z : ι → ℤ} {f g : ι → ℕ}

def Ctx.pull (Γ : Ctx ι) (a : κ → ι) : Ctx κ :=
  ⟨Γ.L ∘ a, Γ.v ∘ a, fun i => Γ.pos (a i), Γ.next, Γ.store ∘ a, fun i => Γ.free (a i)⟩

def Ctx.push (Γ : Ctx ι) (w : ι → List Bool) : Ctx ι where
  L := Γ.L
  v := Γ.v
  pos := Γ.pos
  next := Γ.next+1
  store i := update (Γ.store i) Γ.next (w i)
  free i r hr := by rw [update_of_ne (by omega), Γ.free i r (by omega)]

def Ctx.bind (Γ : Ctx ι) (x : ι → ℤ) := Γ.push fun i => intBits (x i)

/-- Polynomial bounds for loop counts, which must be independent of L. -/
def Poly (Γ : Ctx ι) (f : ι → ℕ) : Prop := ∃ C k : ℕ, ∀ i, f i ≤ C * Γ.v i ^ k

def Time (Γ : Ctx ι) (f : ι → ℕ) : Prop := PolySoft Γ.L Γ.v (fun i => f i)

namespace Poly

theorem pull (h : Poly Γ f) (a : κ → ι) : Poly (Γ.pull a) (fun i => f (a i)) := by
  obtain ⟨C,k,h⟩ := h
  exact ⟨C,k,fun i => h (a i)⟩

theorem const (Γ : Ctx ι) (n : ℕ) : Poly Γ (fun _ => n) :=
  ⟨n,0,fun _ => by simp⟩

theorem param (Γ : Ctx ι) : Poly Γ Γ.v := ⟨1,1,fun _ => by simp⟩

theorem of_le (h : Poly Γ f) (le : ∀ i, g i ≤ f i) : Poly Γ g := by
  obtain ⟨C,k,h⟩ := h
  exact ⟨C,k,fun i => (le i).trans (h i)⟩

theorem add (h : Poly Γ f) (h' : Poly Γ g) : Poly Γ (fun i => f i+g i) := by
  obtain ⟨C,k,h⟩ := h
  obtain ⟨D,l,h'⟩ := h'
  refine ⟨C+D,k+l,fun i => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((h i).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Γ.pos i) (by omega))))
    ((h' i).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right (Γ.pos i) (by omega))))

theorem mul (h : Poly Γ f) (h' : Poly Γ g) : Poly Γ (fun i => f i*g i) := by
  obtain ⟨C,k,h⟩ := h
  obtain ⟨D,l,h'⟩ := h'
  refine ⟨C*D,k+l,fun i => (Nat.mul_le_mul (h i) (h' i)).trans ?_⟩
  rw [pow_add,mul_mul_mul_comm C]

theorem time (h : Poly Γ f) : Time Γ f := by
  obtain ⟨C,k,h⟩ := h
  exact PolySoft.poly Γ.pos C k (fun i => ⟨by positivity,by exact_mod_cast h i⟩)

end Poly

namespace Time

theorem pull (h : Time Γ f) (a : κ → ι) : Time (Γ.pull a) (fun i => f (a i)) :=
  PolySoft.reindex h a

theorem const (Γ : Ctx ι) (n : ℕ) : Time Γ (fun _ => n) := (Poly.const Γ n).time

theorem size (Γ : Ctx ι) : Time Γ (fun i => Γ.L i+Γ.v i) := PolySoft.size

theorem of_le (h : Time Γ f) (le : ∀ i, g i ≤ f i) : Time Γ g :=
  PolySoft.of_le h fun i => Nat.cast_le.mpr (le i)

theorem add (h : Time Γ f) (h' : Time Γ g) : Time Γ (fun i => f i+g i) := by
  unfold Time
  simp only [Nat.cast_add]
  exact PolySoft.add Γ.pos h h'

theorem mul (h : Time Γ f) (h' : Poly Γ g) : Time Γ (fun i => g i*f i) := by
  obtain ⟨C,k,h'⟩ := h'
  unfold Time
  simp only [Nat.cast_mul]
  exact PolySoft.mul_poly C k (fun i => ⟨by positivity, by exact_mod_cast h' i⟩) h

theorem scale (h : Time Γ f) (a : ℕ) : Time Γ (fun i => a*f i) :=
  h.mul (Poly.const Γ a)

end Time

/-- A single deterministic program for the whole family of inputs. -/
def Z (Γ : Ctx ι) (x : ι → ℤ) : Prop :=
  ∃ c : Cmd, Affordable c Γ.L Γ.v Γ.store (Γ.bind x).store

def N (Γ : Ctx ι) (f : ι → ℕ) : Prop := Z Γ (fun i => f i)

theorem Z.pull (h : Z Γ x) (a : κ → ι) : Z (Γ.pull a) (fun i => x (a i)) := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,h.reindex a⟩

theorem N.pull (h : N Γ f) (a : κ → ι) : N (Γ.pull a) (fun i => f (a i)) := Z.pull h a

theorem Z.congr (h : Z Γ x) (e : ∀ i, x i = y i) : Z Γ y := funext e ▸ h

theorem N.congr (h : N Γ f) (e : ∀ i, f i = g i) : N Γ g := funext e ▸ h

theorem Z.length (h : Z Γ x) : Time Γ (fun i => (intBits (x i)).length) := by
  obtain ⟨c,h⟩ := h
  have hi : Time Γ (fun i => (Γ.store i Γ.next).length) := by
    simp only [Γ.free _ _ le_rfl,List.length_nil]
    exact Time.const Γ 0
  have he (i : ι) : (Γ.bind x).store i Γ.next = intBits (x i) := update_self _ _ _
  have ht := h.length Γ.pos Γ.next hi
  simp only [he] at ht
  exact ht

theorem N.length (h : N Γ f) : Time Γ (fun i => (intBits (f i)).length) := Z.length h

theorem Z.const (Γ : Ctx ι) (a : ℤ) : Z Γ (fun _ => a) := by
  refine ⟨WidthCost.pushList Γ.next (intBits a), affordable_iff.mpr
    ⟨_, Time.const Γ (intBits a).length, fun i => ?_⟩⟩
  have h := WidthCost.pushList_runs Γ.next (intBits a) (Γ.store i)
  rw [Γ.free i Γ.next le_rfl,List.append_nil] at h
  exact h

theorem N.const (Γ : Ctx ι) (a : ℕ) : N Γ (fun _ => a) := Z.const Γ a

theorem Z.read (r : ℕ) (hr : r < Γ.next) (hx : ∀ i, Γ.store i r = intBits (x i))
    (hl : Time Γ (fun i => (intBits (x i)).length)) : Z Γ x := by
  refine ⟨Cmd.copy r Γ.next (Γ.next+1), affordable_iff.mpr
    ⟨_,(hl.scale 9).add (Time.const Γ 2),fun i => ?_⟩⟩
  have h := copy_runs (a := r) (b := Γ.next) (t := Γ.next+1) (by omega) (by omega)
    (by omega) (Γ.store i) (Γ.free i _ (by omega))
  rw [hx,Γ.free i Γ.next le_rfl,List.append_nil] at h
  exact h

theorem Z.last (hl : Time Γ (fun i => (intBits (x i)).length)) : Z (Γ.bind x) x :=
  Z.read Γ.next (Nat.lt_succ_self _) (fun _ => update_self _ _ _) hl

/-- Insert a protected slot after all inputs. -/
def gap (d r : ℕ) := if r < d then r else r+1

theorem gap_inj (d : ℕ) : Injective (gap d) := by
  intro i j h
  unfold gap at h
  split_ifs at h <;> omega

theorem gap_in (Γ : Ctx ι) (w : ι → List Bool) (i : ι) :
    graft (gap Γ.next) (Γ.store i) ((Γ.push w).store i) = (Γ.push w).store i := by
  funext r
  rcases lt_trichotomy r Γ.next with h|h|h
  · have he : gap Γ.next r = r := ite_eq_left h
    have hm := graft_apply (gap_inj Γ.next) (Γ.store i) ((Γ.push w).store i) r
    rw [he] at hm
    exact hm.trans (update_of_ne h.ne _ _).symm
  · subst r
    exact Function.extend_apply' _ _ _ (by
      rintro ⟨a,ha⟩
      unfold gap at ha
      split at ha <;> omega)
  · have he : gap Γ.next (r-1) = r := by unfold gap; split <;> omega
    have hm := graft_apply (gap_inj Γ.next) (Γ.store i) ((Γ.push w).store i) (r-1)
    rw [he,Γ.free i _ (by omega)] at hm
    exact hm.trans ((Γ.push w).free i r h).symm

theorem Z.weaken (h : Z Γ x) (w : ι → List Bool) : Z (Γ.push w) x := by
  obtain ⟨c,h⟩ := h
  have ha := h.rename (gap_inj Γ.next) (Γ.push w).store
  have he (i : ι) :
      graft (gap Γ.next) ((Γ.bind x).store i) ((Γ.push w).store i) =
        ((Γ.push w).bind x).store i := by
    change graft _ (update _ Γ.next (intBits (x i))) _ = update _ (Γ.next+1) _
    rw [graft_update (gap_inj _),gap_in]
    simp only [gap,lt_self_iff_false,ite_false]
  simp only [gap_in,he] at ha
  exact ⟨_,ha⟩

theorem Z.bind (h : Z Γ x) (y : ι → ℤ) : Z (Γ.bind y) x :=
  h.weaken (fun i => intBits (y i))

theorem N.bind (h : N Γ f) (y : ι → ℤ) : N (Γ.bind y) f := Z.bind h y

theorem Z.pair (hx : Z Γ x) (hy : Z Γ y) :
    ∃ c, Affordable c Γ.L Γ.v Γ.store ((Γ.bind x).bind y).store := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy.bind x
  exact ⟨_,ha.seq Γ.pos hb⟩

end Eval

/-!
## Composing signed integer routines on a live register prefix
-/

namespace Eval
open Cmd Division Function

variable {ι κ : Type} {Γ : Ctx ι} {x y z : ι → ℤ} {f g : ι → ℕ}

def offset (d : ℕ) (r : ℕ) := d + r

theorem offset_inj (d : ℕ) : Injective (offset d) := fun _ _ => Nat.add_left_cancel

theorem graft_empty (Γ : Ctx ι) (i : ι) :
    graft (offset Γ.next) (fun _ => []) (Γ.store i) = Γ.store i := by
  funext r
  unfold offset
  rw [graft_block]
  split
  · rfl
  · exact (Γ.free i r (by omega)).symm

theorem graft_result (Γ : Ctx ι) (i : ι) (w : List Bool) :
    graft (offset Γ.next) (wordResult w) (Γ.store i) = update (Γ.store i) Γ.next w := by
  have he : wordResult w = update (fun _ => []) 0 w := by
    funext r
    simp [wordResult,update]
  rw [he,graft_update (offset_inj _),graft_empty]
  rfl

theorem graft_pair (Γ : Ctx ι) (i : ι) (a b : List Bool) :
    graft (offset Γ.next) (pairStore a b) (Γ.store i) =
      update (update (Γ.store i) Γ.next a) (Γ.next+1) b := by
  have he : pairStore a b = update (wordResult a) 1 b := by
    funext r
    rcases r with _|_|r <;> rfl
  rw [he,graft_update (offset_inj _),graft_result]
  rfl

theorem graft_operands (Γ : Ctx ι) (i : ι) (a b : ℤ) :
    graft (offset Γ.next) (operands (a,b)) (Γ.store i) =
      update (update (Γ.store i) (Γ.next+1) (intBits a)) (Γ.next+2) (intBits b) := by
  have he : operands (a,b) =
      update (update (fun _ => []) 1 (intBits a)) 2 (intBits b) := by
    funext r
    rcases r with _|_|_|r <;> rfl
  rw [he,graft_update (offset_inj _),graft_update (offset_inj _),graft_empty]
  rfl

/-- Instantiate a verified soft-time primitive on intermediates of affordable length. -/
theorem primitive {c : Cmd} {l : κ → ℕ} {σ τ : κ → Store}
    (h : Affordable c l (fun _ => 1) σ τ) (hl : ∀ j, 1 ≤ l j)
    (a : ι → κ) (ht : Time Γ (fun i => l (a i))) :
    Affordable c Γ.L Γ.v (σ ∘ a) (τ ∘ a) := by
  obtain ⟨t,hs,hr⟩ := affordable_iff.mp h
  obtain ⟨B,hB⟩ := hs.to_soft hl
  exact affordable_iff.mpr ⟨fun i => t (a i),
    (PolySoft.soft_comp Γ.pos ht B).of_le (fun i => hB (a i)), fun i => hr (a i)⟩

theorem Z.unary (hx : Z Γ x) {c : Cmd} (h : Affordable c Γ.L Γ.v
    (fun i => wordResult (intBits (x i))) (fun i => wordResult (intBits (z i)))) :
    Z Γ z := by
  obtain ⟨a,ha⟩ := hx
  have hc := h.rename (offset_inj Γ.next) Γ.store
  simp only [graft_result] at hc
  exact ⟨_,ha.seq Γ.pos hc⟩

theorem Z.binary (hx : Z Γ x) (hy : Z Γ y) {c : Cmd} (h : Affordable c Γ.L Γ.v
    (fun i => pairStore (intBits (x i)) (intBits (y i))) (fun i => wordResult (intBits (z i)))) :
    Z Γ z := by
  obtain ⟨a,ha⟩ := hx.pair hy
  have hc := h.rename (offset_inj Γ.next) Γ.store
  simp only [graft_pair,graft_result] at hc
  exact ⟨_,ha.seq Γ.pos hc⟩

theorem Z.operands (hx : Z Γ x) (hy : Z Γ y) {c : Cmd} (h : Affordable c Γ.L Γ.v
    (fun i => Division.operands (x i,y i)) (fun i => wordResult (intBits (z i)))) :
    Z Γ z := by
  let D := Γ.push (fun _ => [])
  obtain ⟨a,ha⟩ := (hx.weaken (fun _ => [])).pair (hy.weaken (fun _ => []))
  have e (i : ι) : D.store i = Γ.store i := by
    change update (Γ.store i) Γ.next [] = Γ.store i
    exact update_eq_self_iff.mpr (Γ.free i _ le_rfl).symm
  have hc := h.rename (offset_inj Γ.next) Γ.store
  simp only [graft_operands,graft_result] at hc
  change Affordable a Γ.L Γ.v D.store
    (fun i => update (update (D.store i) (Γ.next+1) (intBits (x i))) (Γ.next+2) (intBits (y i))) at ha
  rw [show D.store = Γ.store from funext e] at ha
  exact ⟨_,ha.seq Γ.pos hc⟩

theorem Z.arith (hx : Z Γ x) (hy : Z Γ y) (minus : Bool) :
    Z Γ (fun i => if minus then x i - y i else x i + y i) := by
  apply hx.operands hy (c := Multiply.Stack.arithCmd minus)
  refine affordable_iff.mpr ⟨_,((hx.length.add hy.length).add (Time.const Γ 1)).scale 226,
    fun i => ?_⟩
  have h := Multiply.Stack.arithCmd_runs minus (x i) (y i)
  have he (w : List Bool) : Multiply.Stack.bank (w,[]) = wordResult w := by
    funext r
    rcases r with _|_|_|r <;> rfl
  rw [he] at h
  exact h

theorem Z.add (hx : Z Γ x) (hy : Z Γ y) : Z Γ (fun i => x i + y i) := hx.arith hy false
theorem Z.sub (hx : Z Γ x) (hy : Z Γ y) : Z Γ (fun i => x i - y i) := hx.arith hy true

theorem Z.neg (hx : Z Γ x) : Z Γ (fun i => -x i) :=
  ((Z.const Γ 0).sub hx).congr fun _ => zero_sub _

theorem Z.mul (hx : Z Γ x) (hy : Z Γ y) : Z Γ (fun i => x i * y i) :=
  hx.operands hy (primitive fastMultiply.clean_affordable
    (by intro j; simp only [argLength,length_intBits]; omega)
    (fun i => (x i,y i)) (hx.length.add hy.length))

theorem Z.ediv (hx : Z Γ x) (hg : N Γ g) (hp : ∀ i, 0 < g i) :
    Z Γ (fun i => x i / (g i : ℤ)) :=
  hx.binary hg (primitive (Fraction.roundProgram_affordable false)
    (by intro j; simp only [Fraction.bits,length_intBits]; omega)
    (fun i => ⟨x i,g i,hp i⟩) (hx.length.add hg.length))

theorem N.int (h : N Γ f) : Z Γ (fun i => f i) := h
theorem N.add (h : N Γ f) (h' : N Γ g) : N Γ (fun i => f i + g i) :=
  (h.int.add h'.int).congr fun _ => (Nat.cast_add _ _).symm
theorem N.mul (h : N Γ f) (h' : N Γ g) : N Γ (fun i => f i * g i) :=
  (h.int.mul h'.int).congr fun _ => (Nat.cast_mul _ _).symm
theorem N.div (h : N Γ f) (h' : N Γ g) (hp : ∀ i, 0 < g i) :
    N Γ (fun i => f i / g i) :=
  (h.int.ediv h' hp).congr fun _ => (Int.natCast_ediv _ _).symm

theorem N.sub_of_le (h : N Γ f) (h' : N Γ g) (le : ∀ i, g i ≤ f i) :
    N Γ (fun i => f i - g i) :=
  (h.int.sub h'.int).congr fun i => (Nat.cast_sub (le i)).symm

end Eval

/-! ## Tests and branches that restore the working registers -/

namespace Eval
open Cmd Function
variable {ι κ : Type} {Γ : Ctx ι} {x y z : ι → ℤ} {f g : ι → ℕ} {P Q : ι → Prop}

/-- The sign of a computed word is the condition. -/
def Test (Γ : Ctx ι) (P : ι → Prop) : Prop :=
  ∃ x, Z Γ x ∧ ∀ i, x i < 0 ↔ P i

theorem Test.pull (hp : Test Γ P) (a : κ → ι) : Test (Γ.pull a) (fun i => P (a i)) := by
  obtain ⟨x,hx,hp⟩ := hp
  exact ⟨_,hx.pull a,fun i => hp (a i)⟩

theorem Test.congr (hp : Test Γ P) (e : ∀ i, P i ↔ Q i) : Test Γ Q :=
  (funext fun i => propext (e i)) ▸ hp

theorem Z.erase (hl : Time Γ (fun i => (intBits (x i)).length)) :
    Affordable (Cmd.clear Γ.next) Γ.L Γ.v (Γ.bind x).store Γ.store := by
  refine affordable_iff.mpr ⟨_,(hl.scale 2).add (Time.const Γ 1),fun i => ?_⟩
  have h := clear_runs Γ.next (update (Γ.store i) Γ.next (intBits (x i)))
  have he : update (Γ.store i) Γ.next [] = Γ.store i :=
    update_eq_self_iff.mpr (Γ.free i Γ.next le_rfl).symm
  rw [update_self,update_idem,he] at h
  exact h

theorem selected {r : ℕ} {e a b c : Cmd} {σ τ : ι → Store}
    (h : Affordable c Γ.L Γ.v σ τ) (hs : ∀ i, select (σ i r) e a b = c) :
    Affordable (.branch r e a b) Γ.L Γ.v σ τ := by
  obtain ⟨t,ht,hr⟩ := affordable_iff.mp h
  have htime : Time Γ t := ht
  refine affordable_iff.mpr ⟨_,htime.add (Time.const Γ 1),fun i => ?_⟩
  apply Runs.branch
  rw [hs]
  exact hr i

/-- Compute a test once. Both branches consume its sign word, restoring
the same prefix, so their local register layouts agree. -/
theorem Z.cases (ht : Test Γ P)
    (yes : Z (Γ.pull (Subtype.val : {i // P i} → ι)) (fun i => z i))
    (no : Z (Γ.pull (Subtype.val : {i // ¬P i} → ι)) (fun i => z i)) : Z Γ z := by
  obtain ⟨x,hx,hp⟩ := ht
  have he := Z.erase hx.length
  obtain ⟨c,hc⟩ := hx
  obtain ⟨a,ha⟩ := yes
  obtain ⟨b,hb⟩ := no
  refine ⟨c ;; .branch Γ.next .skip (Cmd.clear Γ.next ;; b) (Cmd.clear Γ.next ;; a),
    hc.seq Γ.pos (Affordable.cases Γ.pos P ?_ ?_)⟩
  · let e := (Subtype.val : {i // P i} → ι)
    apply selected (Γ := Γ.pull e)
      ((he.reindex e).seq (Γ.pull e).pos ha)
    intro i
    change select (update (Γ.store i) Γ.next (intBits (x i)) Γ.next) _ _ _ = _
    rw [update_self,intBits,decide_eq_true ((hp i).mpr i.property)]
    rfl
  · let e := (Subtype.val : {i // ¬P i} → ι)
    apply selected (Γ := Γ.pull e)
      ((he.reindex e).seq (Γ.pull e).pos hb)
    intro i
    change select (update (Γ.store i) Γ.next (intBits (x i)) Γ.next) _ _ _ = _
    rw [update_self,intBits,decide_eq_false (mt (hp i).mp i.property)]
    rfl

theorem N.cases (ht : Test Γ P)
    (yes : N (Γ.pull (Subtype.val : {i // P i} → ι)) (fun i => f i))
    (no : N (Γ.pull (Subtype.val : {i // ¬P i} → ι)) (fun i => f i)) : N Γ f :=
  Z.cases ht yes no

theorem Test.neg (hp : Test Γ P) : Test Γ (fun i => ¬P i) := by
  obtain ⟨x,hx,hp⟩ := hp
  exact ⟨_,hx.neg.sub (Z.const Γ 1),fun i => by dsimp only; rw [← hp i]; omega⟩

theorem Z.lt (hx : Z Γ x) (hy : Z Γ y) : Test Γ (fun i => x i < y i) :=
  ⟨_,hx.sub hy,fun _ => sub_neg⟩

theorem Z.le (hx : Z Γ x) (hy : Z Γ y) : Test Γ (fun i => x i ≤ y i) :=
  (hy.lt hx).neg.congr fun _ => not_lt

theorem N.lt (hf : N Γ f) (hg : N Γ g) : Test Γ (fun i => f i < g i) :=
  (hf.int.lt hg.int).congr fun _ => Nat.cast_lt

theorem N.le (hf : N Γ f) (hg : N Γ g) : Test Γ (fun i => f i ≤ g i) :=
  (hf.int.le hg.int).congr fun _ => Nat.cast_le

theorem Z.ite [DecidablePred P] (ht : Test Γ P) (hx : Z Γ x) (hy : Z Γ y) :
    Z Γ (fun i => if P i then x i else y i) :=
  Z.cases ht ((hx.pull _).congr fun i => (ite_eq_left i.property).symm)
    ((hy.pull _).congr fun i => (ite_eq_right i.property).symm)

theorem N.ite [DecidablePred P] (ht : Test Γ P) (hf : N Γ f) (hg : N Γ g) :
    N Γ (fun i => if P i then f i else g i) :=
  N.cases ht ((hf.pull _).congr fun i => (ite_eq_left i.property).symm)
    ((hg.pull _).congr fun i => (ite_eq_right i.property).symm)

theorem Test.and (hp : Test Γ P) (hq : Test Γ Q) : Test Γ (fun i => P i ∧ Q i) := by
  classical
  obtain ⟨x,hx,hq⟩ := hq
  refine ⟨_,Z.ite hp hx (Z.const Γ 0),fun i => ?_⟩
  by_cases h : P i <;> simp [h,hq]

theorem Test.or (hp : Test Γ P) (hq : Test Γ Q) : Test Γ (fun i => P i ∨ Q i) := by
  classical
  exact (hp.neg.and hq.neg).neg.congr (fun _ => by tauto)

theorem Z.eq (hx : Z Γ x) (hy : Z Γ y) : Test Γ (fun i => x i = y i) :=
  ((hx.le hy).and (hy.le hx)).congr fun _ => le_antisymm_iff.symm

theorem N.eq (hf : N Γ f) (hg : N Γ g) : Test Γ (fun i => f i = g i) :=
  (hf.int.eq hg.int).congr fun _ => Nat.cast_inj

theorem Z.max (hx : Z Γ x) (hy : Z Γ y) : Z Γ (fun i => max (x i) (y i)) :=
  (Z.ite (hx.le hy) hy hx).congr fun _ => (max_def _ _).symm

theorem Z.min (hx : Z Γ x) (hy : Z Γ y) : Z Γ (fun i => min (x i) (y i)) :=
  (Z.ite (hx.le hy) hx hy).congr fun _ => (min_def _ _).symm

theorem Z.toNat (hx : Z Γ x) : N Γ (fun i => (x i).toNat) :=
  (hx.max (Z.const Γ 0)).congr fun _ => by dsimp only; omega

theorem Z.natAbs (hx : Z Γ x) : N Γ (fun i => (x i).natAbs) :=
  (hx.max hx.neg).congr fun _ => by rw [Int.natCast_natAbs,abs_eq_max_neg]

theorem N.sub (hf : N Γ f) (hg : N Γ g) : N Γ (fun i => f i - g i) :=
  (hf.int.sub hg.int).toNat.congr fun _ => by omega

theorem Test.all (S : Finset κ) {p : ι → κ → Prop} (h : ∀ k ∈ S, Test Γ (fun i => p i k)) :
    Test Γ (fun i => ∀ k ∈ S, p i k) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,Z.const Γ (-1),fun _ => by simp⟩
  | @insert a S ha ih =>
    exact ((h a (by simp)).and (ih fun k hk => h k (by simp [hk]))).congr
      fun _ => by simp

theorem Test.any (S : Finset κ) {p : ι → κ → Prop} (h : ∀ k ∈ S, Test Γ (fun i => p i k)) :
    Test Γ (fun i => ∃ k ∈ S, p i k) := by
  classical
  exact (Test.all S (p := fun i k => ¬ p i k) (fun k hk => (h k hk).neg)).neg.congr
    fun _ => by simp

end Eval

/-! ## A binary loop counter with an empty stack as its stopping condition -/

namespace Eval
open Cmd Division Function

/-- Discard an old accumulator and replace it by the next value. -/
def replaceTop : Cmd := Cmd.clear 0 ;; Multiply.Stack.move 1 0 2

theorem replaceTop_runs (a b : List Bool) :
    Runs replaceTop (pairStore a b) (2*a.length+1+(8*b.length+2)) (wordResult b) := by
  have h := clear_runs 0 (pairStore a b)
  have he : update (pairStore a b) 0 [] = pairStore [] b := by
    funext r
    cases r <;> rfl
  rw [he] at h
  have hm := Multiply.Stack.move_runs (a := 1) (b := 0) (t := 2)
    (by decide) (by decide) (by decide) (pairStore [] b) rfl
  apply (h.seq hm).congr
  funext r
  rcases r with _|_|r
  · exact List.append_nil b
  · rfl
  · rfl

/-- With n iterations left, the next body will see index n-1. -/
def counterWord : ℕ → List Bool
  | 0 => []
  | j+1 => intBits j

theorem counterWord_ne {k : ℕ} (hk : 0 < k) : counterWord k ≠ [] := by
  cases k with
  | zero => omega
  | succ k => exact List.cons_ne_nil _ _

def tick : Cmd :=
  (Multiply.Stack.move 0 1 2 ;; WidthCost.pushList 2 (intBits 1)) ;;
    Multiply.Stack.arithCmd true ;; .branch 0 .skip .skip (Cmd.clear 0)

theorem tick_runs (k : ℕ) :
    Runs tick (wordResult (intBits k)) (234*(intBits k).length+700)
      (wordResult (counterWord k)) := by
  have hm := Multiply.Stack.move_runs (a := 0) (b := 1) (t := 2)
    (by decide) (by decide) (by decide) (wordResult (intBits k)) rfl
  have hp : Runs (Multiply.Stack.move 0 1 2 ;; WidthCost.pushList 2 (intBits 1))
      (wordResult (intBits k)) (8*(intBits k).length+2+2) (operands (k,1)) := by
    have h1 : (intBits 1).length = 2 := by decide
    apply ((hm.seq (WidthCost.pushList_runs _ _ _)).mono ?_).congr
    · funext r
      rcases r with _|_|_|r
      · rfl
      · exact List.append_nil _
      · exact List.append_nil _
      · rfl
    · rw [h1]
      exact le_rfl
  have hsub : Runs (Multiply.Stack.arithCmd true) (operands (k,1))
      (226*((intBits k).length+2+1)) (wordResult (intBits ((k : ℤ)-1))) := by
    have h := Multiply.Stack.arithCmd_runs true k 1
    have he (w : List Bool) : Multiply.Stack.bank (w,[]) = wordResult w := by
      funext r
      rcases r with _|_|_|r <;> rfl
    rw [he,Multiply.Stack.width,show (intBits 1).length = 2 by decide] at h
    exact h
  have hcheck : Runs (.branch 0 .skip .skip (Cmd.clear 0))
      (wordResult (intBits ((k : ℤ)-1))) 6 (wordResult (counterWord k)) := by
    apply Runs.branch
    cases k with
    | zero =>
      change Runs (Cmd.clear 0) (wordResult (intBits (-1))) 5 (wordResult [])
      have h := clear_runs 0 (wordResult (intBits (-1)))
      have he : (wordResult (intBits (-1)) 0).length = 2 := by decide
      rw [he] at h
      apply h.congr
      funext r
      cases r <;> rfl
    | succ j =>
      rw [show ((j+1 : ℕ) : ℤ)-1 = j by omega,counterWord]
      have e : select (wordResult (intBits j) 0) .skip .skip (Cmd.clear 0) = .skip := by
        simp [wordResult,intBits,select,show ¬ (j : ℤ) < 0 by omega]
      rw [e]
      exact Runs.skip.mono (by decide)
  have h := (hp.seq (hsub.seq hcheck)).mono (show 8*(intBits k).length+2+2+
    (226*((intBits k).length+2+1)+6) ≤ 234*(intBits k).length+700 by omega)
  exact h

theorem insert_acc (a b : List Bool) :
    graft (gap 1) (wordResult a) (pairStore [] b) = pairStore a b := by
  funext r
  rcases r with _|_|r
  · exact graft_apply (gap_inj 1) (wordResult a) (pairStore [] b) 0
  · exact Function.extend_apply' _ _ _ (by
      rintro ⟨x,hx⟩
      unfold gap at hx
      split at hx <;> omega)
  · have h := graft_apply (gap_inj 1) (wordResult a) (pairStore [] b) (r+1)
    rw [show gap 1 (r+1) = r+2 by unfold gap; split <;> omega] at h
    exact h

def tickWithAcc : Cmd := tick.rename (gap 1)

theorem tickWithAcc_runs (k : ℕ) (a : List Bool) :
    Runs tickWithAcc (pairStore (intBits k) a) (234*(intBits k).length+700)
      (pairStore (counterWord k) a) := by
  have h := (tick_runs k).rename (gap_inj 1) (pairStore [] a)
  rw [insert_acc,insert_acc] at h
  exact h

variable {ι : Type} {Γ : Ctx ι} {x : ι → ℤ} {f : ι → ℕ} {a b : ι → List Bool}

def Ctx.state (Γ : Ctx ι) (k : ι → ℕ) (acc : ι → ℤ) :=
  ((Γ.push (fun i => counterWord (k i))).bind acc).store

theorem tick_affordable (x : ι → ℤ) (hl : Time Γ (fun i => (intBits (f i)).length)) :
    Affordable (tickWithAcc.rename (offset Γ.next)) Γ.L Γ.v
      ((Γ.bind (fun i => f i)).bind x).store (Γ.state f x) := by
  refine affordable_iff.mpr ⟨_,(hl.scale 234).add (Time.const Γ 700),fun i => ?_⟩
  have ht := (tickWithAcc_runs (f i) (intBits (x i))).rename (offset_inj Γ.next) (Γ.store i)
  rw [graft_pair,graft_pair] at ht
  exact ht

theorem replace_affordable (ha : Time Γ (fun i => (a i).length))
    (hb : Time Γ (fun i => (b i).length)) :
    Affordable (replaceTop.rename (offset Γ.next)) Γ.L Γ.v
      ((Γ.push a).push b).store (Γ.push b).store := by
  refine affordable_iff.mpr ⟨_,((ha.scale 2).add (Time.const Γ 1)).add
    ((hb.scale 8).add (Time.const Γ 2)),fun i => ?_⟩
  have h := (replaceTop_runs (a i) (b i)).rename (offset_inj Γ.next) (Γ.store i)
  rw [graft_pair,graft_result] at h
  exact h

end Eval

/-!
## Uniform iteration with a single integer accumulator

Iteration starts at index k-1 and ends at zero. The same command is used at
each index. The bound on k is only used in the time proof.
-/

namespace Eval
open Cmd Function
variable {ι : Type} {Γ : Ctx ι} {k f : ι → ℕ} {x y : ι → ℤ}

abbrev Step (k : ι → ℕ) := {p : ι × ℕ // p.2 < k p.1}

def source : Step k → ι := fun t => t.val.1
def index : Step k → ℕ := fun t => t.val.2

theorem index_lt (t : Step k) : index t < k (source t) := t.property

def Ctx.scope (Γ : Ctx ι) (k : ι → ℕ) :=
  (Γ.pull (source (k := k))).bind (fun t => index t)

theorem Z.scope (h : Z Γ x) (k : ι → ℕ) :
    Z (Γ.scope k) (fun t => x (source t)) :=
  (h.pull source).bind _

theorem N.scope (h : N Γ f) (k : ι → ℕ) :
    N (Γ.scope k) (fun t => f (source t)) := Z.scope h k

theorem Poly.scope (h : Poly Γ f) (k : ι → ℕ) :
    Poly (Γ.scope k) (fun t => f (source t)) := h.pull source

theorem Poly.index (hk : Poly Γ k) : Poly (Γ.scope k) Eval.index :=
  (hk.scope k).of_le fun t => (index_lt t).le

theorem Poly.bits (h : Poly Γ f) : Time Γ (fun i => (intBits (f i)).length) := by
  apply (h.time.add (Time.const Γ 2)).of_le
  intro i
  rw [length_intBits,Int.natAbs_natCast]
  have hsize : (f i).size ≤ f i := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

theorem N.index (hk : Poly Γ k) : N (Γ.scope k) Eval.index :=
  Z.last hk.index.bits

/-- An affordable bound for every iteration can be made independent of its index. -/
theorem Time.uniform {d : Step k → ℕ} (h : Time (Γ.scope k) d) :
    ∃ b, Time Γ b ∧ ∀ t, d t ≤ b (source t) := by
  obtain ⟨a,B,h⟩ := h
  exact ⟨fun i => ⌊(Γ.v i : ℝ)^a * B.soft (Γ.L i + Γ.v i)⌋₊,
    ⟨a,B,fun i => Nat.floor_le (mul_nonneg (by positivity) (B.soft_nonneg _))⟩,
    fun t => Nat.le_floor (h t)⟩

theorem Ctx.state_apply (Γ : Ctx ι) (k : ι → ℕ) (x : ι → ℤ) (i : ι) :
    Γ.state k x i =
      update (update (Γ.store i) Γ.next (counterWord (k i))) (Γ.next+1) (intBits (x i)) := rfl

theorem Ctx.guard (Γ : Ctx ι) (k : ι → ℕ) (x : ι → ℤ) (i : ι) :
    Γ.state k x i Γ.next = counterWord (k i) := by
  rw [Ctx.state_apply,update_of_ne (by omega),update_self]

/-- A body computes a new value with the current index and accumulator available.
The old accumulator is erased before advancing the counter. -/
theorem loopBody (hj : Time Γ (fun i => (intBits (f i)).length))
    (hx : Time Γ (fun i => (intBits (x i)).length))
    (hy : Z ((Γ.bind (fun i => f i)).bind x) y) :
    ∃ c, Affordable c Γ.L Γ.v (Γ.state (fun i => f i+1) x) (Γ.state f y) := by
  let A := Γ.bind (fun i => f i)
  have move := replace_affordable (Γ := A) (a := fun i => intBits (x i))
    (b := fun i => intBits (y i)) hx hy.length
  obtain ⟨c,h⟩ := hy
  exact ⟨_,h.seq Γ.pos (move.seq Γ.pos (tick_affordable y hj))⟩

theorem loopStart (hk : N Γ k) (hx : Z Γ x) :
    ∃ c, Affordable c Γ.L Γ.v Γ.store (Γ.state k x) := by
  obtain ⟨c,hc⟩ := hk.int.pair hx
  exact ⟨_,hc.seq Γ.pos (tick_affordable x hk.length)⟩

theorem loopEnd (hx : Time Γ (fun i => (intBits (x i)).length)) :
    ∃ c, Affordable c Γ.L Γ.v (Γ.state (fun _ => 0) x) (Γ.bind x).store :=
  ⟨_,replace_affordable (Γ := Γ) (a := fun _ => []) (b := fun i => intBits (x i))
    (Time.const Γ 0) hx⟩

def loopState (Γ : Ctx ι) (k : ι → ℕ) (a : ι → ℕ → ℤ) (i : ι) (j : ℕ) : Store :=
  Γ.state (fun i => k i - j) (fun i => a i (k i-j)) i

theorem loopState_guard (Γ : Ctx ι) (k : ι → ℕ) (a : ι → ℕ → ℤ) (i : ι) (j : ℕ) :
    loopState Γ k a i j Γ.next = counterWord (k i-j) := Γ.guard _ _ i

def backwards (t : Step k) : Step k :=
  ⟨(source t,k (source t)-index t-1),by
    change k (source t)-index t-1 < k (source t)
    have := index_lt t
    omega⟩

theorem runLoop (hk : Poly Γ k) (a : ι → ℕ → ℤ) {cmd : Cmd}
    (body : Affordable cmd (Γ.L ∘ source) (Γ.v ∘ source)
      ((Γ.pull (source (k := k))).state (fun t => index t+1) (fun t => a (source t) (index t+1)))
      ((Γ.pull (source (k := k))).state index (fun t => a (source t) (index t)))) :
    Affordable (.loop Γ.next cmd) Γ.L Γ.v (Γ.state k (fun i => a i (k i)))
      (Γ.state (fun _ => 0) (fun i => a i 0)) := by
  have hr := body.reindex (backwards (k := k))
  let s := loopState Γ k a
  have hin : ((Γ.pull source).state (fun t => index t+1) (fun t => a (source t) (index t+1))
      ∘ backwards) = (fun t : Step k => s (source t) (index t)) := by
    funext t
    have := index_lt t
    simp only [s,loopState,Ctx.state_apply,Ctx.pull,comp_apply,backwards,source,index]
    simp only [source,index] at this
    rw [show k t.val.1 - t.val.2 - 1 + 1 = k t.val.1 - t.val.2 by omega]
  have hout : ((Γ.pull source).state index (fun t => a (source t) (index t))
      ∘ backwards) = (fun t : Step k => s (source t) (index t+1)) := by
    funext t
    simp only [s,loopState,Ctx.state_apply,Ctx.pull,comp_apply,backwards,source,index,Nat.sub_sub]
  rw [hin,hout] at hr
  obtain ⟨C,l,hk⟩ := hk
  have run := Affordable.loop (c := cmd) (r := Γ.next) (K := k) (s := s) Γ.pos C l hk
    (fun i j hj => by unfold s; rw [loopState_guard]; exact counterWord_ne (by omega))
    (fun i => by unfold s; rw [loopState_guard,Nat.sub_self]; rfl) hr
  have h0 : (fun i => s i 0) = Γ.state k (fun i => a i (k i)) := by
    funext i
    simp only [s,loopState,Ctx.state_apply,Nat.sub_zero]
  have h1 : (fun i => s i (k i)) = Γ.state (fun _ => 0) (fun i => a i 0) := by
    funext i
    simp only [s,loopState,Ctx.state_apply,Nat.sub_self]
  rw [h0,h1] at run
  exact run

/-- The invariant a i j is the value after the indices in [j,k i) have been processed. -/
theorem Z.fold (hk : N Γ k) (hp : Poly Γ k) (a : ι → ℕ → ℤ)
    (init : Z Γ (fun i => a i (k i)))
    (size : ∃ d, Time Γ d ∧ ∀ i j, j ≤ k i → (intBits (a i j)).length ≤ d i)
    (step : Z ((Γ.scope k).bind (fun t => a (source t) (index t+1)))
      (fun t => a (source t) (index t))) :
    Z Γ (fun i => a i 0) := by
  obtain ⟨d,hd,hsize⟩ := size
  have hlen : Time (Γ.pull (source (k := k)))
      (fun t => (intBits (a (source t) (index t+1))).length) :=
    (hd.pull source).of_le fun t => hsize _ _ (index_lt t)
  obtain ⟨c,hc⟩ := loopBody (Γ := Γ.pull (source (k := k))) (f := index)
    (x := fun t => a (source t) (index t+1)) hp.index.bits hlen step
  obtain ⟨p,hp'⟩ := loopStart hk init
  obtain ⟨q,hq⟩ := loopEnd (Γ := Γ) (x := fun i => a i 0)
    (hd.of_le fun i => hsize _ _ (Nat.zero_le _))
  exact ⟨_,hp'.seq Γ.pos ((runLoop hp a hc).seq Γ.pos hq)⟩

end Eval

/-! ## Sums and products evaluated by a counted loop -/

namespace Eval
variable {ι κ : Type} {Γ : Ctx ι} {k f : ι → ℕ} {x : ι → ℤ}

theorem Z.foldLinear (hk : N Γ k) (hp : Poly Γ k) (a : ι → ℕ → ℤ)
    (init : Z Γ (fun i => a i (k i)))
    {d : Step k → ℕ} (cost : Time (Γ.scope k) d)
    (grow : ∀ t, (intBits (a (source t) (Eval.index t))).length ≤
      d t + (intBits (a (source t) (index t+1))).length)
    (step : let S := (Γ.scope k).bind (fun t => a (source t) (index t+1))
            Z S (fun t => a (source t) (index t+1)) →
            Z S (fun t => a (source t) (Eval.index t))) :
    Z Γ (fun i => a i 0) := by
  obtain ⟨b,hb,bd⟩ := cost.uniform
  let u (i : ι) := (intBits (a i (k i))).length
  have size (i : ι) (j r : ℕ) (hjr : j+r = k i) :
      (intBits (a i j)).length ≤ r*b i+u i := by
    induction r generalizing j with
    | zero =>
      rw [show j = k i by omega,zero_mul,zero_add]
    | succ r ih =>
      let t : Step k := ⟨(i,j),by change j < k i; omega⟩
      have h := (grow t).trans (Nat.add_le_add (bd t) (ih (j+1) (by omega)))
      change (intBits (a i j)).length ≤ b i+(r*b i+u i) at h
      rw [Nat.succ_mul]
      omega
  have hu : Time Γ (fun i => k i*b i+u i) := (hb.mul hp).add init.length
  have bound (i : ι) (j : ℕ) (hj : j ≤ k i) :
      (intBits (a i j)).length ≤ k i*b i+u i :=
    (size i j (k i-j) (by omega)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  apply Z.fold hk hp a init ⟨_,hu,bound⟩
  exact step (Z.last (Γ := Γ.scope k) ((hu.pull source).of_le
    fun t => bound _ _ (index_lt t)))

theorem Z.sum (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℤ)
    (hF : Z (Γ.scope k) (fun t => F (source t) (Eval.index t))) :
    Z Γ (fun i => ∑ j ∈ range (k i), F i j) := by
  let a (i : ι) (j : ℕ) := ∑ r ∈ Ico j (k i), F i r
  have he (t : Step k) : a (source t) (Eval.index t) =
      F (source t) (Eval.index t) + a (source t) (index t+1) :=
    sum_eq_sum_Ico_succ_bot (index_lt t) _
  have h0 : Z Γ (fun i => a i (k i)) := (Z.const Γ 0).congr fun _ => by simp [a]
  apply Z.congr (Z.foldLinear hk hp a h0 hF.length ?_ ?_)
  · intro i
    simp [a]
  · intro t
    rw [he]
    simp only [WidthCost.length_intBits_len]
    have := WidthCost.Expr.len_add (F (source t) (Eval.index t)) (a (source t) (index t+1))
    omega
  · intro S h
    exact ((hF.bind _).add h).congr fun t => (he t).symm

theorem Z.prod (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℤ)
    (hF : Z (Γ.scope k) (fun t => F (source t) (Eval.index t))) :
    Z Γ (fun i => ∏ j ∈ range (k i), F i j) := by
  let a (i : ι) (j : ℕ) := ∏ r ∈ Ico j (k i), F i r
  have he (t : Step k) : a (source t) (Eval.index t) =
      F (source t) (Eval.index t) * a (source t) (index t+1) :=
    prod_eq_prod_Ico_succ_bot (index_lt t) _
  have h0 : Z Γ (fun i => a i (k i)) := (Z.const Γ 1).congr fun _ => by simp [a]
  apply Z.congr (Z.foldLinear hk hp a h0 hF.length ?_ ?_)
  · intro i
    simp [a]
  · intro t
    rw [he]
    simp only [WidthCost.length_intBits_len]
    have := WidthCost.Expr.len_mul (F (source t) (Eval.index t)) (a (source t) (index t+1))
    omega
  · intro S h
    exact ((hF.bind _).mul h).congr fun t => (he t).symm

theorem N.sum (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℕ)
    (hF : N (Γ.scope k) (fun t => F (source t) (Eval.index t))) :
    N Γ (fun i => ∑ j ∈ range (k i), F i j) :=
  (Z.sum hk hp (fun i j => F i j) hF).congr fun _ => by simp

theorem N.prod (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℕ)
    (hF : N (Γ.scope k) (fun t => F (source t) (Eval.index t))) :
    N Γ (fun i => ∏ j ∈ range (k i), F i j) :=
  (Z.prod hk hp (fun i j => F i j) hF).congr fun _ => by simp

theorem Z.pow (hx : Z Γ x) (hk : N Γ k) (hp : Poly Γ k) :
    Z Γ (fun i => x i ^ k i) :=
  (Z.prod hk hp (fun i _ => x i) (hx.scope k)).congr fun _ => by simp

theorem N.pow (hf : N Γ f) (hk : N Γ k) (hp : Poly Γ k) :
    N Γ (fun i => f i ^ k i) :=
  (hf.int.pow hk hp).congr fun _ => by simp

theorem N.factorial (hk : N Γ k) (hp : Poly Γ k) : N Γ (fun i => (k i).factorial) :=
  (N.prod hk hp (fun _ j => j+1) ((N.index hp).add (N.const _ 1))).congr
    fun _ => (Nat.factorial_eq_prod_range_add_one _).symm

theorem N.choose (hf : N Γ f) (hk : N Γ k) (hp : Poly Γ k) :
    N Γ (fun i => (f i).choose (k i)) := by
  have desc := N.prod hk hp (fun i j => f i-j) ((hf.scope k).sub (N.index hp))
  exact (desc.div (hk.factorial hp) (fun _ => Nat.factorial_pos _)).congr fun _ => by
    rw [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial_eq_prod_range]

/-- Fixed finite index sets are unrolled once when the command is chosen. -/
theorem Z.sumFin (S : Finset κ) (F : ι → κ → ℤ) (h : ∀ j ∈ S, Z Γ (fun i => F i j)) :
    Z Γ (fun i => ∑ j ∈ S, F i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Z.const Γ 0).congr fun _ => by simp
  | @insert j S hj ih =>
    exact ((h j (by simp)).add (ih fun s hs => h s (by simp [hs]))).congr fun _ =>
      (sum_insert hj).symm

theorem N.sumFin (S : Finset κ) (F : ι → κ → ℕ) (h : ∀ j ∈ S, N Γ (fun i => F i j)) :
    N Γ (fun i => ∑ j ∈ S, F i j) :=
  (Z.sumFin S (fun i j => F i j) h).congr fun _ => by simp

end Eval

/-! ## Computable rational functions with unreduced, positive denominators -/

namespace Eval
open Division

variable {ι κ : Type} {Γ : Ctx ι} {u v : ι → ℚ} {x : ι → ℤ} {f k : ι → ℕ}
  {P : ι → Prop}

/-- Both components can be computed from the same input. Reduction by a gcd is unnecessary. -/
def Q (Γ : Ctx ι) (u : ι → ℚ) : Prop :=
  ∃ r : ι → Fraction, Z Γ (fun i => (r i).num) ∧ N Γ (fun i => (r i).den) ∧
    ∀ i, (r i).value = u i

theorem Q.fraction (hx : Z Γ x) (hf : N Γ f) (pos : ∀ i, 0 < f i)
    (val : ∀ i, (x i : ℚ) / f i = u i) : Q Γ u :=
  ⟨fun i => ⟨x i,f i,pos i⟩,hx,hf,val⟩

theorem Q.const (Γ : Ctx ι) (c : ℚ) : Q Γ (fun _ => c) :=
  Q.fraction (Z.const Γ c.num) (N.const Γ c.den) (fun _ => c.den_pos) (fun _ => Rat.num_div_den c)

theorem Z.rat (h : Z Γ x) : Q Γ (fun i => x i) :=
  Q.fraction h (N.const Γ 1) (fun _ => one_pos) (fun _ => by simp)

theorem N.rat (h : N Γ f) : Q Γ (fun i => f i) :=
  Q.fraction h.int (N.const Γ 1) (fun _ => one_pos) (fun _ => by simp)

theorem Q.congr (h : Q Γ u) (he : ∀ i, u i = v i) : Q Γ v := funext he ▸ h

theorem Q.pull (h : Q Γ u) (a : κ → ι) : Q (Γ.pull a) (fun i => u (a i)) := by
  obtain ⟨r,hn,hd,hv⟩ := h
  exact ⟨r ∘ a,hn.pull a,hd.pull a,fun i => hv (a i)⟩

theorem Q.scope (h : Q Γ u) (k : ι → ℕ) : Q (Γ.scope k) (fun t => u (source t)) := by
  obtain ⟨r,hn,hd,hv⟩ := h
  exact ⟨r ∘ source,hn.scope k,hd.scope k,fun t => hv (source t)⟩

theorem Q.cases (ht : Test Γ P)
    (yes : Q (Γ.pull (Subtype.val : {i // P i} → ι)) (fun i => u i))
    (no : Q (Γ.pull (Subtype.val : {i // ¬P i} → ι)) (fun i => u i)) : Q Γ u := by
  classical
  obtain ⟨a,an,ad,av⟩ := yes
  obtain ⟨b,bn,bd,bv⟩ := no
  let r (i : ι) := if h : P i then a ⟨i,h⟩ else b ⟨i,h⟩
  have hy (i : {i // P i}) : r i = a i := by simp [r,i.property]
  have hn (i : {i // ¬P i}) : r i = b i := by simp [r,i.property]
  refine ⟨r,Z.cases ht (an.congr fun i => ?_) (bn.congr fun i => ?_),
    N.cases ht (ad.congr fun i => ?_) (bd.congr fun i => ?_), fun i => ?_⟩
  · exact congrArg Fraction.num (hy i).symm
  · exact congrArg Fraction.num (hn i).symm
  · exact congrArg Fraction.den (hy i).symm
  · exact congrArg Fraction.den (hn i).symm
  · unfold r
    split
    · exact av _
    · exact bv _

theorem Q.ite [DecidablePred P] (ht : Test Γ P) (hu : Q Γ u) (hv : Q Γ v) :
    Q Γ (fun i => if P i then u i else v i) :=
  Q.cases ht ((hu.pull _).congr fun i => (ite_eq_left i.property).symm)
    ((hv.pull _).congr fun i => (ite_eq_right i.property).symm)

theorem Q.add (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => u i + v i) := by
  obtain ⟨a,an,ad,av⟩ := hu
  obtain ⟨b,bn,bd,bv⟩ := hv
  exact ⟨fun i => (a i).add (b i),(an.mul bd.int).add (bn.mul ad.int),ad.mul bd,
    fun i => by rw [Fraction.add_value,av,bv]⟩

theorem Q.neg (hu : Q Γ u) : Q Γ (fun i => -u i) := by
  obtain ⟨a,an,ad,av⟩ := hu
  exact ⟨fun i => (a i).neg,an.neg,ad,fun i => by simp [← av i,Fraction.neg,Fraction.value,neg_div]⟩

theorem Q.sub (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => u i - v i) :=
  (hu.add hv.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem Q.mul (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => u i * v i) := by
  obtain ⟨a,an,ad,av⟩ := hu
  obtain ⟨b,bn,bd,bv⟩ := hv
  exact ⟨fun i => (a i).mul (b i),an.mul bn,ad.mul bd,
    fun i => by rw [Fraction.mul_value,av,bv]⟩

theorem Q.inv (hu : Q Γ u) : Q Γ (fun i => (u i)⁻¹) := by
  obtain ⟨a,an,ad,av⟩ := hu
  apply Q.cases (an.eq (Z.const Γ 0))
  · exact (Q.const _ 0).congr fun i => by simp [← av i,Fraction.value,i.property]
  · let e := (Subtype.val : {i // (a i).num ≠ 0} → ι)
    have h := an.pull e
    have d := (ad.pull e).int
    refine ⟨fun i => (a i).inv i.property,Z.ite (h.lt (Z.const _ 0)) d.neg d,h.natAbs,?_⟩
    intro i
    rw [Fraction.inv_value,av]

theorem Q.div (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => u i / v i) :=
  (hu.mul hv.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem Q.le (hu : Q Γ u) (hv : Q Γ v) : Test Γ (fun i => u i ≤ v i) := by
  obtain ⟨a,an,ad,av⟩ := hu.sub hv
  apply (an.le (Z.const Γ 0)).congr
  intro i
  change ∀ i, (a i).value = u i - v i at av
  rw [← show u i - v i ≤ 0 ↔ u i ≤ v i from sub_nonpos,← av i,Fraction.value,
    div_le_iff₀ (by exact_mod_cast (a i).positive),zero_mul]
  exact_mod_cast Iff.rfl

theorem Q.max (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => max (u i) (v i)) :=
  (Q.ite (hu.le hv) hv hu).congr fun _ => (max_def _ _).symm

theorem Q.min (hu : Q Γ u) (hv : Q Γ v) : Q Γ (fun i => min (u i) (v i)) :=
  (Q.ite (hu.le hv) hu hv).congr fun _ => (min_def _ _).symm

theorem Q.floor (hu : Q Γ u) : Z Γ (fun i => ⌊u i⌋) := by
  obtain ⟨a,an,ad,av⟩ := hu
  exact (an.ediv ad (fun i => (a i).positive)).congr fun i => by
    rw [← av i,Fraction.value,Rat.floor_intCast_div_natCast]

theorem Q.ceil (hu : Q Γ u) : Z Γ (fun i => ⌈u i⌉) := by
  obtain ⟨a,an,ad,av⟩ := hu
  exact (an.neg.ediv ad (fun i => (a i).positive)).neg.congr fun i => by
    rw [← av i,Fraction.value,Rat.ceil_intCast_div_natCast]

theorem Q.pow (hu : Q Γ u) (hk : N Γ k) (hp : Poly Γ k) :
    Q Γ (fun i => u i ^ k i) := by
  obtain ⟨a,an,ad,av⟩ := hu
  exact Q.fraction (an.pow hk hp) (ad.pow hk hp)
    (fun i => pow_pos (a i).positive _) fun i => by
      rw [← av i,Fraction.value,div_pow,Int.cast_pow,Nat.cast_pow]

theorem Q.zpow (hu : Q Γ u) (hx : Z Γ x) (hp : Poly Γ (fun i => (x i).natAbs)) :
    Q Γ (fun i => u i ^ x i) := by
  have h := hu.pow hx.natAbs hp
  apply (Q.ite (hx.lt (Z.const Γ 0)) h.inv h).congr
  intro i
  split
  · rw [← zpow_natCast,← zpow_neg,show -((x i).natAbs : ℤ) = x i by omega]
  · rw [← zpow_natCast,show ((x i).natAbs : ℤ) = x i by omega]

theorem Q.sumFin (S : Finset κ) (F : ι → κ → ℚ) (h : ∀ j ∈ S, Q Γ (fun i => F i j)) :
    Q Γ (fun i => ∑ j ∈ S, F i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Q.const Γ 0).congr fun _ => by simp
  | @insert j S hj ih =>
    exact ((h j (by simp)).add (ih fun s hs => h s (by simp [hs]))).congr fun _ =>
      (sum_insert hj).symm

theorem Q.prodFin (S : Finset κ) (F : ι → κ → ℚ) (h : ∀ j ∈ S, Q Γ (fun i => F i j)) :
    Q Γ (fun i => ∏ j ∈ S, F i j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Q.const Γ 1).congr fun _ => by simp
  | @insert j S hj ih =>
    exact ((h j (by simp)).mul (ih fun s hs => h s (by simp [hs]))).congr fun _ =>
      (prod_insert hj).symm

end Eval

/-! ## Rational loops without an externally supplied coefficient table -/

namespace Eval
open Division

variable {ι : Type} {Γ : Ctx ι} {k : ι → ℕ}

/-- Extend a term's representation off the index range. No out-of-range term is evaluated. -/
theorem Q.terms (F : ι → ℕ → ℚ) (hF : Q (Γ.scope k) (fun t => F (source t) (index t))) :
    ∃ a : ι → ℕ → Fraction,
      Z (Γ.scope k) (fun t => (a (source t) (index t)).num) ∧
      N (Γ.scope k) (fun t => (a (source t) (index t)).den) ∧
      ∀ i j, j < k i → (a i j).value = F i j := by
  obtain ⟨r,hn,hd,hv⟩ := hF
  let a (i : ι) (j : ℕ) := if h : j < k i then r ⟨(i,j),h⟩ else ⟨0,1,one_pos⟩
  have e (t : Step k) : a (source t) (index t) = r t := by
    unfold a
    rw [dite_eq_left (index_lt t)]
    rfl
  refine ⟨a,hn.congr (fun t => congrArg Fraction.num (e t).symm),
    hd.congr (fun t => congrArg Fraction.den (e t).symm),fun i j h => ?_⟩
  unfold a
  rw [dite_eq_left h]
  exact hv ⟨(i,j),h⟩

theorem Q.prod (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℚ)
    (hF : Q (Γ.scope k) (fun t => F (source t) (index t))) :
    Q Γ (fun i => ∏ j ∈ range (k i), F i j) := by
  obtain ⟨a,hn,hd,hv⟩ := Q.terms F hF
  apply Q.fraction (Z.prod hk hp (fun i j => (a i j).num) hn)
    (N.prod hk hp (fun i j => (a i j).den) hd)
    (fun i => prod_pos (fun j _ => (a i j).positive))
  intro i
  rw [Int.cast_prod,Nat.cast_prod,← prod_div_distrib]
  exact prod_congr rfl fun j hj => hv i j (mem_range.mp hj)

private theorem scaleTerm (a : Fraction) (D : ℕ) (hD : 0 < D) (hd : a.den ∣ D) :
    ((a.num * (D/a.den : ℕ) : ℤ) : ℚ) / D = a.value := by
  have he : ((D / a.den : ℕ) : ℚ) * a.den = D := by exact_mod_cast Nat.div_mul_cancel hd
  rw [Int.cast_mul,Int.cast_natCast,Fraction.value]
  have hp : (0 : ℚ) < a.den := by exact_mod_cast a.positive
  have hq : (0 : ℚ) < D := by exact_mod_cast hD
  rw [div_eq_div_iff hq.ne' hp.ne',mul_assoc,he]

/-- Multiply denominators once. Each term uses an exact integer quotient to
scale its numerator. Both loops read their index from the binary counter. -/
theorem Q.sum (hk : N Γ k) (hp : Poly Γ k) (F : ι → ℕ → ℚ)
    (hF : Q (Γ.scope k) (fun t => F (source t) (index t))) :
    Q Γ (fun i => ∑ j ∈ range (k i), F i j) := by
  obtain ⟨a,hn,hd,hv⟩ := Q.terms F hF
  let D (i : ι) := ∏ j ∈ range (k i), (a i j).den
  have hD : N Γ D := N.prod hk hp (fun i j => (a i j).den) hd
  have hpos (i : ι) : 0 < D i := prod_pos fun j _ => (a i j).positive
  let w (i : ι) (j : ℕ) := (a i j).num * (D i / (a i j).den : ℕ)
  have hw := (hD.scope k).div hd (fun t => (a (source t) (index t)).positive)
  apply Q.fraction (Z.sum hk hp w (hn.mul hw.int)) hD hpos
  intro i
  rw [Int.cast_sum,Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  exact (scaleTerm (a i j) (D i) (hpos i)
    (dvd_prod_of_mem (fun j => (a i j).den) hj)).trans (hv i j (mem_range.mp hj))

end Eval

/-!
## A table-free evaluation of the power sums of Section 13.15

The summation identity for forward differences involves at most l+1 terms for
degree l. In particular the command never loops up to the cell displacement n.
-/

namespace Eval

def difference (l j : ℕ) : ℤ :=
  ∑ t ∈ range (j+1), (-1 : ℤ)^(j-t) * (j.choose t : ℤ) * ((t : ℤ)+1)^l

theorem powerSum_difference (n l : ℕ) :
    (Series.powerSum n l : ℤ) =
      ∑ j ∈ range (l+1), (n.choose (j+1) : ℤ) * difference l j := by
  let a (j : ℕ) := (n.choose (j+1) : ℤ) * (fwdDiff (1 : ℤ))^[j] (fun x => x^l) 1
  have h : (Series.powerSum n l : ℤ) = ∑ j ∈ range n, a j := by
    simpa only [Series.powerSum,Nat.cast_sum,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
      nsmul_eq_mul,mul_one,add_comm (1 : ℤ),a] using
      (sum_range_shift_eq_sum_fwdDiff_iter (1 : ℤ) (fun x => x^l) 1 n)
  have bound : ∑ j ∈ range n, a j = ∑ j ∈ range (l+1), a j := by
    rcases le_total n (l+1) with hn|hn
    · refine sum_subset (range_mono hn) ?_
      intro j _ hj
      have hnj : n < j+1 := by rw [mem_range] at hj; omega
      simp [a,Nat.choose_eq_zero_of_lt hnj]
    · symm
      refine sum_subset (range_mono hn) ?_
      intro j _ hj
      have hlj : l < j := by rw [mem_range] at hj; omega
      simp [a,fwdDiff_iter_pow_eq_zero_of_lt hlj]
  rw [h,bound]
  refine sum_congr rfl fun j _ => ?_
  unfold a difference
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [nsmul_eq_mul,zsmul_eq_mul,Int.cast_id,mul_one,add_comm (1 : ℤ)]

variable {ι : Type} {Γ : Ctx ι} {j l n : ι → ℕ}

theorem Z.difference (hl : N Γ l) (pl : Poly Γ l) (hj : N Γ j) (pj : Poly Γ j) :
    Z Γ (fun i => Eval.difference (l i) (j i)) := by
  let k (i : ι) := j i+1
  have pk : Poly Γ k := pj.add (Poly.const _ 1)
  apply Z.sum (hj.add (N.const _ 1)) pk
    (fun i t => (-1 : ℤ)^(j i-t) * ((j i).choose t : ℤ) * ((t : ℤ)+1)^l i)
  have t := N.index pk
  have J := hj.scope k
  have sign := (Z.const (Γ.scope k) (-1)).pow (J.sub t)
    ((pj.scope k).of_le (fun _ => Nat.sub_le _ _))
  have c := J.choose t pk.index
  exact (sign.mul c.int).mul ((t.int.add (Z.const _ 1)).pow (hl.scope k) (pl.scope k))

theorem N.powerSum (hn : N Γ n) (hl : N Γ l) (pl : Poly Γ l) :
    N Γ (fun i => Series.powerSum (n i) (l i)) := by
  let k (i : ι) := l i + 1
  have pk : Poly Γ k := pl.add (Poly.const _ 1)
  have t := N.index pk
  have c := (hn.scope k).choose (t.add (N.const _ 1)) (pk.index.add (Poly.const _ 1))
  have d := Z.difference (hl.scope k) (pl.scope k) t pk.index
  exact (Z.sum (hl.add (N.const _ 1)) pk
    (fun i j => ((n i).choose (j+1) : ℤ) * difference (l i) j) (c.int.mul d)).congr
      fun _ => (powerSum_difference _ _).symm

end Eval

/-! ## Uniform evaluation of the rational series and outward dyadic rounding -/

namespace Eval

variable {ι : Type} {Γ : Ctx ι} {u v : ι → ℚ} {H : ι → ℤ} {Y k p K : ι → ℕ}

theorem Q.dirArg (hu : Q Γ u) : Q Γ (fun i => Series.dirArgQ (u i)) :=
  (hu.sub (Q.const Γ 1)).div (hu.add (Q.const Γ 1))

theorem Q.dirSeries (hu : Q Γ u) (hk : N Γ k) (pk : Poly Γ k) :
    Q Γ (fun i => Series.dirSeriesQ (u i) (k i)) := by
  apply (Q.const Γ 2).mul
  apply Q.sum hk pk (fun i j => u i ^ (2*j+1) / (2*j+1 : ℚ))
  have t := N.index pk
  have e := ((N.const _ 2).mul t).add (N.const _ 1)
  have pe := ((Poly.const _ 2).mul pk.index).add (Poly.const _ 1)
  exact ((hu.scope k).pow e pe).div (((Q.const _ 2).mul t.rat).add (Q.const _ 1))

theorem Q.cellSeries (hy : N Γ Y) (hh : Z Γ H) (hk : N Γ k) (pk : Poly Γ k) :
    Q Γ (fun i => Series.cellCorrSeriesQ (Y i) (H i) (k i)) := by
  have t := N.index pk
  have l := t.add (N.const _ 1)
  have pl := pk.index.add (Poly.const _ 1)
  have den := (t.rat.add (Q.const _ 1)).mul ((hy.rat.scope k).pow l pl)
  have plus := (hh.toNat.scope k).powerSum l pl
  have minus := ((hh.neg.toNat.sub (N.const Γ 1)).scope k).powerSum l pl
  have sign := (Q.const (Γ.scope k) (-1)).pow l pl
  have a := Q.sum hk pk
    (fun i j => (-1 : ℚ)^(j+1) * (Series.powerSum (H i).toNat (j+1) : ℚ) /
      ((j+1 : ℚ) * (Y i : ℚ)^(j+1))) ((sign.mul plus.rat).div den)
  have b := Q.sum hk pk
    (fun i j => (Series.powerSum ((-H i).toNat-1) (j+1) : ℚ) /
      ((j+1 : ℚ) * (Y i : ℚ)^(j+1))) (minus.rat.div den)
  exact Q.ite ((Z.const Γ 0).lt hh) a (Q.ite (hh.lt (Z.const Γ 0)) b.neg (Q.const Γ 0))

theorem Q.taylor (hu : Q Γ u) (hk : N Γ k) (pk : Poly Γ k) :
    Q Γ (fun i => Exp.taylorPoly (u i) (k i)) := by
  have t := N.index pk
  exact Q.sum hk pk (fun i j => u i ^ j / (j.factorial : ℚ))
    (((hu.scope k).pow t pk.index).div (t.factorial pk.index).rat)

theorem Q.expApprox (hu : Q Γ u) (hk : N Γ k) (pk : Poly Γ k) :
    Q Γ (fun i => Exp.expApproxProj (u i) (k i)) := by
  have s := hu.min (Q.const Γ 0)
  have n := (N.const Γ 8).mul (hk.add (N.const Γ 1))
  have pn := (Poly.const Γ 8).mul (pk.add (Poly.const Γ 1))
  exact Q.ite (s.le hk.rat.neg) (Q.const Γ 0) (s.taylor n pn)

theorem Q.scaled (hp : N Γ p) (pp : Poly Γ p) (hK : N Γ K) (pK : Poly Γ K)
    (hu : Q Γ u) (hv : Q Γ v) :
    Q Γ (fun i => Exp.scaledApprox (p i) (K i) (u i) (v i)) :=
  (((Q.const Γ 2).pow hK pK).mul hu).mul
    (hv.expApprox ((hp.add hK).add (N.const Γ 10)) ((pp.add pK).add (Poly.const Γ 10)))

theorem Q.gridScale (hp : N Γ p) (pp : Poly Γ p) :
    Q Γ (fun i => (2 : ℚ)^Exp.gridPrec (p i)) :=
  (Q.const Γ 2).pow (hp.add (N.const Γ 7)) (pp.add (Poly.const Γ 7))

theorem Q.enclose (hp : N Γ p) (pp : Poly Γ p) (hu : Q Γ u) :
    Q Γ (fun i => (Exp.enclose (u i) (p i)).1) ∧
    Q Γ (fun i => (Exp.enclose (u i) (p i)).2) := by
  have delta := (Q.const Γ 1).div ((Q.const Γ 2).pow
    (hp.add (N.const Γ 9)) (pp.add (Poly.const Γ 9)))
  have scale := Q.gridScale hp pp
  exact ⟨(Q.const Γ 0).max (((hu.sub delta).mul scale).floor.rat.div scale),
    (Q.const Γ 1).min (((hu.add delta).mul scale).ceil.rat.div scale)⟩

theorem Q.interval (hp : N Γ p) (pp : Poly Γ p) (hK : N Γ K) (pK : Poly Γ K)
    (hu : Q Γ u) (hv : Q Γ v) :
    Q Γ (fun i => (Exp.expEnclose (p i) (K i) (u i) (v i)).1) ∧
    Q Γ (fun i => (Exp.expEnclose (p i) (K i) (u i) (v i)).2) :=
  Q.enclose hp pp (Q.scaled hp pp hK pK hu hv)

end Eval

/-! ## Computing the width and block index from a mode and the corner coordinates -/

namespace Eval
open Cmd Division WidthCost Function

variable {ι : Type} {Γ : Ctx ι} {x y : ι → ℤ}

theorem Z.elim (hx : Z Γ x) (hy : Z (Γ.bind x) y) : Z Γ y := by
  have h := replace_affordable (Γ := Γ) (a := fun i => intBits (x i))
    (b := fun i => intBits (y i)) hx.length hy.length
  obtain ⟨c,hc⟩ := hx
  obtain ⟨d,hd⟩ := hy
  exact ⟨_,hc.seq Γ.pos (hd.seq Γ.pos h)⟩

theorem Z.len (hx : Z Γ x) : Time Γ (fun i => WidthCost.len (x i)) :=
  hx.length.of_le fun _ => by rw [length_intBits_len]; omega

private theorem frame_one (a : ℤ) : frame [a] = wordResult (intBits a) := by
  funext r
  cases r with
  | zero => rfl
  | succ r => exact frame_ge (by simp)

private theorem frame_two (a b : ℤ) : frame [a,b] = pairStore (intBits a) (intBits b) := by
  funext r
  rcases r with _|_|r
  · rfl
  · rfl
  · exact frame_ge (by simp)

theorem Z.halfLen (hx : Z Γ x) :
    Z Γ (fun i => 2 ^ ((WidthCost.len (x i) - 1) / 2)) := by
  apply hx.elim
  refine ⟨(halfCmd 0 1).rename (offset Γ.next),affordable_iff.mpr
    ⟨_,(hx.len.scale 40).add (Time.const Γ 40),fun i => ?_⟩⟩
  have h := (half_runs [x i] 0 (by simp)).rename (offset_inj Γ.next) (Γ.store i)
  rw [frame_one,List.cons_append,List.nil_append,frame_two,graft_result,graft_pair] at h
  exact h

theorem Z.gapLen (hx : Z Γ x) (hy : Z Γ y) :
    Z Γ (fun i => 2 ^ (WidthCost.len (x i) - WidthCost.len (y i))) := by
  apply hx.elim
  apply (hy.bind x).elim
  refine ⟨(gapCmd 0 1 2).rename (offset Γ.next),affordable_iff.mpr
    ⟨_,((hx.len.add hy.len).scale 40).add (Time.const Γ 40),fun i => ?_⟩⟩
  have h := (gap_runs [x i,y i] 0 1 (by simp) (by simp)).rename (offset_inj Γ.next) (Γ.store i)
  rw [frame_snoc,frame_two,graft_update (offset_inj _),graft_pair] at h
  exact h

theorem Z.expr {a : ι → List ℤ} {d : ℕ} (e : Expr) (he : e.Vars d)
    (ha : ∀ j, j < d → Z Γ (fun i => get (a i) j)) :
    Z Γ (fun i => e.val (a i)) := by
  induction e with
  | var j => exact ha j he
  | const c => exact Z.const Γ c
  | add _ _ ih ih' => exact (ih he.1).add (ih' he.2)
  | sub _ _ ih ih' => exact (ih he.1).sub (ih' he.2)
  | mul _ _ ih ih' => exact (ih he.1).mul (ih' he.2)
  | sel _ _ _ h h1 h2 => exact Z.ite ((h he.1).lt (Z.const Γ 0)) (h1 he.2.1) (h2 he.2.2)
  | half _ h => exact (h he).halfLen
  | gap _ _ ih ih' => exact (ih he.1).gapLen (ih' he.2)

/-- The mode is the only variable input of a fixed ray's width expression. -/
theorem N.width {Y : ι → Point m} (w : RatWeights m) (G : ℕ) (g : Move m)
    (hy : ∀ r, N Γ (fun i => Y i r)) (hg : g ≠ 0)
    (hr : ∀ i, Ray.rho w.toReal (Y i) g ≤ 1) :
    N Γ (fun i => Ray.width w.toReal (Y i) g G) := by
  have hy' : ∀ j, j < m → Z Γ (fun i => get (ys (Y i)) j) := by
    intro j hj
    exact (hy ⟨j,hj⟩).int.congr fun i => (get_ys (Y i) ⟨j,hj⟩).symm
  apply (Z.expr (widthE w g G) (widthE_vars _ _ _) hy').congr
  intro i
  rw [widthE_val w G (Y i) hg (hr i)]
  simp [Ray.width]

end Eval

/-!
## Computing the data of one cone

Only the dimension and the ordered generators belong to the cone. The mode,
coordinates and requested precision are input words. The width expressions
of Chapter 11 give the block index used by the precision schedule.
-/

section

structure Cone (m : ℕ) where
  dim : ℕ
  ray : Fin dim → Move m

namespace Cone
variable (R : Cone m)

def depth (w : RatWeights m) (G : ℕ) (y : Point m) (k : Point R.dim) :=
  ∑ j, k j / Ray.width w.toReal y (R.ray j) G

def feasible (y : Point m) (k : Point R.dim) :=
  ∀ h, 0 ≤ (y h : ℤ) + ∑ j, (k j : ℤ) * R.ray j h

def short (y : Point m) (G v : ℕ) : Finset (Fin R.dim) :=
  univ.filter fun j => Ray.minCount y (R.ray j) ≤ Shift.Bstar m R.dim G * v^2

def part (k : Point R.dim) (S : Finset (Fin R.dim)) : Move m :=
  fun h => ∑ j ∈ S, (k j : ℤ) * R.ray j h

def base (y : Point m) (k : Point R.dim) (S : Finset (Fin R.dim)) : Point m :=
  fun h => ((y h : ℤ) + R.part k S h).toNat

def product (w : RatWeights m) (y : Point m) (k : Point R.dim) (S : Finset (Fin R.dim)) :=
  ∏ h, shortCellFactor (w.val h) (y h) (R.part k S h)

def logSum (w : RatWeights m) (y : Point m) (k : Point R.dim) (S : Finset (Fin R.dim)) (T : ℕ) :=
  let Y := R.base y k S
  let H := R.part k Sᶜ
  (∑ j ∈ Sᶜ, (k j : ℚ) * Series.dirSeriesQ (Series.dirArgQ (dirRat w Y (R.ray j))) T) +
    ∑ h, Series.cellCorrSeriesQ (Y h) (H h) T

/-- A cone test guards all computations involving short displacements. -/
def interval (w : RatWeights m) (G : ℕ) (y : Point m) (k : Point R.dim) (p K T : ℕ) :
    ℚ × ℚ := by
  classical
  exact if R.feasible y k then
    let S := R.short y G (p+K+2)
    Exp.expEnclose p K (R.product w y k S) (R.logSum w y k S T)
  else (0,0)

end Cone

namespace Eval

variable {ι κ : Type} {Γ : Ctx ι} {x : ι → ℤ} {n : ι → ℕ}

theorem Q.shortCell (w : ℚ) (hn : N Γ n) (hx : Z Γ x) (px : Poly Γ (fun i => (x i).natAbs)) :
    Q Γ (fun i => shortCellFactor w (n i) (x i)) := by
  have p : Poly Γ (fun i => (x i).toNat) := px.of_le (by intro i; omega)
  have q : Poly Γ (fun i => (-x i).toNat) := px.of_le (by intro i; omega)
  have a := Q.prod hx.toNat p (fun i j => ((n i+j+1 : ℕ) : ℚ))
    (((hn.scope _).add (N.index p)).add (N.const _ 1)).rat
  have b := Q.prod hx.neg.toNat q (fun i j => ((n i-j : ℕ) : ℚ))
    ((hn.scope _).sub (N.index q)).rat
  exact Q.ite ((Z.const Γ 0).le hx) (((Q.const Γ w).pow hx.toNat p).div a)
    (b.div ((Q.const Γ w).pow hx.neg.toNat q))

theorem Q.dirRat (w : RatWeights m) (g : Move m) {Y : ι → Point m}
    (hy : ∀ h, N Γ (fun i => Y i h)) :
    Q Γ (fun i => Corner.dirRat w (Y i) g) :=
  Q.prodFin univ (fun i h => (w.val h / (Y i h : ℚ)) ^ (g h))
    (fun h _ => ((Q.const Γ (w.val h)).div (hy h).rat).zpow
      (Z.const Γ (g h)) (Poly.const _ _))

theorem Z.sumSet [Fintype κ] [DecidableEq κ] {S : ι → Finset κ}
    (hs : ∀ j, Test Γ (fun i => j ∈ S i)) (F : ι → κ → ℤ) (h : ∀ j, Z Γ (fun i => F i j)) :
    Z Γ (fun i => ∑ j ∈ S i, F i j) := by
  apply (Z.sumFin univ (fun i j => if j ∈ S i then F i j else 0)
    (fun j _ => Z.ite (hs j) (h j) (Z.const Γ 0))).congr
  intro i
  simp [sum_ite_mem]

theorem Q.sumSet [Fintype κ] [DecidableEq κ] {S : ι → Finset κ}
    (hs : ∀ j, Test Γ (fun i => j ∈ S i)) (F : ι → κ → ℚ) (h : ∀ j, Q Γ (fun i => F i j)) :
    Q Γ (fun i => ∑ j ∈ S i, F i j) := by
  apply (Q.sumFin univ (fun i j => if j ∈ S i then F i j else 0)
    (fun j _ => Q.ite (hs j) (h j) (Q.const Γ 0))).congr
  intro i
  simp [sum_ite_mem]

variable {R : Cone m} {w : RatWeights m} {G : ℕ}
  {y : ι → Point m} {k : ι → Point R.dim} {S : ι → Finset (Fin R.dim)}
  {p K T v : ι → ℕ}

theorem N.depth (G : ℕ) (w : RatWeights m) (R : Cone m) {k : ι → Point R.dim}
    (hy : ∀ h, N Γ (fun i => y i h)) (hk : ∀ j, N Γ (fun i => k i j))
    (hg : ∀ j, R.ray j ≠ 0) (hr : ∀ i j, Ray.rho w.toReal (y i) (R.ray j) ≤ 1) :
    N Γ (fun i => R.depth w G (y i) (k i)) :=
  N.sumFin univ (fun i j => k i j / Ray.width w.toReal (y i) (R.ray j) G)
    (fun j _ => (hk j).div (N.width w G _ hy (hg j) (fun i => hr i j))
      (fun _ => Nat.two_pow_pos _))

theorem Test.feasible (R : Cone m) {k : ι → Point R.dim} (hy : ∀ h, N Γ (fun i => y i h))
    (hk : ∀ j, N Γ (fun i => k i j)) : Test Γ (fun i => R.feasible (y i) (k i)) := by
  let P (i : ι) (h : Fin m) := 0 ≤ (y i h : ℤ) + ∑ j, (k i j : ℤ) * R.ray j h
  have ht (h : Fin m) : Test Γ (fun i => P i h) :=
    (Z.const Γ 0).le ((hy h).int.add (Z.sumFin univ
      (fun i j => (k i j : ℤ) * R.ray j h) (fun j _ => (hk j).int.mul (Z.const _ _))))
  exact (Test.all univ (p := P) (fun h _ => ht h)).congr fun _ => by simp [Cone.feasible,P]

theorem Test.short (R : Cone m) (G : ℕ) (hy : ∀ h, N Γ (fun i => y i h))
    (hv : N Γ v) (hg : ∀ j, R.ray j ≠ 0) (j : Fin R.dim) :
    Test Γ (fun i => j ∈ R.short (y i) G (v i)) := by
  let b (i : ι) := Shift.Bstar m R.dim G * v i ^ 2
  have hb : N Γ b := (N.const _ _).mul (hv.pow (N.const _ 2) (Poly.const _ 2))
  let cells := univ.filter fun h => R.ray j h ≠ 0
  apply (Test.any cells (p := fun i h => y i h+1 ≤ b i)
    (fun h _ => ((hy h).add (N.const Γ 1)).le hb)).congr
  intro i
  rw [Cone.short,mem_filter]
  constructor
  · rintro ⟨h,hh,hle⟩
    exact ⟨mem_univ _, (Ray.minCount_le (y := y i) (mem_filter.mp hh).2).trans hle⟩
  · rintro ⟨_,hle⟩
    obtain ⟨h,hh,e⟩ := Ray.minCount_mem (y i) (hg j)
    exact ⟨h,mem_filter.mpr ⟨mem_univ _,hh⟩,e.le.trans hle⟩

theorem Z.part (R : Cone m) {k : ι → Point R.dim} {S : ι → Finset (Fin R.dim)}
    (hk : ∀ j, N Γ (fun i => k i j)) (hs : ∀ j, Test Γ (fun i => j ∈ S i)) (h : Fin m) :
    Z Γ (fun i => R.part (k i) (S i) h) :=
  Z.sumSet hs (fun i j => (k i j : ℤ) * R.ray j h) (fun j => (hk j).int.mul (Z.const _ _))

theorem Q.logSum (w : RatWeights m) (R : Cone m) {k : ι → Point R.dim} {S : ι → Finset (Fin R.dim)}
    (hy : ∀ h, N Γ (fun i => y i h)) (hk : ∀ j, N Γ (fun i => k i j))
    (hs : ∀ j, Test Γ (fun i => j ∈ S i)) (ht : N Γ T) (pt : Poly Γ T) :
    Q Γ (fun i => R.logSum w (y i) (k i) (S i) (T i)) := by
  have hc (j) : Test Γ (fun i => j ∈ (S i)ᶜ) :=
    (hs j).neg.congr fun _ => mem_compl.symm
  have hY (h) : N Γ (fun i => R.base (y i) (k i) (S i) h) :=
    ((hy h).int.add (Z.part R hk hs h)).toNat
  have hD := Z.part R hk hc
  apply Q.add
  · apply Q.sumSet hc (fun i j => (k i j : ℚ) *
      Series.dirSeriesQ (Series.dirArgQ (Corner.dirRat w (R.base (y i) (k i) (S i)) (R.ray j))) (T i))
    intro j
    exact (hk j).rat.mul ((Q.dirRat w (R.ray j) hY).dirArg.dirSeries ht pt)
  · apply Q.sumFin univ (fun i h =>
      Series.cellCorrSeriesQ (R.base (y i) (k i) (S i) h) (R.part (k i) (S i)ᶜ h) (T i))
    exact fun h _ => Q.cellSeries (hY h) (hD h) ht pt

/-- Lower and upper outputs have the same grid. -/
def endpoint (upper : Bool) (a : ℚ × ℚ) := if upper then a.2 else a.1

/-- The order and both precision parameters are computed from the input.
The polynomial bound on the short part is used only on the feasible branch. -/
theorem Q.cone (w : RatWeights m) (G : ℕ) (R : Cone m) {k : ι → Point R.dim}
    (hy : ∀ h, N Γ (fun i => y i h)) (hk : ∀ j, N Γ (fun i => k i j))
    (hg : ∀ j, R.ray j ≠ 0) (hp : N Γ p) (pp : Poly Γ p) (hK : N Γ K)
    (pK : Poly Γ K) (ht : N Γ T) (pt : Poly Γ T)
    (hδ : ∃ C : ℕ, ∀ i, R.feasible (y i) (k i) → ∀ h,
      (R.part (k i) (R.short (y i) G (p i+K i+2)) h).natAbs ≤ C * Γ.v i ^ 2)
    (upper : Bool) :
    Q Γ (fun i => endpoint upper (R.interval w G (y i) (k i) (p i) (K i) (T i))) := by
  let S i := R.short (y i) G (p i+K i+2)
  have hs (j) : Test Γ (fun i => j ∈ S i) :=
    Test.short R G hy ((hp.add hK).add (N.const Γ 2)) hg j
  have hl := Q.logSum w R hy hk hs ht pt
  obtain ⟨C,hδ⟩ := hδ
  apply Q.cases (Test.feasible R hy hk)
  · let I := {i // R.feasible (y i) (k i)}
    let a : I → ι := Subtype.val
    have hd (h) : Poly (Γ.pull a)
        (fun i => (R.part (k (a i)) (S (a i)) h).natAbs) :=
      ⟨C,2,fun i => hδ (a i) i.property h⟩
    have prod : Q (Γ.pull a) (fun i => R.product w (y (a i)) (k (a i)) (S (a i))) :=
      Q.prodFin univ (fun i h => shortCellFactor (w.val h) (y (a i) h)
        (R.part (k (a i)) (S (a i)) h)) (fun h _ =>
          Q.shortCell _ ((hy h).pull a) ((Z.part R hk hs h).pull a) (hd h))
    have e := Q.interval (hp.pull a) (pp.pull a) (hK.pull a) (pK.pull a) prod (hl.pull a)
    cases upper
    · apply e.1.congr
      intro i
      rw [Cone.interval,ite_eq_left i.property]
      rfl
    · apply e.2.congr
      intro i
      rw [Cone.interval,ite_eq_left i.property]
      rfl
  · apply (Q.const _ 0).congr
    intro i
    rw [Cone.interval,ite_eq_right i.property]
    cases upper <;> rfl

end Eval
end

/-!
## Input layout and finite dispatch for all supports and labels

There is one entry for each mode count, each coordinate (padded to m),
and each support indicator, followed by the label and precision. The input
does not contain widths, the block depth, arithmetic results or advice.
-/

section
open Cmd Function


structure Arguments (m : ℕ) where
  y : Point m
  coord : ℕ → ℕ
  support : Finset (Fin m)
  label : ℕ
  p : ℕ

/-- The two endpoint numerators go in registers 3m+2 and 3m+3. -/
def outputBase (m : ℕ) := 3*m+2

def Arguments.store (a : Arguments m) : Store := fun r =>
  if h : r < m then intBits (a.y ⟨r,h⟩)
  else if r < 2*m then intBits (a.coord (r-m))
  else if h' : r < 3*m then intBits (if (⟨r-2*m,by omega⟩ : Fin m) ∈ a.support then 1 else 0)
  else if r = 3*m then intBits a.label
  else if r = 3*m+1 then intBits a.p
  else []

theorem Arguments.modeAt (a : Arguments m) (h : Fin m) :
    a.store h = intBits (a.y h) := by simp [store,h.isLt]

theorem Arguments.coordAt (a : Arguments m) (j : ℕ) (hj : j < m) :
    a.store (m+j) = intBits (a.coord j) := by
  simp [store,show ¬ m+j < m by omega,show m+j < 2*m by omega]

theorem Arguments.supportAt (a : Arguments m) (h : Fin m) :
    a.store (2*m+h.val) = intBits (if h ∈ a.support then 1 else 0) := by
  simp [store,show ¬ 2*m+h.val < m by omega,show ¬ 2*m+h.val < 2*m by omega,
    show 2*m+h.val < 3*m by omega]

theorem Arguments.labelAt (a : Arguments m) : a.store (3*m) = intBits a.label := by
  simp [store,show ¬ 3*m < m by omega,show ¬ 3*m < 2*m by omega]

theorem Arguments.precisionAt (a : Arguments m) : a.store (3*m+1) = intBits a.p := by
  simp [store,show ¬ 3*m+1 < m by omega,show ¬ 3*m+1 < 2*m by omega]

theorem Arguments.free (a : Arguments m) (r : ℕ) (hr : outputBase m ≤ r) :
    a.store r = [] := by
  unfold outputBase at hr
  unfold store
  split_ifs <;> first | rfl | omega

def Arguments.output (a : Arguments m) (lo hi : ℤ) : Store :=
  update (update a.store (outputBase m) (intBits lo)) (outputBase m+1) (intBits hi)

theorem Arguments.output_low (a : Arguments m) (lo hi : ℤ) :
    a.output lo hi (outputBase m) = intBits lo := by simp [output]

theorem Arguments.output_high (a : Arguments m) (lo hi : ℤ) :
    a.output lo hi (outputBase m+1) = intBits hi := by simp [output]

theorem Arguments.output_preserves (a : Arguments m) (lo hi : ℤ) {r : ℕ} (hr : r < outputBase m) :
    a.output lo hi r = a.store r := by
  rw [output,update_of_ne (by omega),update_of_ne (by omega)]

theorem Arguments.output_free (a : Arguments m) (lo hi : ℤ) {r : ℕ} (hr : outputBase m+2 ≤ r) :
    a.output lo hi r = [] := by
  rw [output,update_of_ne (by omega),update_of_ne (by omega),free _ _ (by omega)]

namespace Eval
variable {ι κ : Type} {Γ : Ctx ι} {x : ι → ℤ}

/-- Finite dispatch is compiled to tests. There is no run-time generation of a program. -/
theorem Z.dispatch [Fintype κ] (key : ι → κ)
    (ht : ∀ c, Test Γ (fun i => key i = c))
    (row : ∀ c, Z (Γ.pull (Subtype.val : {i // key i = c} → ι)) (fun i => x i)) :
    Z Γ x := by
  classical
  suffices ∀ (s : Finset κ) (δ : Type) (a : δ → ι), (∀ t, key (a t) ∈ s) →
      Z (Γ.pull a) (fun t => x (a t)) by
    exact this univ ι id (fun _ => mem_univ _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro δ a ha
    exact (Z.const _ 0).congr fun i => False.elim (notMem_empty _ (ha i))
  | @insert c s _ ih =>
    intro δ a ha
    apply Z.cases ((ht c).pull a)
    · exact (row c).pull (fun i : {t // key (a t) = c} => ⟨a i,i.property⟩)
    · exact ih {t // key (a t) ≠ c} (fun i => a i) (fun i => (mem_insert.mp (ha i)).resolve_left i.property)

def Ctx.inputs (a : ι → Arguments m) (L v : ι → ℕ) (h : ∀ i, 1 ≤ v i) : Ctx ι :=
  ⟨L,v,h,outputBase m,fun i => (a i).store,fun i => (a i).free⟩

theorem Test.support {a : ι → Arguments m} (L v : ι → ℕ) (h : ∀ i, 1 ≤ v i)
    (I : Finset (Fin m)) :
    Test (Ctx.inputs a L v h) (fun i => (a i).support = I) := by
  let D := Ctx.inputs a L v h
  let bit (S : Finset (Fin m)) (r : Fin m) : ℤ := if r ∈ S then 1 else 0
  have test (r : Fin m) : Z D (fun i => bit (a i).support r) := by
    apply Z.read (2*m+r.val) (by dsimp only [D,Ctx.inputs,outputBase]; omega)
      (fun i => (a i).supportAt r)
    apply (Time.const D 2).of_le
    intro i
    unfold bit
    split <;> decide
  have hall := Test.all univ (p := fun i r => bit (a i).support r = bit I r)
    (fun r _ => (test r).eq (Z.const _ _))
  apply hall.congr
  intro i
  constructor
  · intro hi
    ext r
    have he := hi r (mem_univ _)
    unfold bit at he
    split_ifs at he <;> tauto
  · intro hi _ _
    rw [hi]

end Eval
end

/-! ## One uniform command for Proposition 13.1 -/

namespace Eval
open Cmd Division
variable {ι : Type} {Γ : Ctx ι} {f p K : ι → ℕ}

theorem Time.arith (h : Time Γ f) : Time Γ (fun i => arithStepCost (f i)) :=
  ((PolySoft.soft_comp Γ.pos h arithBudget).add Γ.pos (PolySoft.const Γ.pos 1)).of_le
    fun _ => arithStepCost_le _

/-- Adapt the digit-counting program to the one-word result convention. -/
def logWord : Cmd :=
  (.push 1 true ;; .push 1 false) ;; orderLogProgram ;; (.pop 1 ;; .pop 1)

theorem logWord_runs (q : ℕ) :
    let j := Nat.clog 2 (max 1 q)
    Runs logWord (wordResult (intBits q)) ((2*j+3)*arithStepCost (q+4)+4)
      (wordResult (intBits j)) := by
  intro j
  have pre : Runs (.push 1 true ;; .push 1 false) (wordResult (intBits q)) 2
      (natFrac q).store := by
    apply (Runs.push.seq Runs.push).congr
    funext r
    rcases r with _|_|r
    · rfl
    · change [false,true] = intBits 1
      decide
    · rfl
  have post : Runs (.pop 1 ;; .pop 1) (natFrac j).store 2 (wordResult (intBits j)) := by
    apply (Runs.pop.seq Runs.pop).congr
    funext r
    rcases r with _|_|r
    · rfl
    · change (intBits 1).tail.tail = []
      decide
    · rfl
  have h := orderLogProgram_runs (n := q+4) (q := q) (by omega)
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega))
  apply (pre.seq (h.seq post)).mono
  change 2+((2*j+3)*arithStepCost (q+4)+2) ≤ _
  omega

theorem N.log (hf : N Γ f) (pf : Poly Γ f) :
    N Γ (fun i => Nat.clog 2 (max 1 (f i))) := by
  have l : Poly Γ (fun i => Nat.clog 2 (max 1 (f i))) := by
    apply pf.of_le
    intro i
    rw [← size_pred_eq_clog]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.sub_le _ _)
  have t := ((pf.add (Poly.const _ 4)).time.arith.mul
    (((Poly.const _ 2).mul l).add (Poly.const _ 3))).add (Time.const _ 4)
  exact hf.int.unary (c := logWord) (affordable_iff.mpr ⟨_,t,fun i => logWord_runs (f i)⟩)

theorem N.trunc (m d G : ℕ) (hp : N Γ p) (hK : N Γ K)
    (hv : ∀ i, p i + K i + 2 = Γ.v i) :
    N Γ (fun i => cornerTrunc m d G (p i) (K i)) ∧
    Poly Γ (fun i => cornerTrunc m d G (p i) (K i)) := by
  let C := Series.C4 m d (Shift.D0 G) (Shift.C0 d G) (Shift.C2 m d G)
  let v i := p i + K i + 2
  have pv : Poly Γ v := (Poly.param Γ).of_le fun i => (hv i).le
  have nv : N Γ v := (hp.add hK).add (N.const Γ 2)
  have hq := (N.const Γ C).mul (nv.pow (N.const Γ 2) (Poly.const _ 2))
  have pq : Poly Γ (fun i => C * v i ^ 2) := by
    simp only [sq]
    exact (Poly.const Γ C).mul (pv.mul pv)
  have hl := hq.log pq
  have hb : N Γ (fun i => Exp.logPrec (p i) (K i)) := (hp.add hK).add (N.const Γ 10)
  constructor
  · apply (((hb.add hl).add (N.const _ 1)).div (N.const Γ 2) (fun _ => by decide)).congr
    intro i
    have h : 2 ≤ Exp.logPrec (p i) (K i) := by unfold Exp.logPrec; omega
    exact (max_eq_right (by omega : 1 ≤ (Exp.logPrec (p i) (K i) +
      Nat.clog 2 (max 1 (C*v i^2)) + 1)/2)).symm
  · exact ((((pv.add (Poly.const _ 8)).add (Poly.const _ (C+1).size)).add
      ((Poly.const _ 2).mul pv)).add (Poly.const _ 4)).of_le
        fun i => cornerTrunc_le m d G (p i) (K i)

end Eval

variable {A : Model s m} {T : FanFamily A} {w : RatWeights m}

/-- Inputs over which the command and the soft-time constants are uniform. -/
structure Query (T : FanFamily A) (w : RatWeights m) where
  b : RHS s
  face : Face A b
  y : Point m
  mode : IsMode A w.toReal b y
  c : Corner (T.widths w.toReal face y)

namespace Query

def args (q : Query T w) : Arguments m :=
  ⟨q.y,fun r => if h : r < q.face.dim then q.c.k ⟨r,h⟩ else 0,
    q.face.I,q.c.j.val,q.c.p⟩

def key (q : Query T w) : Finset (Fin m) × Fin T.labels :=
  (q.face.I,⟨q.c.j.val,q.c.j.isLt.trans_le (T.labels_le q.face)⟩)

def cone (q : Query T w) : Cone m := ⟨q.face.dim,(T.fan q.face).ray q.c.j⟩

def coord (q : Query T w) (R : Cone m) : Point R.dim := fun j => q.args.coord j.val

theorem coord_eq (q : Query T w) : q.coord q.cone = q.c.k := by
  funext j
  simp [coord,args,show j.val < q.face.dim from j.isLt]
  rfl

private theorem cone_transport {b b' : RHS s} {F : Face A b} {F' : Face A b'}
    (G : Fan F) (h : F.I = F'.I) (j : Fin G.count)
    (l : Fin (G.transport F' h).count) (e : j.val = l.val) :
    (⟨F.dim,G.ray j⟩ : Cone m) = ⟨F'.dim,(G.transport F' h).ray l⟩ := by
  obtain ⟨I,e1,a⟩ := F
  obtain ⟨I',e2,a'⟩ := F'
  obtain rfl : I = I' := h
  have hl : j = l := Fin.ext e
  subst l
  rfl

theorem cone_eq {q r : Query T w} (h : q.key = r.key) : q.cone = r.cone := by
  have hI : q.face.I = r.face.I := congrArg Prod.fst h
  have he : q.c.j.val = r.c.j.val := congrArg (fun k => k.2.val) h
  let G := T.fan q.face
  have aux (H : Fan r.face) (e : H = G.transport r.face hI) (l : Fin H.count)
      (hj : q.c.j.val = l.val) : q.cone = ⟨r.face.dim,H.ray l⟩ := by
    subst H
    exact cone_transport _ hI _ _ hj
  exact aux _ (T.same _ _ hI) _ he

def v (q : Query T w) := q.c.p+q.c.K+2

def ctx (T : FanFamily A) (w : RatWeights m) : Eval.Ctx (Query T w) :=
  Eval.Ctx.inputs args (fun q => inputLength q.b) v (fun q => by unfold v; omega)

theorem depth (q : Query T w) (R : Cone m) (he : q.cone = R) :
    R.depth w T.entry q.y (q.coord R) = q.c.K := by
  subst R
  rw [coord_eq]
  rfl

theorem nonzero (q : Query T w) (R : Cone m) (he : q.cone = R) :
    ∀ j, R.ray j ≠ 0 := by
  subst R
  exact Ray.ray_ne_zero (T.fan q.face) q.c.j

theorem ratio_le (q : Query T w) (R : Cone m) (he : q.cone = R) :
    ∀ j, Ray.rho w.toReal q.y (R.ray j) ≤ 1 := by
  subst R
  exact fun j => Ray.rho_le_one ((T.fan q.face).kernel q.c.j j) q.mode

theorem short_bound (q : Query T w) (R : Cone m) (he : q.cone = R)
    (hf : R.feasible q.y (q.coord R)) (h : Fin m) :
    (R.part (q.coord R) (R.short q.y T.entry q.v) h).natAbs ≤
      shortDeltaBound m R.dim T.entry q.v := by
  subst R
  rw [coord_eq] at hf ⊢
  let W := T.widths w.toReal q.face q.y
  let t := fun i => q.c.k i / W.n q.c.j i
  have htk : ∀ i, q.c.k i < W.n q.c.j i * (t i + 1) :=
    fun i => Nat.lt_mul_div_succ _ (by simp [Widths.n])
  have htv : ∑ i, t i + 1 ≤ q.v := by
    have hK : ∑ i, t i = q.c.K := rfl
    unfold v
    omega
  have hh : Shift.Hyp (G := T.fan q.face) w.toReal q.c.j q.c.k q.y T.entry
      (Shift.Bstar m q.face.dim T.entry) q.v :=
    ⟨q.mode,T.entry_le q.face q.c.j,le_rfl,by unfold v; omega,
      Shift.size_of_block w.toReal q.c.j q.c.k q.mode T.entry t htk htv,hf⟩
  exact short_shift_natAbs_le hh h

def interval (q : Query T w) :=
  cornerInterval (G := T.fan q.face) w q.y T.entry q.c.j q.c.k q.c.p q.c.K

theorem interval_eq (q : Query T w) (R : Cone m) (he : q.cone = R) :
    R.interval w T.entry q.y (q.coord R) q.c.p q.c.K
      (cornerTrunc m R.dim T.entry q.c.p q.c.K) = q.interval := by
  subst R
  rw [coord_eq]
  unfold Cone.interval interval cornerInterval
  by_cases hf : q.cone.feasible q.y q.c.k
  · have hg : ∀ h, 0 ≤ shifted (G := T.fan q.face) q.y q.c.j q.c.k h := hf
    rw [ite_eq_left hf,ite_eq_left hg]
    rfl
  · have hg : ¬∀ h, 0 ≤ shifted (G := T.fan q.face) q.y q.c.j q.c.k h := hf
    rw [ite_eq_right hf,ite_eq_right hg]

open Eval

theorem read_p (T : FanFamily A) (w : RatWeights m) : N (ctx T w) (fun q => q.c.p) := by
  have hp : Poly (ctx T w) (fun q => q.c.p) :=
    (Poly.param _).of_le fun q => by change q.c.p ≤ q.v; unfold v; omega
  exact Z.read (3*m+1) (by change 3*m+1 < outputBase m; unfold outputBase; omega)
    (fun q => q.args.precisionAt) hp.bits

theorem read_y (T : FanFamily A) (w : RatWeights m) (h : Fin m) :
    N (ctx T w) (fun q => q.y h) := by
  refine Z.read h.val (by change h.val < outputBase m; unfold outputBase; omega)
    (fun q => q.args.modeAt h) ?_
  apply ((Time.size (ctx T w)).add (Time.const _ 2)).of_le
  intro q
  change (intBits (q.y h)).length ≤ inputLength q.b + q.v + 2
  rw [length_intBits,Int.natAbs_natCast]
  have := cell_size_le_inputLength q.mode.1 h
  omega

theorem coord_size (q : Query T w) (r : ℕ) :
    (q.args.coord r).size ≤ inputLength q.b + q.v + (Shift.D0 T.entry).size + 2 := by
  unfold args
  dsimp only
  split
  · next h =>
    let B := (q.b A.total).natAbs
    have h1 : 1 + max 1 B.size ≤ inputLength q.b :=
      single_le_sum (f := fun i => 1 + max 1 (q.b i).natAbs.size)
        (fun _ _ => Nat.zero_le _) (mem_univ A.total)
    have h2 := Nat.size_le_size (corner_coord_bound q.mode q.c ⟨r,h⟩)
    change (q.c.k ⟨r,h⟩).size ≤ (Shift.D0 T.entry * q.v * (B+1)).size at h2
    have h3 := Series.size_mul_le (Shift.D0 T.entry * q.v) (B+1)
    have h4 := Series.size_mul_le (Shift.D0 T.entry) q.v
    have h5 := Series.size_add_le B 1
    have h6 : q.v.size ≤ q.v := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [Nat.size_one] at h5
    omega
  · simp

theorem read_coord (T : FanFamily A) (w : RatWeights m) (r : ℕ) (hr : r < m) :
    N (ctx T w) (fun q => q.args.coord r) := by
  refine Z.read (m+r) (by change m+r < outputBase m; unfold outputBase; omega)
    (fun q => q.args.coordAt r hr) ?_
  apply ((Time.size (ctx T w)).add (Time.const _ ((Shift.D0 T.entry).size+4))).of_le
  intro q
  change (intBits (q.args.coord r)).length ≤ inputLength q.b + q.v + ((Shift.D0 T.entry).size+4)
  rw [length_intBits,Int.natAbs_natCast]
  have := q.coord_size r
  omega

theorem read_key (T : FanFamily A) (w : RatWeights m) (c : Finset (Fin m) × Fin T.labels) :
    Test (ctx T w) (fun q => q.key = c) := by
  have hl : Poly (ctx T w) (fun q => q.c.j.val) := (Poly.const _ T.labels).of_le
    fun q => q.c.j.isLt.le.trans (T.labels_le _)
  have hj : N (ctx T w) (fun q => q.c.j.val) := Z.read (3*m)
    (by change 3*m < outputBase m; unfold outputBase; omega) (fun q => q.args.labelAt) hl.bits
  have hI : Test (ctx T w) (fun q => q.args.support = c.1) :=
    Test.support (a := args) (fun q => inputLength q.b) v (ctx T w).pos _
  apply (hI.and (hj.eq (N.const _ c.2.val))).congr
  intro q
  rw [Prod.ext_iff,Fin.ext_iff]
  rfl

/-- Signed integer numerator on the common dyadic grid. -/
def tick (q : Query T w) (upper : Bool) : ℤ :=
  ⌊endpoint upper q.interval * (2 : ℚ)^Exp.gridPrec q.c.p⌋

/-- Each support and label determines a fixed cone. All mode counts, coordinates,
and precisions vary within that case. -/
theorem compute_tick (T : FanFamily A) (w : RatWeights m) (upper : Bool) :
    Z (ctx T w) (fun q => q.tick upper) := by
  apply Z.dispatch key (read_key T w)
  intro c
  let I := {q : Query T w // q.key = c}
  let a := (Subtype.val : I → Query T w)
  let D := (ctx T w).pull a
  by_cases h : Nonempty I
  · obtain ⟨q⟩ := h
    let R := (a q).cone
    have he (t : I) : (a t).cone = R := cone_eq (t.property.trans q.property.symm)
    have hy (r : Fin m) : N D (fun t => (a t).y r) := (read_y T w r).pull a
    have hk (j : Fin R.dim) : N D (fun t => (a t).coord R j) :=
      (read_coord T w j.val (j.isLt.trans_le (a q).face.dim_le)).pull a
    have hd : N D (fun t => (a t).c.K) :=
      (N.depth T.entry w R hy hk ((a q).nonzero _ rfl)
        (fun t => (a t).ratio_le _ (he t))).congr fun t => (a t).depth _ (he t)
    have hp : N D (fun t => (a t).c.p) := (read_p T w).pull a
    have pp : Poly D (fun t => (a t).c.p) := (Poly.param D).of_le fun t => by
      change (a t).c.p ≤ (a t).v
      unfold v
      omega
    have pd : Poly D (fun t => (a t).c.K) := (Poly.param D).of_le fun t => by
      change (a t).c.K ≤ (a t).v
      unfold v
      omega
    obtain ⟨ht,pt⟩ := N.trunc m R.dim T.entry hp hd (fun _ => rfl)
    have hx := Q.cone w T.entry R hy hk ((a q).nonzero _ rfl) hp pp hd pd ht pt
      ⟨Shift.C0 R.dim T.entry * (8 * Shift.cc m R.dim T.entry),
        fun t => (a t).short_bound R (he t)⟩ upper
    have result : Q D (fun t => endpoint upper (a t).interval) :=
      hx.congr fun t => congrArg _ ((a t).interval_eq R (he t))
    exact (result.mul (Q.gridScale hp pp)).floor
  · exact (Z.const D 0).congr fun i => (h ⟨i⟩).elim

theorem computed (T : FanFamily A) (w : RatWeights m) :
    ∃ program, Cmd.Affordable program
      (fun q : Query T w => inputLength q.b) v (fun q => q.args.store)
      (fun q => q.args.output (q.tick false) (q.tick true)) :=
  (compute_tick T w false).pair (compute_tick T w true)

theorem tick_value (q : Query T w) (upper : Bool) :
    endpoint upper q.interval = (q.tick upper : ℚ) / (2 : ℚ)^Exp.gridPrec q.c.p := by
  have h := (cornerInterval_spec (G := T.fan q.face) (T.entry_le q.face) q.mode q.c).2.2.2.2.2.2
  have he : ∃ n : ℤ, endpoint upper q.interval = (n : ℚ) / (2 : ℚ)^Exp.gridPrec q.c.p := by
    cases upper
    · exact h.1
    · exact h.2
  obtain ⟨n,hn⟩ := he
  unfold tick
  rw [hn,div_mul_cancel₀ _ (by positivity),Int.floor_intCast]

end Query

/-- A single finite command, chosen before the right-hand side, face, mode,
label, coordinates and precision. Its output registers are given by outputBase. -/
def cornerProgram (T : FanFamily A) (w : RatWeights m) : Cmd :=
  (Query.computed T w).choose

theorem cornerProgram_time (T : FanFamily A) (w : RatWeights m) :
    ∃ (deg : ℕ) (B : Budget), ∀ q : Query T w, ∃ t,
      Cmd.Exec (cornerProgram T w) q.args.store [] t 0
        (q.args.output (q.tick false) (q.tick true)) ∧
      (t : ℝ) ≤ (q.v : ℝ)^deg * B.soft (inputLength q.b + q.v) := by
  obtain ⟨deg,B,h⟩ := (Query.computed T w).choose_spec
  refine ⟨deg,B,fun q => ?_⟩
  obtain ⟨_,limit,t,ht,run⟩ := h q
  exact ⟨t,run,(Nat.cast_le.mpr ht).trans limit⟩

/-- The exact, deterministic running time, including testing, data movement and loop control. -/
def Query.elapsed (q : Query T w) : ℕ :=
  ((cornerProgram_time T w).choose_spec.choose_spec q).choose

def Query.result (q : Query T w) : IntervalResult :=
  ⟨q.interval.1,q.interval.2,q.elapsed⟩

theorem Query.exec (q : Query T w) :
    Cmd.Exec (cornerProgram T w) q.args.store [] q.result.steps 0
      (q.args.output (q.tick false) (q.tick true)) :=
  ((cornerProgram_time T w).choose_spec.choose_spec q).choose_spec.1

theorem Query.unique_time (q : Query T w) {t : ℕ} {σ : Cmd.Store}
    (hr : Cmd.Exec (cornerProgram T w) q.args.store [] t 0 σ) : t = q.result.steps := by
  exact (hr.unique q.exec (w := []) (w' := []) rfl).2.1

/-- The oracle used by a caller that needs the full machine cost. -/
def programOracle (T : FanFamily A) (w : RatWeights m) {b : RHS s}
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y)) : IntervalResult :=
  (⟨b,F,y,hy,c⟩ : Query T w).result

/-- Proposition 13.1. The exact step count in the interval guarantee is
the one in the execution of the same command for every input. The caller
receives two grid numerators and the original input prefix, with clean scratch space. -/
theorem FanFamily.corner_program_spec {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
        (c : Corner (T.widths w.toReal F y)),
        let q : Query T w := ⟨b,F,y,hy,c⟩
        let r := programOracle T w F hy c
        CornerSpec (G := T.fan F) (W := T.widths w.toReal F y) w.toReal y B deg c r ∧
        (r.lo,r.hi) = cornerInterval (G := T.fan F) w y T.entry c.j c.k c.p c.K ∧
        ∃ lo hi : ℤ, Cmd.Exec (cornerProgram T w) q.args.store [] r.steps 0
            (q.args.output lo hi) ∧
          r.lo = (lo : ℚ) / 2^Exp.gridPrec c.p ∧
          r.hi = (hi : ℚ) / 2^Exp.gridPrec c.p := by
  let cert := cornerProgram_time T w
  refine ⟨cert.choose,cert.choose_spec.choose,fun {b} F {y} hy c => ?_⟩
  let q : Query T w := ⟨b,F,y,hy,c⟩
  have h := cornerInterval_spec (G := T.fan F) (T.entry_le F) hy c
  exact ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    (cert.choose_spec.choose_spec q).choose_spec.2⟩,rfl,
    q.tick false,q.tick true,q.exec,q.tick_value false,q.tick_value true⟩

section
open Cmd Function

private def fillBank (S : Finset ℕ) (live σ : Store) : Store :=
  fun r => if r ∈ S then σ r else live r

private theorem fillBank_at {S : Finset ℕ} (live σ : Store) {r : ℕ} (hr : r ∈ S) :
    fillBank S live σ r = σ r := ite_eq_left hr

private theorem fillBank_update {S : Finset ℕ} (live σ : Store) {r : ℕ} (hr : r ∈ S)
    (l : List Bool) :
    fillBank S live (update σ r l) = update (fillBank S live σ) r l := by
  funext j
  by_cases h : j = r
  · subst j
    rw [fillBank_at _ _ hr,update_self,update_self]
  · simp only [fillBank,update_of_ne h]

/-- A subroutine can use a finite set of registers while other words stay live. -/
private theorem exec_bank {c : Cmd} {σ τ : Store} {u : List Bool} {n p : ℕ}
    (e : Exec c σ u n p τ) (live : Store) {S : Finset ℕ} (h : c.regs ⊆ S) :
    Exec c (fillBank S live σ) u n p (fillBank S live τ) := by
  induction e with
  | skip => exact .skip
  | @push σ r a =>
    have hr : r ∈ S := h (by simp [regs])
    rw [fillBank_update _ _ hr,← fillBank_at live σ hr]
    exact .push
  | @pop σ r =>
    have hr : r ∈ S := h (by simp [regs])
    rw [fillBank_update _ _ hr,← fillBank_at live σ hr]
    exact .pop
  | @readBit σ r a =>
    have hr : r ∈ S := h (by simp [regs])
    rw [fillBank_update _ _ hr,← fillBank_at live σ hr]
    exact .readBit a
  | propose => exact .propose
  | seq _ _ ih ih' =>
    exact .seq (ih (fun _ hr => h (mem_union_left _ hr))) (ih' (fun _ hr => h (mem_union_right _ hr)))
  | @branch r e z o σ _ _ _ _ _ ih =>
    refine .branch ?_
    rw [fillBank_at _ _ (h (by simp [regs] : r ∈ (branch r e z o).regs))]
    exact ih fun _ hr => h (mem_union_right _ (select_regs _ _ _ _ hr))
  | done he =>
    exact .done ((fillBank_at _ _ (h (mem_union_left _ (mem_singleton_self _)))).trans he)
  | again he _ _ ih ih' =>
    exact .again (by rwa [fillBank_at _ _ (h (mem_union_left _ (mem_singleton_self _)))])
      (ih fun _ hr => h (mem_union_right _ hr)) (ih' h)

end

theorem Query.output_regs (q : Query T w) :
    outputBase m ∈ (cornerProgram T w).regs ∧ outputBase m+1 ∈ (cornerProgram T w).regs := by
  constructor
  · by_contra hn
    have h := q.exec.frame _ hn
    rw [Arguments.output_low,Arguments.free _ _ le_rfl] at h
    cases h
  · by_contra hn
    have h := q.exec.frame _ hn
    rw [Arguments.output_high,Arguments.free _ _ (by omega)] at h
    cases h

/-- Only the finitely many registers of this program need to be prepared.
The caller can keep arbitrary live data on all other registers. -/
theorem Query.exec_on_regs (q : Query T w) (σ : Cmd.Store) {f : ℕ → ℕ} (hf : Function.Injective f)
    (input : ∀ j ∈ (cornerProgram T w).regs, σ (f j) = q.args.store j) :
    Cmd.Exec ((cornerProgram T w).rename f) σ [] q.result.steps 0
      (Function.update (Function.update σ (f (outputBase m)) (intBits (q.tick false)))
        (f (outputBase m+1)) (intBits (q.tick true))) := by
  let S := (cornerProgram T w).regs
  have he : Cmd.graft f (fillBank S (σ ∘ f) q.args.store) σ = σ := by
    funext r
    by_cases h : ∃ j, f j = r
    · obtain ⟨j,rfl⟩ := h
      rw [Cmd.graft_apply hf]
      by_cases hj : j ∈ S
      · exact (fillBank_at _ _ hj).trans (input _ hj).symm
      · exact ite_eq_right hj
    · exact Function.extend_apply' _ _ _ h
  have h := (exec_bank q.exec (σ ∘ f) (S := S) (fun _ hr => hr)).rename hf σ
  rw [Arguments.output,fillBank_update _ _ q.output_regs.2,fillBank_update _ _ q.output_regs.1,
    Cmd.graft_update hf,Cmd.graft_update hf,he] at h
  exact h

/-- Use a designated bank of a caller's store. The only changes to the entire
store are the two endpoint words. The bank may be interleaved with live registers. -/
theorem Query.exec_on (q : Query T w) (σ : Cmd.Store) {f : ℕ → ℕ} (hf : Function.Injective f)
    (input : ∀ j, σ (f j) = q.args.store j) :
    Cmd.Exec ((cornerProgram T w).rename f) σ [] q.result.steps 0
      (Function.update (Function.update σ (f (outputBase m)) (intBits (q.tick false)))
        (f (outputBase m+1)) (intBits (q.tick true))) :=
  q.exec_on_regs σ hf (fun j _ => input j)

/-- The two tick values are ordered and lie in one unit interval. Their
separation is at most eight units of the selected grid. -/
theorem Query.tick_bounds (q : Query T w) :
    0 ≤ q.tick false ∧ q.tick false ≤ q.tick true ∧
    q.tick true ≤ 2^Exp.gridPrec q.c.p ∧ q.tick true - q.tick false ≤ 8 := by
  obtain ⟨h0,hl,hh,h1,hw,_,_,_⟩ :=
    cornerInterval_spec (G := T.fan q.face) (T.entry_le q.face) q.mode q.c
  have hle : q.interval.1 ≤ q.interval.2 := by exact_mod_cast hl.trans hh
  let g := Exp.gridPrec q.c.p
  have dl : q.interval.1 = (q.tick false : ℚ) / 2^g := q.tick_value false
  have dh : q.interval.2 = (q.tick true : ℚ) / 2^g := q.tick_value true
  have pos : (0 : ℚ) < 2^g := by positivity
  change 0 ≤ q.interval.1 at h0
  change q.interval.2 ≤ 1 at h1
  change q.interval.2 - q.interval.1 ≤ 1 / 2^(q.c.p+4) at hw
  rw [dl,le_div_iff₀ pos,zero_mul] at h0
  rw [dl,dh,div_le_div_iff_of_pos_right pos] at hle
  rw [dh,div_le_iff₀ pos,one_mul] at h1
  rw [dl,dh,← sub_div,div_le_iff₀ pos] at hw
  have scale : (1 : ℚ) / 2^(q.c.p+4) * 2^g = 8 := by
    rw [show g = q.c.p+4+3 from rfl,pow_add (2 : ℚ) (q.c.p+4) 3,← mul_assoc,
      one_div,inv_mul_cancel₀ (by positivity)]
    norm_num
  rw [scale] at hw
  exact ⟨by exact_mod_cast h0,by exact_mod_cast hle,by exact_mod_cast h1,by exact_mod_cast hw⟩

/-- A negative shifted count produces two zero words at any positive precision. -/
theorem Query.reject (q : Query T w)
    (h : ∃ i, shifted (G := T.fan q.face) q.y q.c.j q.c.k i < 0) :
    Cmd.Exec (cornerProgram T w) q.args.store [] q.result.steps 0 (q.args.output 0 0) := by
  have he : q.interval = (0,0) := by
    unfold interval cornerInterval
    rw [ite_eq_right]
    obtain ⟨i,hi⟩ := h
    exact fun hf => (not_le.mpr hi) (hf i)
  have hz (b : Bool) : q.tick b = 0 := by cases b <;> simp [tick,Eval.endpoint,he]
  have run := q.exec
  rw [hz,hz] at run
  exact run

/-- The numerical oracle is unchanged. The program oracle charges the entire execution. -/
theorem programOracle_endpoints (T : FanFamily A) (w : RatWeights m) {b : RHS s}
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y)) :
    let old := cornerOracle (G := T.fan F) w y T.entry c
    let r := programOracle T w F hy c
    r.lo = old.lo ∧ r.hi = old.hi := ⟨rfl,rfl⟩

/-- The oracle interface for callers which only need the cost and grid guarantees. -/
theorem FanFamily.program_oracle_spec {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ (deg : ℕ) (B : Budget),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
        (c : Corner (T.widths w.toReal F y)),
        let r := programOracle T w F hy c
        CornerSpec (G := T.fan F) (W := T.widths w.toReal F y) w.toReal y B deg c r ∧
        (∃ lo : ℤ, r.lo = (lo : ℚ) / 2^Exp.gridPrec c.p) ∧
        (∃ hi : ℤ, r.hi = (hi : ℚ) / 2^Exp.gridPrec c.p) := by
  obtain ⟨d,B,hs⟩ := FanFamily.corner_program_spec T w
  refine ⟨d,B,fun {b} F {y} hy c => ?_⟩
  obtain ⟨h,_,lo,hi,_,hl,hh⟩ := hs F hy c
  exact ⟨h,⟨lo,hl⟩,⟨hi,hh⟩⟩

end
end EntropyFiber.Corner
