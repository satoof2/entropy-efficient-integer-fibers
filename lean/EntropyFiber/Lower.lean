module

public import EntropyFiber.Streams
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropyFiber
noncomputable section

/-! ## Shannon entropy on a finite set -/

/-- Base-2 Shannon entropy over a finite support `S`. -/
def shannonEntropy {α : Type} (S : Finset α) (p : α → ℝ) : ℝ :=
  ∑ x ∈ S, p x * Real.logb 2 (1 / p x)

theorem shannonEntropy_singleton {α : Type} {x₀ : α} {p : α → ℝ} (hp : p x₀ = 1) :
    shannonEntropy {x₀} p = 0 := by
  simp [shannonEntropy, hp]

theorem shannonEntropy_nonneg {α : Type} {S : Finset α} {p : α → ℝ}
    (h0 : ∀ x ∈ S, 0 ≤ p x) (h1 : ∀ x ∈ S, p x ≤ 1) :
    0 ≤ shannonEntropy S p := by
  refine Finset.sum_nonneg fun x hx => ?_
  rcases eq_or_lt_of_le (h0 x hx) with hpx | hpx
  · rw [← hpx, zero_mul]
  · refine mul_nonneg (h0 x hx) ?_
    exact Real.logb_nonneg (by norm_num) ((one_le_div hpx).mpr (h1 x hx))

/-! ## Leaf-level probability and length bounds -/

namespace Run
variable {α : Type} (r : Run α)

/-- Output probability of `x` induced by the leaves of `r`. -/
def outputProb (x : α) : ℝ :=
  (r.mass (fun _ t => t.output = x)).toReal

theorem outputProb_nonneg (x : α) : 0 ≤ r.outputProb x :=
  ENNReal.toReal_nonneg

theorem outputProb_le_one (x : α) : r.outputProb x ≤ 1 := by
  simpa [outputProb] using
    ENNReal.toReal_mono ENNReal.one_ne_top (r.mass_le_one (fun _ t => t.output = x))

theorem event_outputProb (x : α) :
    r.event (fun t => t.output = x) (r.outputProb x) := by
  rw [event_iff]
  refine ⟨r.outputProb_nonneg x, ?_⟩
  rw [outputProb, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (r.mass_le_one _)

variable {r} in
theorem event_nonneg {P : Trace α → Prop} {a : ℝ} (h : r.event P a) : 0 ≤ a :=
  (r.event_iff.mp h).1

variable {r} in
theorem event_le_one {P : Trace α → Prop} {a : ℝ} (h : r.event P a) : a ≤ 1 := by
  obtain ⟨ha, hm⟩ := r.event_iff.mp h
  have hle : ENNReal.ofReal a ≤ ENNReal.ofReal 1 := by
    rw [← hm, ENNReal.ofReal_one]
    exact r.mass_le_one _
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle

variable {r} in
/-- A single leaf of length `|u|` contributes `2^(-|u|)` to its event mass. -/
theorem inv_two_pow_le_mass {P : Trace α → Prop} {u : List Bool} {t : Trace α}
    (hu : r.leaf u = some t) (ht : P t) :
    (2⁻¹ : ℝ≥0∞) ^ u.length ≤ r.mass (fun _ t' => P t') := by
  classical
  rw [← r.mass_leaf hu]
  refine r.weight_mono fun v t' hv => ?_
  by_cases hvu : v = u
  · subst hvu
    have htt' : t' = t := Option.some_injective _ (hv.symm.trans hu)
    subst htt'
    simp [ht]
  · simp [hvu]

variable {r} in
/-- A single leaf of length `|u|` has mass at most the probability of its output. -/
theorem inv_two_pow_le_mass_output {u : List Bool} {t : Trace α}
    (hu : r.leaf u = some t) :
    (2⁻¹ : ℝ≥0∞) ^ u.length ≤ r.mass (fun _ t' => t'.output = t.output) :=
  inv_two_pow_le_mass hu rfl

variable {r} in
/-- Real-valued version: `2^(-|u|) ≤ P(event)` for every leaf satisfying the event. -/
theorem inv_two_pow_le_event {P : Trace α → Prop} {a : ℝ} {u : List Bool} {t : Trace α}
    (hP : r.event P a) (hu : r.leaf u = some t) (ht : P t) :
    1 / (2 : ℝ) ^ u.length ≤ a := by
  obtain ⟨ha, hm⟩ := r.event_iff.mp hP
  have hle : (2⁻¹ : ℝ≥0∞) ^ u.length ≤ ENNReal.ofReal a :=
    hm ▸ inv_two_pow_le_mass hu ht
  have hpow : (2⁻¹ : ℝ≥0∞) ^ u.length = ENNReal.ofReal (1 / (2 : ℝ) ^ u.length) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, one_div, ENNReal.inv_pow]
  rw [hpow] at hle
  exact (ENNReal.ofReal_le_ofReal_iff ha).mp hle

variable {r} in
/-- Every leaf returning an event of probability `a` has length at least `-log₂ a`. -/
theorem logb_inv_le_length {P : Trace α → Prop} {a : ℝ} {u : List Bool} {t : Trace α}
    (hP : r.event P a) (hu : r.leaf u = some t) (ht : P t) :
    Real.logb 2 (1 / a) ≤ (u.length : ℝ) := by
  have hle : 1 / (2 : ℝ) ^ u.length ≤ a := inv_two_pow_le_event hP hu ht
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) hle
  have hinv : 1 / a ≤ (2 : ℝ) ^ u.length := by
    rw [div_le_iff₀ ha_pos]
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ (2 : ℝ) ^ u.length by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  calc
    Real.logb 2 (1 / a) ≤ Real.logb 2 ((2 : ℝ) ^ u.length) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv
    _ = (u.length : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ## Partitioning leaves by output -/

/-- Summing leaf masses grouped by output recovers the total stopping mass. -/
theorem sum_output_mass_eq_mass {S : Finset α}
    (hS : ∀ u t, r.leaf u = some t → t.output ∈ S) :
    ∑ x ∈ S, r.mass (fun _ t => t.output = x) = r.mass (fun _ _ => True) := by
  classical
  have hsum : ∀ u, (∑ x ∈ S, (r.leaf u).elim (0 : ℝ≥0∞) fun t =>
      (if t.output = x then (1 : ℝ≥0∞) else 0) * 2⁻¹ ^ u.length) =
      (r.leaf u).elim (0 : ℝ≥0∞) fun _ => 1 * 2⁻¹ ^ u.length := by
    intro u
    cases hu : r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some, ← Finset.sum_mul, Finset.sum_ite_eq, hS u t hu, ite_true]
  simp only [mass, weight, ite_true]
  have hswap : ∀ (T : Finset α) (f : α → List Bool → ℝ≥0∞),
      (∑ x ∈ T, ∑' u, f x u) = ∑' u, ∑ x ∈ T, f x u := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, ih]
      rw [← tsum_add]
  rw [hswap]
  exact tsum_congr hsum

/-- For an almost surely terminating run with outputs in `S`, output probabilities sum to 1. -/
theorem sum_outputProb_eq_one {S : Finset α}
    (hstop : r.mean (fun _ _ => 1) 1)
    (hS : ∀ u t, r.leaf u = some t → t.output ∈ S) :
    ∑ x ∈ S, r.outputProb x = 1 := by
  have hmass : r.mass (fun _ _ => True) = 1 := by
    have h1 := (r.mean_iff (fun _ _ => zero_le_one)).mp hstop
    simpa [mass] using h1.2
  have hfin : ∀ x ∈ S, r.mass (fun _ t => t.output = x) ≠ ⊤ := fun x _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (r.mass_le_one _)
  have htoReal := congrArg ENNReal.toReal (r.sum_output_mass_eq_mass hS)
  rw [ENNReal.toReal_sum hfin, hmass, ENNReal.toReal_one] at htoReal
  exact htoReal

/-! ## Entropy lower bound -/

/-- Auxiliary per-leaf lower-bound integrand: `log₂(1 / p(output))` when output is in `S`
with positive probability, and `0` otherwise. -/
private def leafInfo (S : Finset α) (p : α → ℝ) (_ : List Bool) (t : Trace α) : ℝ :=
  by classical exact if t.output ∈ S ∧ 0 < p t.output then Real.logb 2 (1 / p t.output) else 0

private theorem leafInfo_nonneg {S : Finset α} {p : α → ℝ}
    (hlaw : ∀ x ∈ S, r.event (fun t => t.output = x) (p x))
    (u : List Bool) (t : Trace α) :
    0 ≤ leafInfo S p u t := by
  classical
  simp only [leafInfo]
  split
  · next h =>
    exact Real.logb_nonneg (by norm_num)
      ((one_le_div h.2).mpr (event_le_one (hlaw t.output h.1)))
  · exact le_rfl

private theorem leafInfo_le_length {S : Finset α} {p : α → ℝ}
    (hlaw : ∀ x ∈ S, r.event (fun t => t.output = x) (p x))
    {u : List Bool} {t : Trace α} (hu : r.leaf u = some t) :
    leafInfo S p u t ≤ (u.length : ℝ) := by
  classical
  simp only [leafInfo]
  split
  · next h =>
    exact logb_inv_le_length (hlaw t.output h.1) hu rfl
  · exact Nat.cast_nonneg _

/-- The leaf sum of `leafInfo` equals the Shannon entropy of `p` on `S`. -/
private theorem mean_leafInfo {S : Finset α} {p : α → ℝ}
    (hlaw : ∀ x ∈ S, r.event (fun t => t.output = x) (p x)) :
    r.mean (leafInfo S p) (shannonEntropy S p) := by
  classical
  have hterm : ∀ x ∈ S,
      HasSum (fun u => match r.leaf u with
        | none => (0 : ℝ)
        | some t => (if t.output = x ∧ 0 < p x then Real.logb 2 (1 / p x) else 0) / 2 ^ u.length)
        (p x * Real.logb 2 (1 / p x)) := by
    intro x hx
    by_cases hpos : 0 < p x
    · have hmul := (hlaw x hx).mul_right (Real.logb 2 (1 / p x))
      refine hmul.congr_fun fun u => ?_
      cases r.leaf u with
      | none => simp
      | some t =>
        by_cases htx : t.output = x
        · simp only [htx, hpos, and_self, ite_true, one_div]
          rw [inv_mul_eq_div]
        · simp [htx]
    · have hzero : p x = 0 := le_antisymm (not_lt.mp hpos) (event_nonneg (hlaw x hx))
      have hfun : (fun u => match r.leaf u with
          | none => (0 : ℝ)
          | some t => (if t.output = x ∧ 0 < p x then Real.logb 2 (1 / p x) else 0) / 2 ^ u.length) =
          fun _ => 0 := by
        funext u
        cases r.leaf u <;> simp [hpos]
      rw [hfun, hzero, zero_mul]
      exact hasSum_zero
  have hsum := hasSum_sum hterm
  refine hsum.congr_fun fun u => ?_
  cases hu : r.leaf u with
  | none => simp
  | some t =>
    simp only [leafInfo, ← Finset.sum_div]
    congr 1
    by_cases hmem : t.output ∈ S
    · rw [Finset.sum_eq_single t.output]
      · simp [hmem]
      · intro x _ hne
        simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero]
      · simp [hmem]
      · intro x hx
        have hne : t.output ≠ x := fun h => hmem (h ▸ hx)
        simp [hne]

/-- Section 14.12 (`ℝ≥0∞` form, without requiring finite expected length):
the Shannon entropy of the output law is at most the expected leaf length. -/
theorem shannonEntropy_le_weight {S : Finset α} {p : α → ℝ}
    (hlaw : ∀ x ∈ S, r.event (fun t => t.output = x) (p x)) :
    ENNReal.ofReal (shannonEntropy S p) ≤ r.weight (fun u _ => (u.length : ℝ≥0∞)) := by
  have hm := (r.mean_iff (r.leafInfo_nonneg hlaw)).mp (r.mean_leafInfo hlaw)
  rw [← hm.2]
  refine r.weight_mono fun u t hu => ?_
  calc
    ENNReal.ofReal (leafInfo S p u t) ≤ ENNReal.ofReal (u.length : ℝ) :=
      ENNReal.ofReal_le_ofReal (r.leafInfo_le_length hlaw hu)
    _ = (u.length : ℝ≥0∞) := by simp

/-- Section 14.12 (real form): for any finite support `S` and output law `p`,
if the expected number of consumed bits is `E`, then `H(p) ≤ E`. -/
theorem shannonEntropy_le_mean_length {S : Finset α} {p : α → ℝ} {E : ℝ}
    (hlaw : ∀ x ∈ S, r.event (fun t => t.output = x) (p x))
    (hE : r.mean (fun u _ => (u.length : ℝ)) E) :
    shannonEntropy S p ≤ E := by
  refine hasSum_le (fun u => ?_) (r.mean_leafInfo hlaw) hE
  cases hu : r.leaf u with
  | none => exact le_rfl
  | some t =>
    exact div_le_div_of_nonneg_right (r.leafInfo_le_length hlaw hu) (by positivity)

/-- Lower bound for the run's own induced output distribution on any finite `S`. -/
theorem entropy_le_mean_length {S : Finset α} {E : ℝ}
    (hE : r.mean (fun u _ => (u.length : ℝ)) E) :
    shannonEntropy S r.outputProb ≤ E :=
  r.shannonEntropy_le_mean_length (fun x _ => r.event_outputProb x) hE

/-- Combined Section 14.12 statement for an almost surely terminating decision tree
whose leaves all land in a finite set `S`: output probabilities sum to 1 and `H ≤ E B`. -/
theorem entropy_le_mean_length_of_ae_stop {S : Finset α} {E : ℝ}
    (hstop : bits (r.stops fun _ _ => True)ᶜ = 0)
    (hS : ∀ u t, r.leaf u = some t → t.output ∈ S)
    (hE : r.mean (fun u _ => (u.length : ℝ)) E) :
    ∑ x ∈ S, r.outputProb x = 1 ∧ shannonEntropy S r.outputProb ≤ E :=
  ⟨r.sum_outputProb_eq_one (r.mean_one_iff.mpr hstop) hS, r.entropy_le_mean_length hE⟩

end Run

/-! ## Application to fiber distributions and Theorem A/B -/

namespace Model
variable {s m : ℕ} (M : Model s m) (w : Weights m) (b : RHS s)

theorem entropy_eq_shannonEntropy (h : (M.fiber b).Nonempty) :
    M.entropy w b h =
      shannonEntropy ((M.fiber b).image some) (fun o => o.elim 0 (M.prob w b h)) := by
  rw [entropy, shannonEntropy, Finset.sum_image (fun _ _ _ _ heq => Option.some_injective _ heq)]
  rfl

theorem entropy_nonneg (h : (M.fiber b).Nonempty) : 0 ≤ M.entropy w b h := by
  rw [M.entropy_eq_shannonEntropy w b h]
  refine shannonEntropy_nonneg ?_ ?_
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    exact (M.prob_pos w b h hx).le
  · intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    simp only [Option.elim_some]
    rw [← M.sum_prob w b h]
    exact Finset.single_le_sum (fun y hy => (M.prob_pos w b h hy).le) hx

theorem entropy_singleton {x₀ : Point m} (h : (M.fiber b).Nonempty)
    (hsingle : M.fiber b = {x₀}) :
    M.entropy w b h = 0 := by
  have hprob : M.prob w b h x₀ = 1 := by
    have hs := M.sum_prob w b h
    simpa [hsingle] using hs
  simp [entropy, hsingle, hprob]

/-- Section 14.12 for a fiber distribution (`ℝ≥0∞` form). -/
theorem entropy_le_weight (h : (M.fiber b).Nonempty) {r : Run (Outcome m)}
    (hlaw : ∀ x, r.event (fun t => t.output = some x) (M.prob w b h x)) :
    ENNReal.ofReal (M.entropy w b h) ≤ r.weight (fun u _ => (u.length : ℝ≥0∞)) := by
  rw [M.entropy_eq_shannonEntropy w b h]
  refine r.shannonEntropy_le_weight ?_
  intro o ho
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
  exact hlaw x

/-- Section 14.12 for a fiber distribution: any run realizing `M.prob w b h`
with expected bit consumption `E` satisfies `H ≤ E`. -/
theorem entropy_le_mean_length (h : (M.fiber b).Nonempty) {r : Run (Outcome m)} {E : ℝ}
    (hlaw : ∀ x, r.event (fun t => t.output = some x) (M.prob w b h x))
    (hE : r.mean (fun u _ => (u.length : ℝ)) E) :
    M.entropy w b h ≤ E := by
  rw [M.entropy_eq_shannonEntropy w b h]
  refine r.shannonEntropy_le_mean_length ?_ hE
  intro o ho
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ho
  exact hlaw x

end Model

/-- Direct handoff to ticket 36: any run satisfying `TheoremA` satisfies the
lower-bound half of `TheoremB`. -/
theorem entropy_le_of_theoremA {s m : ℕ} {A : Model s m} {w : RatWeights m} {B : Limits}
    {rhs : RHS s} {r : Run (Outcome m)} (hA : TheoremA A w B rhs r)
    (h : (A.fiber rhs).Nonempty) {E : ℝ}
    (hE : r.mean (fun u _ => (u.length : ℝ)) E) :
    A.entropy w.toReal rhs h ≤ E :=
  A.entropy_le_mean_length w.toReal rhs h (hA.2.2.1 h) hE

end
end EntropyFiber
