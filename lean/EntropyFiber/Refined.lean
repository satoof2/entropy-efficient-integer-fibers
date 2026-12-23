module

public import EntropyFiber.Mixture
public import EntropyFiber.RefinedStage
public import EntropyFiber.RefinedTail
public import EntropyFiber.RefinedFinish
public import EntropyFiber.Decision
public import EntropyFiber.Sampler
public import EntropyFiber.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Chapter 15. Direct sampling from the refined envelope

`EntropyFiber.Refined.theoremD` gives one program for all right-hand sides
at each fixed tolerance. The proposal table comes from `Mixture`. The head
comparison on shortened blocks uses `RefinedStage`, the tail indices use
`RefinedTail`, and the decision loop and output use `RefinedFinish`.

The proof first analyzes the stopping tree, including the proposal count
and both costs. It then constructs the bit commands and matches each leaf
of that tree with its execution on the same input bits.
-/

@[expose] public section
namespace EntropyFiber.Refined
open Head Mixture.Link
open scoped ENNReal

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  (W : Widths G) (oracle : Corner W → IntervalResult) (π : Params)
  (w : Weights m) (y : Point m) {B : Budget} {deg : ℕ}

/-- §15.6. Removed rectangles have comparison probability zero by total division. -/
noncomputable def compareProb (p : Fin G.count × Point F.dim) : ℝ :=
  if π.InHead W p then Trial.threshold W w y p / height W oracle π p.1 p.2
  else Trial.threshold W w y p

variable {W oracle w y} (hy : IsMode A w b y) (hW : W.Dominates w y)
  (hG : G.PatternRule) (hspec : ∀ c, CornerSpec w y B deg c (oracle c))
include hy hW hG hspec

theorem comparison (p : Fin G.count × Point F.dim) :
    compareProb W oracle π w y p ∈ Set.Icc (0 : ℝ) 1 ∧
    refined W oracle π p * compareProb W oracle π w y p =
      base W p * Trial.threshold W w y p := by
  have hf := Trial.threshold_nonneg (W := W) (w := w) (y := y) p
  unfold compareProb refined
  split
  · have hu : (0 : ℝ) ≤ height W oracle π p.1 p.2 := by
      exact_mod_cast height_nonneg hspec π p.1 p.2
    have hl : Trial.threshold W w y p ≤ height W oracle π p.1 p.2 :=
      threshold_le_height hy hW hG hspec (π.rect_self _ _)
    rcases hu.eq_or_lt with hz | hp
    · have he := le_antisymm (hl.trans hz.ge) hf
      simp [he]
    exact ⟨⟨div_nonneg hf hu, (div_le_one hp).mpr hl⟩,
      by rw [mul_assoc, mul_div_cancel₀ _ hp.ne']⟩
  · exact ⟨⟨hf, Trial.threshold_le_one hW p⟩, rfl⟩

theorem accepted_sum (hb : 0 < π.b₀) :
    HasSum (fun p => ((setup W π).pointLaw (headNum W π oracle) (toPt W π p)).toReal *
      compareProb W oracle π w y p) (relMass A w b y / mass W oracle π) := by
  refine ((hasSum_target W hy.1 hW).div_const (mass W oracle π)).congr_fun ?_
  intro p
  rw [pointLaw_refined hy hW hG hspec hb, ENNReal.toReal_ofReal
    (div_nonneg (refined_nonneg hy hW hG hspec π p)
      ((one_pos.trans_le (one_le_relMass hy.1)).le.trans (mass_bounds hy hW hG hspec π).1)),
    div_mul_eq_mul_div, (comparison π hy hW hG hspec p).2]

/- §15.6. P + 1 extra bits suffice for absolute error after division. -/
omit hy hW hG in
theorem precision {p : Fin G.count × Point F.dim} (hr : π.Retained W oracle p.1 p.2)
    {a f δ : ℝ} (hδ : 0 ≤ δ) (ha : |a - f| ≤ δ * (1 / 2 ^ (π.P + 1))) :
    |a / (height W oracle π p.1 p.2 : ℝ) - f / (height W oracle π p.1 p.2 : ℝ)| ≤ δ := by
  have hu : (1 : ℝ) / 2 ^ (π.P + 1) ≤ height W oracle π p.1 p.2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (height_floor hspec hr)
  have hp := lt_of_lt_of_le (by positivity) hu
  rw [← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (ha.trans (mul_le_mul_of_nonneg_left hu hδ))

theorem proposal_acceptance (hb : 0 < π.b₀) {C ε : ℝ} (hC0 : 0 < C)
    (hε : 0 ≤ ε) (hC : (W.total : ℝ) ≤ C * relMass A w b y)
    (hπ : F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ ε / C) :
    1 - ε ≤ ∑' p, ((setup W π).pointLaw (headNum W π oracle) (toPt W π p)).toReal *
      compareProb W oracle π w y p := by
  rw [(accepted_sum π hy hW hG hspec hb).tsum_eq]
  exact (Head.acceptance hy hW hG hspec π hC0 hε hC hπ).2

/- §15.7. Average a bounded error over every block before summing over labels. -/
omit hG hspec in
theorem average (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (f : Fin G.count × Point F.dim → ℝ) (hf : ∀ p, f p ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ j t (a : W.Address j), ¬ W.Exceptional j t n a →
      f (j, W.tuple j t fun i => a i) ≤
      W.height w y j (W.low j t n a) - W.height w y j (W.high j t n a) + r) :
    ∑' p, base W p * f p ≤ W.total * (2 * F.dim * (1 / 2 : ℝ) ^ n + r) := by
  let g := fun p => base W p * f p
  have g0 (p) : 0 ≤ g p := mul_nonneg (base_nonneg W p) (hf p).1
  have hs : Summable g := Summable.of_nonneg_of_le g0
    (fun p => mul_le_of_le_one_right (base_nonneg W p) (hf p).2) (hasSum_base W).summable
  rw [(hasSum_pairs g0 fun j => (hs.prod_factor j).hasSum).tsum_eq]
  rw [show (W.total : ℝ) = 2 ^ F.dim * ∑ j, (W.volume j : ℝ) by simp [Widths.total],
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have ht := ((split W j).symm.hasSum_iff.mpr (hs.prod_factor j).hasSum).prod_fiberwise
    fun t => hasSum_fintype (fun a => g (j, (split W j).symm (t, a)))
  refine hasSum_le (fun t => ?_) ht (((hasSum_blocks F.dim).mul_right
    (W.volume j : ℝ)).mul_right _)
  have hm := W.mean_error hy hW j t n hr
    (f := fun a => f (j, W.tuple j t fun i => a i)) (fun a => (hf _).2) (he j t)
  have hc : (Fintype.card (W.Address j) : ℝ) = W.volume j := by
    simp [Fintype.card_pi, Widths.volume]
  rw [Fintype.expect_eq_sum_div_card, hc, div_le_iff₀ (by exact_mod_cast W.volume_pos j)] at hm
  change ∑ a : W.Address j, base W (j, W.tuple j t fun i => a i) *
    f (j, W.tuple j t fun i => a i) ≤ _
  simp_rw [base_tuple, ← Finset.mul_sum]
  rw [mul_assoc, mul_comm (W.volume j : ℝ)]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- §15.7. Joint head continuation bound from the resolved-box estimate.
No lower bound on the probability of selecting any particular rectangle is needed. -/
theorem head_tail (hb : 0 < π.b₀) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (q : Fin G.count × Point F.dim → ℝ) (hq : ∀ p, q p ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ j t (a : W.Address j), (∀ i, t i < π.b₀) →
      ¬ W.Exceptional j t (π.r₀ + n) a →
      (height W oracle π j (W.tuple j t fun i => a i) : ℝ) *
        q (j, W.tuple j t fun i => a i) ≤
      W.height w y j (W.low j t (π.r₀ + n) a) -
        W.height w y j (W.high j t (π.r₀ + n) a) + r) :
    (∑' p, if π.InHead W p then
      ((setup W π).pointLaw (headNum W π oracle) (toPt W π p)).toReal * q p else 0) ≤
      W.total / mass W oracle π * (2 * F.dim * (1 / 2 : ℝ) ^ (π.r₀ + n) + r) := by
  let f := fun p : Fin G.count × Point F.dim =>
    if π.InHead W p then (height W oracle π p.1 p.2 : ℝ) * q p else 0
  have hf (p) : f p ∈ Set.Icc (0 : ℝ) 1 := by
    unfold f
    split
    · have hu : (0 : ℝ) ≤ height W oracle π p.1 p.2 := by
        exact_mod_cast height_nonneg hspec π p.1 p.2
      exact ⟨mul_nonneg hu (hq p).1, (mul_le_of_le_one_right hu (hq p).2).trans
        (by exact_mod_cast height_le_one (oracle := oracle) π p.1 p.2)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hav := average hy hW (π.r₀ + n) hr f hf (by
    intro j t a ha
    simp only [f, head_tuple]
    split
    · exact he j t a ‹_› ha
    · exact add_nonneg (sub_nonneg.mpr (W.height_anti hy
        ((W.low_le a).trans (W.le_high a)) ((W.block_low a).trans (W.block_high a).symm))) hr)
  have hm : 0 < mass W oracle π :=
    (one_pos.trans_le (one_le_relMass hy.1)).trans_le (mass_bounds hy hW hG hspec π).1
  rw [div_mul_eq_mul_div]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hav hm.le)
  rw [← tsum_div_const]
  refine tsum_congr fun p => ?_
  rw [pointLaw_refined hy hW hG hspec hb, ENNReal.toReal_ofReal
    (div_nonneg (refined_nonneg hy hW hG hspec π p) hm.le)]
  simp only [refined, f]
  split <;> ring

/- The factor multiplying the geometric tail is uniform over the input. -/
omit hy hW hG hspec in
theorem geometric_bound {M Z T C R : ℝ} (hZ : 0 < Z) (hM : Z ≤ M)
    (hT : T ≤ C * Z) (hC : 0 ≤ C) (hR : 0 ≤ R) (d k n : ℕ) :
    T / M * (2 * d * (1 / 2 : ℝ) ^ (k + n) + R * (1 / 2 : ℝ) ^ n) ≤
      C * (2 * d * (1 / 2 : ℝ) ^ k + R) * (1 / 2 : ℝ) ^ n := by
  have ht : T / M ≤ C := (div_le_iff₀ (hZ.trans_le hM)).mpr
    (hT.trans (mul_le_mul_of_nonneg_left hM hC))
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

open Decision

omit hy hW hG hspec in
/-- Two outward endpoint errors of at most 2^(-n-4) after scaling,
plus overlap with an independent n-bit interval. -/
theorem overlap (n : ℕ) {u lo hi drop : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (h : lo ≤ hi) (hw : hi - lo ≤ drop + 2 * (1 / 2 : ℝ) ^ (n + 4) * u) :
    u * (bits {s | lo / u ≤ (uHi s n : ℝ) ∧ (uLo s n : ℝ) ≤ hi / u}).toReal ≤
      drop + 3 * (1 / 2 : ℝ) ^ n := by
  have hd := div_le_div_of_nonneg_right h hu.le
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bits_interval_meets_le hd n)
  rw [ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr hd) (by positivity)),
    ← sub_div] at ht
  refine (mul_le_mul_of_nonneg_left ht hu.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hu.ne']
  rw [pow_add] at hw
  have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  nlinarith [mul_le_of_le_one_right hp hu1]

/- Adapt Decision.boxInterval_width_nonexceptional to independent depth and precision. -/
omit hy hW hG hspec in
theorem corner_width {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (depth p : ℕ) (hp : 1 ≤ p) (a : W.Address j)
    (hne : ¬ W.Exceptional j t depth a) :
    let iq := boxInterval oracle j p hp (W.low j t depth a) (W.high j t depth a)
    (iq.1 : ℝ) ≤ iq.2 ∧ ((iq.2 : ℝ) - (iq.1 : ℝ)) ≤
      W.height w y j (W.low j t depth a) - W.height w y j (W.high j t depth a) +
        2 * (1 / 2 : ℝ) ^ (p + 4) := by
  classical
  dsimp only [boxInterval]
  have hne' : ¬ ∃ i, W.low j t depth a i = 0 ∧ 0 < W.high j t depth a i := hne
  rw [ite_eq_right hne']
  have hspecL := hSpec ⟨j, W.low j t depth a, p, hp⟩
  have hspecH := hSpec ⟨j, W.high j t depth a, p, hp⟩
  have hm1 : (1 : ℝ) ≤ G.multiplicity (G.displacement j (W.low j t depth a)) := by
    exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j _)
  have hmono : W.height w y j (W.high j t depth a) ≤ W.height w y j (W.low j t depth a) :=
    Widths.height_anti hy ((Widths.low_le a).trans (Widths.le_high a))
      ((Widths.block_low a).trans (Widths.block_high a).symm)
  have hLoH : ((oracle ⟨j, W.high j t depth a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.high j t depth a) :=
    hspecH.2.1
  have hHiH : W.height w y j (W.high j t depth a) ≤ ((oracle ⟨j, W.high j t depth a, p, hp⟩).hi : ℝ) :=
    hspecH.2.2.1
  have hLoL : ((oracle ⟨j, W.low j t depth a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.low j t depth a) :=
    hspecL.2.1
  have hHiL : W.height w y j (W.low j t depth a) ≤ ((oracle ⟨j, W.low j t depth a, p, hp⟩).hi : ℝ) :=
    hspecL.2.2.1
  have hdiffL : ((oracle ⟨j, W.low j t depth a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.low j t depth a, p, hp⟩).lo : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 4) := by
    have h := hspecL.2.2.2.2.1
    have h' : (((oracle ⟨j, W.low j t depth a, p, hp⟩).hi -
        (oracle ⟨j, W.low j t depth a, p, hp⟩).lo : ℚ) : ℝ) ≤
        ((1 / 2 ^ (p + 4) : ℚ) : ℝ) := by exact_mod_cast h
    simpa [one_div, inv_pow] using h'
  have hdiffH : ((oracle ⟨j, W.high j t depth a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.high j t depth a, p, hp⟩).lo : ℝ) ≤ (1 / 2 : ℝ) ^ (p + 4) := by
    have h := hspecH.2.2.2.2.1
    have h' : (((oracle ⟨j, W.high j t depth a, p, hp⟩).hi -
        (oracle ⟨j, W.high j t depth a, p, hp⟩).lo : ℚ) : ℝ) ≤
        ((1 / 2 ^ (p + 4) : ℚ) : ℝ) := by exact_mod_cast h
    simpa [one_div, inv_pow] using h'
  have hnum_nonneg : 0 ≤ ((oracle ⟨j, W.low j t depth a, p, hp⟩).hi : ℝ) -
      ((oracle ⟨j, W.high j t depth a, p, hp⟩).lo : ℝ) := by linarith
  push_cast
  rw [← sub_div]
  have hdiv := div_le_self hnum_nonneg hm1
  exact ⟨div_le_div_of_nonneg_right (sub_nonneg.mp hnum_nonneg) (zero_le_one.trans hm1), by linarith⟩

/- The undecided branch of the rational comparison forces interval overlap. -/
omit hy hW hG hspec in
theorem undecided (n : ℕ) (lo hi u : ℚ) :
    {s | stageDecision (prefixNat s n) n (lo / u, hi / u) = none} ⊆
      {s | (lo : ℝ) / u ≤ (uHi s n : ℝ) ∧ (uLo s n : ℝ) ≤ (hi : ℝ) / u} := by
  intro s hs
  change stageDecision _ _ _ = none at hs
  dsimp only [stageDecision] at hs
  split_ifs at hs with h1 h2
  change (lo : ℝ) / u ≤ (uHi s n : ℝ) ∧ (uLo s n : ℝ) ≤ (hi : ℝ) / u
  unfold uHi uLo
  exact_mod_cast And.intro (not_lt.mp h1) (not_lt.mp h2)

/-- At round n, address depth is r₀+n and corner precision is n+P+1. -/
noncomputable def headStage (W : Widths G) (oracle : Corner W → IntervalResult)
    (π : Params) (n : ℕ) (p : Fin G.count × Point F.dim) (s : ℕ → Bool) : Option Bool :=
  open Classical in
  let j := p.1
  let (t, a) := Head.split W j p.2
  let d := π.r₀ + n
  let u := height W oracle π j p.2
  let iq := boxInterval oracle j (n + π.P + 1) (by omega) (W.low j t d a) (W.high j t d a)
  stageDecision (prefixNat s n) n
    (if W.Exceptional j t d a then (0, 1) else (iq.1 / u, iq.2 / u))

omit hG hW in
theorem stage_bound (n : ℕ) (j : Fin G.count) (t : Point F.dim) (a : W.Address j)
    (hne : ¬ W.Exceptional j t (π.r₀ + n) a) :
    let k := W.tuple j t fun i => a i
    (height W oracle π j k : ℝ) * (bits {s | headStage W oracle π n (j,k) s = none}).toReal ≤
      W.height w y j (W.low j t (π.r₀ + n) a) -
        W.height w y j (W.high j t (π.r₀ + n) a) + 3 * (1 / 2 : ℝ) ^ n := by
  intro k
  let u := height W oracle π j k
  have hw := corner_width hy hspec j t (π.r₀ + n) (n + π.P + 1) (by omega) a hne
  let iq := boxInterval oracle j (n + π.P + 1) (by omega)
    (W.low j t (π.r₀ + n) a) (W.high j t (π.r₀ + n) a)
  by_cases hz : u = 0
  · have hd := W.height_anti (w := w) hy
      ((W.low_le (t := t) (p := π.r₀ + n) a).trans (W.le_high (p := π.r₀ + n) a))
      ((W.block_low a).trans (W.block_high a).symm)
    rw [show height W oracle π j k = 0 from hz, Rat.cast_zero, zero_mul]
    exact add_nonneg (sub_nonneg.mpr hd) (by positivity)
  have hf : (1 : ℝ) / 2 ^ (π.P + 1) ≤ u := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (height_floor hspec
      (show π.Retained W oracle j k from hz))
  have hu : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hf
  have hu1 : (u : ℝ) ≤ 1 := by exact_mod_cast height_le_one (oracle := oracle) π j k
  have hs : {s | headStage W oracle π n (j,k) s = none} ⊆
      {s | (iq.1 : ℝ) / u ≤ (uHi s n : ℝ) ∧ (uLo s n : ℝ) ≤ (iq.2 : ℝ) / u} := by
    simpa only [headStage, k, split_tuple, ite_eq_right hne] using undecided n iq.1 iq.2 u
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_mono hs)) hu.le).trans (overlap n hu hu1 hw.1 ?_)
  refine hw.2.trans (add_le_add_right ?_ _)
  rw [show n + π.P + 1 + 4 = n + 4 + (π.P + 1) by omega, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [one_div, inv_pow] using hf) (by positivity)

/-- The head test is still running after n rounds exactly when all n comparisons failed. -/
def pending (W : Widths G) (oracle : Corner W → IntervalResult)
    (π : Params) (n : ℕ) (p : Fin G.count × Point F.dim) : Set (ℕ → Bool) :=
  {s | ∀ i, 1 ≤ i → i ≤ n → headStage W oracle π i p s = none}

/-- §15.7. Joint probability of selecting the head and continuing past round n. -/
theorem pending_tail (hb : 0 < π.b₀) (n : ℕ) (hn : 1 ≤ n)
    {C : ℝ} (hC : 0 ≤ C) (hT : (W.total : ℝ) ≤ C * relMass A w b y) :
    (∑' p, if π.InHead W p then
      ((setup W π).pointLaw (headNum W π oracle) (toPt W π p)).toReal *
        (bits (pending W oracle π n p)).toReal else 0) ≤
      C * (2 * F.dim * (1 / 2 : ℝ) ^ π.r₀ + 3) * (1 / 2 : ℝ) ^ n := by
  have hz : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  refine le_trans ?_ (geometric_bound hz (mass_bounds hy hW hG hspec π).1 hT hC
    (R := 3) (by norm_num) F.dim π.r₀ n)
  refine head_tail π hy hW hG hspec hb n (by positivity)
    (fun p => (bits (pending W oracle π n p)).toReal) (fun p => ⟨ENNReal.toReal_nonneg, ?_⟩) ?_
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top MeasureTheory.prob_le_one).trans_eq
      ENNReal.toReal_one
  · intro j t a _ hne
    refine le_trans ?_ (stage_bound π hy hspec n j t a hne)
    refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _)
      (MeasureTheory.measure_mono ?_)) ?_
    · exact fun _ hs => hs n hn le_rfl
    · exact_mod_cast height_nonneg hspec π j (W.tuple j t fun i => a i)

/- Decision.boxInterval_contains with separate precision. -/
omit hy hW hG hspec in
theorem corner_contains {W : Widths G} {w : Weights m} {y : Point m}
    {B : Budget} {deg : ℕ} {oracle : Corner W → IntervalResult}
    (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hSpec : ∀ c : Corner W, CornerSpec w y B deg c (oracle c))
    (j : Fin G.count) (t : Point F.dim) (depth p : ℕ) (hp : 1 ≤ p) (a : W.Address j)
    {k : Point F.dim} (hl : W.low j t depth a ≤ k) (hh : k ≤ W.high j t depth a) :
    let iq := boxInterval oracle j p hp (W.low j t depth a) (W.high j t depth a)
    (iq.1 : ℝ) ≤ trueThreshold W w y j k ∧ trueThreshold W w y j k ≤ (iq.2 : ℝ) := by
  classical
  dsimp only [boxInterval]
  split_ifs with hex
  · exact ⟨by simpa using trueThreshold_nonneg W w y j k,
      by simpa using trueThreshold_le_one hW j k⟩
  · have hne : ¬ W.Exceptional j t depth a := hex
    have hmul : G.multiplicity (G.displacement j k) =
        G.multiplicity (G.displacement j (W.low j t depth a)) :=
      Widths.multiplicity_box hG hne hl hh
    have hmpos : (0 : ℝ) < G.multiplicity (G.displacement j (W.low j t depth a)) := by
      exact_mod_cast G.multiplicity_pos _ (G.displacement_kernel j _)
    have hbox := Widths.height_box hy a hl hh
    have hspecL := hSpec ⟨j, W.low j t depth a, p, hp⟩
    have hspecH := hSpec ⟨j, W.high j t depth a, p, hp⟩
    have hLoH : ((oracle ⟨j, W.high j t depth a, p, hp⟩).lo : ℝ) ≤ W.height w y j (W.high j t depth a) :=
      hspecH.2.1
    have hHiL : W.height w y j (W.low j t depth a) ≤ ((oracle ⟨j, W.low j t depth a, p, hp⟩).hi : ℝ) :=
      hspecL.2.2.1
    rw [trueThreshold, hmul]
    push_cast
    exact ⟨div_le_div_of_nonneg_right (hLoH.trans hbox.1) hmpos.le,
      div_le_div_of_nonneg_right (hbox.2.trans hHiL) hmpos.le⟩

omit hy hW hG hspec in
theorem compare_sound (s : ℕ → Bool) (n : ℕ) (iq : ℚ × ℚ) {x : ℝ}
    (hl : (iq.1 : ℝ) ≤ x) (hh : x ≤ (iq.2 : ℝ)) {v : Bool}
    (hv : stageDecision (prefixNat s n) n iq = some v) :
    v = true ↔ realVal s < x := by
  unfold stageDecision at hv
  split_ifs at hv with h1 h2
  · cases hv
    have h : (uHi s n : ℝ) < iq.1 := by unfold uHi; exact_mod_cast h1
    exact iff_of_true rfl ((realVal_le_uHi s n).trans_lt (h.trans_le hl))
  · cases hv
    have h : (iq.2 : ℝ) < uLo s n := by unfold uLo; exact_mod_cast h2
    exact iff_of_false (by decide) (not_lt.mpr (hh.trans (h.le.trans (uLo_le_realVal s n))))

theorem head_sound (n : ℕ) (p : Fin G.count × Point F.dim) (s : ℕ → Bool)
    (hp : π.InHead W p) {v : Bool} (hv : headStage W oracle π n p s = some v) :
    v = true ↔ realVal s < compareProb W oracle π w y p := by
  have hc := corner_contains hy hW hG hspec p.1 (Head.split W p.1 p.2).1
    (π.r₀ + n) (n + π.P + 1) (by omega) (Head.split W p.1 p.2).2
    (Widths.low_le _) (Widths.le_high _)
  rw [tuple_split] at hc
  have hu : (0 : ℝ) ≤ height W oracle π p.1 p.2 := by
    exact_mod_cast height_nonneg hspec π p.1 p.2
  apply compare_sound s n _ _ _ hv
  · split
    · simpa using (comparison π hy hW hG hspec p).1.1
    · rw [compareProb, ite_eq_left hp, Rat.cast_div]
      exact div_le_div_of_nonneg_right hc.1 hu
  · split
    · simpa using (comparison π hy hW hG hspec p).1.2
    · rw [compareProb, ite_eq_left hp, Rat.cast_div]
      exact div_le_div_of_nonneg_right hc.2 hu

open MeasureTheory Filter

omit hW hG in
theorem head_halts (p : Fin G.count × Point F.dim) (hr : π.Retained W oracle p.1 p.2) :
    ∀ᵐ s ∂bits, ∃ n, 1 ≤ n ∧ headStage W oracle π n p s ≠ none := by
  let E := {s | ¬ ∃ n, 1 ≤ n ∧ headStage W oracle π n p s ≠ none}
  let u : ℝ := height W oracle π p.1 p.2
  have hu : 0 < u := by
    unfold u
    exact_mod_cast (lt_of_le_of_ne (height_nonneg hspec π p.1 p.2) (Ne.symm hr))
  have ht : Tendsto (fun n : ℕ => 3 * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
  have hz : u * (bits E).toReal ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (Finset.univ.sup (W.exponent p.1))]
      with n hn hN
    have hd : ∀ i, W.exponent p.1 i ≤ π.r₀ + n := fun i =>
      (Finset.le_sup (f := W.exponent p.1) (Finset.mem_univ i)).trans (by omega)
    let t := (Head.split W p.1 p.2).1
    let a := (Head.split W p.1 p.2).2
    have hb := stage_bound π hy hspec n p.1 t a (Widths.not_exceptional_done hd a)
    have he := Widths.box_done (t := t) hd a
    dsimp only at hb
    rw [he.1, he.2, sub_self, zero_add, show (W.tuple p.1 t fun i => a i) = p.2 from
      tuple_split (W := W) p.1 p.2] at hb
    refine le_trans ?_ hb
    apply mul_le_mul_of_nonneg_left _ hu.le
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    exact fun s hs => by_contra fun h => hs ⟨n, hn, h⟩
  change bits E = 0
  exact (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm (le_of_mul_le_mul_left (by simpa using hz : u * (bits E).toReal ≤ u * 0) hu)
      ENNReal.toReal_nonneg) |>.resolve_right (measure_ne_top _ _)

/-- Acceptance at the first decisive round, on an independent fair stream. -/
def acceptsHead (W : Widths G) (oracle : Corner W → IntervalResult) (π : Params)
    (p : Fin G.count × Point F.dim) : Set (ℕ → Bool) :=
  {s | ∃ n, 1 ≤ n ∧ s ∈ pending W oracle π (n - 1) p ∧ headStage W oracle π n p s = some true}

theorem head_law (p : Fin G.count × Point F.dim) (hp : π.InHead W p)
    (hr : π.Retained W oracle p.1 p.2) :
    bits (acceptsHead W oracle π p) = ENNReal.ofReal (compareProb W oracle π w y p) := by
  classical
  have hc := (comparison π hy hW hG hspec p).1
  rw [← bits_realVal_lt hc.1 hc.2]
  apply measure_congr
  filter_upwards [head_halts π hy hspec p hr] with s hs
  constructor
  · rintro ⟨n, _, _, hv⟩
    exact (head_sound π hy hW hG hspec n p s hp hv).mp rfl
  · intro h
    let n := Nat.find hs
    obtain ⟨hn, hd⟩ := Nat.find_spec hs
    refine ⟨n, hn, ?_, ?_⟩
    · intro i hi hi'
      by_contra hne
      have hmin : n ≤ i := Nat.find_min' hs ⟨hi, hne⟩
      change 1 ≤ n at hn
      omega
    · change headStage W oracle π n p s ≠ none at hd
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hd
      exact hv.trans (congrArg some ((head_sound π hy hW hG hspec n p s hp hv).mpr h))

/-- Replace the ideal head comparison in accepted_sum by the first decisive round.
The tail still uses its ordinary threshold. -/
theorem accepted_sum_head (hb : 0 < π.b₀) :
    HasSum (fun p => ((setup W π).pointLaw (headNum W π oracle) (toPt W π p)).toReal *
      (if π.InHead W p then (bits (acceptsHead W oracle π p)).toReal
       else Trial.threshold W w y p)) (relMass A w b y / mass W oracle π) := by
  refine (accepted_sum π hy hW hG hspec hb).congr_fun ?_
  intro p
  split
  · next hp =>
    by_cases hr : π.Retained W oracle p.1 p.2
    · rw [head_law π hy hW hG hspec p hp hr,
        ENNReal.toReal_ofReal (comparison π hy hW hG hspec p).1.1]
    · have hz : height W oracle π p.1 p.2 = 0 := not_ne_iff.mp hr
      rw [pointLaw_refined hy hW hG hspec hb]
      simp [refined, hp, hz]
  · next hp => simp [compareProb, hp]

end EntropyFiber.Refined

/-! ## §15.6. The rectangle as a block of shorter widths

Move the fixed residue prefix into the block number. The existing sequential test
then reads exactly the free suffixes. The coordinates passed to the corner
program are unchanged, and it still uses the original widths to compute K. -/

namespace EntropyFiber.Refined.Box
open Head Mixture.Link Decision MeasureTheory
open scoped ENNReal
noncomputable section

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  (W : Widths G) (π : Params)

/-- Width of the address suffix left after the first r₀ prefix positions. -/
def short : Widths G := ⟨fun j i => W.exponent j i - π.r₀⟩

def block (x : (setup W π).HIdx) : Point F.dim :=
  fun i => 2 ^ min (W.exponent x.1 i) π.r₀ * (x.2.1 i : ℕ) + x.2.2 i

def address (x : (setup W π).HIdx) (a : (short W π).Address x.1) : W.Address x.1 :=
  fun i => ⟨(x.2.2 i : ℕ) * (short W π).n x.1 i + a i, by
    change _ < 2 ^ W.exponent x.1 i
    rw [Grid.split (W.exponent x.1 i) π.r₀]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (a i).isLt _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (x.2.2 i).isLt)⟩

def tuple (x : (setup W π).HIdx) (a : (short W π).Address x.1) : Point F.dim :=
  (short W π).tuple x.1 (block W π x) fun i => a i

theorem tuple_eq (x : (setup W π).HIdx) (a : (short W π).Address x.1) :
    tuple W π x a = W.tuple x.1 (fun i => x.2.1 i) fun i => address W π x a i := by
  funext i
  simp only [tuple, Widths.tuple, block, address, Widths.n, short]
  rw [Grid.split (W.exponent x.1 i) π.r₀]
  ring

theorem address_pre (x : (setup W π).HIdx) (a : (short W π).Address x.1) (i : Fin F.dim) :
    (address W π x a i : ℕ) / 2 ^ (W.exponent x.1 i - π.r₀) = x.2.2 i := by
  change (_ * (short W π).n x.1 i + (a i : ℕ)) / (short W π).n x.1 i = _
  rw [Nat.mul_comm, Nat.mul_add_div ((short W π).n_pos _ _), Nat.div_eq_of_lt (a i).isLt,
    add_zero]

theorem head (x : (setup W π).HIdx) (a : (short W π).Address x.1) :
    π.InHead W (x.1, tuple W π x a) := by
  rw [tuple_eq, head_tuple]
  exact fun i => (x.2.1 i).isLt

theorem rect (x : (setup W π).HIdx) (a : (short W π).Address x.1) :
    π.Rect W x.1 (rep W π x) (tuple W π x a) := by
  let z : (short W π).Address x.1 := fun i => ⟨0, (short W π).n_pos _ _⟩
  have hrep : rep W π x = tuple W π x z := by
    rw [tuple_eq]
    simp [rep, address, z, short, Widths.n]
  rw [hrep, Params.rect_iff, tuple_eq, tuple_eq, split_tuple, split_tuple]
  exact ⟨rfl, fun i => (address_pre _ _ _ _ i).trans (address_pre _ _ _ _ i).symm⟩

theorem block_sum (x : (setup W π).HIdx) :
    ∑ i, block W π x i ≤ F.dim * (2 ^ π.r₀ * π.b₀) := by
  refine le_trans (b := ∑ _ : Fin F.dim, 2 ^ π.r₀ * π.b₀) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  unfold block
  have hc : (x.2.2 i : ℕ) < 2 ^ min (W.exponent x.1 i) π.r₀ := (x.2.2 i).isLt
  refine (Nat.add_le_add_left hc.le _).trans ?_
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (min_le_right _ _)) (x.2.1 i).isLt

/-- Refining a suffix box and refining the original rectangle give the same corners. -/
theorem lower_add (e r n c a : ℕ) :
    Grid.lower e (r + n) (c * 2 ^ (e - r) + a) =
      c * 2 ^ (e - r) + Grid.lower (e - r) n a := by
  simp only [Grid.lower, ← Nat.sub_sub]
  have hd : (2 : ℕ) ^ (e - r - n) ∣ c * 2 ^ (e - r) :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.sub_le _ _)) _
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_add_div (Nat.two_pow_pos _)]
  ring

theorem edges (x : (setup W π).HIdx) (a : (short W π).Address x.1) (n : ℕ) :
    (short W π).low x.1 (block W π x) n a =
      W.low x.1 (fun i => x.2.1 i) (π.r₀ + n) (address W π x a) ∧
    (short W π).high x.1 (block W π x) n a =
      W.high x.1 (fun i => x.2.1 i) (π.r₀ + n) (address W π x a) := by
  constructor <;> funext i <;>
    simp only [Widths.low, Widths.high, Widths.tuple, block, address, Widths.n, short,
      Grid.upper, lower_add, ← Nat.sub_sub] <;>
    rw [Grid.split (W.exponent x.1 i) π.r₀] <;> ring

/-- Evaluate the original corner at extra precision and divide both endpoints
by the fixed height. There is no change to the input coordinates or the multiplier 2^K. -/
def adjust (oracle : Corner W → IntervalResult) (heightQ : ℚ)
    (c : Corner (short W π)) : IntervalResult :=
  let v := oracle ⟨c.j, c.k, c.p + π.P + 1, by omega⟩
  ⟨v.lo / heightQ, v.hi / heightQ, v.steps⟩

def scaled (oracle : Corner W → IntervalResult) (x : (setup W π).HIdx) :=
  adjust W π oracle (height W oracle π x.1 (rep W π x))

open Classical in
theorem box_adjust (oracle : Corner W → IntervalResult) (u : ℚ)
    (j : Fin G.count) (n : ℕ) (hn : 1 ≤ n) (l h : Point F.dim) :
    boxInterval (adjust W π oracle u) j n hn l h =
      if ∃ i, l i = 0 ∧ 0 < h i then (0, 1) else
        let iq := boxInterval oracle j (n + π.P + 1) (by omega) l h
        (iq.1 / u, iq.2 / u) := by
  unfold boxInterval
  split
  · rfl
  · exact Prod.ext (div_right_comm _ _ _) (div_right_comm _ _ _)

theorem stage_eq (oracle : Corner W → IntervalResult) (x : (setup W π).HIdx)
    (n : ℕ) (hn : 1 ≤ n) (ω : Row F.dim × ℕ → Bool) :
    stageAt (scaled W π oracle x) x.1 (block W π x) n hn ω =
      headStage W oracle π n (x.1, tuple W π x (fullAddress (short W π) x.1 ω))
        (uStream ω) := by
  let a := fullAddress (short W π) x.1 ω
  have hu := height_rect (oracle := oracle) (rect W π x a)
  rw [tuple_eq] at hu ⊢
  have he := edges W π x a n
  dsimp only [stageAt, headStage, Widths.Exceptional]
  rw [split_tuple]
  dsimp only
  rw [he.1, he.2, hu]
  exact congrArg (stageDecision _ _) (box_adjust W π oracle _ _ n hn _ _)

variable {W π} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  {oracle : Corner W → IntervalResult} (hy : IsMode A w b y)
  (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

/-- Any null exceptional set of comparison streams may depend on the free address. -/
theorem address_ae (W : Widths G) (j : Fin G.count)
    (P : W.Address j → (ℕ → Bool) → Prop) (hp : ∀ a, ∀ᵐ s ∂bits, P a s) :
    ∀ᵐ ω ∂rows (Row F.dim), P (fullAddress W j ω) (uStream ω) := by
  let E := fun a => toMeasurable bits {s | ¬ P a s}
  have he : ∀ a, bits (E a) = 0 := fun a => (measure_toMeasurable _).trans (hp a)
  apply measure_mono_null (t := {ω | uStream ω ∈ E (fullAddress W j ω)})
  · exact fun _ h => subset_toMeasurable _ _ h
  · rw [rows_address_event W j E (fun _ => measurableSet_toMeasurable _ _)]
    simp [he]

include hy hs in
theorem decides_ae (x : (setup W π).HIdx) (hr : π.Retained W oracle x.1 (rep W π x)) :
    ∀ᵐ ω ∂rows (Row F.dim), decides (scaled W π oracle x) x.1 (block W π x) ω := by
  have h := address_ae (short W π) x.1
    (fun a s => ∃ n, 1 ≤ n ∧ headStage W oracle π n (x.1, tuple W π x a) s ≠ none)
    (fun a => head_halts π hy hs _ (by
      change height W oracle π x.1 (tuple W π x a) ≠ 0
      rw [height_rect oracle (rect W π x a)]
      exact hr))
  filter_upwards [h] with ω hω
  obtain ⟨n, hn, hn'⟩ := hω
  exact ⟨n, hn, by rw [stage_eq]; exact hn'⟩

/-- The decision and the completed trial have full mass on the single input stream. -/
theorem total_of_decides {j : Fin G.count} {t : Point F.dim}
    (h : ∀ᵐ ω ∂rows (Row F.dim), decides oracle j t ω) :
    (decisionRun oracle j t).mass (fun _ _ => True) = 1 ∧
      (trialRun oracle j t).mass (fun _ _ => True) = 1 := by
  classical
  constructor
  · rw [← (decisionRun oracle j t).rows_stops (trialAsk oracle j t)]
    apply (prob_compl_eq_zero_iff
      (measurable_replies _ ((decisionRun oracle j t).measurableSet_stops _))).mp
    exact measure_mono_null (t := {ω | ¬decides oracle j t ω}) (fun ω hn hd => hn ((decisionRun_stops_iff oracle j t ω _).mpr
      ⟨hd, trivial⟩)) h
  · rw [← (trialRun oracle j t).rows_stops (trialAsk oracle j t)]
    apply (prob_compl_eq_zero_iff
      (measurable_replies _ ((trialRun oracle j t).measurableSet_stops _))).mp
    refine measure_mono_null (t := {ω | ¬decides oracle j t ω}) (fun ω hn hd => hn ((trialRun_stops_iff oracle j t ω _).mpr
      ⟨hd, ?_⟩)) h
    dsimp only
    cases stageAt oracle j t (Nat.find hd) (Nat.find_spec hd).1 ω with
    | none => trivial
    | some b => cases b <;> trivial

theorem law_of_decides {j : Fin G.count} {t : Point F.dim}
    (h : ∀ᵐ ω ∂rows (Row F.dim), decides oracle j t ω)
    (f : W.Address j → ℝ) (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1)
    (sound : ∀ ω n hn v, stageAt oracle j t n hn ω = some v →
      (v = true ↔ realVal (uStream ω) < f (fullAddress W j ω)))
    (a : W.Address j) :
    (trialRun oracle j t).mass (fun _ tr => tr.output = some a) =
      (W.volume j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (f a) := by
  classical
  rw [← (trialRun oracle j t).rows_stops (trialAsk oracle j t),
    ← bits_realVal_lt (hf a).1 (hf a).2,
    ← rows_address_and_threshold W j a (measurableSet_lt measurable_realVal measurable_const)]
  apply measure_congr
  filter_upwards [h] with ω hd
  change replies (trialAsk oracle j t) ω ∈ (trialRun oracle j t).stops (fun _ tr => tr.output = some a) ↔ fullAddress W j ω = a ∧ realVal (uStream ω) < f a
  rw [trialRun_stops_iff]
  have hc := Nat.find_spec hd
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hc.2
  have he := sound ω _ _ _ hv
  constructor
  · rintro ⟨hd', hh⟩
    dsimp only at hh
    rw [hv] at hh
    cases v with
    | false => cases hh
    | true =>
      have ha : fullAddress W j ω = a := Option.some.inj hh
      exact ⟨ha, by rw [← ha]; exact he.mp rfl⟩
  · rintro ⟨ha, hu⟩
    have hv' : v = true := he.mpr (by rw [ha]; exact hu)
    refine ⟨hd, ?_⟩
    dsimp only
    rw [hv, hv']
    exact congrArg some ha

include hy hW hG hs in
/-- Single-stream law at a head component. Completion occurs only after acceptance. -/
theorem law (x : (setup W π).HIdx) (hr : π.Retained W oracle x.1 (rep W π x))
    (a : (short W π).Address x.1) :
    (trialRun (scaled W π oracle x) x.1 (block W π x)).mass (fun _ tr => tr.output = some a) =
      ((short W π).volume x.1 : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (compareProb W oracle π w y (x.1, tuple W π x a)) := by
  refine law_of_decides (decides_ae hy hs x hr)
    (fun z => compareProb W oracle π w y (x.1, tuple W π x z))
    (fun _ => (comparison π hy hW hG hs _).1) ?_ a
  intro ω n hn v hv
  rw [stage_eq] at hv
  exact head_sound π hy hW hG hs _ _ _ (head _ _ _ _) hv

/-- Transfer the tail estimate without conditioning on the height of an individual box. -/
theorem tail (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult)
    (x : (setup W π).HIdx) (n : ℕ) :
    (decisionRun (scaled W π oracle x) x.1 (block W π x)).mass (fun _ tr => n < tr.output.depth) ≤
      ((short W π).volume x.1 : ℝ≥0∞)⁻¹ * ∑ a : (short W π).Address x.1,
        bits (pending W oracle π n (x.1, tuple W π x a)) := by
  classical
  let E (a : (short W π).Address x.1) :=
    toMeasurable bits (pending W oracle π n (x.1, tuple W π x a))
  have hE := rows_address_event (short W π) x.1 E (fun _ => measurableSet_toMeasurable _ _)
  have he (a) : bits (E a) = bits (pending W oracle π n (x.1, tuple W π x a)) :=
    measure_toMeasurable _
  simp_rw [he] at hE
  rw [← hE, ← (decisionRun (scaled W π oracle x) x.1 (block W π x)).rows_stops (trialAsk (scaled W π oracle x) x.1 (block W π x))]
  apply measure_mono
  intro ω hω
  obtain ⟨hd, hn⟩ := (decisionRun_stops_iff _ _ _ ω _).mp hω
  apply subset_toMeasurable
  intro i hi hin
  rw [← stage_eq W π oracle x i hi ω]
  by_contra h
  exact Nat.find_min hd (lt_of_le_of_lt hin hn) ⟨hi, h⟩

end
end EntropyFiber.Refined.Box


/-! ## The finite table used by the preparation command

Missing prefixes have zero weight. The selector uses the fixed padded table
in register order, and writes its chosen index in unary for finite dispatch.
-/
namespace EntropyFiber.Refined.Padded
open Mixture Mixture.Form
open scoped ENNReal
noncomputable section

variable (σ : Mixture.Setup) (num : σ.HIdx → ℕ)

abbrev Column := Comp' σ.J σ.d σ.b₀ σ.r₀
abbrev Index := Fin (Fintype.card (Column σ))

def column (k : Index σ) := (Fintype.equivFin (Column σ)).symm k

def weights (k : Index σ) :=
  2 ^ (σ.d * σ.r₀) * (back σ (column σ k)).elim 0 (σ.wt num)

def choose := Choice.actual (weights σ num) (Sampler.labelCode _)

/-- Relabel valid columns, preserving the actual bit strings and charges. -/
def select : Run σ.Comp where
  leaf u := ((choose σ num).leaf u).bind fun v =>
    (back σ (column σ v.output)).map fun c => ⟨c, v.steps, v.proposals⟩
  terminal u z hz v hv := by
    obtain ⟨t, ht, _⟩ := Option.bind_eq_some_iff.mp hz
    rw [(choose σ num).terminal u t ht v hv]; rfl

def draw := (select σ num).bind fun c => Choice.mapOut (fun t => (c,t)) (σ.compRunM c)

theorem card : Fintype.card (Column σ) =
    σ.J * (σ.b₀ ^ σ.d * 2 ^ (σ.d * σ.r₀)) + σ.J * σ.d := by
  simp [Column, Comp', U, ← pow_mul, Nat.mul_comm σ.r₀]

theorem total : Choice.total (weights σ num) = 2 ^ (σ.d * σ.r₀) * Choice.total (σ.cw num) := by
  rw [Choice.total, Mixture.Setup.total_cw]
  unfold weights column
  rw [← Finset.mul_sum, Equiv.sum_comp (Fintype.equivFin (Column σ)).symm
    (fun v => (back σ v).elim 0 (σ.wt num)), sum_back σ (fun o => o.elim 0 (σ.wt num)) rfl]
  rfl

variable {σ num}

theorem total_pos (h : 0 < Choice.total (σ.cw num)) : 0 < Choice.total (weights σ num) := by
  rw [total]; exact Nat.mul_pos (Nat.two_pow_pos _) h

theorem select_leaf {u z} (hz : (select σ num).leaf u = some z) :
    ∃ v, (choose σ num).leaf u = some v ∧ back σ (column σ v.output) = some z.output ∧
      z.steps = v.steps ∧ z.proposals = v.proposals := by
  obtain ⟨v, hv, hz'⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hz'
  exact ⟨v,hv,hc,rfl,rfl⟩

theorem select_weight (σ : Mixture.Setup) (num : σ.HIdx → ℕ)
    (g : List Bool → Trace σ.Comp → ℝ≥0∞) :
    (select σ num).weight g = (choose σ num).weight fun u v =>
      (back σ (column σ v.output)).elim 0 fun c => g u ⟨c,v.steps,v.proposals⟩ := by
  refine tsum_congr fun u => ?_
  simp only [select]
  cases (choose σ num).leaf u with
  | none => rfl
  | some v =>
    simp only [Option.bind_some]
    cases h : back σ (column σ v.output) <;> simp [h]

theorem select_le (σ : Mixture.Setup) (num : σ.HIdx → ℕ) (f : List Bool → ℕ → ℝ≥0∞) :
    (select σ num).weight (fun u t => f u t.steps) ≤
      (choose σ num).weight (fun u t => f u t.steps) := by
  rw [select_weight]
  refine Run.weight_mono _ fun u v _ => ?_
  cases back σ (column σ v.output) <;> simp

theorem select_law (h : 0 < Choice.total (σ.cw num)) :
    HasLaw (select σ num) fun c => (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) := by
  intro g
  rw [select_weight, choose, Mixture.Setup.actual_weight _ (total_pos h) _ (fun _ => 0)
    (fun _ k => (back σ (column σ k)).elim 0 g),
    hasLaw_choice (total_pos h) (fun _ => 0) (fun k => (back σ (column σ k)).elim 0 g),
    tsum_fintype, tsum_fintype, total]
  let φ : Option σ.Comp → ℝ≥0∞ := fun o =>
    ((o.elim 0 (σ.wt num) : ℕ) : ℝ≥0∞) / Choice.total (σ.cw num) * o.elim 0 g
  refine Eq.trans (b := ∑ k, φ (back σ (column σ k))) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold weights φ
    push_cast
    rw [ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  · unfold column
    rw [Equiv.sum_comp (Fintype.equivFin (Column σ)).symm (fun v => φ (back σ v)),
      sum_back σ φ (by simp [φ])]
    rfl

theorem select_bits (h : 0 < Choice.total (σ.cw num)) :
    (select σ num).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * Fintype.card (Column σ) := by
  refine (select_le σ num (fun u _ => (u.length : ℝ≥0∞))).trans ?_
  rw [choose, Mixture.Setup.actual_weight _ (total_pos h) _ (fun _ => 0)
    (fun u _ => (u.length : ℝ≥0∞))]
  exact Choice.expected_depth (total_pos h)

theorem draw_weight (hb : 0 < σ.b₀) (h : 0 < Choice.total (σ.cw num))
    (g : σ.Comp × Point σ.d → ℝ≥0∞) :
    (draw σ num).weight (fun _ t => g t.output) =
      (σ.samplerAct num).weight (fun _ t => g t.output) := by
  rw [draw, Mixture.Setup.samplerAct, Run.weight_bind, Run.weight_bind]
  simp only [Choice.weight_mapOut]
  rw [select_law h (fun c => (σ.compRunM c).weight fun _ t => g (c,t.output)),
    Mixture.Setup.hasLaw_choiceAct h (fun c => (σ.compRun c).weight fun _ t => g (c,t.output))]
  exact tsum_congr fun c => congrArg (_ * ·)
    (Mixture.Setup.compRunM_weight hb c fun _ t => g (c,t))

end
end EntropyFiber.Refined.Padded

/-! ## Direct mixture and the labeled trial

Each component supplies a label, a block and a width table for the same
single-stream decision/completion code. A tail component uses the original
table, while a head component reads only the suffix table of the previous section.
-/

namespace EntropyFiber.Refined
open Head Mixture.Link Decision MeasureTheory
open scoped ENNReal
noncomputable section

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult)

abbrev Draw := (setup W π).Comp × Point F.dim

/-- One direct proposal, before any comparison or residue reading. -/
def proposal : Run (Draw W π) := Padded.draw (setup W π) (headNum W π oracle)

def Valid : Draw W π → Prop
  | (.inl x, t) => t = (fun i => (x.2.1 i : ℕ)) ∧ π.Retained W oracle x.1 (rep W π x)
  | (.inr (_, i), t) => π.b₀ ≤ t i

theorem leaf_support {α : Type} {R : Run α} {μ : α → ℝ≥0∞} (h : Mixture.HasLaw R μ)
    {u v} (hv : R.leaf u = some v) : μ v.output ≠ 0 := by
  classical
  intro hz
  have he := h (fun x => if x = v.output then 1 else 0)
  rw [tsum_eq_single v.output (fun x hx => by simp [hx]), hz, zero_mul] at he
  unfold Run.weight at he
  have hc := (tsum_eq_zero_iff.mp he) u
  simp [hv] at hc

variable {W π oracle} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

include hy hW hG hs in
theorem proposal_valid (hb : 0 < π.b₀) {u v}
    (hv : (proposal W π oracle).leaf u = some v) : Valid W π oracle v.output := by
  obtain ⟨l, r, c, z, rfl, hc, hz, rfl⟩ := (Padded.select (setup W π) (headNum W π oracle)).bind_leaf.mp hv
  obtain ⟨t, ht, rfl⟩ := Sampler.mapOut_leaf.mp hz
  have hwt := leaf_support (Padded.select_law (cw_pos hy hW hG hs hb)) hc
  change Valid W π oracle (c.output, t.output)
  cases h : c.output with
  | inl x =>
    rw [h] at ht hwt
    have he : t.output = fun i => (x.2.1 i : ℕ) := by
      simp only [Mixture.Setup.compRunM, Mixture.pureRun] at ht
      split at ht <;> cases ht
      rfl
    refine ⟨he, ?_⟩
    intro hzero
    have hn : headNum W π oracle x = 0 := by
      simp [headNum, hzero]
    simp [Mixture.Setup.wt, hn] at hwt
  | inr ji =>
    obtain ⟨j,i⟩ := ji
    rw [h] at ht
    have hax (k : ℕ) : Mixture.HasLaw (Mixture.Setup.axisAct π.b₀ i k) (Mixture.axisLaw π.b₀ i k) :=
      fun g => (Mixture.Setup.axisAct_weight hb i k fun _ x => g x).trans (Mixture.hasLaw_axis hb i k g)
    have ht' := leaf_support (Mixture.hasLaw_seq hax F.dim 0) ht
    simp only [zero_add] at ht'
    exact (Mixture.Setup.tail_support (σ := setup W π) (i := i) (t := t.output) ht').2

include hy hW hG hs in
theorem proposal_full (hb : 0 < π.b₀) : (proposal W π oracle).weight (fun _ _ => 1) = 1 := by
  have hc := cw_pos hy hW hG hs hb
  exact (Padded.draw_weight hb hc (fun _ => 1)).trans
    ((Mixture.Setup.samplerAct_weight hc (fun _ _ => 1)).trans (Mixture.Setup.total_sampler hb hc))

/-- The input of the standard decision and completion loop. -/
structure Probe (G : Fan F) where
  widths : Widths G
  j : Fin G.count
  t : Point F.dim
  query : Corner widths → IntervalResult

abbrev Probe.Addr (d : Probe G) := d.widths.Address d.j

def Probe.pos (d : Probe G) (a : d.Addr) : Fin G.count × Point F.dim :=
  (d.j, d.widths.tuple d.j d.t fun i => a i)

theorem Probe.injective (d : Probe G) : Function.Injective d.pos := by
  intro a a' h
  have he := congrArg (fun p => Head.split d.widths d.j p.2) h
  simp only [pos, split_tuple, Prod.mk.injEq] at he
  exact he.2

def Probe.test (d : Probe G) := decisionRun d.query d.j d.t

def Probe.run (d : Probe G) := trialRun d.query d.j d.t

def probe (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) :
    Draw W π → Probe G
  | (.inl x, _) => ⟨Box.short W π, x.1, Box.block W π x, Box.scaled W π oracle x⟩
  | (.inr (j, _), t) => ⟨W, j, t, oracle⟩

theorem probe_size (o : Draw W π) :
    (probe W π oracle o).widths.volume (probe W π oracle o).j = (setup W π).size o := by
  rcases o with ⟨x | ⟨j,i⟩, t⟩ <;> rfl

theorem probe_head (o : Draw W π) (hv : Valid W π oracle o)
    (a : (probe W π oracle o).Addr) :
    π.InHead W ((probe W π oracle o).pos a) ↔ o.1.isLeft := by
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · exact iff_of_true (Box.head W π x a) rfl
  · have h : π.b₀ ≤ t i := hv
    exact iff_of_false (fun h' => (not_lt.mpr h) ((head_tuple.mp h') i)) (by simp)

theorem probe_mem (o : Draw W π) (hv : Valid W π oracle o)
    (a : (probe W π oracle o).Addr) :
    (setup W π).Mem (toPt W π ((probe W π oracle o).pos a)) o := by
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · change (Box.short W π).Address x.1 at a
    change (setup W π).Mem (toPt W π (x.1, Box.tuple W π x a)) (.inl x,t)
    simp only [Box.tuple_eq, toPt_apply, split_tuple]
    exact ⟨rfl, hv.1, fun i => (Box.address_pre W π x a i).symm⟩
  · change W.Address j at a
    change (setup W π).Mem (toPt W π (j, W.tuple j t fun i => a i)) (.inr (j,i),t)
    simp only [toPt_apply, split_tuple]
    exact ⟨rfl, rfl⟩

theorem probe_range (o : Draw W π) (hvalid : Valid W π oracle o) {p : Fin G.count × Point F.dim}
    (h : (setup W π).Mem (toPt W π p) o) : p ∈ Set.range (probe W π oracle o).pos := by
  obtain ⟨j, k⟩ := p
  obtain ⟨⟨t,a⟩,rfl⟩ := (Head.split W j).symm.surjective k
  rw [toPt_apply, Equiv.apply_symm_apply] at h
  rcases o with ⟨⟨j',t',c⟩ | ⟨j',i⟩, z⟩
  · change j' = j ∧ z = t ∧ ∀ i, (c i : ℕ) = (a i : ℕ) / 2 ^ (W.exponent j i - π.r₀) at h
    obtain ⟨rfl, rfl, hc⟩ := h
    let r : (Box.short W π).Address j' := fun i =>
      ⟨(a i : ℕ) % (Box.short W π).n j' i, Nat.mod_lt _ ((Box.short W π).n_pos _ _)⟩
    let x : (setup W π).HIdx := ⟨j',t',c⟩
    refine ⟨r, ?_⟩
    change (j', Box.tuple W π x r) = (j', W.tuple j' z fun i => a i)
    rw [Box.tuple_eq]
    have ht : z = fun i => (t' i : ℕ) := by
      -- supplied by validity of the head proposal
      exact hvalid.1
    rw [ht]
    have ha : Box.address W π x r = a := by
      funext i
      apply Fin.ext
      change (c i : ℕ) * 2 ^ (W.exponent j' i - π.r₀) + a i % 2 ^ (W.exponent j' i - π.r₀) = a i
      rw [hc, Nat.mul_comm, Nat.div_add_mod]
    rw [ha]
  · change j' = j ∧ z = t at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl⟩

/-- Expectation under the uniform free residues in the selected box.
This is a formula for analysis only. The run never samples these in advance. -/
def Probe.avg (d : Probe G) (f : Fin G.count × Point F.dim → ℝ≥0∞) :=
  (d.widths.volume d.j : ℝ≥0∞)⁻¹ * ∑ a : d.Addr, f (d.pos a)

open Classical in
theorem avg_eq (o : Draw W π) (hv : Valid W π oracle o)
    (f : Fin G.count × Point F.dim → ℝ≥0∞) :
    (probe W π oracle o).avg f =
      ∑' p, (if (setup W π).Mem (toPt W π p) o then
        ((setup W π).size o : ℝ≥0∞)⁻¹ else 0) * f p := by
  let d := probe W π oracle o
  rw [tsum_eq_sum (s := Finset.univ.image d.pos), Finset.sum_image d.injective.injOn]
  · unfold Probe.avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left (probe_mem o hv a), probe_size]
  · intro p hp
    have hn : ¬ (setup W π).Mem (toPt W π p) o := by
      intro h
      obtain ⟨a, rfl⟩ := probe_range o hv h
      exact hp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [ite_eq_right hn, zero_mul]

include hy hW hG hs in
/-- Average after direct selection using ticket 38's point law. -/
theorem proposal_avg (hb : 0 < π.b₀) (f : Fin G.count × Point F.dim → ℝ≥0∞) :
    (proposal W π oracle).weight (fun _ v => (probe W π oracle v.output).avg f) =
      ∑' p, (setup W π).pointLaw (headNum W π oracle) (toPt W π p) * f p := by
  classical
  let R := proposal W π oracle
  let g := fun p (_ : List Bool) (v : Trace (Draw W π)) =>
    (if (setup W π).Mem (toPt W π p) v.output then
      ((setup W π).size v.output : ℝ≥0∞)⁻¹ else 0) * f p
  refine Eq.trans (b := R.weight fun u v => ∑' p, g p u v)
    (R.weight_congr fun _ v hv => avg_eq v.output (proposal_valid hy hW hG hs hb hv) f) ?_
  rw [Sampler.weight_tsum' R g]
  refine tsum_congr fun p => ?_
  unfold g
  rw [Run.weight_mul]
  have hc := cw_pos hy hW hG hs hb
  exact congrArg (· * f p) ((Padded.draw_weight hb hc (fun o =>
    if (setup W π).Mem (toPt W π p) o then ((setup W π).size o : ℝ≥0∞)⁻¹ else 0)).trans
      (Mixture.Setup.pointLaw_act hc (toPt W π p)))

include hy hW hG hs in
theorem probe_total (o : Draw W π) (hv : Valid W π oracle o) :
    (probe W π oracle o).test.mass (fun _ _ => True) = 1 ∧
      (probe W π oracle o).run.mass (fun _ _ => True) = 1 := by
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · exact Box.total_of_decides (Box.decides_ae hy hs x hv.2)
  · exact ⟨decisionRun_halts hy hW hG hs j t, trialRun_halts hy hW hG hs j t⟩

include hy hW hG hs in
theorem probe_law (o : Draw W π) (hv : Valid W π oracle o) (a : (probe W π oracle o).Addr) :
    (probe W π oracle o).run.mass (fun _ tr => tr.output = some a) =
      ((probe W π oracle o).widths.volume (probe W π oracle o).j : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (compareProb W oracle π w y ((probe W π oracle o).pos a)) := by
  have hh := probe_head o hv a
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · exact Box.law hy hW hG hs x hv.2 a
  · have hn := mt hh.mp (by simp)
    rw [compareProb, ite_eq_right hn]
    exact trialRun_law_some hy hW hG hs j t a

abbrev Before (W : Widths G) (π : Params) := Draw W π × DecisionOut F.dim

def Probe.record (d : Probe G) (D : DecisionOut F.dim) : Sampler.Pre G.count F.dim :=
  ⟨d.j, d.t, D⟩

def before (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) :
    Run (Before W π) :=
  (proposal W π oracle).bind fun o =>
    Choice.mapOut (Prod.mk o) (probe W π oracle o).test

def after (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult)
    (y : Point m) (rc : Sampler.Pre G.count F.dim → ℕ) (v : Before W π) : Run (Outcome m) :=
  let d := probe W π oracle v.1
  Sampler.postRun d.widths y rc (d.record v.2)

/-- A single fair stream: component and indices, adaptive comparison, then completion
on success only. The optional execution charges do not affect any branch. -/
def trial (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) (y : Point m)
    (rc : Sampler.Pre G.count F.dim → ℕ) (fee : Before W π → ℕ) (extra : ℕ) :=
  Sampler.billed (before W π oracle) (after W π oracle y rc) fee extra

variable {rc : Sampler.Pre G.count F.dim → ℕ} {fee : Before W π → ℕ} {extra : ℕ}

theorem before_weight (g : Before W π → ℝ≥0∞) :
    (before W π oracle).weight (fun _ v => g v.output) =
      (proposal W π oracle).weight (fun _ v =>
        (probe W π oracle v.output).test.weight fun _ z => g (v.output,z.output)) := by
  rw [before, Run.weight_bind]
  simp only [Choice.weight_mapOut]

theorem trial_mass (P : Outcome m → Prop) :
    (trial W π oracle y rc fee extra).mass (fun _ v => P v.output) =
      (proposal W π oracle).weight (fun _ v =>
        let d := probe W π oracle v.output
        d.run.mass fun _ z => P (Sampler.recover d.widths y d.j d.t z.output)) := by
  rw [trial, Sampler.billed_mass _ _ _ (fun _ => P), Sampler.mass_bind_out _ _ P,
    before_weight (fun p => (after W π oracle y rc p).mass fun _ z => P z.output)]
  refine Run.weight_congr _ fun _ v _ => ?_
  let d := probe W π oracle v.output
  exact Sampler.decision_complete_mass (rc := rc) (oracle := d.query) (y := y) d.j d.t P

include hy hW hG hs in
theorem trial_total (hb : 0 < π.b₀) :
    (trial W π oracle y rc fee extra).mass (fun _ _ => True) = 1 := by
  rw [trial_mass (W := W) (π := π) (oracle := oracle) (y := y) (rc := rc)
    (fee := fee) (extra := extra) (fun _ => True), ← proposal_full hy hW hG hs hb]
  exact Run.weight_congr _ fun _ v hv =>
    (probe_total hy hW hG hs _ (proposal_valid hy hW hG hs hb hv)).2

/-- Integrate a payoff on successful outcomes, taking zero on rejection. -/
theorem recover_weight (d : Probe G) (g : Point m → ℝ≥0∞) :
    d.run.weight (fun _ z => (Sampler.recover d.widths y d.j d.t z.output).elim 0 g) =
      ∑ a : d.Addr, d.run.mass (fun _ z => z.output = some a) * g (Trial.point y (d.pos a)) := by
  rw [Sampler.weight_out_fintype _ (fun o => (Sampler.recover d.widths y d.j d.t o).elim 0 g),
    Fintype.sum_option]
  simp [Sampler.recover, Probe.pos]

include hy hW hG hs in
theorem trial_success_weight (hb : 0 < π.b₀) (g : Point m → ℝ≥0∞) :
    (trial W π oracle y rc fee extra).weight (fun _ z => z.output.elim 0 g) =
      ∑' p, (setup W π).pointLaw (headNum W π oracle) (toPt W π p) *
        (ENNReal.ofReal (compareProb W oracle π w y p) * g (Trial.point y p)) := by
  rw [trial, Sampler.billed_weight, Run.weight_bind,
    before_weight (fun p => (after W π oracle y rc p).weight fun _ z => z.output.elim 0 g),
    ← proposal_avg hy hW hG hs hb (fun p => ENNReal.ofReal (compareProb W oracle π w y p) *
      g (Trial.point y p))]
  refine Run.weight_congr _ fun _ v hv => ?_
  let d := probe W π oracle v.output
  have hv' := proposal_valid hy hW hG hs hb hv
  simp only [after, Sampler.postRun, Sampler.weight_charge, Choice.weight_mapOut,
    Probe.record]
  have hrec := recover_weight (y := y) d g
  unfold Probe.run trialRun at hrec
  rw [Run.weight_bind] at hrec
  refine hrec.trans ?_
  rw [Probe.avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (congrArg (· * g (Trial.point y (d.pos a))) (probe_law hy hW hG hs v.output hv' a)).trans (mul_assoc _ _ _)

include hy hW hG hs in
theorem success_term (hb : 0 < π.b₀) (p : Fin G.count × Point F.dim) :
    (setup W π).pointLaw (headNum W π oracle) (toPt W π p) *
      ENNReal.ofReal (compareProb W oracle π w y p) =
    ENNReal.ofReal ((W.total : ℝ) / mass W oracle π) *
      ENNReal.ofReal (G.rel w y p.1 p.2 / W.total / Trial.copies p) := by
  have hT : (0 : ℝ) < W.total := by exact_mod_cast Trial.total_pos W
  have hM : 0 < mass W oracle π :=
    (one_pos.trans_le (one_le_relMass hy.1)).trans_le (mass_bounds hy hW hG hs π).1
  rw [pointLaw_refined hy hW hG hs hb,
    ← ENNReal.ofReal_mul (div_nonneg (refined_nonneg hy hW hG hs π p) hM.le),
    div_mul_eq_mul_div, (comparison π hy hW hG hs p).2,
    ← ENNReal.ofReal_mul (div_pos hT hM).le]
  have hpow : (1 / 2 : ℝ) ^ W.block p.1 p.2 * 2 ^ W.block p.1 p.2 = 1 := by
    rw [← mul_pow]; norm_num
  congr 1
  unfold base Trial.threshold
  rw [← mul_div_assoc, ← mul_assoc, hpow, one_mul]
  field_simp

include hy hW hG hs in
theorem trial_some (hb : 0 < π.b₀) (hne : (A.fiber b).Nonempty) (x : Point m) :
    (trial W π oracle y rc fee extra).mass (fun _ z => z.output = some x) =
      ENNReal.ofReal (relMass A w b y / mass W oracle π * A.prob w b hne x) := by
  classical
  let g : Point m → ℝ≥0∞ := fun z => if z = x then 1 else 0
  have he : (trial W π oracle y rc fee extra).mass (fun _ z => z.output = some x) =
      (trial W π oracle y rc fee extra).weight (fun _ z => z.output.elim 0 g) := by
    refine Run.weight_congr _ fun _ v _ => ?_
    cases h : v.output <;> simp [g, h]
  rw [he, trial_success_weight hy hW hG hs hb]
  have hT : (0 : ℝ) < W.total := by exact_mod_cast Trial.total_pos W
  have hM : 0 < mass W oracle π :=
    (one_pos.trans_le (one_le_relMass hy.1)).trans_le (mass_bounds hy hW hG hs π).1
  trans ENNReal.ofReal ((W.total : ℝ) / mass W oracle π) *
    Trial.law W {ω | Trial.outcome W w y ω = some x}
  · rw [Trial.law_some_tsum hW, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases hx : Trial.point y p = x
    · simpa [g, hx] using success_term hy hW hG hs hb p
    · simp [g, hx]
  · by_cases hx : x ∈ A.fiber b
    · rw [Trial.law_some hy.1 hW hx, ← ENNReal.ofReal_mul (div_pos hT hM).le,
        Model.prob, ite_eq_left hx, relMass_eq]
      congr 1
      have hm := A.mass_pos w b hne
      field_simp
    · rw [Trial.law_outside hy.1 hW hx, Model.prob, ite_eq_right hx, mul_zero, mul_zero,
        ENNReal.ofReal_zero]

include hy hW hG hs in
theorem trial_accept (hb : 0 < π.b₀) :
    (trial W π oracle y rc fee extra).mass (fun _ z => z.output.isSome) =
      ENNReal.ofReal (relMass A w b y / mass W oracle π) := by
  classical
  have he : (trial W π oracle y rc fee extra).mass (fun _ z => z.output.isSome) =
      (trial W π oracle y rc fee extra).weight (fun _ z => z.output.elim 0 (fun _ => 1)) := by
    refine Run.weight_congr _ fun _ v _ => ?_
    cases h : v.output <;> simp [h]
  rw [he, trial_success_weight hy hW hG hs hb]
  have ha := accepted_sum π hy hW hG hs hb
  rw [← ha.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun p => mul_nonneg ENNReal.toReal_nonneg (comparison π hy hW hG hs p).1.1) ha.summable]
  refine tsum_congr fun p => ?_
  rw [mul_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg, pointLaw_refined hy hW hG hs hb,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

include hy hW hG hs in
/-- The acceptance event is measured on the same stopping leaves as table recovery. -/
theorem trial_acceptance (hb : 0 < π.b₀) {C ε : ℝ} (hC0 : 0 < C)
    (hε : 0 ≤ ε) (hC : (W.total : ℝ) ≤ C * relMass A w b y)
    (hπ : F.dim * (1 / 2) ^ π.b₀ + 2 * F.dim * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ ε / C) :
    (trial W π oracle y rc fee extra).event (fun t => t.output.isSome)
      (relMass A w b y / mass W oracle π) ∧ 1 - ε ≤ relMass A w b y / mass W oracle π := by
  have hZ := (show 0 < relMass A w b y from one_pos.trans_le (one_le_relMass hy.1))
  exact ⟨(Run.event_iff _).mpr ⟨(div_pos hZ (hZ.trans_le (mass_bounds hy hW hG hs π).1)).le,
    trial_accept hy hW hG hs hb⟩, (Head.acceptance hy hW hG hs π hC0 hε hC hπ).2⟩

end
end EntropyFiber.Refined

/-! ## §15.7–15.8. Averaging on the actual stopping tree -/

namespace EntropyFiber.Refined
open Head Mixture.Link Decision MeasureTheory
open scoped ENNReal
noncomputable section

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

def headCost (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) (n : ℕ)
    (p : Fin G.count × Point F.dim) : ℝ≥0∞ :=
  if π.InHead W p then bits (pending W oracle π n p) else 0

include hy hW hG hs in
theorem headCost_bound (hb : 0 < π.b₀) {C : ℝ} (hC : 0 ≤ C)
    (hT : (W.total : ℝ) ≤ C * relMass A w b y) {n : ℕ} (hn : 1 ≤ n) :
    (proposal W π oracle).weight
      (fun _ v => (probe W π oracle v.output).avg (headCost W π oracle n)) ≤
      (⌈C⌉₊ : ℝ≥0∞) * tailConst F.dim * 2⁻¹ ^ n := by
  rw [proposal_avg hy hW hG hs hb]
  let μ := fun p => (setup W π).pointLaw (headNum W π oracle) (toPt W π p)
  let f := fun p => μ p * headCost W π oracle n p
  have hsum : ∑' p, μ p = 1 :=
    ((toPt W π).tsum_eq _).trans (Mixture.Setup.sum_pointLaw hb (cw_pos hy hW hG hs hb))
  have hfin : ∑' p, f p ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hsum ▸ ENNReal.one_ne_top) (tsum_le_tsum fun p => ?_)
    refine mul_le_of_le_one_right bot_le ?_
    unfold headCost
    split
    · exact prob_le_one
    · exact zero_le_one
  refine (ENNReal.toReal_le_toReal hfin (by finiteness)).mp ?_
  rw [ENNReal.tsum_toReal_eq (fun p => ne_top_of_tsum_ne_top hfin p)]
  have hterm (p) : (f p).toReal =
      if π.InHead W p then (μ p).toReal * (bits (pending W oracle π n p)).toReal else 0 := by
    simp only [f, headCost, ENNReal.toReal_mul]
    split <;> simp
  simp_rw [hterm]
  refine (pending_tail π hy hW hG hs hb n hn hC hT).trans ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, tailConst]
  push_cast
  refine mul_le_mul_of_nonneg_right (mul_le_mul (Nat.le_ceil C) ?_
    (by positivity) (by positivity)) (by positivity)
  exact add_le_add (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))) le_rfl

include hy hW hG hs in
theorem probe_tail (o : Draw W π) (hv : Valid W π oracle o) (n : ℕ) :
    (probe W π oracle o).test.mass (fun _ z => n < z.output.depth) ≤
      (probe W π oracle o).avg (headCost W π oracle n) +
        (tailConst F.dim : ℝ≥0∞) * 2⁻¹ ^ n := by
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · refine (Box.tail W π oracle x n).trans (le_trans ?_ le_self_add)
    unfold Probe.avg
    apply mul_le_mul_right
    refine Finset.sum_le_sum fun a _ => ?_
    change _ ≤ headCost W π oracle n (x.1, Box.tuple W π x a)
    rw [headCost, ite_eq_left (Box.head W π x a)]
  · exact (decisionRun_tail hy hW hG hs j t n).trans le_add_self

/-- A uniform geometric tail coefficient for all faces of dimension at most d. -/
def coef (d : ℕ) (C : ℝ) : ℕ := (⌈C⌉₊ + 1) * tailConst d

include hy hW hG hs in
theorem before_tail (hb : 0 < π.b₀) {C : ℝ} (hC : 0 ≤ C)
    (hT : (W.total : ℝ) ≤ C * relMass A w b y) (n : ℕ) :
    (before W π oracle).mass (fun _ v => n < v.output.2.depth) ≤
      (coef F.dim C : ℝ≥0∞) * 2⁻¹ ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, mul_one]
    refine (Run.mass_le_one _ _).trans ?_
    exact_mod_cast (show 0 < coef F.dim C by unfold coef tailConst; positivity)
  have he : (before W π oracle).mass (fun _ v => n < v.output.2.depth) =
      (proposal W π oracle).weight (fun _ v =>
        (probe W π oracle v.output).test.mass fun _ z => n < z.output.depth) := by
    simp only [Run.mass, before, Run.weight_bind, Choice.weight_mapOut]
  rw [he]
  refine (Run.weight_mono _ (fun _ v hv =>
    probe_tail hy hW hG hs v.output (proposal_valid hy hW hG hs hb hv) n)).trans ?_
  rw [Run.weight_add]
  refine (add_le_add (headCost_bound hy hW hG hs hb hC hT hn)
    (Sampler.weight_le_const _ (fun _ _ _ => le_rfl))).trans_eq ?_
  simp only [coef, Nat.cast_mul, Nat.cast_add, add_mul, one_mul]

include hy hW hG hs in
theorem mean_depth (hb : 0 < π.b₀) {C : ℝ} (hC : 0 ≤ C)
    (hT : (W.total : ℝ) ≤ C * relMass A w b y) :
    (before W π oracle).weight (fun _ v => (v.output.2.depth : ℝ≥0∞)) ≤
      (coef F.dim C : ℝ≥0∞) * 2 := by
  rw [Choice.weight_nat (before W π oracle) (fun _ v => v.output.2.depth)]
  refine (tsum_le_tsum (before_tail hy hW hG hs hb hC hT)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

/-- Bits of the truncated or translated geometric block variables. -/
theorem comp_bits (σ : Mixture.Setup) (hb : 0 < σ.b₀) (c : σ.Comp) :
    (σ.compRun c).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ σ.d * (Mixture.truncWork σ.b₀ + 4) := by
  refine (Run.weight_mono _ (g' := Mixture.work) (fun u v _ =>
    Nat.cast_le.mpr (Nat.le_add_right _ _))).trans ?_
  cases c with
  | inl x =>
    rw [Mixture.Setup.compRun, Mixture.weight_pure]
    simp [Mixture.work]
  | inr ji =>
    exact Mixture.work_seq (fun k => Mixture.total_axis hb _ k)
      (fun k => Mixture.work_axis hb _ k) _ _

include hy hW hG hs in
theorem proposal_bits (hb : 0 < π.b₀) :
    (proposal W π oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      2 * Fintype.card (Padded.Column (setup W π)) + F.dim * (Mixture.truncWork π.b₀ + 4) := by
  rw [proposal, Padded.draw]
  refine (Sampler.bits_bind_le _ _).trans (add_le_add
    (Padded.select_bits (cw_pos hy hW hG hs hb)) ?_)
  refine Sampler.weight_le_const _ fun _ v _ => ?_
  rw [Choice.weight_mapOut]
  exact (Mixture.Setup.compRunM_weight hb v.output (fun u _ => (u.length : ℝ≥0∞))).trans_le
    (comp_bits _ hb v.output)

/-- Cost incurred on every attempt. J, d can be replaced by fixed upper bounds. -/
def preBits (π : Params) (J d : ℕ) (C : ℝ) : ℝ≥0∞ :=
  2 * ↑(J * (π.b₀ ^ d * 2 ^ (d * π.r₀)) + J * d) + d * (Mixture.truncWork π.b₀ + 4) +
    coef d C * 2 * (d + 1)

theorem preBits_finite (π : Params) (J d : ℕ) (C : ℝ) : preBits π J d C ≠ ⊤ := by
  have := Choice.timeConst_ne_top π.b₀ (Multiply.multiplyBudget.degree + 1)
  unfold preBits Mixture.truncWork
  finiteness

include hy hW hG hs in
theorem before_bits (hb : 0 < π.b₀) {C : ℝ} (hC : 0 ≤ C)
    (hT : (W.total : ℝ) ≤ C * relMass A w b y) :
    (before W π oracle).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      preBits π G.count F.dim C := by
  have hm := mean_depth hy hW hG hs hb hC hT
  rw [before_weight (fun v : Before W π => (v.2.depth : ℝ≥0∞))] at hm
  unfold preBits
  rw [before]
  refine (Sampler.bits_bind_le _ _).trans (add_le_add
    (by have hp := proposal_bits hy hW hG hs hb; rw [Padded.card] at hp; exact hp) ?_)
  refine le_trans ?_ (mul_le_mul_left hm _)
  rw [← Run.weight_mul]
  refine Run.weight_mono _ fun _ v _ => ?_
  rw [Choice.weight_mapOut, ← Run.weight_mul]
  refine Run.weight_mono _ fun u z hz => ?_
  unfold Probe.test at hz
  have he := (decisionRun_bits_le hz).2
  simpa [Nat.cast_mul, Nat.cast_add, mul_comm] using
    (Nat.cast_le.mpr he : (u.length : ℝ≥0∞) ≤ (((F.dim + 1) * z.output.depth : ℕ) : ℝ≥0∞))

theorem preBits_mono {J J' d d' : ℕ} (hb : 0 < π.b₀) (C : ℝ)
    (hJ : J ≤ J') (hd : d ≤ d') : preBits π J d C ≤ preBits π J' d' C := by
  unfold preBits coef tailConst
  gcongr

theorem volume_le (o : Draw W π) :
    Real.logb 2 ((probe W π oracle o).widths.volume (probe W π oracle o).j) ≤
      Real.logb 2 (W.volume (probe W π oracle o).j) := by
  rw [Sampler.logb_volume, Sampler.logb_volume]
  refine Nat.cast_le.mpr (Finset.sum_le_sum fun i _ => ?_)
  rcases o with ⟨x | ⟨j,i⟩, t⟩
  · exact Nat.sub_le _ _
  · exact le_rfl

variable {rc : Sampler.Pre G.count F.dim → ℕ} {fee : Before W π → ℕ} {extra : ℕ}

theorem trial_leaf_bits {u z} (hz : (trial W π oracle y rc fee extra).leaf u = some z) :
    ∃ l v p, u = l ++ v ∧ (before W π oracle).leaf l = some p ∧
      Sampler.beforeFill (before W π oracle) u = l.length ∧
      (z.output = none → v = []) ∧
      (z.output.isSome → (v.length : ℝ) ≤ Real.logb 2
        (W.volume (probe W π oracle p.output.1).j)) := by
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hz
  obtain ⟨l,v,p,a,rfl,hp,ha,rfl⟩ := (before W π oracle).bind_leaf.mp ho
  refine ⟨l,v,p,rfl,hp,Sampler.beforeFill_eq hp v, ?_⟩
  let d := probe W π oracle p.output.1
  have he := Sampler.postRun_leaf (W := d.widths) (y := y) (rc := rc)
    (p := d.record p.output.2) ha
  change (a.output = none → v = []) ∧
    (a.output.isSome → (v.length : ℝ) ≤ Real.logb 2 (W.volume d.j))
  cases h : p.output.2.accept with
  | false =>
    obtain ⟨hv,hout⟩ := he.1 h
    simp [hout, hv]
  | true =>
    obtain ⟨hout,hv⟩ := he.2 h
    refine ⟨fun hn => by simp [hn] at hout, fun _ => ?_⟩
    refine le_trans ?_ (volume_le (oracle := oracle) p.output.1)
    rw [hv, Sampler.logb_volume]
    exact Nat.cast_le.mpr (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)

include hy hW hG hs in
theorem trial_pre_bits (hb : 0 < π.b₀) {C : ℝ} (hC : 0 ≤ C)
    (hT : (W.total : ℝ) ≤ C * relMass A w b y) :
    (trial W π oracle y rc fee extra).weight (fun u _ =>
      (Sampler.beforeFill (before W π oracle) u : ℝ≥0∞)) ≤ preBits π G.count F.dim C := by
  rw [trial, Sampler.billed_weight, Run.weight_bind]
  refine le_trans ?_ (before_bits hy hW hG hs hb hC hT)
  refine Run.weight_mono _ fun l p hp => Sampler.weight_le_const _ fun v _ _ => ?_
  simp [Sampler.beforeFill_eq hp]

end
end EntropyFiber.Refined

/-! ## The actual proposal counter and the two deterministic branches -/

namespace EntropyFiber.Refined
open Exact Cmd
open scoped ENNReal

variable {s m : ℕ} {A : Model s m} {b : RHS s} {r : ℕ} {c : Cmd} {σ : Store}
  {α ε : ℝ} {μ : Point m → ℝ}

theorem proposals_iter (h : Contract r c σ α μ)
    (one : ∀ u z, (tree c σ).leaf u = some z → z.proposals = 1)
    {n : ℕ} {u z} (hz : (iterTree r c n σ).leaf u = some z) :
    z.proposals = n ∧ 0 < n := by
  induction n generalizing u z with
  | zero => exact (h.guard (iterTree_zero_leaf.mp hz).2.1).elim
  | succ n ih =>
    obtain ⟨-, l, v, t, a, -, hl, hv, rfl⟩ := iterTree_succ_leaf.mp hz
    refine ⟨?_, Nat.succ_pos _⟩
    change t.proposals + a.proposals = n + 1
    rw [one _ _ hl, Nat.add_comm]
    rcases h.shape _ _ hl with he | he
    · rw [he] at hv
      rw [(ih hv).1]
    · cases n with
      | zero =>
        obtain ⟨-, -, rfl⟩ := iterTree_zero_leaf.mp hv
        rfl
      | succ n => exact ((iterTree_succ_leaf.mp hv).1 he).elim

/-- The probability of exactly k+1 recorded proposals. A proposal is charged
once on every path through the body, including failures. -/
theorem proposal_law (h : Contract r c σ α μ)
    (one : ∀ u z, (tree c σ).leaf u = some z → z.proposals = 1) (k : ℕ) :
    (Contract.record (m := m) r c σ).mass (fun _ z => z.proposals = k + 1) =
      (tree c σ).mass (fun _ z => z.output = σ) ^ k * ENNReal.ofReal α := by
  classical
  let g := fun (_ : List Bool) (_ p : ℕ) => if p = k+1 then (1 : ℝ≥0∞) else 0
  have hrecord : (Contract.record (m := m) r c σ).mass (fun _ z => z.proposals = k + 1) =
      (tree (loop r c) σ).weight (fun u z => g u z.steps z.proposals) := by
    refine Eq.trans ?_ (toRun_weight_of_decodes _ _ _ h.decodes g)
    refine Run.weight_congr _ fun _ v _ => ?_
    unfold g
    split_ifs <;> rfl
  rw [hrecord, weight_loop_eq_tsum_iterTree, tsum_eq_single (k + 1), ← h.success_mass,
    ← iterTree_succ_mass h.guard h.shape k]
  · refine Run.weight_congr _ fun u z hz => ?_
    simp [g, (proposals_iter h one hz).1]
  · intro n hn
    unfold Run.weight
    refine tsum_eq_zero_iff.mpr fun u => ?_
    cases he : (iterTree r c n σ).leaf u with
    | none => rfl
    | some z => simp [g, (proposals_iter h one he).1, hn]

theorem refined_retry (F : Face A b) (hd : 0 < F.dim) (hne : (A.fiber b).Nonempty)
    (h : Contract r c σ α μ) (one : ∀ u z, (tree c σ).leaf u = some z → z.proposals = 1)
    (ha : 1 - ε ≤ α) : Refined A ε b (Contract.record (m := m) r c σ) := by
  constructor
  · rintro (he | ⟨F', he⟩)
    · exact (hne.ne_empty he).elim
    · have hi : F.I = F'.I := Finset.ext fun i => (F.active i).trans (F'.active i).symm
      unfold Face.dim at hd he
      rw [hi] at hd
      omega
  · intro _ _ _
    refine ⟨?_, α, (Run.event_iff _).mpr ⟨h.pos.le, ?_⟩, ha⟩
    · intro u z hz
      obtain ⟨τ, hτ, -⟩ := toRun_leaf.mp hz
      obtain ⟨n, hn⟩ := iterTree_leaf_complete hτ
      obtain ⟨he, hp⟩ := proposals_iter h one hn
      exact he.symm ▸ hp
    · simpa using proposal_law h one 0

/-- A deterministic prefix with no proposals leaves both parts of D unchanged. -/
theorem refined_prefix {R R' : Run (Outcome m)} {n : ℕ}
    (h : Refined A ε b R) (hp : Prefixed R R' n 0) : Refined A ε b R' := by
  constructor
  · intro hd
    obtain ⟨t, ht, hz⟩ := h.1 hd
    rw [hp, ht]
    exact ⟨_, rfl, (zero_add _).trans hz⟩
  · intro hn F hd
    obtain ⟨hl, a, ha, hε⟩ := h.2 hn F hd
    refine ⟨?_, a, ?_, hε⟩
    · intro u t ht
      rw [hp] at ht
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp ht
      simpa using hl _ _ hz
    · classical
      rw [Run.event_iff] at ha ⊢
      refine ⟨ha.1, ?_⟩
      rw [Run.mass, hp.weight, ← ha.2, Run.mass]
      exact Run.weight_congr _ fun _ z _ => by simp

theorem refined_empty {R : Run (Outcome m)} {n : ℕ} (he : A.fiber b = ∅)
    (h : R.leaf [] = some ⟨none, n, 0⟩) : Refined A ε b R :=
  ⟨fun _ => ⟨_, h, rfl⟩, fun hn => (hn.ne_empty he).elim⟩

theorem refined_zero (F : Face A b) (hd : F.dim = 0) {R : Run (Outcome m)} {x n}
    (h : R.leaf [] = some ⟨x, n, 0⟩) : Refined A ε b R := by
  refine ⟨fun _ => ⟨_, h, rfl⟩, fun _ F' hd' => ?_⟩
  have hi : F.I = F'.I := Finset.ext fun i => (F.active i).trans (F'.active i).symm
  unfold Face.dim at hd hd'
  rw [hi] at hd
  omega

/-- Ticket 35 handles empty inputs before the list of modes is handed to rest.
This assembly keeps the guarantees of A, B and D on a single program. -/
theorem of_rest {w : RatWeights m} (rest : Cmd) (Bt : Budget) {N C : ℝ} (hN : 0 ≤ N)
    (hr : ∀ (b : RHS s) (l : List (Point m)), l ≠ [] → l.Nodup →
      (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
      let R := toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m)
      Case A w Bt N b R ∧ Upper A w C b R ∧ Refined A ε b R) :
    ∃ (p : (bitMachine s m).Sampler) (B : Limits), ∀ rhs,
      let R := (bitMachine s m).sample p rhs
      Joint A w B rhs R ∧ Refined A ε rhs R := by
  obtain ⟨pre, Bp, hf⟩ := frame_cases A w
  obtain ⟨Bt', hc⟩ := case_of_frame hf rest Bt (N := N)
    (fun b l hn hd hm => (hr b l hn hd hm).1)
  refine ⟨sampler pre rest s, ⟨Bt', N, C⟩, fun b => ?_⟩
  have ha := theoremA_of_case (B := ⟨Bt', N, C⟩) hN (hc b)
  obtain ⟨n, _, he | ⟨l, hn, hd, hm, hp⟩⟩ := hf rest b
  · exact ⟨joint_of_upper ha (fun h => (h.ne_empty he.1).elim), refined_empty he.1 he.2⟩
  · obtain ⟨_, hu, hD⟩ := hr b l hn hd hm
    refine ⟨joint_of_upper ha ?_, refined_prefix hD hp⟩
    intro h
    obtain ⟨E, he, hi⟩ := hu h
    exact ⟨E, hp.bits he, hi⟩

end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Exact Cmd Sampler.Restart
open scoped ENNReal

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  {rc : Sampler.Pre G.count F.dim → ℕ} {fee : Before W π → ℕ} {extra : ℕ}
  {K L : ℕ} {c : Cmd} {σ : Store}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀)
  (he : Implements c σ K L (trial W π oracle y rc fee extra))

include hy hW hG hs hb he in
theorem trial_contract (hne : (A.fiber b).Nonempty) :
    Contract 1 (body K c) (layout K σ σ) (relMass A w b y / mass W oracle π)
      (A.prob w b hne) := by
  have full : (trial W π oracle y rc fee extra).mass (fun _ _ => True) = 1 :=
    trial_total hy hW hG hs hb
  have hz : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  have ha := div_pos hz (hz.trans_le (mass_bounds hy hW hG hs π).1)
  refine ⟨by simp [guard], he.total full, fun _ _ ht => (he.restart full ht).2,
    fun _ _ ht hg => he.emits full ht hg, ha, (Run.event_iff _).mpr
    ⟨ha.le, (he.success full).trans (trial_accept hy hW hG hs hb)⟩, fun x =>
      (he.output full x).trans (trial_some hy hW hG hs hb hne x), fun x => ?_⟩
  by_cases hx : x ∈ A.fiber b
  · exact (A.prob_pos w b hne hx).le
  · simp [Model.prob, hx]

include hy hW hG hs hb he in
theorem trial_refined (hd : 0 < F.dim) {ε : ℝ}
    (ha : 1 - ε ≤ relMass A w b y / mass W oracle π) :
    Refined A ε b (Contract.record (m := m) 1 (body K c) (layout K σ σ)) := by
  have hn : (A.fiber b).Nonempty := ⟨y,hy.1⟩
  exact refined_retry F hd hn (trial_contract hy hW hG hs hb he hn)
    (fun _ _ ht => (he.restart (trial_total hy hW hG hs hb) ht).1) ha

include hy hW hG hs hb he in
theorem split_costs {C V : ℝ} (hC : 0 ≤ C) (hT : (W.total : ℝ) ≤ C * relMass A w b y)
    (hV : 0 ≤ V) (hv : ∀ j, Real.logb 2 (W.volume j) ≤ V) :
    ∃ E, (Contract.record (m := m) 1 (body K c) (layout K σ σ)).mean
      (fun u _ => u.length) E ∧
      E ≤ (preBits π G.count F.dim C).toReal / (relMass A w b y / mass W oracle π) + V := by
  have hn : (A.fiber b).Nonempty := ⟨y,hy.1⟩
  have full : (trial W π oracle y rc fee extra).mass (fun _ _ => True) = 1 :=
    trial_total hy hW hG hs hb
  have hc := trial_contract hy hW hG hs hb he hn
  refine hc.split_bits (fun u _ => Sampler.beforeFill (before W π oracle) u)
    ENNReal.toReal_nonneg hV ?_ ?_
  · rw [he.transcript_weight full (fun u => Sampler.beforeFill (before W π oracle) u),
      ENNReal.ofReal_toReal (preBits_finite _ _ _ _)]
    exact trial_pre_bits hy hW hG hs hb hC hT
  · intro u z hz
    cases hu : (trial W π oracle y rc fee extra).leaf u with
    | none => rw [he.no_extra full hu] at hz; contradiction
    | some t =>
      obtain ⟨z',hz',_,_,ho⟩ := he.leaf hu
      obtain rfl := Option.some.inj (hz'.symm.trans hz)
      obtain ⟨l,v,p,rfl,_,hpre,hfail,hsucc⟩ := trial_leaf_bits hu
      rw [hpre, List.length_append, Nat.cast_add]
      cases ht : t.output with
      | none =>
        rw [hfail ht]
        simp
      | some x =>
        rw [ht] at ho
        rw [ite_eq_left ho.1]
        have hl := (hsucc (by rw [ht]; rfl)).trans (hv _)
        simpa using add_le_add (le_refl (l.length : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal hl)

/-- Parameters and bit overhead are fixed before the right-hand side. -/
def Tuned (T : FanFamily A) (π : Params) (ε : ℝ) : Prop :=
  0 < π.b₀ ∧ 0 ≤ ε ∧ ∀ d ≤ m, (d : ℝ) * (1 / 2) ^ π.b₀ +
    2 * d * (1 / 2) ^ π.r₀ + (1 / 2) ^ π.P ≤ ε / max T.loss 1

theorem tune (T : FanFamily A) {ε : ℝ} (hε : 0 < ε) : ∃ π, Tuned T π ε := by
  obtain ⟨q, hq⟩ := dyadic_exists hε
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max T.loss 1) (by norm_num : (1 : ℝ) < 2)
  exact ⟨Params.ofDyadic m c q, by simp [Params.ofDyadic], hε.le, fun _ hd =>
    ofDyadic_le hd (lt_of_lt_of_le one_pos (le_max_right _ _)) hc.le hq⟩

noncomputable def overhead (T : FanFamily A) (π : Params) :=
  (preBits π T.labels m T.loss).toReal * T.loss + max (Real.logb 2 T.cone) 0

theorem overhead_nonneg (T : FanFamily A) (π : Params) : 0 ≤ overhead T π :=
  add_nonneg (mul_nonneg ENNReal.toReal_nonneg (loss_nonneg T)) (le_max_right _ _)

theorem acceptance_bounds (T : FanFamily A) (F : Face A b) {ε : ℝ}
    (hp : Tuned T π ε) (hy : IsMode A w b y)
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (hs : ∀ c, CornerSpec w y B deg c (oracle c)) :
    1 / T.loss ≤ relMass A w b y / mass (T.widths w F y) oracle π ∧
    1 - ε ≤ relMass A w b y / mass (T.widths w F y) oracle π := by
  obtain ⟨hw, _, _, ht, _⟩ := T.envelope F hy
  have hz : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  obtain ⟨hl,hu⟩ := mass_bounds hy hw (T.pattern F) hs π
  have hc := ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) hz.le)
  exact ⟨(loss_bound T F hy).2.trans (div_le_div_of_nonneg_left hz.le (hz.trans_le hl) hu),
    (Head.acceptance hy hw (T.pattern F) hs π (one_pos.trans_le (le_max_right _ _))
      hp.2.1 hc (hp.2.2 _ F.dim_le)).2⟩

/-- Upper bit bound on the very same execution as the proposal counter. -/
theorem upper (T : FanFamily A) (F : Face A b) {w : RatWeights m}
    (hy : IsMode A w.toReal b y)
    {oracle : Corner (T.widths w.toReal F y) → IntervalResult}
    (hs : ∀ c, CornerSpec w.toReal y B deg c (oracle c)) (hb : 0 < π.b₀)
    {rc : Sampler.Pre (T.fan F).count F.dim → ℕ}
    {fee : Before (T.widths w.toReal F y) π → ℕ}
    (he : Implements c σ K L (trial (T.widths w.toReal F y) π oracle y rc fee extra))
    {R : Run (Outcome m)} {k : ℕ}
    (hp : Prefixed (Contract.record (m := m) 1 (body K c) (layout K σ σ)) R k 0) :
    Upper A w (overhead T π) b R := by
  intro hn
  obtain ⟨hw, _, _, ht, hv⟩ := T.envelope F hy
  have hz : 0 < relMass A w.toReal b y := one_pos.trans_le (one_le_relMass hy.1)
  obtain ⟨hl,ha⟩ := loss_bound T F hy
  obtain ⟨hl',hu⟩ := mass_bounds hy hw (T.pattern F) hs π
  have ha' := ha.trans (div_le_div_of_nonneg_left hz.le (hz.trans_le hl') hu)
  let V := A.entropy w.toReal b hn + max (Real.logb 2 T.cone) 0
  have hv0 : 0 ≤ V := add_nonneg (A.entropy_nonneg _ _ hn) (le_max_right _ _)
  obtain ⟨E,hE,hb'⟩ := split_costs hy hw (T.pattern F) hs hb he hl.le ht hv0
    (fun j => (hv hn j).trans (add_le_add le_rfl (le_max_left _ _)))
  have hp' := ENNReal.toReal_mono (preBits_finite _ _ _ _)
    (preBits_mono hb T.loss (T.labels_le F) F.dim_le)
  have hcost := (retry_costs_le hl ha' (le_refl (0 : ℝ))
    (show 0 ≤ (preBits π (T.fan F).count F.dim T.loss).toReal from ENNReal.toReal_nonneg)).2
  refine ⟨E,hp.bits hE,hb'.trans ?_⟩
  unfold overhead V
  linarith [mul_le_mul_of_nonneg_right hp' hl.le]

/-- Joint certificate at a positive-dimensional face. The remaining hypotheses
are machine execution and time bounds, not probabilistic or entropy assumptions. -/
theorem certified (T : FanFamily A) (F : Face A b) {w : RatWeights m} {ε : ℝ}
    (hd : 0 < F.dim) (hπ : Tuned T π ε) (hy : IsMode A w.toReal b y)
    {oracle : Corner (T.widths w.toReal F y) → IntervalResult}
    (hs : ∀ c, CornerSpec w.toReal y B deg c (oracle c))
    {rc : Sampler.Pre (T.fan F).count F.dim → ℕ}
    {fee : Before (T.widths w.toReal F y) π → ℕ}
    (he : Implements c σ K L (trial (T.widths w.toReal F y) π oracle y rc fee extra))
    {R : Run (Outcome m)} {k : ℕ}
    (hp : Prefixed (Contract.record (m := m) 1 (body K c) (layout K σ σ)) R k 0)
    (I Bm Bp Bt : Budget) (hBt : ∀ n : ℕ, 1 ≤ n →
      Bp.soft n + T.loss * (budget K I Bm).soft n + (T.loss + 1) ≤ Bt.soft n)
    (hi : (L : ℝ) + 1 ≤ I.soft (inputLength b))
    (ht : (trial (T.widths w.toReal F y) π oracle y rc fee extra).weight
      (fun _ t => (t.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (Bm.soft (inputLength b)))
    (hk : (k : ℝ) ≤ Bp.soft (inputLength b)) :
    Case A w Bt T.loss b R ∧ Upper A w (overhead T π) b R ∧ Refined A ε b R := by
  have hw := (T.envelope F hy).1
  have hg := T.pattern F
  have hn : (A.fiber b).Nonempty := ⟨y,hy.1⟩
  obtain ⟨hl,ha⟩ := acceptance_bounds T F hπ hy hs
  refine ⟨?_, upper T F hy hs hπ.1 he hp, refined_prefix
    (trial_refined hy hw hg hs hπ.1 he hd ha) hp⟩
  have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
  simpa using case_of_implements (w := w) hn (trial_contract hy hw hg hs hπ.1 he hn) he
    (trial_total hy hw hg hs hπ.1) (loss_bound T F hy).1 hl hp I Bm Bp Bt hBt hL hi ht hk
    (q₀ := 0) (by simp)

end EntropyFiber.Refined

/-! ## Joint moments of the block sum and the number of tests

Both quantities refer to the same execution. No independence of the stopping
depth and the selected rectangle is needed. -/
namespace EntropyFiber.Refined
open Head Mixture.Link Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

def size (p : Before W π) : ℕ := ((∑ i, p.1.2 i) + 1) + p.2.depth

theorem size_pos (p : Before W π) : 1 ≤ size p := by unfold size; omega

include hy hW hG hs in
theorem block_exp (hb : 0 < π.b₀) :
    (before W π oracle).weight (fun _ v => Choice.base ^ (∑ i, v.output.1.2 i)) ≤
      (2 * Choice.base ^ π.b₀) ^ m := by
  have hT := cw_pos hy hW hG hs hb
  rw [before_weight (fun p : Before W π => Choice.base ^ (∑ i, p.1.2 i))]
  refine le_trans (b := (proposal W π oracle).weight
    (fun _ v => Choice.base ^ (∑ i, v.output.2 i))) ?_ ?_
  · exact Run.weight_mono _ fun _ _ _ => Sampler.weight_le_const _ (fun _ _ _ => le_rfl)
  · refine (Padded.draw_weight hb hT (fun o => Choice.base ^ (∑ i, o.2 i))).trans_le
      ((Mixture.Setup.samplerAct_exp hb hT).trans ?_)
    exact pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ Mixture.one_le_base)) F.dim_le

theorem add_pow_bound (a i j : ℕ) :
    ((i+j : ℕ) : ℝ≥0∞)^a ≤ ((i : ℝ≥0∞)^a + (j : ℝ≥0∞)^a) * 2^a := by
  rcases le_total i j with hij | hji
  · calc _ ≤ ((j : ℝ≥0∞) * 2)^a := by
            gcongr
            exact_mod_cast (show i+j ≤ j*2 by omega)
         _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_self
  · calc _ ≤ ((i : ℝ≥0∞) * 2)^a := by
            gcongr
            exact_mod_cast (show i+j ≤ i*2 by omega)
         _ ≤ _ := by rw [mul_pow]; gcongr; exact le_self_add

theorem moment (A : Model s m) (π : Params) (C : ℝ) (a : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ {b : RHS s} {F : Face A b} {G : Fan F}
      {W : Widths G} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
      {oracle : Corner W → IntervalResult},
      IsMode A w b y → W.Dominates w y → G.PatternRule →
      (∀ c, CornerSpec w y B deg c (oracle c)) → 0 < π.b₀ → 0 ≤ C →
      (W.total : ℝ) ≤ C * relMass A w b y →
      (before W π oracle).weight (fun _ v => (size v.output : ℝ≥0∞)^a) ≤ M := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨1, by simp, fun _ _ _ _ _ _ _ => Sampler.weight_le_const _ ?_⟩
    simp
  obtain ⟨D,hD,hpow⟩ := Choice.poly_le_base a
  refine ⟨((2 * Choice.base ^ π.b₀) ^ m * D +
    (coef m C : ℝ≥0∞) * ENNReal.ofReal (geomPolySum a)) * 2^a, ?_, ?_⟩
  · unfold Choice.base
    finiteness
  intro b F G W w y B deg oracle hy hw hg hs hb hc ht
  have hd := Run.weight_pow_le_of_tail (before W π oracle) (fun _ v => v.output.2.depth)
    (before_tail hy hw hg hs hb hc ht) ha
  refine (Run.weight_mono _ (fun _ v _ =>
    add_pow_bound a ((∑ i, v.output.1.2 i) + 1) v.output.2.depth)).trans ?_
  rw [Run.weight_mul, Run.weight_add]
  refine mul_le_mul_left (add_le_add ?_ (hd.trans ?_)) _
  · refine le_trans ?_ (mul_le_mul_left (block_exp hy hw hg hs hb) D)
    rw [← Run.weight_mul]
    refine Run.weight_mono _ fun _ v _ => ?_
    rw [mul_comm _ D]
    exact hpow _
  · have := F.dim_le
    unfold coef tailConst
    gcongr

/-- A single budget for any charge bounded by a polynomial of the two
random lengths times a soft-linear function of the input length. -/
theorem mean_poly (A : Model s m) (π : Params) (C : ℝ) (R : Budget) (a : ℕ) :
    ∃ D : Budget, ∀ {b : RHS s} {F : Face A b} {G : Fan F}
      {W : Widths G} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
      {oracle : Corner W → IntervalResult},
      IsMode A w b y → W.Dominates w y → G.PatternRule →
      (∀ c, CornerSpec w y B deg c (oracle c)) → 0 < π.b₀ → 0 ≤ C →
      (W.total : ℝ) ≤ C * relMass A w b y →
      (before W π oracle).weight (fun _ v => (size v.output : ℝ≥0∞)^a *
        ENNReal.ofReal (R.soft (inputLength b))) ≤ ENNReal.ofReal (D.soft (inputLength b)) := by
  obtain ⟨M, hM, h⟩ := moment A π C a
  refine ⟨R.scale (M.toReal + 1) (by positivity), ?_⟩
  intro b F G W w y B deg oracle hy hw hg hs hb hc ht
  rw [Run.weight_mul, Budget.soft_scale, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left ((h hy hw hg hs hb hc ht).trans (by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hM]
    exact le_self_add)) _


/-- The extra precision and all head block indices are covered by this fixed offset. -/
def offset (π : Params) (m : ℕ) := π.P + 3 + m * (2 ^ π.r₀ * π.b₀)
def span (p : Before W π) := size p + offset π m

theorem span_pos (p : Before W π) : 1 ≤ span p := (size_pos p).trans (Nat.le_add_right _ _)

theorem span_blocks (p : Before W π) :
    1 + ∑ i, (probe W π oracle p.1).t i ≤ span p := by
  rcases p with ⟨⟨x|⟨j,i⟩,t⟩,D⟩
  · have he := (Box.block_sum W π x).trans (Nat.mul_le_mul_right _ F.dim_le)
    simp only [span, size, offset, probe]
    omega
  · simp only [span, size, probe]
    omega

theorem span_depth (p : Before W π) : p.2.depth ≤ span p := by unfold span size; omega

theorem soft_offset (R : Budget) {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) (c a : ℕ) :
    ((n+c : ℕ) : ℝ)^a * R.soft (L + (n+c)) ≤ (n : ℝ)^(a + (R.degree + 1)) *
      (R.scale (((c : ℝ) + 2)^(a + (R.degree + 1))) (by positivity)).soft L := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := Nat.cast_nonneg (α := ℝ) c
  have h1 : 1 + ((n+c : ℕ) : ℝ) ≤ n * ((c : ℝ) + 2) := by push_cast; nlinarith
  have h2 : ((n+c : ℕ) : ℝ) ≤ n * ((c : ℝ) + 2) := by linarith
  have h3 := R.soft_nonneg L
  refine (mul_le_mul_of_nonneg_left (R.soft_split hL (n+c)) (by positivity :
    0 ≤ ((n+c : ℕ) : ℝ)^a)).trans ?_
  calc
    _ ≤ ((n : ℝ) * (c+2))^a * (R.soft L * ((n : ℝ) * (c+2))^(R.degree + 1)) := by gcongr
    _ = _ := by rw [Budget.soft_scale]; simp only [mul_pow, pow_add]; ring

/-- Soft-linear time for a polynomial charge in the actual block sum and depth. -/
theorem mean_span (A : Model s m) (π : Params) (C : ℝ) (R : Budget) (a : ℕ) :
    ∃ D : Budget, ∀ {b : RHS s} {F : Face A b} {G : Fan F}
      {W : Widths G} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
      {oracle : Corner W → IntervalResult},
      IsMode A w b y → W.Dominates w y → G.PatternRule →
      (∀ c, CornerSpec w y B deg c (oracle c)) → 0 < π.b₀ → 0 ≤ C →
      (W.total : ℝ) ≤ C * relMass A w b y →
      (before W π oracle).weight (fun _ v => ENNReal.ofReal
        ((span v.output : ℝ)^a * R.soft (inputLength b + span v.output))) ≤
        ENNReal.ofReal (D.soft (inputLength b)) := by
  obtain ⟨D,h⟩ := mean_poly A π C
    (R.scale (((offset π m : ℝ) + 2)^(a + (R.degree + 1))) (by positivity)) (a + (R.degree + 1))
  refine ⟨D, ?_⟩
  intro b F G W w y B deg oracle hy hw hg hs hb hc ht
  have hL : 1 ≤ inputLength b := le_trans (by decide : 1 ≤ 2) (A.two_le_inputLength b)
  refine le_trans ?_ (h hy hw hg hs hb hc ht)
  refine Run.weight_mono _ fun _ v _ => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (soft_offset R hL (size_pos _) _ _)

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

include hs in
theorem head_steps (x : (setup W π).HIdx) (p : ℕ) (hp : 1 ≤ p) (u : List Bool)
    (hu : bitsAt (Box.short W π) x.1 p ≤ u.length) :
    let v := p + π.P + 1 + (∑ i, (x.2.1 i : ℕ)) + 2
    (stepsOfWord (Box.scaled W π oracle x) x.1 (Box.block W π x) p hp u : ℝ) ≤
      2 * (v : ℝ)^deg * B.soft (inputLength b + v) := by
  intro v
  let a := Sampler.boxAddress (Box.short W π) x.1 p u hu
  obtain ⟨hl,hh⟩ := Box.edges W π x a p
  rw [Sampler.boxAddress_low] at hl
  rw [Sampler.boxAddress_high] at hh
  simp only [stepsOfWord, hl, hh, boxSteps]
  split
  · simp only [Nat.cast_zero]
    exact mul_nonneg (by positivity) (B.soft_nonneg _)
  · let t := fun i => (x.2.1 i : ℕ)
    let l : Corner W := ⟨x.1,W.low x.1 t (π.r₀+p) (Box.address W π x a),p+π.P+1,by omega⟩
    let h : Corner W := ⟨x.1,W.high x.1 t (π.r₀+p) (Box.address W π x a),p+π.P+1,by omega⟩
    have el : l.K = ∑ i, t i := Widths.block_low (Box.address W π x a)
    have eh : h.K = ∑ i, t i := Widths.block_high (Box.address W π x a)
    have h₁ := (hs l).2.2.2.2.2.2
    have h₂ := (hs h).2.2.2.2.2.2
    rw [el] at h₁
    rw [eh] at h₂
    change (((oracle l).steps + (oracle h).steps : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, mul_assoc, two_mul]
    exact add_le_add h₁ h₂

include hs in
theorem probe_steps (o : Draw W π) (ho : Valid W π oracle o)
    {u z} (hz : (probe W π oracle o).test.leaf u = some z) :
    let n := span (o,z.output)
    (z.steps : ℝ) ≤ (n : ℝ)^(deg + 1) * (B.scale 2 two_pos).soft (inputLength b + n) := by
  intro n
  have hn : z.output.depth ≤ n := span_depth (W := W) (π := π) (o,z.output)
  let d := probe W π oracle o
  obtain ⟨_, hl, _, he, _⟩ := decisionRun_leaf_iff.mp hz
  rw [he, totalStepsOfWord, Nat.cast_sum]
  let f := fun k : ℕ => 2 * (k : ℝ)^deg * B.soft (inputLength b + k)
  have hm {i : ℕ} (hi : i ≤ n) : f i ≤ f n := by
    have := B.soft_nonneg (inputLength b + i)
    unfold f
    gcongr
    exact B.soft_mono (by omega)
  refine le_trans (b := ∑ _ ∈ Finset.range z.output.depth, f n) (Finset.sum_le_sum ?_) ?_
  · intro r hr
    have hr' : r + 1 ≤ z.output.depth := Finset.mem_range.mp hr
    have hu : bitsAt d.widths d.j (r+1) ≤ u.length :=
      hl.1 ▸ (bitsAt_strictMono d.widths d.j).monotone hr'
    rcases o with ⟨x|⟨j,i⟩,t⟩
    · refine (head_steps hs x (r+1) (Nat.succ_pos _) u hu).trans (hm ?_)
      have ht := ho.1
      simp only [n,span,size,offset,ht]
      omega
    · refine (Sampler.stepsOfWord_le hs j t (r+1) (Nat.succ_pos _) u hu).trans (hm ?_)
      simp only [n,span,size,offset]
      omega
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Budget.soft_scale]
    have hf : 0 ≤ f n := mul_nonneg (by positivity) (B.soft_nonneg _)
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hf).trans_eq ?_
    unfold f
    ring

include hy hW hG hs in
theorem decision_mean (hb : 0 < π.b₀) :
    (before W π oracle).weight (fun _ v => (v.steps : ℝ≥0∞)) ≤
      (proposal W π oracle).weight (fun _ v => (v.steps : ℝ≥0∞)) +
      (before W π oracle).weight (fun _ v => ENNReal.ofReal
        ((span v.output : ℝ)^(deg + 1) * (B.scale 2 two_pos).soft (inputLength b + span v.output))) := by
  refine (Sampler.steps_bind_le (proposal W π oracle) _).trans (add_le_add le_rfl ?_)
  rw [before_weight (fun p : Before W π => ENNReal.ofReal
    ((span p : ℝ)^(deg + 1) * (B.scale 2 two_pos).soft (inputLength b + span p)))]
  refine Run.weight_mono _ fun _ v hv => ?_
  rw [Choice.weight_mapOut]
  refine Run.weight_mono _ fun u z hz => ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (probe_steps hs v.output (proposal_valid hy hW hG hs hb hv) hz)
end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

def columns (π : Params) (J d : ℕ) :=
  J * (π.b₀ ^ d * 2 ^ (d * π.r₀)) + J * d

theorem columns_le (T : FanFamily A) (F : Face A b) (W : Widths (T.fan F))
    (hb : 0 < π.b₀) : Fintype.card (Padded.Column (setup W π)) ≤ columns π T.labels m := by
  rw [Padded.card]
  have hj := T.labels_le F
  have hd := F.dim_le
  change columns π (T.fan F).count F.dim ≤ _
  unfold columns
  gcongr

/-- Length of the actual padded total, including the common multiplier. -/
theorem weight_len (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) :
    ∃ D : ℕ, ∀ {b : RHS s} (F : Face A b) {y : Point m} {B : Budget} {deg : ℕ}
      {oracle : Corner (T.widths w.toReal F y) → IntervalResult},
      IsMode A w.toReal b y → (∀ c, CornerSpec w.toReal y B deg c (oracle c)) →
      let W := T.widths w.toReal F y
      Choice.len (Padded.weights (setup W π) (headNum W π oracle)) + 1 ≤ D * inputLength b := by
  obtain ⟨C,hC⟩ := Mixture.family_volume_bits T w
  let E := m * π.r₀ + (columns π T.labels m).size + (m * π.b₀ + π.P + 1 + m) + 1
  refine ⟨E+C, ?_⟩
  intro b F y B deg oracle hy hs W
  let σ := setup W π
  let num := headNum W π oracle
  have hL : 1 ≤ inputLength b := le_trans (by decide : 1 ≤ 2) (A.two_le_inputLength b)
  have h1 : Choice.len (Padded.weights σ num) ≤ σ.d * σ.r₀ + Choice.len (σ.cw num) := by
    rw [Choice.len, Padded.total, Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos _)
  have h2 : (Fintype.card σ.Comp).size ≤ (columns π T.labels m).size := by
    rw [Nat.size_le]
    apply lt_of_le_of_lt _ (Nat.lt_size_self _)
    have hc := columns_le T F W hb
    rw [Padded.card] at hc
    exact Mixture.Setup.card_comp.trans hc
  have h3 := Mixture.Setup.len_cw (num := num) (headNum_le hs)
  have h4 : (∑ j, σ.V j).size ≤ C * inputLength b := hC F hy
  rw [add_mul]
  refine (Nat.add_le_add_right h1 1).trans ((Nat.add_le_add_right
    (Nat.add_le_add_left h3 _) _).trans ?_)
  have hd : σ.d ≤ m := F.dim_le
  have he : E ≤ E * inputLength b := (Nat.mul_one E).symm.le.trans (Nat.mul_le_mul_left E hL)
  refine le_trans ?_ (Nat.add_le_add_right he _)
  have ht : σ.d * π.r₀ ≤ m * π.r₀ := Nat.mul_le_mul_right _ hd
  have hk : σ.d * π.b₀ ≤ m * π.b₀ := Nat.mul_le_mul_right _ hd
  change σ.d * π.r₀ + ((Fintype.card σ.Comp).size + (σ.d * π.b₀ + π.P + 1 + σ.d) +
    (∑ j, σ.V j).size) + 1 ≤ E + _
  unfold E
  omega

open Sampler in
/-- Ticket 31's implementation, for any positive table with fixed count
bound and total length at most D times the input length. -/
theorem selection_time (N D : ℕ) :
    ∃ S : Budget, ∀ {J L : ℕ} (W : Fin J → ℕ), J ≤ N → 0 < Choice.total W →
      Choice.len W + 1 ≤ D * L →
      (Choice.actual W (labelCode J)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
        ENNReal.ofReal (S.soft L) := by
  let coeff := fun J : ℕ => Choice.scratch J * (J * (2*(500*6+250)) + (2*6+1)) +
    (2*J*(1000*6+500)+2 + Choice.scanCost (labelCode J) (List.finRange J) + 3)
  let M := (Finset.range (N + 1)).sup coeff
  let κ := Choice.timeConst N 1
  have hk : κ ≠ ⊤ := Choice.timeConst_ne_top _ _
  let C := M * D
  refine ⟨Budget.unit.scale (((C : ℝ) + 1) * (1 + κ.toReal)) (by positivity),
    fun {J L} W hj hT hlen => ?_⟩
  have hc : coeff J ≤ M := Finset.le_sup (f := coeff) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hj)))
  have hcost : Choice.initCost W + Choice.factor W (labelCode J) ≤ C * L := by
    rw [show C * L = M * (D * L) by unfold C; ring]
    refine le_trans ?_ (Nat.mul_le_mul hc hlen)
    unfold Choice.initCost Choice.slotCost Choice.factor Choice.loopCost Choice.testCost
      Choice.prepCost Choice.width
    dsimp only [coeff]
    refine le_trans (Nat.le_add_right _ ((Choice.scratch J * (J * 5500 + 11) +
      (J * 11000 + 5 + Choice.scanCost (labelCode J) (List.finRange J))) *
      Choice.len W)) (le_of_eq ?_)
    ring
  have hb : ((Choice.initCost W : ℝ≥0∞) + Choice.factor W (labelCode J)) ≤
      (C : ℝ≥0∞) * L := by exact_mod_cast hcost
  refine (Choice.choose_time _ _ hT).trans ?_
  calc
    _ ≤ (C : ℝ≥0∞) * L + (C : ℝ≥0∞) * L * κ := by
      apply add_le_add (le_self_add.trans hb)
      exact (mul_le_mul_left (le_add_self.trans hb) _).trans
        (mul_le_mul_right (timeConst_mono (hj) 1) _)
    _ = ENNReal.ofReal ((C : ℝ) * L * (1 + κ.toReal)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_toReal hk]
      simp [mul_add]
    _ ≤ _ := by
      rw [Budget.soft_scale, Budget.soft_unit]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) κ.toReal_nonneg]

theorem comp_time (σ : Mixture.Setup) (hb : 0 < σ.b₀) (c : σ.Comp) :
    (σ.compRunM c).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      σ.d * (Mixture.Setup.truncWorkM σ.b₀ + 4) := by
  refine (Run.weight_mono _ (g' := Mixture.work) (fun u v _ => ?_)).trans ?_
  · exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  cases c with
  | inl x =>
    rw [Mixture.Setup.compRunM, Mixture.weight_pure]
    simp [Mixture.work]
  | inr ji =>
    exact Mixture.work_seq (fun k => Mixture.Setup.total_axisAct hb _ k)
      (fun k => Mixture.Setup.work_axisAct hb _ k) _ _

theorem proposal_time (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) :
    ∃ D : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m} {B : Budget} {deg : ℕ}
      {oracle : Corner (T.widths w.toReal F y) → IntervalResult},
      IsMode A w.toReal b y → (∀ c, CornerSpec w.toReal y B deg c (oracle c)) →
      (proposal (T.widths w.toReal F y) π oracle).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
        ENNReal.ofReal (D.soft (inputLength b)) := by
  obtain ⟨N,hn⟩ := weight_len T w π hb
  obtain ⟨S,hS⟩ := selection_time (columns π T.labels m) N
  let M : ℝ≥0∞ := m * (Mixture.Setup.truncWorkM π.b₀ + 4)
  have hM : M ≠ ⊤ := by
    have := Choice.timeConst_ne_top π.b₀ 1
    unfold M Mixture.Setup.truncWorkM
    finiteness
  refine ⟨S.join (Budget.unit.scale (M.toReal + 1) (by positivity)), ?_⟩
  intro b F y B deg oracle hy hs
  have hT := cw_pos hy (T.envelope F hy).1 (T.pattern F) hs hb
  rw [proposal,Padded.draw]
  refine (Sampler.steps_bind_le _ _).trans (le_trans ?_
    (ENNReal.ofReal_le_ofReal (Budget.soft_add_le _ _ _)))
  refine Sampler.add_ofReal_le (Budget.soft_nonneg _ _) (Budget.soft_nonneg _ _) ?_ ?_
  · exact (Padded.select_le _ _ (fun _ n => (n : ℝ≥0∞))).trans
      (hS _ (columns_le T F _ hb) (Padded.total_pos hT) (hn F hy hs))
  · refine le_trans (b := M) ?_ ?_
    · refine Sampler.weight_le_const _ fun _ v _ => ?_
      rw [Choice.weight_mapOut]
      exact (comp_time _ hb v.output).trans (mul_le_mul_left (Nat.cast_le.mpr F.dim_le) _)
    · rw [Budget.soft_scale, Budget.soft_unit]
      conv_lhs => rw [← ENNReal.ofReal_toReal hM]
      have hL : (1 : ℝ) ≤ inputLength b := by exact_mod_cast (show 1 ≤ inputLength b by
        have := A.two_le_inputLength b; omega)
      exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (show 0 ≤ M.toReal + 1 by positivity) hL))

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}
  (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
  (hs : ∀ c, CornerSpec w y B deg c (oracle c))

theorem probe_exponent (o : Draw W π) (j : Fin G.count) (i : Fin F.dim) :
    (probe W π oracle o).widths.exponent j i ≤ W.exponent j i := by
  rcases o with ⟨x|⟨k,h⟩, t⟩
  · exact Nat.sub_le _ _
  · exact le_rfl

theorem probe_fill (o : Draw W π) (D : ℕ) :
    let d := probe W π oracle o
    Sampler.fillCost d.widths d.j D ≤ Sampler.fillCost W d.j D := by
  intro d
  unfold Sampler.fillCost
  rw [completionSchedule_length, completionSchedule_length]
  gcongr with i
  exact probe_exponent o d.j i

/-- Additional work budget, including all data movements and deterministic
computations. The charge uses only the stopped prefix. -/
def fee (R : Budget) (p : Before W π) : ℕ := ⌈(span p : ℝ) * R.soft (inputLength b + span p)⌉₊

theorem fee_bound (R : Budget) (p : Before W π) :
    (fee R p : ℝ) ≤ (span p : ℝ)^1 * (R.join Budget.unit).soft (inputLength b + span p) := by
  let n := inputLength b + span p
  have hp : (1 : ℝ) ≤ span p := by exact_mod_cast span_pos p
  have hn : 1 ≤ Budget.unit.soft n := by
    rw [Budget.soft_unit]
    exact_mod_cast ((span_pos p).trans (Nat.le_add_left (span p) (inputLength b)))
  have hr := R.soft_nonneg n
  rw [pow_one]
  refine le_trans (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hr)).le ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.soft_add_le Budget.unit n) (by positivity))
  rw [mul_add]
  exact add_le_add le_rfl (one_le_mul_of_one_le_of_one_le hp hn)

theorem join_mean {X Y : ℝ≥0∞} {S D : Budget} {L : ℕ}
    (hX : X ≤ ENNReal.ofReal (S.soft L)) (hY : Y ≤ ENNReal.ofReal (D.soft L)) :
    X + Y ≤ ENNReal.ofReal ((S.join D).soft L) :=
  (Sampler.add_ofReal_le (S.soft_nonneg _) (D.soft_nonneg _) hX hY).trans
    (ENNReal.ofReal_le_ofReal (S.soft_add_le _ _))

theorem after_time (T : FanFamily A) (F : Face A b) (hy : IsMode A w b y)
    {oracle : Corner (T.widths w F y) → IntervalResult}
    (p : Before (T.widths w F y) π) :
    (after (T.widths w F y) π oracle y (fun _ => 0) p).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal ((Sampler.finishBudget T).soft (inputLength b)) := by
  let d := probe (T.widths w F y) π oracle p.1
  refine (Sampler.postRun_steps (W := d.widths) (y := y) (rc := fun _ => 0)
    (d.record p.2)).trans ?_
  rw [Nat.add_zero, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Sampler.finishCost_le T F hy d.j p.2.depth))
  exact Nat.cast_le.mpr (Nat.add_le_add_right (probe_fill (oracle := oracle) p.1 p.2.depth) _)

/-- The time budget for the entire billed trial is chosen before the right-hand side. -/
theorem trial_time (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀)
    (B : Budget) (deg : ℕ) (R : Budget) (extra : ℕ) :
    ∃ D : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m}
      {oracle : Corner (T.widths w.toReal F y) → IntervalResult},
      IsMode A w.toReal b y → (∀ c, CornerSpec w.toReal y B deg c (oracle c)) →
      (trial (T.widths w.toReal F y) π oracle y (fun _ => 0) (fee R) extra).weight
        (fun _ t => (t.steps : ℝ≥0∞)) ≤ ENNReal.ofReal (D.soft (inputLength b)) := by
  obtain ⟨D₀,h₀⟩ := proposal_time T w π hb
  obtain ⟨D₁,h₁⟩ := mean_span A π T.loss (B.scale 2 two_pos) (deg+1)
  obtain ⟨D₂,h₂⟩ := mean_span A π T.loss (R.join Budget.unit) 1
  let S := (D₀.join D₁).join (Sampler.finishBudget T)
  refine ⟨(S.scale (↑(extra+3 : ℕ)) (by positivity)).join D₂, ?_⟩
  intro b F y oracle hy hs
  obtain ⟨hw,_,_,ht,_⟩ := T.envelope F hy
  have hg := T.pattern F
  have hc := Exact.loss_nonneg T
  refine (Sampler.billed_steps _ _ _).trans (join_mean ?_ ?_)
  · rw [Budget.soft_scale, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_comm]
    refine mul_le_mul_right ((Sampler.steps_bind_le _ _).trans (join_mean ?_ ?_)) _
    · refine (decision_mean hy hw hg hs hb).trans (join_mean (h₀ F hy hs) ?_)
      exact h₁ hy hw hg hs hb hc ht
    · exact Sampler.weight_le_const _ fun _ v _ => after_time T F hy v.output
  · refine le_trans ?_ (h₂ hy hw hg hs hb hc ht)
    refine Run.weight_mono _ fun _ v _ => ?_
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (fee_bound _ _)

end
end EntropyFiber.Refined

/-! ## The mode store and its restart layout

The immutable input of a trial is the chosen mode. All preparation of the
refined table is charged on each attempt. -/
namespace EntropyFiber.Refined
open Head Mixture.Link Decision Cmd WidthCost Sampler.Restart
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m}

/-- Cost sufficient for all deterministic work besides the measured random prefix. -/
def Executes (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) (y : Point m)
    (c : Cmd) (R : Budget) (e : ℕ) : Prop :=
  ∀ (l v : List Bool) (p : Trace (Before W π)) (z : Trace (Outcome m)),
    (before W π oracle).leaf l = some p →
    (after W π oracle y (fun _ => 0) p.output).leaf v = some z →
    ∃ τ n, Exec c (frame (ys y)) (l ++ v) n 0 τ ∧
      τ 0 = (Code.option (Code.point m)).enc z.output ∧
      (n : ℝ) ≤ (e : ℝ) * p.steps + (span p.output : ℝ) * R.soft (inputLength b + span p.output)

def cap (c : Cmd) := c.regs.sup id + 1

theorem mode_length (hy : y ∈ A.fiber b) (i : ℕ) : (frame (ys y) i).length ≤ 1 + inputLength b := by
  rw [frame_ys]
  split
  · rw [length_intBits_len]
    exact Nat.add_le_add_left (len_le_input hy _) _
  · simp

theorem implements_of_executes {c : Cmd} {R : Budget} {e : ℕ} (hy : y ∈ A.fiber b)
    (he : Executes W π oracle y c R e) :
    Implements c (frame (ys y)) (cap c) (1 + inputLength b)
      (trial W π oracle y (fun _ => 0) (fee R) e) := by
  refine ⟨Nat.succ_pos _, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi),
    fun i _ => mode_length hy i, ?_⟩
  intro u t ht
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨l,v,p,z,rfl,hp,hz,rfl⟩ := (before W π oracle).bind_leaf.mp ho
  obtain ⟨τ,n,hr,hout,hn⟩ := he l v p z hp hz
  refine ⟨τ,n,hr,hout,?_⟩
  simp only [Sampler.prefixFee_eq (fee R) hp v]
  have h : n ≤ e * p.steps + fee R p.output := by
    have h₁ := hn.trans (add_le_add le_rfl (Nat.le_ceil _))
    unfold fee
    exact_mod_cast h₁
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _)

def copyMode (m K : ℕ) (i : ℕ) : Prepare.Source :=
  if i = 0 then Prepare.blank else if i = 1 then ⟨[true],none⟩ else
    let j := if i < K+2 then i-2 else i-(K+2)
    if j < m then ⟨[],some j⟩ else Prepare.blank

theorem copyMode_read (K : ℕ) (y : Point m) :
    (fun i => (copyMode m K i).read (frame (ys y))) =
      layout K (frame (ys y)) (frame (ys y)) := by
  funext i
  by_cases hi : i < K + 2
  · rw [low _ _ hi]
    simp only [copyMode,saved,hi,ite_true]
    split_ifs with h0 h1 hj
    · rfl
    · rfl
    · rfl
    · rw [frame_ge (by rw [length_ys]; omega)]; rfl
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    have he : i = work K r := by unfold work; omega
    conv_rhs => rw [he, high]
    rw [copyMode,ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ 1)]
    simp only [hi,ite_false,show i-(K+2) = r by omega]
    split
    · rfl
    · rw [frame_ge (by rw [length_ys]; omega)]; rfl

theorem prepare_mode (A : Model s m) (K : ℕ) (Bl : Budget) :
    ∃ (P : Cmd) (Bp : Budget), ∀ {b : RHS s} {y : Point m} (l : List (Point m)),
      y ∈ A.fiber b →
      (((Code.point m).list.enc (y::l)).length : ℝ) ≤ Bl.soft (inputLength b) →
      ∃ n : ℕ, (n : ℝ) ≤ Bp.soft (inputLength b) ∧
        Runs P (Function.update (load b) (s+2) ((Code.point m).list.enc (y::l))) n
          (layout K (frame (ys y)) (frame (ys y))) := by
  obtain ⟨Q,D,hQ⟩ := Prepare.finish_exists .skip (copyMode m K) (K+2+m) m
    (Budget.unit.scale 2 two_pos) (by
      intro i hi
      simp only [copyMode, show i ≠ 0 by omega, show i ≠ 1 by omega, ite_false,
        show ¬i<K+2 by omega, show ¬i-(K+2)<m by omega])
  refine ⟨.seq (Prepare.extract s m) Q,(Prepare.extractBudget s Bl).join D,?_⟩
  intro b y l hy hl
  obtain ⟨n, hn, he⟩ := Prepare.extract_soft A Bl b y l hl
  have hb : 2 ≤ inputLength b := A.two_le_inputLength b
  obtain ⟨k, hk, hr⟩ := hQ (frame (ys y)) (frame (ys y)) (1 + inputLength b) 0
    (inputLength b) (by omega) (by rw [Budget.soft_scale,Budget.soft_unit]; exact_mod_cast
      (show 1 + inputLength b ≤ 2 * inputLength b by omega))
    (fun i => mode_length hy i) (fun i hi => frame_ge (by rw [length_ys]; exact hi)) Runs.skip
  rw [copyMode_read] at hr
  refine ⟨n+k, ?_, he.seq hr⟩
  rw [Nat.cast_add]
  exact (add_le_add hn hk).trans (Budget.soft_add_le _ _ _)

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Cmd WidthCost Sampler.Restart Exact
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {π : Params} {ε : ℝ}

/-- A single fixed instruction sequence on a given support. -/
def OnSupport (T : FanFamily A) (w : RatWeights m) (π : Params) (I : Finset (Fin m)) : Prop :=
  ∃ (c : Cmd) (R : Budget) (e : ℕ), ∀ {b : RHS s} (F : Face A b), F.I = I → 0 < F.dim →
    ∀ {y : Point m} (hy : IsMode A w.toReal b y),
    Executes (T.widths w.toReal F y) π (RefinedStage.oracle T w π F hy) y c R e

theorem support_case (T : FanFamily A) (w : RatWeights m) (hπ : Tuned T π ε)
    (Bl : Budget) (I : Finset (Fin m)) (hi : OnSupport T w π I) :
    ∃ (P : Cmd) (Bt : Budget), ∀ {b : RHS s} (F : Face A b), F.I = I → 0 < F.dim →
      ∀ {y : Point m} (l : List (Point m)), IsMode A w.toReal b y →
      (((Code.point m).list.enc (y::l)).length : ℝ) ≤ Bl.soft (inputLength b) →
      let R := toRun P (Function.update (load b) (s+2) ((Code.point m).list.enc (y::l))) (out m)
      Case A w Bt T.loss b R ∧ Upper A w (overhead T π) b R ∧ Refined A ε b R := by
  obtain ⟨c,R,e,he⟩ := hi
  obtain ⟨deg,B,hs⟩ := RefinedStage.oracle_spec T w π
  obtain ⟨Bm,hm⟩ := trial_time T w π hπ.1 B deg R e
  obtain ⟨P,Bp,hp⟩ := prepare_mode A (cap c) Bl
  let Bᵢ := Budget.unit.scale 3 (by norm_num)
  have hl := loss_nonneg T
  obtain ⟨Bt, ht⟩ := budget_affine Bp (budget (cap c) Bᵢ Bm) (a := T.loss)
    (c := T.loss + 1) hl (by linarith)
  let d := loop 1 (body (cap c) c)
  refine ⟨.seq P d, Bt, ?_⟩
  intro b F hI hd y l hy hlen
  obtain ⟨n,hn,hr⟩ := hp l hy.1 hlen
  obtain ⟨k,hk,hk'⟩ := prefixed_runs (d := d) (E := out m) hr
  refine certified T F hd hπ hy (hs F hy) (implements_of_executes hy.1 (he F hI hd hy))
    hk' Bᵢ Bm Bp Bt ht ?_ (hm F hy (hs F hy)) ((Nat.cast_le.mpr hk).trans hn)
  have hL : (2 : ℝ) ≤ inputLength b := by exact_mod_cast A.two_le_inputLength b
  rw [Budget.soft_scale, Budget.soft_unit]
  push_cast
  linarith

/-- Select the support after enumeration, handling a singleton fiber by a
deterministic output. No random choice is made at dimension zero. -/
theorem close (T : FanFamily A) (w : RatWeights m) (hπ : Tuned T π ε)
    (h : ∀ I, OnSupport T w π I) :
    ∃ (p : (bitMachine s m).Sampler) (B : Limits), ∀ rhs,
      let R := (bitMachine s m).sample p rhs
      Joint A w B rhs R ∧ Refined A ε rhs R := by
  obtain ⟨_,Bl,_,hlen⟩ := frame_bound A w
  choose P Bs hs using fun I => support_case T w hπ Bl I (h I)
  obtain ⟨Bp,hp⟩ := Mixture.budget_sup Bs
  obtain ⟨Bd,hd⟩ := pick_exists A
  obtain ⟨B₀,h₀⟩ := budget_affine Bd Bl (a := 8) (c := 3) (by norm_num) (by norm_num)
  let go : Finset (Fin m) → Cmd := fun I => if Modes.dimOf A I = 0 then zeroCmd s else P I
  let Bt := B₀.join (Bd.join Bp)
  refine of_rest (pick A go) Bt (N := T.loss) (C := overhead T π) (loss_nonneg T) ?_
  intro b l hn hnd hmem
  have hlen' := hlen b l hnd hmem
  obtain ⟨n,hnd',hpick⟩ := hd go b ((Code.point m).list.enc l) (out m)
  obtain ⟨y,l,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hy : IsMode A w.toReal b y := (hmem y).mp (by simp)
  have hv : (A.vertices b).Nonempty := by
    by_contra h'
    have := Model.fiber_empty_of_infeasible (Finset.not_nonempty_iff_eq_empty.mp h')
    exact (show (A.fiber b).Nonempty from ⟨y,hy.1⟩).ne_empty this
  let F := A.face b hv
  have hFI : F.I = A.active b := Model.face_unique F
  have hdim : F.dim = Modes.dimOf A (A.active b) := by rw [Modes.dim_eq,hFI]
  rcases Nat.eq_zero_or_pos F.dim with hzero | hpos
  · obtain ⟨x,hx⟩ := fiber_singleton_of_dim_zero F hzero ⟨y,hy.1⟩
    have hlx := list_eq_singleton hx hn hnd hmem
    rw [show go (A.active b) = zeroCmd s by simp [go,← hdim,hzero]] at hpick
    rw [hlx] at hpick hlen' ⊢
    obtain ⟨τ,hz,hτ⟩ := zeroCmd_runs b x
    obtain ⟨k,hk,hl⟩ := hz.leaf (E := out m) hτ
    have hleaf : (toRun (pick A go)
        (Function.update (load b) (s+2) ((Code.point m).list.enc [x])) (out m)).leaf [] =
        some ⟨some x,n+k,0⟩ := by rw [hpick [],hl]; rfl
    refine ⟨case_of_dim_zero F hzero (by rw [hx]; simp) hleaf ?_,
      upper_of_det hleaf (overhead_nonneg T π),refined_zero F hzero hleaf⟩
    have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
    have hk' : (k : ℝ) ≤ 8 * (((Code.point m).list.enc [x]).length : ℝ) + 3 := by exact_mod_cast hk
    refine le_trans ?_ (B₀.soft_le_join_left _ _)
    push_cast
    linarith [h₀ (inputLength b) hL]
  · rw [show go (A.active b) = P (A.active b) by simp [go,← hdim,hpos.ne']] at hpick
    obtain ⟨hc,hu,hr⟩ := hs (A.active b) F hFI hpos l hy hlen'
    refine ⟨hc.prefix hpick ?_,?_,refined_prefix hr hpick⟩
    · exact ((add_le_add hnd' (hp (A.active b) _)).trans
        (Bd.soft_add_le Bp _)).trans (B₀.soft_le_join_right _ _)
    · intro hne
      obtain ⟨E,hE,hi⟩ := hu hne
      exact ⟨E,hpick.bits hE,hi⟩

end
end EntropyFiber.Refined

/-! ## Composing the instructions of a single attempt

Only a constant multiple of the measured steps and the initial register
length may be used for moving data. The remaining term is covered by
`mean_span`. Each composition below takes account of the growth of the store.
-/
namespace EntropyFiber.Refined
open Cmd
noncomputable section

structure Work where
  base : ℕ
  size : ℕ
  steps : ℕ
  pos : 1 ≤ size

def Work.arg (x : Work) := x.base + x.size

theorem Work.arg_pos (x : Work) : 1 ≤ x.arg := x.pos.trans (Nat.le_add_left _ _)

def Vacant (K : ℕ) (σ : Store) : Prop := ∀ i, K ≤ i → σ i = []

def Bound (L : ℕ) (σ : Store) : Prop := ∀ i, (σ i).length ≤ L

structure Piece where
  cmd : Cmd
  coeff : ℕ
  budget : Budget

def Piece.time (p : Piece) (x : Work) (L : ℕ) :=
  (p.coeff : ℝ) * ((x.steps : ℝ) + L) + (x.size : ℝ) * p.budget.soft x.arg

def Piece.Runs (p : Piece) (x : Work) (σ : Store) (u : List Bool) (τ : Store) : Prop :=
  ∃ n, Exec p.cmd σ u n 0 τ ∧ ∀ L, Bound L σ → (n : ℝ) ≤ p.time x L

def Piece.endReg (p : Piece) (K : ℕ) := K + p.cmd.regs.sup id + 1

variable {p q : Piece} {x : Work} {σ τ ρ : Store} {u v : List Bool} {K : ℕ}

theorem Piece.Runs.vacant (h : p.Runs x σ u τ) (hk : Vacant K σ) :
    Vacant (p.endReg K) τ := by
  obtain ⟨n,he,_⟩ := h
  intro i hi
  unfold endReg at hi
  rw [he.frame i ?_, hk i (by omega)]
  intro hm
  have : i ≤ p.cmd.regs.sup id := Finset.le_sup (f := id) hm
  omega

/-- The second command starts with registers of length at most L plus
the actual number of steps of the first command. -/
def Piece.seq (p q : Piece) : Piece :=
  ⟨.seq p.cmd q.cmd, (1 + q.coeff)*p.coeff + q.coeff,
    (p.budget.scale (1 + (q.coeff : ℝ)) (by positivity)).join q.budget⟩

theorem Piece.Runs.seq (h : p.Runs x σ u τ) (h' : q.Runs x τ v ρ) :
    (p.seq q).Runs x σ (u ++ v) ρ := by
  obtain ⟨n,he,hn⟩ := h
  obtain ⟨m,hg,hm⟩ := h'
  refine ⟨n+m,he.seq hg, fun L hl => ?_⟩
  have ht : Bound (L+n) τ := fun i => (he.length_le i).trans (Nat.add_le_add_right (hl i) _)
  have h₁ := mul_le_mul_of_nonneg_left (hn L hl) (show 0 ≤ 1 + (q.coeff : ℝ) by positivity)
  have h₂ := hm _ ht
  have h₃ := mul_le_mul_of_nonneg_left
    (Budget.soft_add_le (p.budget.scale (1 + (q.coeff : ℝ)) (by positivity)) q.budget x.arg)
      (Nat.cast_nonneg (α := ℝ) x.size)
  rw [Budget.soft_scale] at h₃
  simp only [time,Piece.seq, Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]

theorem Piece.Runs.pre (h : p.Runs x σ [] τ) (h' : q.Runs x τ v ρ) :
    (p.seq q).Runs x σ v ρ := h.seq h'

theorem Piece.Runs.post (h : p.Runs x σ u τ) (h' : q.Runs x τ [] ρ) :
    (p.seq q).Runs x σ u ρ := by simpa using h.seq h'

def Piece.pair (p : Piece) : Piece := { p with cmd := Sampler.pairCmd p.cmd .skip }

theorem Piece.Runs.pair (h : p.Runs x σ u τ) (ρ : Store) :
    p.pair.Runs x (Sampler.paired σ ρ) u (Sampler.paired τ ρ) := by
  obtain ⟨n,he,hn⟩ := h
  refine ⟨n,by simpa [Piece.pair] using Sampler.pairCmd_exec he (Exec.skip (σ := ρ)),
    fun L hl => hn L ?_⟩
  intro i
  simpa [Sampler.paired] using hl (2*i)

/-- A deterministic step bound independent of the starting registers. -/
def Piece.fixed (c : Cmd) (B : Budget) : Piece := ⟨c,0,B⟩

theorem Piece.run_fixed {c : Cmd} {B : Budget} {n : ℕ} (h : Cmd.Runs c σ n τ)
    (ht : (n : ℝ) ≤ B.soft x.arg) : (fixed c B).Runs x σ [] τ := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k,he,fun L _ => ?_⟩
  simp only [time,fixed,Nat.cast_zero,zero_mul,zero_add]
  exact ((Nat.cast_le.mpr hk).trans ht).trans (le_mul_of_one_le_left (B.soft_nonneg _)
    (by exact_mod_cast x.pos))

theorem Piece.measured {c : Cmd} {n : ℕ} (he : Exec c σ u n 0 τ)
    (ht : n ≤ x.steps) : (Piece.mk c 1 Budget.unit).Runs x σ u τ := by
  refine ⟨n,he,fun L _ => ?_⟩
  simp only [time,Nat.cast_one,one_mul,Budget.soft_unit]
  exact ((Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right (Nat.cast_nonneg L))).trans
    (le_add_of_nonneg_right (by positivity))

theorem Piece.Runs.start (he : p.Runs x σ u τ) (L : ℕ) (hl : Bound L σ)
    (hL : (L : ℝ) ≤ 2 * x.arg) :
    ∃ n : ℕ, Exec p.cmd σ u n 0 τ ∧ (n : ℝ) ≤ (p.coeff : ℝ) * x.steps +
      (x.size : ℝ) * (p.budget.join
        (Budget.unit.scale (2 * (p.coeff : ℝ) + 1) (by positivity))).soft x.arg := by
  obtain ⟨n,h,hn⟩ := he
  refine ⟨n,h,(hn L hl).trans ?_⟩
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Budget.soft_add_le _ _ _) (by positivity)))
  rw [Budget.soft_scale,Budget.soft_unit]
  have h1 := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) p.coeff)
  have h2 := le_mul_of_one_le_left (show (0 : ℝ) ≤ (2 * p.coeff + 1) * x.arg by positivity)
    (show (1 : ℝ) ≤ x.size by exact_mod_cast x.pos)
  unfold time
  linarith [Nat.cast_nonneg (α := ℝ) x.arg]

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Cmd Function
noncomputable section
variable {p q : Piece} {x : Work} {σ τ ρ : Store} {u v : List Bool} {K : ℕ}

theorem Vacant.bound (h : Vacant K σ) : ∃ L, Bound L σ ∧ ∀ L', Bound L' σ → L ≤ L' := by
  let f := fun i => (σ i).length
  refine ⟨(Finset.range K).sup f, fun i => ?_, fun L hl => Finset.sup_le (fun i _ => hl i)⟩
  by_cases hi : i < K
  · exact Finset.le_sup (f := f) (Finset.mem_range.mpr hi)
  · rw [h i (by omega)]; simp

theorem Piece.time_mono (p : Piece) (x : Work) {L L' : ℕ} (h : L ≤ L') :
    p.time x L ≤ p.time x L' := by unfold time; gcongr

theorem Piece.from_bound (p : Piece) (x : Work) (h : Vacant K σ)
    (run : ∀ L, Bound L σ → ∃ n : ℕ, Exec p.cmd σ u n 0 τ ∧ (n : ℝ) ≤ p.time x L) :
    p.Runs x σ u τ := by
  obtain ⟨L,hL,hle⟩ := h.bound
  obtain ⟨n,he,hn⟩ := run L hL
  exact ⟨n,he,fun L' hL' => hn.trans (time_mono _ _ (hle L' hL'))⟩

def Piece.linear (c : Cmd) (a : ℕ) : Piece :=
  ⟨c,a,Budget.unit.scale (a+1) (by positivity)⟩

theorem Piece.linear_le (c : Cmd) (a : ℕ) (x : Work) (L : ℕ) :
    (↑(a * (x.steps + L + x.arg) : ℕ) : ℝ) ≤ (linear c a).time x L := by
  simp only [time,linear,Budget.soft_scale,Budget.soft_unit,Nat.cast_add,Nat.cast_mul]
  have h : (1 : ℝ) ≤ x.size := by exact_mod_cast x.pos
  have h' := le_mul_of_one_le_left (show (0 : ℝ) ≤ (a+1) * (x.arg : ℝ) by positivity) h
  linarith [Nat.cast_nonneg (α := ℝ) x.arg]

theorem Piece.run_linear {n : ℕ} {c : Cmd} {a : ℕ} (he : Exec c σ u n 0 τ)
    (ht : ∀ L, Bound L σ → n ≤ a * (x.steps + L + x.arg)) :
    (linear c a).Runs x σ u τ :=
  ⟨n,he,fun L hl => (Nat.cast_le.mpr (ht L hl)).trans (linear_le _ _ _ _)⟩

/-- Put literals and copies of the designated words in the first N
registers, erasing all other registers. -/
def Piece.move (K N : ℕ) (f : ℕ → Prepare.Source) : Piece :=
  let D := K + N + (Finset.range N).sup (fun i => (f i).reg.getD 0) + 1
  let H := (Finset.range N).sup (fun i => (f i).bits.length)
  linear (Prepare.relocate f D (D+N) N) (D*3 + N*(21+9*H))

theorem Piece.move_runs {N : ℕ} {f : ℕ → Prepare.Source} (x : Work)
    (h : Vacant K σ) (hv : ∀ i, i < N → τ i = (f i).read σ) (hz : Vacant N τ) :
    (move K N f).Runs x σ [] τ := by
  let S := Finset.range N
  let a := fun i => (f i).reg.getD 0
  let d := fun i => (f i).bits.length
  let D := K + N + S.sup a + 1
  let H := S.sup d
  let C := D*3 + N*(21+9*H)
  refine from_bound _ _ h ?_
  intro L hl
  let M := x.steps + L + x.arg
  have hM : 1 ≤ M := x.arg_pos.trans (Nat.le_add_left _ _)
  have he : Vacant D σ := fun i hi => h i (by unfold D at hi; omega)
  have hr := Prepare.relocate_runs f D (D+N) M H N σ σ (by unfold D; omega) le_rfl
    (he _ (by omega)) (fun i hi => by
      have mem : i ∈ S := Finset.mem_range.mpr hi
      have ha : a i ≤ S.sup a := Finset.le_sup mem
      exact ⟨ha.trans_lt (by unfold D; omega),Finset.le_sup (f := d) mem⟩)
    (fun i => (hl i).trans (by unfold M; omega)) (fun _ _ => rfl) (fun i _ => he _ (by omega))
  have hr' : Prepare.result f σ σ D N = τ := by
    funext i
    unfold Prepare.result
    split
    · exact (hv _ ‹_›).symm
    · rw [hz i (by omega)]
      split
      · rfl
      · exact he i (by omega)
  rw [hr'] at hr
  obtain ⟨n,hn,hr⟩ := hr
  refine ⟨n,hr,le_trans ?_ (linear_le _ C x L)⟩
  refine Nat.cast_le.mpr (hn.trans ?_)
  change _ ≤ C * M
  unfold C
  conv_rhs => rw [Nat.add_mul,Nat.mul_assoc D,Nat.mul_assoc N]
  refine Nat.add_le_add (Nat.mul_le_mul_left D (by omega)) (Nat.mul_le_mul_left N ?_)
  conv_rhs => rw [Nat.add_mul]
  have := Nat.mul_le_mul_left (9*H) hM
  omega

theorem Piece.Runs.pairRight (h : p.Runs x σ u τ) (ρ : Store) :
    ({ p with cmd := Sampler.pairCmd .skip p.cmd } : Piece).Runs x
      (Sampler.paired ρ σ) u (Sampler.paired ρ τ) := by
  obtain ⟨n,he,hn⟩ := h
  refine ⟨n,by simpa using Sampler.pairCmd_exec (Exec.skip (σ := ρ)) he,fun L hl => hn L ?_⟩
  intro i
  simpa [Sampler.paired, show (2*i+1)%2 ≠ 0 by omega, show (2*i+1)/2 = i by omega]
    using hl (2*i+1)

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Cmd Function
noncomputable section
variable {p q : Piece} {x : Work} {σ τ ρ : Store} {u v : List Bool} {K : ℕ}

def Piece.branch (r : ℕ) (p q : Piece) : Piece :=
  ⟨.branch r .skip p.cmd q.cmd,p.coeff + q.coeff,(p.budget.join q.budget).join Budget.unit⟩

theorem Piece.time_nonneg (p : Piece) (x : Work) (L : ℕ) : 0 ≤ p.time x L :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (p.budget.soft_nonneg _))

theorem Piece.branch_le (r : ℕ) (p q : Piece) (x : Work) (L : ℕ) :
    p.time x L + q.time x L + 1 ≤ (branch r p q).time x L := by
  have h := (add_le_add (p.budget.soft_add_le q.budget x.arg)
    (le_refl (Budget.unit.soft x.arg))).trans (Budget.soft_add_le _ _ _)
  rw [Budget.soft_unit] at h
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) x.size)
  have hm : (1 : ℝ) ≤ x.size * (x.arg : ℝ) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast x.pos) (by exact_mod_cast x.arg_pos)
  simp only [branch,time,Nat.cast_add]
  linarith only [ht,hm]

theorem Piece.branch_runs {r : ℕ} {b : Bool} {bs : List Bool}
    (hr : σ r = b :: bs) (h : (if b then q else p).Runs x σ u τ) :
    (branch r p q).Runs x σ u τ := by
  obtain ⟨n,he,hn⟩ := h
  refine ⟨n+1,.branch ?_,fun L hl => ?_⟩
  · rw [hr]; cases b <;> exact he
  · rw [Nat.cast_add,Nat.cast_one]
    refine le_trans (add_le_add ((hn L hl).trans ?_) le_rfl) (branch_le _ _ _ _ _)
    split
    · exact le_add_of_nonneg_left (time_nonneg _ _ _)
    · exact le_add_of_nonneg_right (time_nonneg _ _ _)

def Piece.pop (r : ℕ) := fixed (.pop r) Budget.unit

theorem Piece.pop_runs (x : Work) {r : ℕ} {b : Bool} {bs : List Bool} (hr : σ r = b::bs) :
    (pop r).Runs x σ [] (update σ r bs) := by
  refine run_fixed (n := 1) (Cmd.Runs.pop.congr (by rw [hr]; rfl)) ?_
  rw [Budget.soft_unit]; exact_mod_cast x.arg_pos

/-- Consume the selector's unary index and execute the corresponding
continuation. All bits thereafter belong to that continuation. -/
def Piece.unary (r : ℕ) : {N : ℕ} → (Fin N → Piece) → Piece
  | 0, _ => fixed .skip Budget.unit
  | _+1, f => branch r ((pop r).seq (f 0)) ((pop r).seq (unary r (fun k => f k.succ)))

theorem Piece.unary_runs {r N : ℕ} (f : Fin N → Piece) (k : Fin N)
    (hr : σ r = Choice.unary k.val) (h : (f k).Runs x (update σ r []) u τ) :
    (unary r f).Runs x σ u τ := by
  induction N generalizing σ with
  | zero => exact Fin.elim0 k
  | succ N ih =>
    rw [unary]
    cases k using Fin.cases with
    | zero =>
      change σ r = false :: [] at hr
      refine branch_runs hr ?_
      exact (pop_runs x hr).pre h
    | succ i =>
      rw [Fin.val_succ, Choice.unary_succ] at hr
      refine branch_runs hr ?_
      refine (pop_runs x hr).pre (ih (fun k => f k.succ) i (update_self _ _ _) ?_)
      rwa [update_idem]

/-- A sign in register r k is set precisely when the height index is ≤ k. -/
def Piece.byHeight (r : ℕ → ℕ) (f : ℕ → Piece) : ℕ → Piece
  | 0 => f 0
  | n+1 => branch (r n) (f (n+1)) (byHeight r f n)

theorem Piece.height_runs {r : ℕ → ℕ} {f : ℕ → Piece} {h N : ℕ} (hle : h ≤ N)
    (hr : ∀ k, k < N → ∃ w, σ (r k) = decide (h ≤ k) :: w)
    (he : (f h).Runs x σ u τ) : (byHeight r f N).Runs x σ u τ := by
  induction N with
  | zero => rw [byHeight,← Nat.eq_zero_of_le_zero hle]; exact he
  | succ n ih =>
    obtain ⟨w,hw⟩ := hr n (by omega)
    rw [byHeight]
    refine branch_runs hw ?_
    by_cases h' : h ≤ n
    · simp only [h',decide_true,ite_true]
      exact ih h' fun k hk => hr k (by omega)
    · simp only [h',decide_false,Bool.false_eq_true,ite_false]
      rwa [← show h = n+1 by omega]

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Cmd Function
noncomputable section
variable {p q : Piece} {x : Work} {σ τ ρ : Store} {u v : List Bool} {K : ℕ}

open WidthCost Sampler

def both (f g : ℕ → Prepare.Source) (i : ℕ) :=
  if i % 2 = 0 then f (i/2) else g (i/2)

def source (j : ℕ) : Prepare.Source := ⟨[],some j⟩

theorem both_read (f g : ℕ → Prepare.Source) (σ : Store) :
    (fun i => (both f g i).read σ) =
      paired (fun i => (f i).read σ) (fun i => (g i).read σ) := by
  funext i
  unfold paired both
  split <;> rfl

theorem pair_even (a b : Store) (i : ℕ) : paired a b (2*i) = a i := by simp [paired]

theorem pair_odd (a b : Store) (i : ℕ) : paired a b (2*i+1) = b i := by
  simp [paired,show (2*i+1)/2 = i by omega]

theorem Vacant.both {J : ℕ} (h : Vacant K σ) (h' : Vacant J τ) :
    Vacant (2*(K+J)) (paired σ τ) := by
  intro i hi
  unfold paired
  split
  · exact h _ (by omega)
  · exact h' _ (by omega)

theorem Vacant.update_zero (h : Vacant K σ) : Vacant K (update σ 0 []) := by
  intro i hi
  by_cases e : i = 0
  · simp [e]
  · rw [update_of_ne e,h _ hi]

theorem mode_vacant {m : ℕ} (y : Point m) : Vacant m (frame (ys y)) :=
  fun _ hi => frame_ge (by rw [length_ys]; exact hi)

/-- Keep the mode in a separate bank during preparation. -/
def double (m : ℕ) := Piece.move m (2*(m+m)) (both source source)

theorem double_runs {m : ℕ} (x : Work) (y : Point m) :
    (double m).Runs x (frame (ys y)) [] (paired (frame (ys y)) (frame (ys y))) := by
  refine Piece.move_runs x (mode_vacant y) (fun i _ => ?_) ((mode_vacant y).both (mode_vacant y))
  exact (congrFun (both_read source source (frame (ys y))) i).symm

variable {N m : ℕ}

def rawSource (reg : Fin N → ℕ) (r : ℕ) : Prepare.Source :=
  if r < 3 then (if r = 1 then ⟨[true],none⟩ else Prepare.blank)
  else if r < Choice.baseReg N then ⟨intBits (Choice.seed r),none⟩
  else if h : r-Choice.baseReg N < N then source (2*reg ⟨r-Choice.baseReg N,h⟩)
  else Prepare.blank

theorem rawSource_read {reg a : Fin N → ℕ} (h : ∀ k, σ (reg k) = intBits (a k)) :
    (fun r => (rawSource reg r).read (paired σ ρ)) = Choice.raw a := by
  funext r
  unfold rawSource Choice.raw
  split_ifs <;> first | rfl | simp only [Prepare.Source.read,source,List.nil_append,
    Option.elim_some,Option.elim_none,List.append_nil,pair_even,h]

/-- The selector may overwrite all its input. The copy contains the selected
weight used below to read off the height, as well as the mode. -/
def archive (y : Point m) (a : Fin N → ℕ) := paired (frame (ys y)) (Choice.raw a)

def selectCap (m N : ℕ) := 2 * (Choice.scratch N + 2*(m + Choice.scratch N))

def loadTable (m K : ℕ) (reg : Fin N → ℕ) : Piece :=
  Piece.move K (selectCap m N)
    (both (rawSource reg) (both (fun i => source (2*i+1)) (rawSource reg)))

theorem loadTable_runs (x : Work) (y : Point m) {reg a : Fin N → ℕ}
    (h : ∀ k, σ (reg k) = intBits (a k)) (hk : Vacant K (paired σ (frame (ys y)))) :
    (loadTable m K reg).Runs x (paired σ (frame (ys y))) []
      (paired (Choice.raw a) (archive y a)) := by
  have hz : Vacant (Choice.scratch N) (Choice.raw a) := Choice.raw_empty a
  refine Piece.move_runs x hk ?_ (hz.both ((mode_vacant y).both hz))
  have hm : (fun i => (source (2*i+1)).read (paired σ (frame (ys y)))) = frame (ys y) :=
    funext fun i => pair_odd _ _ _
  have he := both_read (rawSource reg) (both (fun i => source (2*i+1)) (rawSource reg))
    (paired σ (frame (ys y)))
  rw [both_read (fun i => source (2*i+1)) (rawSource reg), rawSource_read h, hm] at he
  exact fun i _ => (congrFun he i).symm

def selectTable (N : ℕ) := (Piece.mk (Choice.chooseCmd (labelCode N)) 1 Budget.unit).pair

theorem selectTable_runs (x : Work) (y : Point m) {a : Fin N → ℕ}
    (ha : 0 < Choice.total a) {z} (h : (Choice.actual a (labelCode N)).leaf u = some z)
    (ht : z.steps ≤ x.steps) :
    ∃ ρ, (selectTable N).Runs x (paired (Choice.raw a) (archive y a)) u (paired ρ (archive y a)) ∧
      ρ 0 = Choice.unary z.output.val := by
  obtain ⟨ρ,he,ho⟩ := Cmd.leaf_iff.mp h
  have hz : z.proposals = 0 := by
    cases e : (Choice.model a (labelCode N)).leaf u with
    | none => rw [Choice.choose_none _ _ ha e] at h; contradiction
    | some t =>
      obtain ⟨v,hv,_,hzero,_⟩ := Choice.choose_exec _ _ e
      exact Option.some.inj (h.symm.trans hv) ▸ hzero
  rw [hz] at he
  exact ⟨ρ,(Piece.measured he ht).pair _,ho⟩

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Cmd WidthCost
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool}

/-- A constant affine change in the input to a fixed soft budget. -/
def stretch (B : Budget) (K C D : ℕ) : Budget := (soft_linear B K (C+D)).choose

theorem stretch_le (B : Budget) (K C D : ℕ) {n L : ℕ} (hL : 1 ≤ L)
    (h : n ≤ C * L + D) : (K : ℝ) * B.soft n ≤ (stretch B K C D).soft L := by
  refine le_trans ?_ ((soft_linear B K (C+D)).choose_spec L hL)
  refine mul_le_mul_of_nonneg_left (B.soft_mono ?_) (by positivity)
  rw [Nat.add_mul]
  have := Nat.mul_le_mul_left D hL
  omega

abbrev Index (π : Params) (J d : ℕ) := Fin (Fintype.card (Mixture.Form.Comp' J d π.b₀ π.r₀))

def column {J d : ℕ} (k : Index π J d) : Mixture.Form.Comp' J d π.b₀ π.r₀ :=
  (Fintype.equivFin _).symm k

def regs (T : FanFamily A) (w : RatWeights m) (π : Params) (G : Fan F)
    (k : Index π G.count F.dim) := Mixture.Prep.outReg G w T.entry π (column k)

def makeTable (T : FanFamily A) (w : RatWeights m) (π : Params) (G : Fan F) (B : Budget) :=
  Piece.fixed (Mixture.Prep.prepCmd G w T.entry π (Corner.cornerProgram T w)) B

abbrev tableW (W : Widths G) (π : Params) (oracle : Corner W → IntervalResult) :=
  Padded.weights (setup W π) (headNum W π oracle)

open Mixture.Prep in
theorem supply (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) :
    ∃ B : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y) (x : Work), inputLength b ≤ x.arg →
      let G := T.fan F
      let a := tableW (T.widths w.toReal F y) π (RefinedStage.oracle T w π F hy)
      ∃ τ, (makeTable T w π G B).Runs x (frame (ys y)) [] τ ∧
        ∀ k, τ (regs T w π G k) = intBits (a k) := by
  obtain ⟨deg,B,B₁,Bf,C,hprep⟩ := family_prep_machine T w π
  let N := columns π T.labels m
  let V := vMax π m
  let D := (B₁.join (stretch B (N * V^deg) 1 V)).join
    (stretch Bf 1 C (π.P + 9 + T.labels))
  refine ⟨D, ?_⟩
  intro b F y hy x hx G a
  obtain ⟨n,τ,he,hn,hout⟩ := hprep F hy
  refine ⟨τ,Piece.run_fixed he (hn.trans ?_),fun k => hout (column k)⟩
  have hN : NU G π ≤ N := by
    refine le_trans ?_ (columns_le T F (T.widths w.toReal F y) hb)
    unfold Padded.Column Mixture.Form.Comp'
    rw [Fintype.card_sum]
    exact Nat.le_add_right _ _
  have hV : vMax π F.dim ≤ V := Nat.add_le_add_left
    (Nat.mul_le_mul_right _ F.dim_le) _
  refine le_trans (add_le_add (le_trans (add_le_add (B₁.soft_mono hx) ?_)
    (Budget.soft_add_le _ _ _)) ?_) (Budget.soft_add_le _ _ _)
  · have hl : inputLength b + vMax π F.dim ≤ 1 * x.arg + V := by omega
    refine le_trans ?_ (stretch_le B (N*V^deg) 1 V x.arg_pos hl)
    rw [← mul_assoc, Nat.cast_mul, Nat.cast_pow]
    have hn' : NU (T.fan F) π ≤ N := hN
    have := B.soft_nonneg (inputLength b + vMax π F.dim)
    gcongr
  · have hl : C * inputLength b + π.P + 9 + T.labels ≤ C*x.arg + (π.P+9+T.labels) := by
      have := Nat.mul_le_mul_left C hx
      omega
    simpa only [Nat.cast_one, one_mul] using stretch_le Bf 1 C (π.P+9+T.labels) x.arg_pos hl

def first (T : FanFamily A) (w : RatWeights m) (π : Params) (G : Fan F) (B : Budget) : Piece :=
  let p := (double m).seq (makeTable T w π G B).pair
  let q := loadTable m (p.endReg m) (regs T w π G)
  p.seq (q.seq (selectTable (Fintype.card (Mixture.Form.Comp' G.count F.dim π.b₀ π.r₀))))

theorem first_runs (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) :
    ∃ B : Budget, ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y) (x : Work), inputLength b ≤ x.arg →
      let G := T.fan F
      let W := T.widths w.toReal F y
      let O := RefinedStage.oracle T w π F hy
      let a := tableW W π O
      ∀ {u z}, (Padded.select (setup W π) (headNum W π O)).leaf u = some z → z.steps ≤ x.steps →
      ∃ (k : Index π G.count F.dim) (ρ : Store),
        (first T w π G B).Runs x (frame (ys y)) u (Sampler.paired ρ (archive y a)) ∧
        ρ 0 = Choice.unary k.val ∧ Mixture.Form.back (setup W π) (column k) = some z.output := by
  obtain ⟨B,hB⟩ := supply T w π hb
  obtain ⟨_,_,hS⟩ := RefinedStage.oracle_spec T w π
  refine ⟨B,?_⟩
  intro b F y hy x hx G W O a u z hz ht
  obtain ⟨v,hv,hk,hsteps,_⟩ := Padded.select_leaf hz
  obtain ⟨τ,he,hw⟩ := hB F hy x hx
  have h₁ := (double_runs x y).pre (he.pair (frame (ys y)))
  have h₂ := loadTable_runs x y hw (h₁.vacant (mode_vacant y))
  have ha : 0 < Choice.total a :=
    Padded.total_pos (cw_pos hy (T.envelope F hy).1 (T.pattern F) (hS F hy) hb)
  obtain ⟨ρ,h₃,hout⟩ := selectTable_runs x y ha hv (hsteps ▸ ht)
  exact ⟨v.output,ρ,h₁.pre (h₂.pre h₃),hout,hk⟩

end
end EntropyFiber.Refined

namespace EntropyFiber.Refined
open Head Mixture.Link Cmd WidthCost
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool}

open Mixture.Form

def unaryBlocks {d : ℕ} (t : Point d) := ((List.ofFn t).flatMap Choice.unary).reverse

def fixedBlocks {d : ℕ} (t : Point d) : Piece :=
  Piece.linear (RefinedTail.put 0 (unaryBlocks t)) (unaryBlocks t).length

theorem fixedBlocks_runs {d : ℕ} (t : Point d) (x : Work) :
    (fixedBlocks t).Runs x (fun _ => []) [] (Choice.bank (unaryBlocks t) []) := by
  obtain ⟨n,hn,he⟩ := RefinedTail.put_runs 0 (unaryBlocks t) (fun _ => [])
  rw [List.append_nil, show Function.update (fun _ => []) 0 (unaryBlocks t) =
    Choice.bank (unaryBlocks t) [] by
      funext i; by_cases h : i = 0 <;> simp [Choice.bank,h]] at he
  exact Piece.run_linear he (fun L _ => hn.trans (Nat.le_mul_of_pos_right _
    (x.arg_pos.trans (Nat.le_add_left _ _))))

def tailBlocks (b₀ d : ℕ) (hb : 0 < b₀) (i : Fin d) : Piece :=
  let h := RefinedTail.tail_exists b₀ d hb
  Piece.linear (h.choose_spec.choose i) h.choose

theorem tailBlocks_runs {b₀ d : ℕ} (hb : 0 < b₀) (i : Fin d) {t : Trace (Point d)}
    (h : (Mixture.seq (Mixture.Setup.axisAct b₀ i.val) d 0).leaf u = some t)
    (hs : t.steps ≤ x.steps) (ht : 1 + ∑ k, t.output k ≤ x.size) :
    (tailBlocks b₀ d hb i).Runs x (fun _ => []) u (Choice.bank (unaryBlocks t.output) []) := by
  obtain ⟨n,he,hn⟩ := (RefinedTail.tail_exists b₀ d hb).choose_spec.choose_spec i u t h
  refine Piece.run_linear he fun L _ => hn.trans (Nat.mul_le_mul_left _ ?_)
  unfold Work.arg
  omega

def makeBlocks {J d : ℕ} (hb : 0 < π.b₀) : Comp' J d π.b₀ π.r₀ → Piece
  | .inl a => fixedBlocks (fun i => (a.2.1 i : ℕ))
  | .inr ji => tailBlocks π.b₀ d hb ji.2

theorem makeBlocks_runs (hb : 0 < π.b₀) {c : (setup W π).Comp}
    (a : Comp' G.count F.dim π.b₀ π.r₀) (ha : back (setup W π) a = some c)
    {t : Trace (Point F.dim)} (h : ((setup W π).compRunM c).leaf u = some t)
    (hs : t.steps ≤ x.steps) (ht : 1 + ∑ k, t.output k ≤ x.size) :
    (makeBlocks (π := π) hb a).Runs x (fun _ => []) u (Choice.bank (unaryBlocks t.output) []) := by
  cases a with
  | inl a =>
    rw [back] at ha
    split at ha
    · cases ha
      simp only [Mixture.Setup.compRunM,Mixture.pureRun] at h
      split at h
      · subst u; cases h; exact fixedBlocks_runs _ x
      · contradiction
    · contradiction
  | inr ji =>
    cases ha
    exact tailBlocks_runs hb ji.2 h hs ht

def decode (d : ℕ) : Piece :=
  ⟨Sampler.decodeCmd d,0,Budget.unit.scale (12*(d : ℝ)+23) (by positivity)⟩

theorem decode_runs {d : ℕ} (t : Point d) (ρ : Store) (ht : 1 + ∑ i, t i ≤ x.size) :
    (decode d).Runs x (Sampler.paired ρ (Choice.bank (unaryBlocks t) [])) []
      (Sampler.paired ρ (Sampler.Decode.result (List.ofFn t))) := by
  obtain ⟨n,hn,he⟩ := Sampler.decodeCmd_runs t ρ
  refine ⟨n,he,fun L _ => ?_⟩
  have h₁ := hn.trans (Sampler.decode_cost_bound (le_refl d) _)
  have h₂ : 1 + ∑ i, t i ≤ x.arg := ht.trans (Nat.le_add_left _ _)
  have h₃ := Nat.mul_le_mul_right (12*d+23) (Nat.mul_le_mul ht h₂)
  rw [sq] at h₁
  simp only [Piece.time,decode,Nat.cast_zero,zero_mul,zero_add,Budget.soft_scale,Budget.soft_unit]
  refine (Nat.cast_le (α := ℝ) |>.mpr (h₁.trans h₃)).trans_eq ?_
  push_cast
  ring

end
end EntropyFiber.Refined

/-! ## Read the selected weight and decode the block indices -/
namespace EntropyFiber.Refined
open Head Mixture.Link Cmd WidthCost
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {oracle : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool}

def baseVals (y : Point m) (a : ℕ) := ys y ++ [(a : ℤ)]

def blockVals {d : ℕ} (t : Point d) := List.ofFn (fun i => (t i : ℤ))

def vals {d : ℕ} (y : Point m) (a : ℕ) (t : Point d) := baseVals y a ++ blockVals t

theorem base_length (y : Point m) (a : ℕ) : (baseVals y a).length = m+1 := by
  simp [baseVals,length_ys]

theorem vals_length {d : ℕ} (y : Point m) (a : ℕ) (t : Point d) :
    (vals y a t).length = m+1+d := by simp [vals,base_length,blockVals]

theorem weight_at (y : Point m) (a : ℕ) : get (baseVals y a) m = (a : ℤ) := by
  simpa [baseVals,length_ys] using get_append_right (ys y) [] (a : ℤ)

theorem block_at {d : ℕ} (y : Point m) (a : ℕ) (t : Point d) (i : Fin d) :
    get (vals y a t) (m+1+i.val) = (t i : ℤ) := by
  rw [vals, ← base_length y a, Sampler.get_shift]
  exact Sampler.get_ofFn _ i

def keepColumn {N : ℕ} (m K : ℕ) (k : Fin N) : Piece :=
  Piece.move K (2*(m+1+0))
    (both (fun i => if i < m then source (2*(2*i)+1)
      else source (2*(2*(Choice.baseReg N + k.val)+1)+1)) (fun _ => Prepare.blank))

theorem keepColumn_runs {K N : ℕ} {a : Fin N → ℕ} (k : Fin N) (x : Work) (y : Point m)
    (h : Vacant K (Function.update (Sampler.paired σ (archive y a)) 0 [])) :
    (keepColumn m K k).Runs x (Function.update (Sampler.paired σ (archive y a)) 0 []) []
      (Sampler.paired (frame (baseVals y (a k))) (fun _ => [])) := by
  have hv : Vacant (m+1) (frame (baseVals y (a k))) :=
    fun _ hi => frame_ge (by rw [base_length]; exact hi)
  refine Piece.move_runs x h ?_ (hv.both (J := 0) (fun _ _ => rfl))
  intro i hi
  by_cases he : i % 2 = 0
  · obtain ⟨r,rfl⟩ : ∃ r, i = 2*r := ⟨i/2,by omega⟩
    rw [pair_even,frame_lt (by rw [base_length]; omega)]
    simp only [both, Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    split
    · rename_i hr
      rw [baseVals,get_append (by rw [length_ys]; exact hr)]
      simp only [source,Prepare.Source.read,List.nil_append,Option.elim_some,
        Function.update_of_ne (by omega : 2*(2*r)+1 ≠ 0),pair_odd,archive,pair_even,
        frame_lt (by rw [length_ys]; exact hr : r < (ys y).length)]
    · have heq : r = m := by omega
      subst r
      simp only [source,Prepare.Source.read,List.nil_append,Option.elim_some,weight_at,
        Function.update_of_ne (by omega : 2*(2*(Choice.baseReg N+k.val)+1)+1 ≠ 0),
        pair_odd,archive,Choice.raw_weight]
  · simp only [Sampler.paired,both,he,ite_false]; rfl

def collect (m d K : ℕ) := Piece.move K (m+1+d) fun i =>
  if i < m+1 then source (2*i) else source (2*(3+(i-(m+1)))+1)

theorem collect_runs {d K : ℕ} (x : Work) (y : Point m) (a : ℕ) (t : Point d)
    (h : Vacant K (Sampler.paired (frame (baseVals y a)) (Sampler.Decode.result (List.ofFn t)))) :
    (collect m d K).Runs x
      (Sampler.paired (frame (baseVals y a)) (Sampler.Decode.result (List.ofFn t))) []
      (frame (vals y a t)) := by
  refine Piece.move_runs x h ?_ (fun i hi => frame_ge (by rw [vals_length]; exact hi))
  intro i hi
  rw [frame_lt (by rw [vals_length]; exact hi)]
  split
  · rename_i h₁
    have hi' : i < (baseVals y a).length := by rw [base_length]; exact h₁
    rw [vals,get_append hi']
    simp [source,Prepare.Source.read,pair_even,frame_lt hi']
  · let j : Fin d := ⟨i-(m+1), by omega⟩
    have hi' : i = m+1+j.val := by change i = m+1+(i-(m+1)); omega
    simp only [Prepare.Source.read,source,Option.elim_some,List.nil_append]
    rw [Sampler.decodeCmd_get t _ j]
    exact congrArg intBits (hi'.symm ▸ block_at y a t j)

def readBlocks {J d : ℕ} (m K : ℕ) (hb : 0 < π.b₀) (k : Index π J d) :=
  let p := makeBlocks hb (column k)
  let q := (keepColumn m K k).seq
    ({p with cmd := Sampler.pairCmd .skip p.cmd} : Piece)
  let r := q.seq (decode d)
  r.seq (collect m d (r.endReg K))

theorem readBlocks_runs {K : ℕ} (hb : 0 < π.b₀) (y : Point m)
    (k : Index π G.count F.dim) {c : (setup W π).Comp}
    (hc : Mixture.Form.back (setup W π) (column k) = some c)
    {t : Trace (Point F.dim)} (h : ((setup W π).compRunM c).leaf u = some t)
    (hs : t.steps ≤ x.steps) (ht : 1 + ∑ i, t.output i ≤ x.size)
    {a : Index π G.count F.dim → ℕ}
    (hi : Vacant K (Function.update (Sampler.paired σ (archive y a)) 0 [])) :
    (readBlocks m K hb k).Runs x (Function.update (Sampler.paired σ (archive y a)) 0 []) u
      (frame (vals y (a k) t.output)) := by
  have h₁ := keepColumn_runs k x y hi
  have h₂ := makeBlocks_runs hb (column k) hc h hs ht
  have h₃ := (h₁.pre (h₂.pairRight _)).post (decode_runs t.output _ ht)
  exact h₃.post (collect_runs x y (a k) t.output (h₃.vacant hi))

end
end EntropyFiber.Refined

/-! ## Shortened widths, block coordinates and integer height comparisons -/
namespace EntropyFiber.Refined.Load
open Head Mixture.Link Mixture.Form Cmd WidthCost
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b}
  (G : Fan F) (w : RatWeights m) (D : ℕ) (π : Params)
  (v : Comp' G.count F.dim π.b₀ π.r₀)

def label {J d b r : ℕ} : Comp' J d b r → Fin J
  | .inl u => u.1
  | .inr ji => ji.1

def tag (σ : Mixture.Setup) : σ.Comp → Comp' σ.J σ.d σ.b₀ σ.r₀
  | .inl x => .inl (emb σ x)
  | .inr ji => .inr ji

theorem back_unique {σ : Mixture.Setup} {c : σ.Comp} {a : Comp' σ.J σ.d σ.b₀ σ.r₀}
    (ha : back σ a = some c) : a = tag σ c := by
  cases a with
  | inl a =>
    rw [back] at ha
    split at ha
    · cases ha; rfl
    · contradiction
  | inr ji => cases ha; rfl

def r {J d b z : ℕ} : Comp' J d b z → ℕ
  | .inl _ => z
  | .inr _ => 0

def scale {J d b z : ℕ} : Comp' J d b z → ℕ
  | .inl a => 2 ^ (d*z) * 2 ^ (d*b - ∑ i, (a.2.1 i : ℕ))
  | .inr _ => 0

def widthE (i : Fin F.dim) : Expr :=
  .gap (Mixture.Prep.nE G w D (label v) i) (.const ((2 ^ r v : ℕ) : ℤ))

def minE (e : Expr) (r : ℕ) : Expr :=
  let c := Expr.const ((2 ^ r : ℕ) : ℤ)
  .sel (.sub e c) e c

def blockE (i : Fin F.dim) : Expr :=
  match v with
  | .inl a => .add (.mul (minE (Mixture.Prep.nE G w D a.1 i) π.r₀)
      (.const (a.2.1 i : ℕ))) (.const (a.2.2 i : ℕ))
  | .inr _ => .var (m+1+i.val)

/-- Compare the actual integer weight against the weight with numerator k+1.
In particular the computation never divides by a small height. -/
def flagE (k : ℕ) : Expr :=
  .sub (.var m) (.mul (.const (((k+1) * scale v : ℕ) : ℤ))
    (prodE (List.ofFn (widthE G w D π v))))

def expr (k : ℕ) : Expr :=
  if h : k < F.dim then widthE G w D π v ⟨k,h⟩
  else if h' : k - F.dim < F.dim then blockE G w D π v ⟨k-F.dim,h'⟩
  else flagE G w D π v (k-2*F.dim)

def heightMax (π : Params) := 2^(π.P+1)

def es := List.ofFn fun k : Fin (2*F.dim + heightMax π) => expr G w D π v k.val

theorem width_vars (i : Fin F.dim) : (widthE G w D π v i).Vars (m+1+F.dim) :=
  ⟨Expr.vars_mono (by omega : m ≤ m+1+F.dim) _ (Mixture.Prep.nE_vars _ _ _ _ _),trivial⟩

theorem block_vars (i : Fin F.dim) : (blockE G w D π v i).Vars (m+1+F.dim) := by
  cases v with
  | inl a =>
    have h := Expr.vars_mono (by omega : m ≤ m+1+F.dim) _ (Mixture.Prep.nE_vars G w D a.1 i)
    exact ⟨⟨⟨⟨h,trivial⟩,h,trivial⟩,trivial⟩,trivial⟩
  | inr _ => change m+1+i.val < _; omega

theorem flag_vars (k : ℕ) : (flagE G w D π v k).Vars (m+1+F.dim) := by
  refine ⟨(by show m < m+1+F.dim; omega),trivial,prodE_vars ?_⟩
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact width_vars G w D π v i

theorem es_vars : ∀ e ∈ es G w D π v, e.Vars (m+1+F.dim) := by
  intro e he
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
  unfold expr
  split
  · exact width_vars _ _ _ _ _ _
  split
  · exact block_vars _ _ _ _ _ _
  · exact flag_vars _ _ _ _ _ _

theorem min_val (e : Expr) (vs : List ℤ) (n r : ℕ) (h : e.val vs = ((2 ^ n : ℕ) : ℤ)) :
    (minE e r).val vs = ((2 ^ min n r : ℕ) : ℤ) := by
  simp only [minE,Expr.val,h,sub_neg]
  rcases le_total n r with hle|hle
  · rw [min_eq_left hle]
    have hh : ((2 ^ n : ℕ) : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.two_pos hle
    split <;> omega
  · rw [min_eq_right hle]
    have hh : ((2 ^ r : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right Nat.two_pos hle
    rw [ite_eq_right (not_lt.mpr hh)]

variable {G w π} {T : FanFamily A} {y : Point m}
  (hy : IsMode A w.toReal b y)

include hy in
theorem orig (T : FanFamily A) (F : Face A b) (a : ℕ) (t : Point F.dim)
    (j : Fin (T.fan F).count) (i : Fin F.dim) :
    (Mixture.Prep.nE (T.fan F) w T.entry j i).val (vals y a t) =
      (((T.widths w.toReal F y).n j i : ℕ) : ℤ) := by
  unfold vals baseVals
  rw [List.append_assoc,Expr.val_append _ _ (by rw [length_ys]; exact Mixture.Prep.nE_vars _ _ _ _ _)]
  exact Mixture.Prep.nE_val (T.fan F) T.entry hy j i

include hy in
theorem width_val (T : FanFamily A) (F : Face A b) (π : Params)
    (v : Comp' (T.fan F).count F.dim π.b₀ π.r₀) (a : ℕ) (t : Point F.dim) (i : Fin F.dim) :
    (widthE (T.fan F) w T.entry π v i).val (vals y a t) =
      ((2 ^ ((T.widths w.toReal F y).exponent (label v) i - r v) : ℕ) : ℤ) := by
  rw [widthE,Expr.val,orig hy T F,Expr.val,Widths.n,
    Mixture.Prep.len_two_pow,Mixture.Prep.len_two_pow,Nat.add_sub_add_right]
  push_cast
  rfl


variable {W : Widths G} {O : Corner W → IntervalResult}

def index (W : Widths G) (π : Params) (O : Corner W → IntervalResult) :
    (setup W π).Comp → ℕ
  | .inl x => headNum W π O x
  | .inr _ => heightMax π

theorem index_le {B : Budget} {deg : ℕ} (hs : ∀ c, CornerSpec w.toReal y B deg c (O c))
    (c : (setup W π).Comp) : index W π O c ≤ heightMax π := by
  cases c with
  | inl x => exact headNum_le hs x
  | inr _ => exact le_rfl

theorem column_weight (k : Index π G.count F.dim) {c : (setup W π).Comp}
    (hk : back (setup W π) (column k) = some c) :
    tableW W π O k = 2 ^ (F.dim * π.r₀) * (setup W π).wt (headNum W π O) c := by
  unfold tableW Padded.weights
  change _ * (back (setup W π) (column k)).elim _ _ = _
  rw [hk]; rfl

theorem label_eq (o : Draw W π) :
    label (tag (setup W π) o.1) = (probe W π O o).j := by
  rcases o with ⟨x | ⟨j,i⟩,t⟩ <;> rfl

include hy in
theorem short_val (T : FanFamily A) (F : Face A b) (π : Params)
    (O : Corner (T.widths w.toReal F y) → IntervalResult)
    (o : Draw (T.widths w.toReal F y) π) (a : ℕ) (i : Fin F.dim) :
    let W := T.widths w.toReal F y
    let d := probe W π O o
    (widthE (T.fan F) w T.entry π (tag (setup W π) o.1) i).val (vals y a o.2) =
      (d.widths.n d.j i : ℤ) := by
  intro W d
  rw [width_val hy T F]
  rcases o with ⟨x | ⟨j,h⟩,t⟩ <;> rfl

include hy in
theorem block_val (T : FanFamily A) (F : Face A b) (π : Params)
    (O : Corner (T.widths w.toReal F y) → IntervalResult)
    (o : Draw (T.widths w.toReal F y) π) (a : ℕ) (i : Fin F.dim) :
    let W := T.widths w.toReal F y
    (blockE (T.fan F) w T.entry π (tag (setup W π) o.1) i).val (vals y a o.2) =
      ((probe W π O o).t i : ℤ) := by
  intro W
  rcases o with ⟨x | ⟨j,h⟩,t⟩
  · simp only [tag,blockE,emb,Expr.val,probe,Box.block]
    rw [min_val _ _ (W.exponent x.1 i) _ (orig hy T F a t x.1 i)]
    push_cast
    rfl
  · exact block_at y a t i

theorem flag_form (σ : Mixture.Setup) (num : σ.HIdx → ℕ) (c : σ.Comp)
    (k : ℕ) (hk : k < 2^(σ.P+1)) :
    2 ^ (σ.d * σ.r₀) * σ.wt num c <
      ((k+1) * scale (tag σ c)) * ∏ i,
        2 ^ (σ.e (label (tag σ c)) i - r (tag σ c)) ↔
      (match c with | .inl z => num z | .inr _ => 2^(σ.P+1)) ≤ k := by
  cases c with
  | inl z =>
    let f := 2^(σ.d*σ.r₀) * 2^(σ.d*σ.b₀ - σ.hK z) * σ.free z.1
    have hf : 0 < f := Nat.mul_pos (by positivity) (σ.free_pos _)
    change 2^(σ.d*σ.r₀) * (2^(σ.d*σ.b₀ - σ.hK z) * num z * σ.free z.1) <
      (k+1) * (2^(σ.d*σ.r₀) * 2^(σ.d*σ.b₀ - σ.hK z)) * σ.free z.1 ↔ num z ≤ k
    rw [show 2^(σ.d*σ.r₀) * (2^(σ.d*σ.b₀ - σ.hK z) * num z * σ.free z.1) = num z * f by
      unfold f; ring, Nat.mul_assoc (k+1),Nat.mul_lt_mul_right hf]
    omega
  | inr ji =>
    simp [tag,scale,hk.not_ge]

include hy in
theorem flag_val (T : FanFamily A) (F : Face A b) (π : Params)
    (O : Corner (T.widths w.toReal F y) → IntervalResult)
    (o : Draw (T.widths w.toReal F y) π) (a : ℕ)
    (ha : a = 2 ^ (F.dim * π.r₀) * (setup (T.widths w.toReal F y) π).wt
      (headNum (T.widths w.toReal F y) π O) o.1) (k : ℕ) (hk : k < heightMax π) :
    let W := T.widths w.toReal F y
    (flagE (T.fan F) w T.entry π (tag (setup W π) o.1) k).val (vals y a o.2) < 0 ↔
      index W π O o.1 ≤ k := by
  intro W
  have he : get (vals y a o.2) m = (a : ℤ) := by
    rw [vals,get_append (by rw [base_length]; omega),weight_at]
  simp only [flagE, Expr.val, he, sub_neg, prodE_val, List.map_ofFn,
    Function.comp_def, width_val hy T F, List.prod_ofFn]
  rw [ha]
  norm_cast
  have hh := flag_form (setup W π) (headNum W π O) o.1 k hk
  rcases o with ⟨z | ji,t⟩ <;> exact hh

end
end EntropyFiber.Refined.Load

namespace EntropyFiber.Refined.Load
open Head Mixture.Link Mixture.Form Cmd WidthCost
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b}
  (G : Fan F) (w : RatWeights m) (D : ℕ) (π : Params)
  (v : Comp' G.count F.dim π.b₀ π.r₀)

def outReg (i : ℕ) := (outputs (es G w D π v) (m+1+F.dim)).getD i 0

def calcPiece (C : ℕ) : Piece :=
  Piece.fixed (program (es G w D π v) (m+1+F.dim))
    (stretch (Mixture.Prep.program_spec' _ _ (es_vars G w D π v)).choose 1 (C+1) 0)

variable {G w D π v} {x : Work} {y : Point m} {a C : ℕ}

theorem weight_size {J : ℕ} (z : Fin J → ℕ) (k : Fin J) :
    len (z k : ℤ) ≤ Choice.len z + 1 := by
  have h : z k ≤ Choice.total z :=
    Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hs := Choice.size_le_of (W := z) (q := 0) (x := z k) (by simpa using h)
  simp only [len,Int.natAbs_natCast]
  omega

theorem mode_at {d : ℕ} (y : Point m) (a : ℕ) (t : Point d) (i : Fin m) :
    get (vals y a t) i.val = (y i : ℤ) := by
  rw [vals,get_append (by rw [base_length]; omega),baseVals,
    get_append (by rw [length_ys]; omega),get_ys]

theorem vals_sizes {d : ℕ} {t : Point d} (hy : IsMode A w.toReal b y)
    (hx : inputLength b ≤ x.arg) (ha : len (a : ℤ) ≤ C * inputLength b)
    (ht : 1 + ∑ i, t i ≤ x.size) :
    ∀ i < m+1+d, len (get (vals y a t) i) ≤ (C+1)*x.arg := by
  intro i hi
  rw [Nat.add_mul,one_mul]
  rcases lt_trichotomy i m with hi'|rfl|hi'
  · rw [mode_at y a t ⟨i,hi'⟩]
    exact (len_le_input hy.1 _).trans (hx.trans (Nat.le_add_left _ _))
  · rw [vals,get_append (by rw [base_length]; omega),weight_at]
    exact ha.trans ((Nat.mul_le_mul_left C hx).trans (Nat.le_add_right _ _))
  · let j : Fin d := ⟨i-(m+1),by omega⟩
    have hj : i = m+1+j.val := by dsimp [j]; omega
    rw [hj,block_at]
    have hs := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (Sampler.len_nat_le _).trans ((show 1+t j ≤ x.size by omega).trans
      ((Nat.le_add_left _ _ : x.size ≤ x.arg).trans (Nat.le_add_left _ _)))

theorem compute {t : Point F.dim} (hy : IsMode A w.toReal b y)
    (hx : inputLength b ≤ x.arg) (ha : len (a : ℤ) ≤ C * inputLength b)
    (ht : 1 + ∑ i, t i ≤ x.size) (G : Fan F) (D : ℕ) (π : Params)
    (v : Comp' G.count F.dim π.b₀ π.r₀) :
    ∃ τ, (calcPiece G w D π v C).Runs x (frame (vals y a t)) [] τ ∧
      (∀ i : Fin m, τ i.val = intBits (y i)) ∧
      ∀ i < 2*F.dim + heightMax π,
        τ (outReg G w D π v i) = intBits ((expr G w D π v i).val (vals y a t)) := by
  let H := Mixture.Prep.program_spec' _ _ (es_vars G w D π v)
  have hp := Nat.mul_pos (Nat.succ_pos C) x.arg_pos
  obtain ⟨n,os,hn,hr,hl,hv⟩ := H.choose_spec _ _ (vals_length y a t) hp (vals_sizes hy hx ha ht)
  refine ⟨_,Piece.run_fixed hr (hn.trans ?_),?_,?_⟩
  · simpa using stretch_le H.choose 1 (C+1) 0 x.arg_pos (n := (C+1)*x.arg) (by omega)
  · intro i
    rw [frame_lt (by rw [List.length_append,vals_length]; omega),
      get_append (by rw [vals_length]; omega),mode_at]
  · intro i hi
    have h : i < (es G w D π v).length := by simpa [es]
    simpa only [outReg,es,List.getElem_ofFn] using
      Mixture.Prep.frame_output (es_vars G w D π v) (vals_length y a t) hl hv h

structure Cells (d : Probe G) (y : Point m) (os : ℕ → ℕ) (σ : Store) : Prop where
  mode : ∀ i : Fin m, σ i.val = intBits (y i)
  width : ∀ i : Fin F.dim, σ (os i.val) = intBits (d.widths.n d.j i)
  block : ∀ i : Fin F.dim, σ (os (F.dim+i.val)) = intBits (d.t i)

theorem calc_runs (hy : IsMode A w.toReal b y) (T : FanFamily A) (F : Face A b) (π : Params)
    (O : Corner (T.widths w.toReal F y) → IntervalResult)
    (o : Draw (T.widths w.toReal F y) π) (a : ℕ)
    (ha : a = 2 ^ (F.dim * π.r₀) * (setup (T.widths w.toReal F y) π).wt
      (headNum (T.widths w.toReal F y) π O) o.1)
    (hx : inputLength b ≤ x.arg) (hl : len (a : ℤ) ≤ C * inputLength b)
    (ht : 1 + ∑ i, o.2 i ≤ x.size) :
    let W := T.widths w.toReal F y
    let v := tag (setup W π) o.1
    let os := outReg (T.fan F) w T.entry π v
    ∃ τ, (calcPiece (T.fan F) w T.entry π v C).Runs x (frame (vals y a o.2)) [] τ ∧
      Cells (probe W π O o) y os τ ∧
      ∀ k < heightMax π, ∃ bs, τ (os (2*F.dim+k)) = decide (index W π O o.1 ≤ k) :: bs := by
  intro W v os
  obtain ⟨τ,hτ,hm,he⟩ := compute hy hx hl ht (T.fan F) T.entry π v
  refine ⟨τ,hτ,⟨hm,?_,?_⟩,?_⟩
  · intro i
    dsimp only [os]
    rw [he _ (by omega),expr,dite_eq_left i.isLt]
    exact congrArg intBits (short_val hy T F π O o a i)
  · intro i
    dsimp only [os]
    rw [he _ (by omega),expr,dite_eq_right (by omega),dite_eq_left (by omega)]
    simpa only [Nat.add_sub_cancel_left] using
      congrArg intBits (block_val hy T F π O o a ⟨F.dim+i.val-F.dim,by omega⟩)
  · intro k hk
    dsimp only [os]
    rw [he _ (by omega),expr,dite_eq_right (by omega),dite_eq_right (by omega),Nat.add_sub_cancel_left]
    unfold v W intBits
    simp only [flag_val hy T F π O o a ha k hk]
    exact ⟨_,rfl⟩

end
end EntropyFiber.Refined.Load

/-! ## Initialize the counters and the stage registers -/
namespace EntropyFiber.Refined.Load
open Mixture.Link Cmd WidthCost Sampler.Setup
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Head.Params} {O : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool} {K : ℕ} {os : ℕ → ℕ}

/-- The selected row is the only row read by the counter initPiecer.
Leave the stage's scratch registers empty, including those beyond the image. -/
def layout (m J d j : ℕ) (os : ℕ → ℕ) (i : ℕ) : Prepare.Source :=
  let l := slot d j 0
  let z := i - base J d
  if i < base J d then
    if l ≤ i ∧ i < l+d then source (os (i-l)) else Prepare.blank
  else if i = base J d then ⟨Choice.unary j,none⟩
  else if z % 2 = 1 then
    if z / 2 < m then source (z/2) else Prepare.blank
  else if z % 4 = 2 ∧ 14 ≤ z ∧ (z-14)/4 < d then source (os (d+(z-14)/4))
  else Prepare.blank

def cap (m J d : ℕ) := base J d + 2*m + 4*d + 16

def placed (m J d j : ℕ) (os : ℕ → ℕ) (σ : Store) : Store :=
  fun i => if i < cap m J d then (layout m J d j os i).read σ else []

theorem low (m J d j : ℕ) (os : ℕ → ℕ) (σ : Store) :
    ∀ i < 2*d+3, placed m J d j os σ i = [] := by
  intro i hi
  unfold placed cap layout base slot
  dsimp only
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
  rfl

theorem clear (m J d j : ℕ) (os : ℕ → ℕ) (σ : Store) (i : ℕ) :
    placed m J d j os σ (Sampler.Stage.slot m J d i) = [] := by
  unfold Sampler.Stage.slot cell work
  unfold placed layout
  dsimp only
  rw [show base J d + 2*(m+i)+1 - base J d = 2*(m+i)+1 by omega]
  split
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      ite_eq_right (by omega)]
    rfl
  · rfl

theorem kept {d : Probe G} (hc : Cells d y os σ) :
    Sampler.Kept d.widths y d.j d.t (placed m G.count F.dim d.j.val os σ) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold placed cap layout
    dsimp only
    rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left rfl]
    simp [Prepare.Source.read]
  · intro i
    unfold cell work
    unfold placed cap layout
    dsimp only
    rw [show base G.count F.dim + 2*i.val+1 - base G.count F.dim = 2*i.val+1 by omega]
    rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left (by omega),show (2*i.val+1)/2 = i.val by omega,ite_eq_left i.isLt]
    exact hc.mode i
  · intro i
    unfold work
    unfold placed cap layout
    dsimp only
    rw [Nat.add_sub_cancel_left]
    rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega),
      show (2*(2*(3+i.val)+1)-14)/4 = i.val by omega]
    exact hc.block i
  · intro i
    have hj := Nat.mul_le_mul_right F.dim d.j.isLt
    rw [Nat.succ_mul] at hj
    unfold placed cap layout slot base
    dsimp only
    simp only [Nat.add_zero,Nat.add_sub_cancel_left]
    rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
    exact hc.width i

def put (m J d j K : ℕ) (os : ℕ → ℕ) : Piece :=
  Piece.move K (cap m J d) (layout m J d j os)

theorem put_runs (x : Work) (m J d j : ℕ) (os : ℕ → ℕ) (hk : Vacant K σ) :
    (put m J d j K os).Runs x σ [] (placed m J d j os σ) := by
  refine Piece.move_runs x hk (fun i hi => ite_eq_left hi) ?_
  intro i hi
  exact ite_eq_right (not_lt.mpr hi)

theorem initial_prefix {d : Probe G} (hc : Cells d y os σ) :
    Sampler.PrefixState d.widths d.j 0 []
      (started (placed m G.count F.dim d.j.val os σ) F.dim d.j.val) := by
  refine ⟨by simp [Decision.bitsAt,Decision.decisionSchedule],?_,?_,?_⟩
  · intro i
    rw [started,Function.update_of_ne (by omega),inside _ _ _ _ _ i.isLt,(kept hc).widths i,
      List.length_tail,List.length_tail,width_length]; omega
  · rw [started,Function.update_of_ne (by omega),outside _ _ _ _ _ (by intros; omega),
      low _ _ _ _ _ _ _ (by omega)]
    simp [Decision.decisionSchedule,Decision.extract]
  · intro i
    rw [started,Function.update_of_ne (by omega),outside _ _ _ _ _ (by intros; omega),
      low _ _ _ _ _ _ _ (by omega)]
    simp [Decision.decisionSchedule,Decision.extract]

theorem ready {d : Probe G} (hc : Cells d y os σ) :
    Sampler.Stage.Ready d.widths y d.j d.t 0
      (started (placed m G.count F.dim d.j.val os σ) F.dim d.j.val) := by
  refine ⟨(kept hc).transfer (fun i hi => started_high _ _ _ i (by omega)),?_,?_,?_⟩
  · intro i
    rw [started_high _ _ _ _ (Sampler.Stage.high m G.count F.dim i).le,clear]
  · rw [started,Function.update_self]; exact le_rfl
  · rw [started_high _ _ _ _ le_rfl,low _ _ _ _ _ _ _ (by omega)]
    decide

def initPiece (T : FanFamily A) (J d : ℕ) : Piece :=
  Piece.linear (init J d) (11*T.labels + 3 + m*(9*(Ray.multExp T.entry+3)+4))

theorem initPiece_runs (hy : IsMode A w.toReal b y) (T : FanFamily A) (F : Face A b)
    (d : Probe (T.fan F)) (hd : ∀ j i, d.widths.exponent j i ≤
      (T.widths w.toReal F y).exponent j i)
    (hc : Cells d y os σ) (hx : inputLength b ≤ x.arg) :
    let ρ := placed m (T.fan F).count F.dim d.j.val os σ
    (initPiece T (T.fan F).count F.dim).Runs x ρ [] (started ρ F.dim d.j.val) := by
  intro ρ
  have hw : ∀ i < F.dim, (ρ (slot F.dim d.j.val i)).length ≤
      Ray.multExp T.entry + inputLength b + 2 := by
    intro i hi
    dsimp only [ρ]
    rw [(kept hc).widths ⟨i,hi⟩,width_length]
    exact Nat.add_le_add_right ((hd _ _).trans (Sampler.exponent_le T F hy _ _)) _
  obtain ⟨n,hn,he⟩ := init_runs ρ d.j (low _ _ _ _ _ _) (kept hc).label hw
  exact Piece.run_linear he fun _ _ =>
    hn.trans ((Sampler.initCost_family T F).trans (Nat.mul_le_mul_left _
      (hx.trans (Nat.le_add_left _ _))))

end
end EntropyFiber.Refined.Load

/-! ## Link the decision and completion commands to successful leaves -/
namespace EntropyFiber.Refined.Load
open Head Mixture.Link Mixture.Form Cmd WidthCost Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {O : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool} {K : ℕ} {os : ℕ → ℕ}

/-- On every successful leaf the original threshold is positive. The leaf has
positive mass in the shortened decision loop, even when its address is empty. -/
theorem accepted_pos {w : Weights m} {B : Budget} {deg : ℕ}
    (hy : IsMode A w b y) (hw : W.Dominates w y) (hg : G.PatternRule)
    (hs : ∀ c, CornerSpec w y B deg c (O c)) (o : Draw W π) (hv : Valid W π O o)
    {z : Trace (DecisionOut F.dim)} {a : Trace (Option (probe W π O o).Addr)}
    (hz : (probe W π O o).test.leaf u = some z)
    (ha : (complete (probe W π O o).widths (probe W π O o).j z.output).leaf v = some a) :
    ∀ i, a.output = some i → 0 < Trial.threshold W w y ((probe W π O o).pos i) := by
  intro i hi
  let d := probe W π O o
  have hl : d.run.leaf (u ++ v) = some ⟨a.output,z.steps+a.steps,z.proposals+a.proposals⟩ :=
    (Run.bind_leaf _).mpr ⟨u,v,z,a,rfl,hz,ha,rfl⟩
  have hm : 0 < d.run.mass (fun _ t => t.output = some i) := by
    classical
    rw [Run.mass,Run.weight]
    refine lt_of_lt_of_le ?_ (le_tsum _ (u ++ v))
    simp [hl,hi]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
  unfold d at hm
  rw [probe_law hy hw hg hs o hv i] at hm
  have hp := ENNReal.ofReal_pos.mp (pos_of_mul_pos_right hm (by positivity))
  apply lt_of_le_of_ne (Trial.threshold_nonneg _)
  intro he
  simp [compareProb,← he] at hp

def stage (T : FanFamily A) (w : RatWeights m) (π : Params) (I : Finset (Fin m))
    {J d : ℕ} (v : Comp' J d π.b₀ π.r₀) (h : ℕ) : Cmd :=
  match v with
  | .inl _ => (RefinedStage.probe_exists T w π).choose I π.r₀ (π.P+1) h
  | .inr _ => RefinedStage.tailCmd T w I

theorem scaled_eq {B : Budget} {deg : ℕ} {w : Weights m}
    (hs : ∀ c, CornerSpec w y B deg c (O c)) (z : (setup W π).HIdx) :
    Box.scaled W π O z = RefinedStage.scaled O π.r₀ (π.P+1) (headNum W π O z) := by
  funext c
  unfold Box.scaled Box.adjust
  rw [height_eq hs z]
  simp only [RefinedStage.scaled,Nat.add_assoc]

theorem stage_runs (T : FanFamily A) (w : RatWeights m) (π : Params) (F : Face A b)
    (hy : IsMode A w.toReal b y) (o : Draw (T.widths w.toReal F y) π)
    (hv : Valid (T.widths w.toReal F y) π (RefinedStage.oracle T w π F hy) o) :
    let W := T.widths w.toReal F y
    let O := RefinedStage.oracle T w π F hy
    let d := probe W π O o
    Sampler.ProbeRuns d.query d.j d.t
      (stage T w π F.I (tag (setup W π) o.1) (index W π O o.1))
      (Sampler.Stage.Ready d.widths y d.j d.t) := by
  intro W O d
  obtain ⟨deg,B,hs⟩ := RefinedStage.oracle_spec T w π
  specialize hs F hy
  rcases o with ⟨z | ⟨j,i⟩, t⟩
  · have hp : 0 < headNum W π O z := by
      apply Nat.pos_of_ne_zero
      intro hn
      apply hv.2
      rw [height_eq hs z,hn]; simp
    dsimp only [d,probe]
    rw [scaled_eq hs z]
    exact (RefinedStage.probe_exists T w π).choose_spec F hy π.r₀ (π.P+1)
      (headNum W π O z) le_rfl le_rfl hp (headNum_le hs z) z.1 (Box.block W π z)
  · exact RefinedStage.tail_runs T w π F hy j t

def finish (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m)) (M : ℕ) (P : Cmd) : Piece :=
  let h := RefinedFinish.finish_exists T w I M P
  ⟨h.choose,h.choose_spec.choose_spec.choose,h.choose_spec.choose⟩

theorem finish_runs (T : FanFamily A) (w : RatWeights m) (F : Face A b)
    (hy : IsMode A w.toReal b y) (d : Probe (T.fan F))
    (hd : ∀ j i, d.widths.exponent j i ≤ (T.widths w.toReal F y).exponent j i)
    {P : Cmd} (hp : Sampler.ProbeRuns d.query d.j d.t P (Sampler.Stage.Ready d.widths y d.j d.t))
    (hs : Sampler.PrefixState d.widths d.j 0 [] σ)
    (hr : Sampler.Stage.Ready d.widths y d.j d.t 0 σ)
    (hg : σ (2*F.dim+1) ≠ []) (hk : Vacant K σ)
    {z : Trace (DecisionOut F.dim)} {a : Trace (Option d.Addr)}
    (hz : d.test.leaf u = some z) (ha : (complete d.widths d.j z.output).leaf v = some a)
    (hpos : ∀ i, a.output = some i → 0 < Trial.threshold (T.widths w.toReal F y)
      w.toReal y (d.pos i))
    (hx : x.base = inputLength b) (ht : 1 + ∑ i, d.t i ≤ x.size)
    (hzs : z.steps ≤ x.steps) (hD : z.output.depth ≤ x.size) :
    ∃ τ, (finish T w F.I K P).Runs x σ (u ++ v) τ ∧
      τ 0 = (Code.option (Code.point m)).enc (Sampler.recover d.widths y d.j d.t a.output) := by
  obtain ⟨L,hL,hmin⟩ := hk.bound
  let H := RefinedFinish.finish_exists T w F.I K P
  obtain ⟨τ,n,he,ho,hn⟩ := H.choose_spec.choose_spec.choose_spec F rfl hy d.widths hd
    d.query d.j d.t hp σ L x.size hs hr hg hk hL ht u v z a hz ha hD hpos
  refine ⟨τ,⟨n,he,fun L' hL' => hn.trans ?_⟩,ho⟩
  unfold Piece.time Work.arg
  rw [hx]
  change _ ≤ (H.choose_spec.choose_spec.choose : ℝ) * ((x.steps : ℝ) + L') +
    (x.size : ℝ) * H.choose_spec.choose.soft (inputLength b + x.size)
  have := hmin L' hL'
  gcongr

end
end EntropyFiber.Refined.Load

namespace EntropyFiber.Refined.Load
open Head Mixture.Link Mixture.Form Cmd WidthCost Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {O : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool} {K : ℕ} {os : ℕ → ℕ}

def resume (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
    (J d j K : ℕ) (os : ℕ → ℕ) (P : Cmd) : Piece :=
  let q := initPiece T J d
  (put m J d j K os).seq (q.seq (finish T w I (q.endReg (cap m J d)) P))

theorem resume_runs (T : FanFamily A) (w : RatWeights m) (F : Face A b)
    (hy : IsMode A w.toReal b y) (d : Probe (T.fan F))
    (hd : ∀ j i, d.widths.exponent j i ≤ (T.widths w.toReal F y).exponent j i)
    {P : Cmd} (hp : Sampler.ProbeRuns d.query d.j d.t P (Sampler.Stage.Ready d.widths y d.j d.t))
    (hc : Cells d y os σ) (hk : Vacant K σ)
    {z : Trace (DecisionOut F.dim)} {a : Trace (Option d.Addr)}
    (hz : d.test.leaf u = some z) (ha : (complete d.widths d.j z.output).leaf v = some a)
    (hpos : ∀ i, a.output = some i → 0 < Trial.threshold (T.widths w.toReal F y)
      w.toReal y (d.pos i))
    (hx : x.base = inputLength b) (ht : 1 + ∑ i, d.t i ≤ x.size)
    (hzs : z.steps ≤ x.steps) (hD : z.output.depth ≤ x.size) :
    ∃ τ, (resume T w F.I (T.fan F).count F.dim d.j.val K os P).Runs x σ (u ++ v) τ ∧
      τ 0 = (Code.option (Code.point m)).enc (Sampler.recover d.widths y d.j d.t a.output) := by
  have hl : inputLength b ≤ x.arg := by rw [← hx]; exact Nat.le_add_right _ _
  have h₁ := put_runs x m (T.fan F).count F.dim d.j.val os hk
  have h₂ := initPiece_runs hy T F d hd hc hl
  have h₃ : Vacant (cap m (T.fan F).count F.dim)
      (placed m (T.fan F).count F.dim d.j.val os σ) :=
    fun _ hi => ite_eq_right (not_lt.mpr hi)
  obtain ⟨τ,hr,ho⟩ := finish_runs T w F hy d hd hp (initial_prefix hc) (ready hc)
    (by rw [Sampler.Setup.started,Function.update_self]; simp)
    (h₂.vacant h₃) hz ha hpos hx ht hzs hD
  exact ⟨τ,h₁.pre (h₂.pre hr),ho⟩

def dispatch (T : FanFamily A) (w : RatWeights m) (π : Params) (G : Fan F)
    (v : Comp' G.count F.dim π.b₀ π.r₀) (C : ℕ) : Piece :=
  let os := outReg G w T.entry π v
  let p := calcPiece G w T.entry π v C
  p.seq (Piece.byHeight (fun k => os (2*F.dim+k))
    (fun h => resume T w F.I G.count F.dim (label v).val (p.endReg (m+1+F.dim)) os
      (stage T w π F.I v h)) (heightMax π))

theorem dispatch_runs (T : FanFamily A) (w : RatWeights m) (π : Params) (F : Face A b)
    (hy : IsMode A w.toReal b y) (o : Draw (T.widths w.toReal F y) π)
    {z : Trace (DecisionOut F.dim)} {g : Trace (Outcome m)} {a C : ℕ} :
    let W := T.widths w.toReal F y
    let O := RefinedStage.oracle T w π F hy
    Valid W π O o →
    a = 2 ^ (F.dim * π.r₀) * (setup W π).wt (headNum W π O) o.1 →
    len (a : ℤ) ≤ C * inputLength b →
    (probe W π O o).test.leaf u = some z →
    (after W π O y (fun _ => 0) (o,z.output)).leaf v = some g →
    x.base = inputLength b → x.size = span (W := W) (π := π) (o,z.output) → z.steps ≤ x.steps →
    ∃ τ, (dispatch T w π (T.fan F) (tag (setup W π) o.1) C).Runs x
      (frame (vals y a o.2)) (u ++ v) τ ∧ τ 0 = (Code.option (Code.point m)).enc g.output := by
  intro W O hv ha hl hz hg hx hsize hsteps
  have hi : inputLength b ≤ x.arg := by rw [← hx]; exact Nat.le_add_right _ _
  have ht : 1 + ∑ i, o.2 i ≤ x.size := by rw [hsize]; unfold span size; dsimp only; omega
  obtain ⟨ρ,hr,hc,hf⟩ := calc_runs hy T F π O o a ha hi hl ht
  have hk : Vacant (m+1+F.dim) (frame (vals y a o.2)) :=
    fun i hi => frame_ge (by rw [vals_length]; exact hi)
  obtain ⟨deg,B,hs⟩ := RefinedStage.oracle_spec T w π
  specialize hs F hy
  have hp := stage_runs T w π F hy o hv
  obtain ⟨t,h',rfl⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨e,he,rfl⟩ := Sampler.mapOut_leaf.mp h'
  have hpos := accepted_pos hy (T.envelope F hy).1 (T.pattern F) hs o hv hz he
  obtain ⟨τ,hr',ho⟩ := resume_runs T w F hy (probe W π O o) (probe_exponent o) hp hc
    (hr.vacant hk) hz he hpos hx (by rw [hsize]; exact span_blocks (W := W) (π := π) (oracle := O) (o,z.output))
    hsteps (by rw [hsize]; exact span_depth (W := W) (π := π) (o,z.output))
  refine ⟨τ,hr.pre ?_,ho⟩
  apply Piece.height_runs (index_le hs o.1) hf
  rw [label_eq (O := O) o]
  exact hr'

end
end EntropyFiber.Refined.Load

/-! ## One fixed attempt per support -/
namespace EntropyFiber.Refined.Load
open Head Mixture.Link Mixture.Form Cmd WidthCost Decision
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}
  {W : Widths G} {π : Params} {O : Corner W → IntervalResult}
  {w : RatWeights m} {y : Point m} {T : FanFamily A}
  {x : Work} {σ τ : Store} {u v : List Bool} {K : ℕ} {os : ℕ → ℕ}

/-- The sole proposal of an attempt is the direct choice from the modified
table. The original mode and this table survive until the selected column
has been decoded. -/
def branch (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) (G : Fan F)
    (K : ℕ) (k : Index π G.count F.dim) : Piece :=
  (readBlocks m K hb k).seq
    (dispatch T w π G (column k) (weight_len T w π hb).choose)

def machine (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀) (G : Fan F) : Piece :=
  let p := first T w π G (first_runs T w π hb).choose
  p.seq (Piece.unary 0 (branch T w π hb G (p.endReg m)))

theorem machine_transport (T : FanFamily A) (w : RatWeights m) (π : Params)
    (hb : 0 < π.b₀) (G : Fan F) {b' : RHS s} (F' : Face A b') (h : F.I = F'.I) :
    machine T w π hb (G.transport F' h) = machine T w π hb G := by
  obtain ⟨I,e,a⟩ := F
  obtain ⟨I',e',a'⟩ := F'
  obtain rfl : I = I' := h
  let p := first T w π G (first_runs T w π hb).choose
  unfold machine
  apply congrArg (Piece.seq p)
  apply congrArg (Piece.unary (N := Fintype.card (Comp' G.count (Face.mk I e a).dim π.b₀ π.r₀)) 0)
  funext k
  unfold branch
  apply congrArg (Piece.seq (readBlocks m (p.endReg m) hb k))
  have he (v : Comp' G.count (Face.mk I e a).dim π.b₀ π.r₀) :
      dispatch T w π (G.transport (Face.mk I e' a') rfl) v (weight_len T w π hb).choose =
        dispatch T w π G v (weight_len T w π hb).choose := by
    cases v <;> rfl
  exact he (column k)

theorem machine_runs (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀)
    (F : Face A b) (hy : IsMode A w.toReal b y)
    (p : Trace (Before (T.widths w.toReal F y) π)) (z : Trace (Outcome m)) :
    let W := T.widths w.toReal F y
    let O := RefinedStage.oracle T w π F hy
    (before W π O).leaf u = some p →
    (after W π O y (fun _ => 0) p.output).leaf v = some z →
    x.base = inputLength b → x.size = span p.output → x.steps = p.steps →
    ∃ τ, (machine T w π hb (T.fan F)).Runs x (frame (ys y)) (u ++ v) τ ∧
      τ 0 = (Code.option (Code.point m)).enc z.output := by
  intro W O hp hz hx hsize hsteps
  obtain ⟨deg,B,hs⟩ := RefinedStage.oracle_spec T w π
  specialize hs F hy
  obtain ⟨l,d,r,q,rfl,hr,hq,rfl⟩ := (proposal W π O).bind_leaf.mp hp
  have hv := proposal_valid hy (T.envelope F hy).1 (T.pattern F) hs hb hr
  obtain ⟨s₁,s₂,c,f,rfl,hc,hf,rfl⟩ :=
    (Padded.select (setup W π) (headNum W π O)).bind_leaf.mp hr
  obtain ⟨t,ht,rfl⟩ := Sampler.mapOut_leaf.mp hf
  obtain ⟨e,he,rfl⟩ := Sampler.mapOut_leaf.mp hq
  let o : Draw W π := (c.output,t.output)
  change x.size = span (W := W) (π := π) (o,e.output) at hsize
  change x.steps = c.steps + t.steps + e.steps at hsteps
  have hi : inputLength b ≤ x.arg := by rw [← hx]; exact Nat.le_add_right _ _
  have ht' : 1 + ∑ i, t.output i ≤ x.size := by
    rw [hsize]; simp only [span,size,o]; omega
  let p := first T w π (T.fan F) (first_runs T w π hb).choose
  let a := tableW W π O
  obtain ⟨k,ρ,h₁,hk,hcol⟩ := (first_runs T w π hb).choose_spec F hy x hi hc (by omega)
  have h₂ := readBlocks_runs hb y k hcol ht (x := x) (by omega) ht'
    (h₁.vacant (mode_vacant y)).update_zero
  have hl := (weight_size a k).trans ((weight_len T w π hb).choose_spec F hy hs)
  obtain ⟨τ,h₃,hout⟩ := dispatch_runs T w π F hy o hv (column_weight (O := O) k hcol)
    hl he hz hx hsize (by omega)
  refine ⟨τ,?_,hout⟩
  rw [List.append_assoc,List.append_assoc]
  refine h₁.seq (Piece.unary_runs (branch T w π hb (T.fan F) (p.endReg m)) k ?_ ?_)
  · exact (pair_even ρ (archive y a) 0).trans hk
  · unfold branch
    refine h₂.seq ?_
    rw [back_unique hcol]
    exact h₃

end
end EntropyFiber.Refined.Load

/-! ## Uniform execution costs and Theorem D -/
namespace EntropyFiber.Refined
open Head Exact Cmd WidthCost
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {y : Point m}

def Piece.allowance (p : Piece) : Budget :=
  p.budget.join (Budget.unit.scale (2 * (p.coeff : ℝ) + 1) (by positivity))

theorem executes (T : FanFamily A) (w : RatWeights m) (π : Params) (hb : 0 < π.b₀)
    (F : Face A b) (hy : IsMode A w.toReal b y) :
    let p := Load.machine T w π hb (T.fan F)
    Executes (T.widths w.toReal F y) π (RefinedStage.oracle T w π F hy) y
      p.cmd p.allowance p.coeff := by
  intro p l v z g hz hg
  let x : Work := ⟨inputLength b,span z.output,z.steps,span_pos z.output⟩
  obtain ⟨τ,he,ht⟩ := Load.machine_runs T w π hb F hy z g (x := x) hz hg rfl rfl rfl
  have h : ((1 + inputLength b : ℕ) : ℝ) ≤ 2 * (x.arg : ℝ) := by
    exact_mod_cast (show 1 + inputLength b ≤ 2 * x.arg by
      have := span_pos z.output
      dsimp only [Work.arg,x]; omega)
  obtain ⟨n,hr,hn⟩ := he.start _ (mode_length hy.1) h
  exact ⟨τ,n,hr,ht,hn⟩

/-- Fix the entire command and both time coefficients before the input is seen. -/
theorem onSupport (T : FanFamily A) (w : RatWeights m) (π : Params)
    (hb : 0 < π.b₀) (I : Finset (Fin m)) : OnSupport T w π I := by
  by_cases h : ∃ b : RHS s, ∃ F : Face A b, F.I = I
  · obtain ⟨b₀,F₀,h₀⟩ := h
    let p := Load.machine T w π hb (T.fan F₀)
    refine ⟨p.cmd,p.allowance,p.coeff,?_⟩
    intro b F hI _ y hy
    have h := h₀.trans hI.symm
    have hp : p = Load.machine T w π hb (T.fan F) := by
      rw [T.same F₀ F h,Load.machine_transport]
    rw [hp]
    exact executes T w π hb F hy
  · exact ⟨.skip,Budget.unit,0,fun {b} F hI => (h ⟨b,F,hI⟩).elim⟩

/-- Chapters 3 and 15. For every fixed tolerance, the very same bit program
has the joint exactness and cost bounds and accepts its first proposal with
probability at least 1 − ε on every positive-dimensional fiber. -/
theorem theoremD (A : Model s m) (w : RatWeights m) : TheoremD (bitMachine s m) A w := by
  intro ε hε _
  obtain ⟨T⟩ := fanFamily_exists A
  obtain ⟨π,hπ⟩ := tune T hε
  exact close T w hπ (onSupport T w π hπ.1)

end
end EntropyFiber.Refined
