module

public import EntropyFiber.Choice
public import EntropyFiber.ChoiceInit
public import EntropyFiber.Head
public import EntropyFiber.WidthCost
public import EntropyFiber.Corner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Chapter 15.4–15.5: sampling the finite mixture directly

Ticket 38. The components are the head rectangles Q of ticket 37 with mass 2^(-K) u_Q |Q| and,
for each label j and axis i, the tail component of the first axis with t_i ≥ b₀, of mass
W_j (1 − 2^(-b₀))^i 2^(-b₀). Their masses are cleared by the common shift 2^S, S = d b₀ + P + 1,
and one component is chosen by the cumulative interval method of ticket 31 (Chapter 14). A head
component fixes its block indices and depth-r₀ prefixes; a tail component draws t_h for h < i
from Pr(t = s | t < b₀) (again by the Chapter 14 choice), b₀ plus a geometric variable at i, and
ordinary geometric variables after i. The free residues stay uniform and unread.

* `Setup.pointLaw_eq`, `Setup.tsum_env`: each labeled point has probability e′/W′ and W′ = ∑ e′.
* `Setup.card_comp`: at most J b₀^d 2^(d r₀) + J d components.
* `Setup.choice_bits`, `Setup.choice_time`, `Setup.len_cw`, `Setup.sampler_work`: selection bits,
  selection time, bit length of the weights, bits and steps of one proposal.
* `Setup.sampler_exp`, `Setup.sampler_moment`: E (3/2)^K and every fixed moment of K + 1.
* `Link.mixture`: the same statements for the heights of ticket 37 (`Head.height`), with the
  corner routine of ticket 30 as an argument satisfying `CornerSpec`; `volume_bits` uses ticket 23.

The heights enter as `Head.height` with an arbitrary `oracle` satisfying `CornerSpec`.
* `Setup.samplerM`, `Link.mixture_machine`: the proposal on machine commands (component choice and
  truncated tail draws by ticket 31's `chooseCmd`, geometric draws by `Choice.geo`).
* `Prep.family_prep_machine`: the preparation as one machine command: corner arguments by a
  straight-line program, one call of ticket 30's `cornerProgram` per head index, weight formation;
  it returns 2^(d r₀) e′ for every component in soft(L) steps for fixed π.
* `family_machine`: all of the above for a fan family with ticket 30's corner program, the
  parameters and constants chosen before the face and the mode. -/

@[expose] public section

open scoped ENNReal

namespace EntropyFiber.Mixture

/-! ## Runs with a known output law -/

/-- The run that reads nothing and returns x. -/
def pureRun {α : Type} (x : α) : Run α where
  leaf u := if u = [] then some ⟨x, 0, 0⟩ else none
  terminal u t h v hv := by
    split_ifs at h with hu
    subst hu
    simp [hv]

theorem weight_pure {α : Type} (x : α) (g : List Bool → Trace α → ℝ≥0∞) :
    (pureRun x).weight g = g [] ⟨x, 0, 0⟩ :=
  Run.weight_of_nil _ (by simp [pureRun]) g

/-- The output of r has law μ: every function of the output has mean ∑ μ(x) g(x). -/
def HasLaw {α : Type} (r : Run α) (μ : α → ℝ≥0∞) : Prop :=
  ∀ g : α → ℝ≥0∞, r.weight (fun _ t => g t.output) = ∑' x, μ x * g x

theorem hasLaw_pure {α : Type} [DecidableEq α] (x : α) :
    HasLaw (pureRun x) fun y => if y = x then 1 else 0 := by
  intro g
  rw [weight_pure, tsum_eq_single x (fun y hy => by simp [hy])]
  simp

theorem hasLaw_mapOut {α β : Type} {r : Run α} {μ : α → ℝ≥0∞} (h : HasLaw r μ) (f : α → β)
    (g : β → ℝ≥0∞) :
    (Choice.mapOut f r).weight (fun _ t => g t.output) = ∑' x, μ x * g (f x) := by
  rw [Choice.weight_mapOut]
  exact h (g ∘ f)

/-- One geometric index has law 2^(-s-1). -/
theorem hasLaw_geo : HasLaw Choice.geo fun s => 2⁻¹ ^ (s + 1) := by
  intro g
  rw [Choice.geo_weight]
  exact tsum_congr fun n => mul_comm _ _

/-- Finite sums of functions of the output. -/
theorem weight_finsum {α ι : Type} (r : Run α) (s : Finset ι) (f : ι → List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => ∑ i ∈ s, f i u t) = ∑ i ∈ s, r.weight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using Run.weight_mul r 0 fun _ _ => 1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Run.weight_add, ih]

/-- Chapter 14: the cumulative interval choice has the law W_j / W. -/
theorem hasLaw_choice {J : ℕ} {W : Fin J → ℕ} (hS : 0 < Choice.total W) (cost : ℕ → ℕ) :
    HasLaw (Choice.run W cost) fun j => (W j : ℝ≥0∞) / Choice.total W := by
  classical
  intro g
  rw [tsum_fintype]
  have e : (Choice.run W cost).weight (fun _ t => g t.output) =
      (Choice.run W cost).weight fun u t => ∑ j, (if t.output = j then 1 else 0) * g j :=
    Run.weight_congr _ fun u t _ => by simp
  rw [e, weight_finsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Run.weight_mul, ← Choice.mass_eq_weight (P := fun _ t => t.output = j), Choice.mass_label hS]

/-! ## Reading one index per axis -/

/-- Prepend one index. -/
def push {n : ℕ} (s : ℕ) (l : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.cons s l

/-- Read the axes k, k+1, …, k+n−1 in order with the runs R. -/
noncomputable def seq (R : ℕ → Run ℕ) : (n : ℕ) → ℕ → Run (Fin n → ℕ)
  | 0, _ => pureRun Fin.elim0
  | n + 1, k => (R k).bind fun s => Choice.mapOut (push s : (Fin n → ℕ) → Fin (n + 1) → ℕ)
      (seq R n (k + 1))

/-- The axes are independent: the law of the tuple is the product of the laws. -/
theorem hasLaw_seq {R : ℕ → Run ℕ} {μ : ℕ → ℕ → ℝ≥0∞} (h : ∀ k, HasLaw (R k) (μ k)) :
    ∀ n k, HasLaw (seq R n k) fun l => ∏ i : Fin n, μ (k + i) (l i)
  | 0, k => by
    intro g
    rw [seq, weight_pure, tsum_eq_single Fin.elim0 (fun l hl => absurd (Subsingleton.elim _ _) hl)]
    simp
  | n + 1, k => by
    intro g
    rw [seq, Run.weight_bind]
    have e := h k fun s => ∑' l : Fin n → ℕ, (∏ i : Fin n, μ (k + 1 + i) (l i)) * g (push s l)
    have e' : ∀ s, (Choice.mapOut (push s : (Fin n → ℕ) → Fin (n + 1) → ℕ)
        (seq R n (k + 1))).weight (fun v t' => g t'.output) =
          ∑' l : Fin n → ℕ, (∏ i : Fin n, μ (k + 1 + i) (l i)) * g (push s l) :=
      fun s => hasLaw_mapOut (hasLaw_seq h n (k + 1)) _ g
    simp only [e']
    rw [e, ← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq, tsum_prod']
    refine tsum_congr fun s => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    change _ = (∏ i : Fin (n + 1), μ (k + i) (push s l i)) * g (push s l)
    rw [Fin.prod_univ_succ]
    simp only [push, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, add_zero]
    have : ∀ i : Fin n, k + (i + 1) = k + 1 + i := fun i => by omega
    simp only [this]
    ring


/-! ## Components of the mixture -/

/-- The fixed data of Section 15.2: J labels, d axes, the exponents of the widths n_{ji} = 2^{e_{ji}},
and the refinement parameters b₀, r₀, P. -/
structure Setup where
  J : ℕ
  d : ℕ
  e : Fin J → Fin d → ℕ
  b₀ : ℕ
  r₀ : ℕ
  P : ℕ

namespace Setup
variable (σ : Setup)

/-- Residues of one block of label j. -/
abbrev Addr (j : Fin σ.J) := ∀ i, Fin (2 ^ σ.e j i)

/-- Residue prefixes at depth r₀ (a complete axis keeps its whole residue). -/
abbrev Pre (j : Fin σ.J) := ∀ i, Fin (2 ^ min (σ.e j i) σ.r₀)

/-- A head rectangle Q: label, block indices below b₀, and depth-r₀ prefixes. -/
abbrev HIdx := Σ j : Fin σ.J, (Fin σ.d → Fin σ.b₀) × σ.Pre j

/-- Components: head rectangles, and tail components indexed by the first axis i with t_i ≥ b₀. -/
abbrev Comp := σ.HIdx ⊕ (Fin σ.J × Fin σ.d)

/-- Labeled points (j, t, a): label, block indices and residues. -/
abbrev Pt := Σ j : Fin σ.J, (Fin σ.d → ℕ) × σ.Addr j

/-- V_j. -/
def V (j : Fin σ.J) : ℕ := ∏ i, 2 ^ σ.e j i

/-- |Q|, the number of free residue suffixes below a depth-r₀ prefix. -/
def free (j : Fin σ.J) : ℕ := ∏ i, 2 ^ (σ.e j i - σ.r₀)

theorem prefix_lt {e r a : ℕ} (h : a < 2 ^ e) : a / 2 ^ (e - r) < 2 ^ min e r := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    show min e r + (e - r) = e by omega]
  exact h

/-- The depth-r₀ prefix of a residue. -/
def pre {j : Fin σ.J} (a : σ.Addr j) : σ.Pre j :=
  fun i => ⟨(a i : ℕ) / 2 ^ (σ.e j i - σ.r₀), prefix_lt (a i).isLt⟩

/-- The head: every block index is below b₀. -/
def InHead (t : Fin σ.d → ℕ) : Prop := ∀ i, t i < σ.b₀

instance (t : Fin σ.d → ℕ) : Decidable (σ.InHead t) := inferInstanceAs (Decidable (∀ _, _))

/-- The head rectangle of a head point. -/
def idx (p : σ.Pt) (h : σ.InHead p.2.1) : σ.HIdx :=
  ⟨p.1, fun i => ⟨p.2.1 i, h i⟩, σ.pre p.2.2⟩

/-- K of a head rectangle. -/
def hK (x : σ.HIdx) : ℕ := ∑ i, (x.2.1 i : ℕ)

theorem hK_le (x : σ.HIdx) : σ.hK x ≤ σ.d * σ.b₀ := by
  calc σ.hK x ≤ ∑ _i : Fin σ.d, σ.b₀ := Finset.sum_le_sum fun i _ => (x.2.1 i).isLt.le
    _ = σ.d * σ.b₀ := by simp

variable (num : σ.HIdx → ℕ)

/-- u_Q = num(Q) 2^(-P-1), a height on the grid of Section 15.2 (ticket 37 supplies num). -/
noncomputable def u (x : σ.HIdx) : ℝ≥0∞ := num x * 2⁻¹ ^ (σ.P + 1)

/-- The refined envelope e′: 2^(-K) u_Q on the head, 2^(-K) on the tail. -/
noncomputable def env (p : σ.Pt) : ℝ≥0∞ :=
  if h : σ.InHead p.2.1 then 2⁻¹ ^ (∑ i, p.2.1 i) * σ.u num (σ.idx p h) else 2⁻¹ ^ (∑ i, p.2.1 i)

/-- D = 2^b₀ − 1. -/
def D : ℕ := 2 ^ σ.b₀ - 1

/-- Section 15.4: the mass of each component. A head component has 2^(-K) u_Q |Q|; the tail
component of the first exit axis i has W_j (1 − 2^(-b₀))^i 2^(-b₀), with W_j = 2^d V_j. -/
noncomputable def mass : σ.Comp → ℝ≥0∞
  | .inl x => 2⁻¹ ^ σ.hK x * σ.u num x * σ.free x.1
  | .inr (j, i) => 2 ^ σ.d * σ.V j * ((σ.D : ℝ≥0∞) * 2⁻¹ ^ σ.b₀) ^ (i : ℕ) * 2⁻¹ ^ σ.b₀

/-- W′ as the sum of the component masses. -/
noncomputable def total : ℝ≥0∞ := ∑ c, σ.mass num c

/-- The common binary shift S = d b₀ + P + 1. -/
def S : ℕ := σ.d * σ.b₀ + σ.P + 1

/-- The integer weights 2^S · mass. -/
def wt : σ.Comp → ℕ
  | .inl x => 2 ^ (σ.d * σ.b₀ - σ.hK x) * num x * σ.free x.1
  | .inr (j, i) => 2 ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * σ.V j * σ.D ^ (i : ℕ)

theorem two_mul_inv (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := Choice.two_pow_mul_inv n

/-- Clearing the denominators by the common shift. -/
theorem wt_eq (c : σ.Comp) : (σ.wt num c : ℝ≥0∞) = 2 ^ σ.S * σ.mass num c := by
  cases c with
  | inl x =>
    have hK := σ.hK_le x
    simp only [wt, mass, u]
    push_cast
    have e : (2 : ℝ≥0∞) ^ σ.S = 2 ^ (σ.d * σ.b₀ - σ.hK x) * 2 ^ σ.hK x * 2 ^ (σ.P + 1) := by
      rw [← pow_add, ← pow_add, S]; congr 1; omega
    rw [e]
    calc (2 : ℝ≥0∞) ^ (σ.d * σ.b₀ - σ.hK x) * num x * σ.free x.1
        = 2 ^ (σ.d * σ.b₀ - σ.hK x) * num x * σ.free x.1 * ((2 ^ σ.hK x * 2⁻¹ ^ σ.hK x) *
          (2 ^ (σ.P + 1) * 2⁻¹ ^ (σ.P + 1))) := by rw [two_mul_inv, two_mul_inv]; ring
      _ = _ := by ring
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    simp only [wt, mass]
    push_cast
    have hi : σ.b₀ * (i + 1) ≤ σ.S + σ.d := by
      have : σ.b₀ * (i + 1) ≤ σ.b₀ * σ.d := Nat.mul_le_mul_left _ i.isLt
      simp only [S]; nlinarith
    have e : (2 : ℝ≥0∞) ^ σ.S * 2 ^ σ.d =
        2 ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * (2 ^ σ.b₀) ^ ((i : ℕ) + 1) := by
      rw [← pow_add, ← pow_mul, ← pow_add]; congr 1; omega
    have e2 : ((2 : ℝ≥0∞) ^ σ.b₀) ^ ((i : ℕ) + 1) * (2⁻¹ ^ σ.b₀) ^ ((i : ℕ) + 1) = 1 := by
      rw [← mul_pow, two_mul_inv, one_pow]
    calc (2 : ℝ≥0∞) ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * σ.V j * σ.D ^ (i : ℕ)
        = 2 ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * σ.V j * σ.D ^ (i : ℕ) *
          ((2 ^ σ.b₀) ^ ((i : ℕ) + 1) * (2⁻¹ ^ σ.b₀) ^ ((i : ℕ) + 1)) := by rw [e2, mul_one]
      _ = 2 ^ σ.S * 2 ^ σ.d * σ.V j * σ.D ^ (i : ℕ) * (2⁻¹ ^ σ.b₀) ^ ((i : ℕ) + 1) := by
          rw [e]; ring
      _ = _ := by rw [mul_pow, pow_succ]; ring

end Setup

/-! ## The truncated and the translated geometric laws -/

/-- Weights 2^(b−1−s), s < b, for the law Pr(t = s | t < b). -/
def truncW (b : ℕ) : Fin b → ℕ := fun s => 2 ^ (b - 1 - s)

theorem sum_range_two_pow : ∀ n : ℕ, ∑ s ∈ Finset.range n, 2 ^ s = 2 ^ n - 1
  | 0 => rfl
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_pow n, pow_succ]
    have := Nat.one_le_two_pow (n := n)
    omega

theorem total_truncW (b : ℕ) : Choice.total (truncW b) = 2 ^ b - 1 := by
  rw [Choice.total, ← sum_range_two_pow, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem total_truncW_pos {b : ℕ} (hb : 0 < b) : 0 < Choice.total (truncW b) := by
  rw [total_truncW]
  have : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right two_pos hb
  omega

/-- Section 15.4: t_h given t_h < b₀, drawn by the cumulative interval method of Chapter 14. -/
noncomputable def trunc (b : ℕ) : Run ℕ :=
  Choice.mapOut Fin.val (Choice.run (truncW b) (Choice.roundCost (truncW b)))

/-- Pr(t = s | t < b) = 2^(-s-1) / (1 − 2^(-b)), written as 2^(-s-1) 2^b / (2^b − 1). -/
noncomputable def truncLaw (b s : ℕ) : ℝ≥0∞ :=
  if s < b then 2⁻¹ ^ (s + 1) * 2 ^ b / ((2 ^ b - 1 : ℕ) : ℝ≥0∞) else 0

theorem hasLaw_trunc {b : ℕ} (hb : 0 < b) : HasLaw (trunc b) (truncLaw b) := by
  intro g
  rw [trunc, hasLaw_mapOut (hasLaw_choice (total_truncW_pos hb) _) _ g, tsum_fintype,
    tsum_eq_sum (s := Finset.range b) fun s hs => by simp [truncLaw, Finset.mem_range.not.mp hs],
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [truncLaw, ite_eq_left s.isLt, total_truncW]
  congr 1
  rw [truncW]
  push_cast
  congr 1
  have e : (2 : ℝ≥0∞) ^ b = 2 ^ (b - 1 - s) * 2 ^ ((s : ℕ) + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [e, mul_comm (2 ^ (b - 1 - (s : ℕ))), ← mul_assoc, mul_comm (2⁻¹ ^ _), Choice.two_pow_mul_inv,
    one_mul]

/-- b₀ plus an ordinary geometric variable. -/
noncomputable def shifted (b : ℕ) : Run ℕ := Choice.mapOut (· + b) Choice.geo

/-- 2^(-b-s'-1) / 2^(-b) for s = b + s'. -/
noncomputable def shiftLaw (b s : ℕ) : ℝ≥0∞ := if b ≤ s then 2⁻¹ ^ (s + 1) * 2 ^ b else 0

theorem hasLaw_shifted (b : ℕ) : HasLaw (shifted b) (shiftLaw b) := by
  intro g
  rw [shifted, hasLaw_mapOut hasLaw_geo _ g]
  refine (tsum_congr fun n => ?_).trans
    ((add_left_injective b).tsum_eq (f := fun s => shiftLaw b s * g s) fun s hs => ?_)
  · simp only [shiftLaw, Nat.le_add_left, ite_true]
    congr 1
    rw [show n + b + 1 = (n + 1) + b by omega, pow_add (2⁻¹ : ℝ≥0∞) (n + 1) b, mul_assoc,
      mul_comm (2⁻¹ ^ b), Choice.two_pow_mul_inv, mul_one]
  · by_contra hc
    apply hs
    have hb : ¬ b ≤ s := fun h => hc ⟨s - b, by simp; omega⟩
    simp [shiftLaw, hb]

/-- The axis h of the tail component with first exit axis i. -/
noncomputable def axis (b i h : ℕ) : Run ℕ :=
  if h < i then trunc b else if h = i then shifted b else Choice.geo

noncomputable def axisLaw (b i h s : ℕ) : ℝ≥0∞ :=
  if h < i then truncLaw b s else if h = i then shiftLaw b s else 2⁻¹ ^ (s + 1)

theorem hasLaw_axis {b : ℕ} (hb : 0 < b) (i h : ℕ) : HasLaw (axis b i h) (axisLaw b i h) := by
  unfold axis axisLaw
  split_ifs
  · exact hasLaw_trunc hb
  · exact hasLaw_shifted b
  · exact hasLaw_geo

theorem axisLaw_ne_zero {b i h s : ℕ} (hne : axisLaw b i h s ≠ 0) :
    (h < i → s < b) ∧ (h = i → b ≤ s) := by
  unfold axisLaw truncLaw shiftLaw at hne
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · rw [ite_eq_left hh] at hne
    by_contra hc
    exact hne (ite_eq_right hc)
  · rw [ite_eq_right (by omega), ite_eq_left hh] at hne
    by_contra hc
    exact hne (ite_eq_right hc)

/-! ## Total mass one -/

theorem weight_tsum' {α ι : Type} (r : Run α) (f : ι → List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => ∑' i, f i u t) = ∑' i, r.weight (f i) := by
  unfold Run.weight
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  cases r.leaf u with
  | none => simp
  | some t => simp [ENNReal.tsum_mul_right]

theorem total_choice {J : ℕ} {W : Fin J → ℕ} (hS : 0 < Choice.total W) (cost : ℕ → ℕ) :
    (Choice.run W cost).weight (fun _ _ => 1) = 1 := by
  have := hasLaw_choice hS cost fun _ => 1
  simp only [mul_one, tsum_fintype, div_eq_mul_inv] at this
  rw [this, ← Finset.sum_mul, ← Nat.cast_sum]
  refine ENNReal.mul_inv_cancel ?_ (ENNReal.natCast_ne_top _)
  exact_mod_cast hS.ne'

theorem total_geo : Choice.geo.weight (fun _ _ => 1) = 1 := by
  rw [Choice.geo_weight]
  simpa using Choice.geo_total

theorem total_axis {b : ℕ} (hb : 0 < b) (i h : ℕ) : (axis b i h).weight (fun _ _ => 1) = 1 := by
  unfold axis
  split_ifs
  · rw [trunc, Choice.weight_mapOut]; exact total_choice (total_truncW_pos hb) _
  · rw [shifted, Choice.weight_mapOut]; exact total_geo
  · exact total_geo

theorem total_seq {R : ℕ → Run ℕ} (h : ∀ k, (R k).weight (fun _ _ => 1) = 1) :
    ∀ n k, (seq R n k).weight (fun _ _ => 1) = 1
  | 0, k => by rw [seq, weight_pure]
  | n + 1, k => by
    rw [seq, Run.weight_bind]
    simp only [Choice.weight_mapOut]
    simp only [total_seq h n (k + 1)]
    exact h k

/-! ## Exponential moments of the block sum -/

open Choice in
theorem seq_exp {R : ℕ → Run ℕ} {M : ℝ≥0∞}
    (h : ∀ k, (R k).weight (fun _ t => Choice.base ^ t.output) ≤ M) :
    ∀ n k, (seq R n k).weight (fun _ t => Choice.base ^ (∑ i, t.output i)) ≤ M ^ n
  | 0, k => by rw [seq, weight_pure]; simp
  | n + 1, k => by
    rw [seq, Run.weight_bind]
    simp only [Choice.weight_mapOut]
    have e (s : ℕ) : (seq R n (k + 1)).weight (fun _ t => Choice.base ^ (∑ i, push s t.output i)) =
        (seq R n (k + 1)).weight (fun _ t => Choice.base ^ (∑ i, t.output i)) * Choice.base ^ s := by
      rw [← Run.weight_mul]
      refine Run.weight_congr _ fun _ t _ => ?_
      rw [Fin.sum_univ_succ, push, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [pow_add, mul_comm]
    simp only [e]
    calc (R k).weight (fun _ t => (seq R n (k + 1)).weight
          (fun _ t => Choice.base ^ (∑ i, t.output i)) * Choice.base ^ t.output)
        ≤ (R k).weight (fun _ t => M ^ n * Choice.base ^ t.output) :=
          Run.weight_mono _ fun _ t _ => mul_le_mul_left (seq_exp h n (k + 1)) _
      _ = (R k).weight (fun _ t => Choice.base ^ t.output) * M ^ n := by
          rw [← Run.weight_mul]; exact Run.weight_congr _ fun _ _ _ => mul_comm _ _
      _ ≤ M * M ^ n := mul_le_mul_left (h k) _
      _ = M ^ (n + 1) := (pow_succ' M n).symm

theorem one_le_base : 1 ≤ Choice.base := by
  rw [Choice.base, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem axis_exp {b : ℕ} (hb : 0 < b) (i h : ℕ) :
    (axis b i h).weight (fun _ t => Choice.base ^ t.output) ≤ 2 * Choice.base ^ b := by
  unfold axis
  split_ifs
  · rw [trunc, Choice.weight_mapOut]
    calc (Choice.run (truncW b) (Choice.roundCost (truncW b))).weight
          (fun _ t => Choice.base ^ (t.output : ℕ))
        ≤ (Choice.run (truncW b) (Choice.roundCost (truncW b))).weight
          (fun _ _ => 1 * Choice.base ^ b) :=
          Run.weight_mono _ fun _ t _ => by
            rw [one_mul]; exact pow_le_pow_right₀ one_le_base t.output.isLt.le
      _ = Choice.base ^ b := by rw [Run.weight_mul, total_choice (total_truncW_pos hb), one_mul]
      _ ≤ 2 * Choice.base ^ b := le_mul_of_one_le_left zero_le one_le_two
  · rw [shifted, Choice.weight_mapOut, Choice.geo_weight]
    simp only
    rw [tsum_congr fun n => by rw [pow_add, mul_right_comm], ENNReal.tsum_mul_right, Choice.geo_exp,
      mul_comm]
  · rw [Choice.geo_weight]
    simp only
    rw [Choice.geo_exp]
    exact le_mul_of_one_le_right zero_le (one_le_pow₀ one_le_base)

/-! ## Bits and steps -/

/-- Bits read plus steps charged at a leaf. -/
def work {α : Type} (u : List Bool) (t : Trace α) : ℝ≥0∞ := (u.length + t.steps : ℕ)

theorem weight_one_le {α : Type} (r : Run α) (M : ℝ≥0∞) : r.weight (fun _ _ => M) ≤ M := by
  have := Run.weight_mul r M fun _ _ => 1
  simp only [one_mul] at this
  rw [this]
  calc r.weight (fun _ _ => 1) * M ≤ 1 * M := by
        gcongr
        have h := r.mass_le_one fun _ _ => True
        simpa [Run.mass] using h
    _ = M := one_mul M

/-- Work is additive along a composition whose continuations halt surely. -/
theorem work_bind {α β : Type} (r : Run α) (k : α → Run β)
    (hk : ∀ a, (k a).weight (fun _ _ => 1) = 1) {M : ℝ≥0∞} (hM : ∀ a, (k a).weight work ≤ M) :
    (r.bind k).weight work ≤ r.weight work + M := by
  rw [Run.weight_bind]
  have e (u : List Bool) (t : Trace α) : (k t.output).weight (fun v t' =>
      work (u ++ v) (⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩ : Trace β)) =
      work u t + (k t.output).weight work := by
    have : (k t.output).weight (fun v t' =>
        work (u ++ v) (⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩ : Trace β)) =
        (k t.output).weight (fun v t' => (fun _ _ => 1) v t' * work u t + work v t') :=
      Run.weight_congr _ fun v t' _ => by
        simp only [work, List.length_append, one_mul]
        push_cast; ring
    rw [this, Run.weight_add, Run.weight_mul, hk, one_mul]
  simp only [e]
  rw [Run.weight_add]
  gcongr
  exact (Run.weight_mono _ fun _ t _ => hM t.output).trans (weight_one_le _ M)

theorem work_mapOut {α β : Type} (f : α → β) (r : Run α) :
    (Choice.mapOut f r).weight work = r.weight work := by
  rw [Choice.weight_mapOut]; rfl

theorem work_seq {R : ℕ → Run ℕ} (h1 : ∀ k, (R k).weight (fun _ _ => 1) = 1) {M : ℝ≥0∞}
    (hM : ∀ k, (R k).weight work ≤ M) : ∀ n k, (seq R n k).weight work ≤ n * M
  | 0, k => by rw [seq, weight_pure]; simp [work]
  | n + 1, k => by
    rw [seq]
    refine (work_bind (M := (n : ℝ≥0∞) * M) _ _
      (fun s => by rw [Choice.weight_mapOut]; exact total_seq h1 n (k + 1)) fun s => by rw [work_mapOut]; exact work_seq h1 hM n (k + 1)).trans ?_
    calc (R k).weight work + n * M ≤ M + n * M := by gcongr; exact hM k
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * M := by push_cast; ring

theorem work_geo : Choice.geo.weight work = 4 := by
  rw [Choice.geo_weight]
  have e (n : ℕ) : work (Choice.unary n) (⟨n, n + 1, 0⟩ : Trace ℕ) * 2⁻¹ ^ (n + 1) =
      2 * ((n : ℝ≥0∞) * 2⁻¹ ^ (n + 1)) + 2 * 2⁻¹ ^ (n + 1) := by
    simp only [work, Choice.length_unary]
    push_cast; ring
  simp only [e]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, Choice.geo_mean,
    Choice.geo_total]
  norm_num

/-- The work of one axis read by the cumulative interval method on the weights 2^(b−1−s). -/
noncomputable def truncWork (b : ℕ) : ℝ≥0∞ :=
  2 * b + ENNReal.ofReal (Choice.timeFactor (truncW b)) *
    Choice.timeConst b (Multiply.multiplyBudget.degree + 1)

theorem work_axis {b : ℕ} (hb : 0 < b) (i h : ℕ) :
    (axis b i h).weight work ≤ truncWork b + 4 := by
  unfold axis
  split_ifs
  · rw [trunc, work_mapOut]
    refine le_trans ?_ le_self_add
    have e : (Choice.run (truncW b) (Choice.roundCost (truncW b))).weight work =
        (Choice.run (truncW b) (Choice.roundCost (truncW b))).weight
          (fun u _ => (u.length : ℝ≥0∞)) +
        (Choice.run (truncW b) (Choice.roundCost (truncW b))).weight
          (fun _ t => (t.steps : ℝ≥0∞)) := by
      rw [← Run.weight_add]; exact Run.weight_congr _ fun _ _ _ => by simp [work]
    rw [e, truncWork]
    gcongr
    · simpa using Choice.expected_depth (total_truncW_pos hb)
    · exact Choice.selection_time (total_truncW_pos hb)
  · rw [shifted, work_mapOut, work_geo]; exact le_add_self
  · rw [work_geo]; exact le_add_self

/-! ## The sampler -/

namespace Setup
variable (σ : Setup) (num : σ.HIdx → ℕ)

/-- The integer weights in the order of `Fintype.equivFin`. -/
noncomputable def cw : Fin (Fintype.card σ.Comp) → ℕ := σ.wt num ∘ (Fintype.equivFin σ.Comp).symm

theorem total_cw : Choice.total (σ.cw num) = ∑ c, σ.wt num c :=
  Equiv.sum_comp (Fintype.equivFin σ.Comp).symm (σ.wt num)

theorem total_cw_eq : (Choice.total (σ.cw num) : ℝ≥0∞) = 2 ^ σ.S * σ.total num := by
  rw [total_cw]
  push_cast
  simp only [wt_eq, total, Finset.mul_sum]

/-- Section 15.4: choose a component by the cumulative interval method of Chapter 14. -/
noncomputable def choiceRun : Run σ.Comp :=
  Choice.mapOut (Fintype.equivFin σ.Comp).symm
    (Choice.run (σ.cw num) (Choice.roundCost (σ.cw num)))

/-- Block indices of a component: fixed on a head rectangle; on the tail component of axis i,
truncated geometric before i, b₀ plus a geometric at i, and ordinary geometric after i. -/
noncomputable def compRun : σ.Comp → Run (Fin σ.d → ℕ)
  | .inl x => pureRun fun i => x.2.1 i
  | .inr (_, i) => seq (axis σ.b₀ i) σ.d 0

/-- The proposal: a component and its block indices. The residues below the fixed prefixes
stay uniform and unread. -/
noncomputable def sampler : Run (σ.Comp × (Fin σ.d → ℕ)) :=
  (σ.choiceRun num).bind fun c => Choice.mapOut (fun t => (c, t)) (σ.compRun c)

/-- The labeled point (j, t, a) lies in the box of a proposal: same label and block indices,
and on a head rectangle also the same depth-r₀ prefixes. -/
def Mem (p : σ.Pt) : σ.Comp × (Fin σ.d → ℕ) → Prop
  | (.inl x, t) => x.1 = p.1 ∧ t = p.2.1 ∧ ∀ i, (x.2.2 i : ℕ) = (σ.pre p.2.2 i : ℕ)
  | (.inr (j, _), t) => j = p.1 ∧ t = p.2.1

/-- The number of residues of a proposal box. -/
def size : σ.Comp × (Fin σ.d → ℕ) → ℕ
  | (.inl x, _) => σ.free x.1
  | (.inr (j, _), _) => σ.V j

open Classical in
/-- The probability of the labeled point p when the free residues are uniform. -/
noncomputable def pointLaw (p : σ.Pt) : ℝ≥0∞ :=
  (σ.sampler num).weight fun _ tr =>
    if σ.Mem p tr.output then ((σ.size tr.output : ℕ) : ℝ≥0∞)⁻¹ else 0

variable {σ num}

theorem hasLaw_choiceRun (hT : 0 < Choice.total (σ.cw num)) :
    HasLaw (σ.choiceRun num) fun c => (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) := by
  intro g
  rw [choiceRun, hasLaw_mapOut (hasLaw_choice hT _) _ g, tsum_fintype, tsum_fintype]
  exact Equiv.sum_comp (Fintype.equivFin σ.Comp).symm
    (fun c => (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) * g c)

theorem weight_sampler (hT : 0 < Choice.total (σ.cw num))
    (G : σ.Comp × (Fin σ.d → ℕ) → ℝ≥0∞) :
    (σ.sampler num).weight (fun _ tr => G tr.output) =
      ∑ c, (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) *
        (σ.compRun c).weight (fun _ tr => G (c, tr.output)) := by
  rw [sampler, Run.weight_bind]
  simp only [Choice.weight_mapOut]
  rw [hasLaw_choiceRun hT (fun c => (σ.compRun c).weight fun _ tr => G (c, tr.output)),
    tsum_fintype]

theorem weight_tail (hb : 0 < σ.b₀) (j : Fin σ.J) (i : Fin σ.d) (g : (Fin σ.d → ℕ) → ℝ≥0∞) :
    (σ.compRun (.inr (j, i))).weight (fun _ tr => g tr.output) =
      ∑' t : Fin σ.d → ℕ, (∏ h : Fin σ.d, axisLaw σ.b₀ i h (t h)) * g t := by
  rw [compRun, hasLaw_seq (fun h => hasLaw_axis hb i h) σ.d 0 g]
  simp only [zero_add]

/-! ## Section 15.5: each labeled point has probability e′ / W′ -/

theorem mem_head_iff {p : σ.Pt} {x : σ.HIdx} :
    σ.Mem p (.inl x, fun i => x.2.1 i) ↔ ∃ h : σ.InHead p.2.1, x = σ.idx p h := by
  obtain ⟨j, t, c⟩ := x
  obtain ⟨j', t', a⟩ := p
  constructor
  · rintro ⟨hj, ht, hc⟩
    simp only at hj
    subst hj
    have h : σ.InHead t' := fun i => by
      have := congrFun ht i
      simp only at this
      rw [← this]; exact (t i).isLt
    refine ⟨h, ?_⟩
    simp only [idx]
    congr 1
    refine Prod.ext (funext fun i => Fin.ext (congrFun ht i)) (funext fun i => Fin.ext (hc i))
  · rintro ⟨h, hx⟩
    simp only [idx, Sigma.mk.injEq] at hx
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (eq_of_heq hx)
    exact ⟨rfl, rfl, fun i => rfl⟩

theorem tail_support {i : Fin σ.d} {t : Fin σ.d → ℕ}
    (hne : (∏ h : Fin σ.d, axisLaw σ.b₀ i h (t h)) ≠ 0) :
    (∀ h : Fin σ.d, h < i → t h < σ.b₀) ∧ σ.b₀ ≤ t i :=
  ⟨fun h hh => (axisLaw_ne_zero (Finset.prod_ne_zero_iff.mp hne h (Finset.mem_univ _))).1 hh,
    (axisLaw_ne_zero (Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _))).2 rfl⟩

theorem D_pos (hb : 0 < σ.b₀) : 1 ≤ σ.D := by
  have : 2 ≤ 2 ^ σ.b₀ := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ σ.b₀ := Nat.pow_le_pow_right two_pos hb
  unfold D; omega

/-- The product of the axis laws at a point whose first exit axis is i. -/
theorem tail_prod {i : Fin σ.d} {t : Fin σ.d → ℕ}
    (hlt : ∀ h : Fin σ.d, h < i → t h < σ.b₀) (hge : σ.b₀ ≤ t i) :
    ∏ h : Fin σ.d, axisLaw σ.b₀ i h (t h) =
      2⁻¹ ^ (∑ h, t h + σ.d) * ((2 ^ σ.b₀ / (σ.D : ℝ≥0∞)) ^ (i : ℕ) * 2 ^ σ.b₀) := by
  have factor (h : Fin σ.d) : axisLaw σ.b₀ i h (t h) = 2⁻¹ ^ (t h + 1) *
      ((if h < i then 2 ^ σ.b₀ / (σ.D : ℝ≥0∞) else 1) * (if h = i then 2 ^ σ.b₀ else 1)) := by
    unfold axisLaw truncLaw shiftLaw
    by_cases h1 : h < i
    · have h1' : (h : ℕ) < i := h1
      have h2 : h ≠ i := ne_of_lt h1
      simp only [h1', ite_true, hlt h h1, h1, h2, ite_false, mul_one]
      rw [D, mul_div_assoc]
    · have h1' : ¬ (h : ℕ) < i := h1
      by_cases h2 : h = i
      · subst h2
        simp [hge]
      · have h2' : (h : ℕ) ≠ i := fun e => h2 (Fin.ext e)
        simp [h1', h2', h1, h2]
  rw [Finset.prod_congr rfl fun h _ => factor h, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.prod_ite_eq' Finset.univ i,
    Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
  simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  congr 3
  have := Fin.card_filter_val_lt (n := σ.d) (m := i)
  simp only [Fin.lt_def] at this ⊢
  convert this using 1
  omega

theorem mass_tail_mul (hb : 0 < σ.b₀) {j : Fin σ.J} {i : Fin σ.d} {t : Fin σ.d → ℕ}
    (hlt : ∀ h : Fin σ.d, h < i → t h < σ.b₀) (hge : σ.b₀ ≤ t i) :
    σ.mass num (.inr (j, i)) * ((∏ h : Fin σ.d, axisLaw σ.b₀ i h (t h)) * ((σ.V j : ℕ) : ℝ≥0∞)⁻¹) =
      2⁻¹ ^ (∑ h, t h) := by
  rw [tail_prod hlt hge, mass]
  have hD0 : (σ.D : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (σ.D_pos hb))
  have hDt : (σ.D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hV0 : ((σ.V j : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < σ.V j := Finset.prod_pos fun i _ => Nat.two_pow_pos _
    exact_mod_cast this.ne'
  have hVt : ((σ.V j : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have e1 : ((σ.D : ℝ≥0∞) * 2⁻¹ ^ σ.b₀) ^ (i : ℕ) * (2 ^ σ.b₀ / (σ.D : ℝ≥0∞)) ^ (i : ℕ) = 1 := by
    rw [← mul_pow]
    convert one_pow (M := ℝ≥0∞) (i : ℕ)
    rw [div_eq_mul_inv]
    calc (σ.D : ℝ≥0∞) * 2⁻¹ ^ σ.b₀ * (2 ^ σ.b₀ * (σ.D : ℝ≥0∞)⁻¹)
        = ((σ.D : ℝ≥0∞) * (σ.D : ℝ≥0∞)⁻¹) * (2 ^ σ.b₀ * 2⁻¹ ^ σ.b₀) := by ring
      _ = 1 := by rw [ENNReal.mul_inv_cancel hD0 hDt, Choice.two_pow_mul_inv, one_mul]
  have e2 : (2⁻¹ : ℝ≥0∞) ^ σ.b₀ * 2 ^ σ.b₀ = 1 := by rw [mul_comm, Choice.two_pow_mul_inv]
  have e3 : ((σ.V j : ℕ) : ℝ≥0∞) * ((σ.V j : ℕ) : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hV0 hVt
  have e4 : (2 : ℝ≥0∞) ^ σ.d * 2⁻¹ ^ (∑ h, t h + σ.d) = 2⁻¹ ^ (∑ h, t h) := by
    rw [pow_add]
    calc (2 : ℝ≥0∞) ^ σ.d * (2⁻¹ ^ (∑ h, t h) * 2⁻¹ ^ σ.d)
        = 2⁻¹ ^ (∑ h, t h) * (2 ^ σ.d * 2⁻¹ ^ σ.d) := by ring
      _ = _ := by rw [Choice.two_pow_mul_inv, mul_one]
  calc 2 ^ σ.d * ((σ.V j : ℕ) : ℝ≥0∞) * ((σ.D : ℝ≥0∞) * 2⁻¹ ^ σ.b₀) ^ (i : ℕ) * 2⁻¹ ^ σ.b₀ *
        (2⁻¹ ^ (∑ h, t h + σ.d) * ((2 ^ σ.b₀ / (σ.D : ℝ≥0∞)) ^ (i : ℕ) * 2 ^ σ.b₀) *
          ((σ.V j : ℕ) : ℝ≥0∞)⁻¹)
      = (2 ^ σ.d * 2⁻¹ ^ (∑ h, t h + σ.d)) *
        (((σ.D : ℝ≥0∞) * 2⁻¹ ^ σ.b₀) ^ (i : ℕ) * (2 ^ σ.b₀ / (σ.D : ℝ≥0∞)) ^ (i : ℕ)) *
        (2⁻¹ ^ σ.b₀ * 2 ^ σ.b₀) * (((σ.V j : ℕ) : ℝ≥0∞) * ((σ.V j : ℕ) : ℝ≥0∞)⁻¹) := by ring
    _ = _ := by rw [e1, e2, e3, e4, mul_one, mul_one, mul_one]

open Classical in
theorem term_tail (hb : 0 < σ.b₀) (p : σ.Pt) (j : Fin σ.J) (i : Fin σ.d) :
    (σ.compRun (.inr (j, i))).weight (fun _ tr =>
      if σ.Mem p (.inr (j, i), tr.output) then ((σ.size (.inr (j, i), tr.output) : ℕ) : ℝ≥0∞)⁻¹
        else 0) =
      if j = p.1 then (∏ h : Fin σ.d, axisLaw σ.b₀ i h (p.2.1 h)) * ((σ.V j : ℕ) : ℝ≥0∞)⁻¹
        else 0 := by
  rw [weight_tail hb j i (fun t => if σ.Mem p (.inr (j, i), t) then
    ((σ.size (.inr (j, i), t) : ℕ) : ℝ≥0∞)⁻¹ else 0), tsum_eq_single p.2.1 fun t ht => by simp [Mem, ht]]
  by_cases hj : j = p.1 <;> simp [Mem, size, hj]

/-- First exit axis of a tail point. -/
theorem first_exit {t : Fin σ.d → ℕ} (h : ¬ σ.InHead t) :
    ∃ i : Fin σ.d, (∀ h : Fin σ.d, h < i → t h < σ.b₀) ∧ σ.b₀ ≤ t i := by
  have hne : (Finset.univ.filter fun i => σ.b₀ ≤ t i).Nonempty := by
    unfold InHead at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i, by simpa using hi⟩
  refine ⟨_, fun h hh => ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
  by_contra hc
  exact absurd (Finset.min'_le _ h (by simpa using hc)) (not_le.mpr hh)

/-- Sections 15.4–15.5: with uniform free residues, the labeled point p has probability
e′(p) / W′. -/
theorem pointLaw_eq (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) (p : σ.Pt) :
    σ.pointLaw num p = σ.env num p / σ.total num := by
  classical
  unfold pointLaw
  rw [weight_sampler hT (fun o => if σ.Mem p o then ((σ.size o : ℕ) : ℝ≥0∞)⁻¹ else 0)]
  have coef (c : σ.Comp) : (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) =
      σ.mass num c / σ.total num := by
    rw [wt_eq, total_cw_eq, ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  simp only [coef, div_eq_mul_inv, mul_right_comm _ (σ.total num)⁻¹]
  rw [← Finset.sum_mul]
  congr 1
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_prod_type]
  simp only [show ∀ x : σ.HIdx, σ.compRun (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from
    fun _ => rfl, weight_pure]
  simp only [term_tail hb p]
  by_cases hp : σ.InHead p.2.1
  · -- head point: only its own rectangle contributes
    have tail0 (i : Fin σ.d) :
        (∏ h : Fin σ.d, axisLaw σ.b₀ i h (p.2.1 h)) = 0 := by
      by_contra hne
      exact absurd (tail_support hne).2 (not_le.mpr (hp i))
    simp only [tail0, zero_mul, ite_self, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (σ.idx p hp)]
    · rw [ite_eq_left (mem_head_iff.mpr ⟨hp, rfl⟩), env, dite_eq_left hp, mass]
      have hF0 : ((σ.free (σ.idx p hp).1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        have : 0 < σ.free (σ.idx p hp).1 := Finset.prod_pos fun i _ => Nat.two_pow_pos _
        exact_mod_cast this.ne'
      rw [show σ.size (.inl (σ.idx p hp), fun i => ((σ.idx p hp).2.1 i : ℕ)) =
        σ.free (σ.idx p hp).1 from rfl, mul_assoc,
        ENNReal.mul_inv_cancel hF0 (ENNReal.natCast_ne_top _), mul_one]
      rfl
    · intro x _ hx
      rw [ite_eq_right fun hm => hx (by obtain ⟨_, e⟩ := mem_head_iff.mp hm; exact e)]
      exact mul_zero _
    · simp
  · -- tail point: only the component of its first exit axis contributes
    have head0 : ∀ x : σ.HIdx, (σ.mass num (.inl x) *
        if σ.Mem p (.inl x, fun i => (x.2.1 i : ℕ)) then
          ((σ.size (.inl x, fun i => (x.2.1 i : ℕ)) : ℕ) : ℝ≥0∞)⁻¹ else 0) = 0 := fun x => by
      rw [ite_eq_right fun hm => hp (mem_head_iff.mp hm).1, mul_zero]
    simp only [head0, Finset.sum_const_zero, zero_add]
    obtain ⟨i₀, hlt, hge⟩ := first_exit hp
    rw [Finset.sum_eq_single p.1, Finset.sum_eq_single i₀]
    · rw [ite_eq_left rfl, mass_tail_mul hb hlt hge, env, dite_eq_right hp]
    · intro i _ hi
      rw [ite_eq_left rfl]
      by_cases hne : (∏ h : Fin σ.d, axisLaw σ.b₀ i h (p.2.1 h)) = 0
      · rw [hne, zero_mul, mul_zero]
      · exfalso
        obtain ⟨hlt', hge'⟩ := tail_support hne
        rcases lt_or_gt_of_ne hi with h | h
        · exact absurd hge' (not_le.mpr (hlt i h))
        · exact absurd hge (not_le.mpr (hlt' i₀ h))
    · simp
    · intro j _ hj
      simp [hj]
    · simp

/-! ## W′ is the sum of e′ -/

theorem card_prefix {e r c : ℕ} (hc : c < 2 ^ min e r) :
    (Finset.univ.filter fun a : Fin (2 ^ e) => (a : ℕ) / 2 ^ (e - r) = c).card = 2 ^ (e - r) := by
  have hm : 0 < 2 ^ (e - r) := Nat.two_pow_pos _
  have hN : (c + 1) * 2 ^ (e - r) ≤ 2 ^ e := by
    calc (c + 1) * 2 ^ (e - r) ≤ 2 ^ min e r * 2 ^ (e - r) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ e := by rw [← pow_add]; congr 1; omega
  rw [← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun a : Fin (2 ^ e) => (a : ℕ) / 2 ^ (e - r) = c).map Fin.valEmbedding =
      Finset.Ico (c * 2 ^ (e - r)) ((c + 1) * 2 ^ (e - r)) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hm⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨a, h2.trans_le hN⟩, ?_, rfl⟩
      refine le_antisymm ?_ ((Nat.le_div_iff_mul_le hm).mpr h1)
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr h2)
  rw [this, Nat.card_Ico, ← Nat.sub_mul]
  simp

/-- A depth-r₀ prefix has exactly |Q| residues. -/
theorem card_pre {j : Fin σ.J} (c : σ.Pre j) :
    (Finset.univ.filter fun a : σ.Addr j => ∀ i, (c i : ℕ) = (σ.pre a i : ℕ)).card = σ.free j := by
  have : (Finset.univ.filter fun a : σ.Addr j => ∀ i, (c i : ℕ) = (σ.pre a i : ℕ)) =
      Fintype.piFinset fun i => Finset.univ.filter fun x : Fin (2 ^ σ.e j i) =>
        (x : ℕ) / 2 ^ (σ.e j i - σ.r₀) = c i := by
    ext a
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact forall_congr' fun i => eq_comm
  rw [this, Fintype.card_piFinset, free]
  exact Finset.prod_congr rfl fun i _ => card_prefix (c i).isLt

theorem free_pos (j : Fin σ.J) : 0 < σ.free j := Finset.prod_pos fun _ _ => Nat.two_pow_pos _

theorem V_pos (j : Fin σ.J) : 0 < σ.V j := Finset.prod_pos fun _ _ => Nat.two_pow_pos _

theorem card_addr (j : Fin σ.J) : Fintype.card (σ.Addr j) = σ.V j := by
  simp [Fintype.card_pi, V]

open Classical in
/-- Every proposal box carries total point mass one. -/
theorem box_sum (o : σ.Comp × (Fin σ.d → ℕ))
    (ho : ∀ x, o.1 = .inl x → o.2 = fun i => (x.2.1 i : ℕ)) :
    ∑' p : σ.Pt, (if σ.Mem p o then ((σ.size o : ℕ) : ℝ≥0∞)⁻¹ else 0) = 1 := by
  obtain ⟨c, t⟩ := o
  rw [tsum_sigma']
  have inner (j : Fin σ.J) : ∑' q : (Fin σ.d → ℕ) × σ.Addr j,
      (if σ.Mem ⟨j, q⟩ (c, t) then ((σ.size (c, t) : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ∑ a : σ.Addr j, (if σ.Mem ⟨j, (t, a)⟩ (c, t) then ((σ.size (c, t) : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
    rw [tsum_prod', tsum_eq_single t, tsum_fintype]
    intro t' ht'
    refine tsum_eq_zero_iff.mpr fun a => ?_
    cases c with
    | inl x => simp [Mem, Ne.symm ht']
    | inr ji => simp [Mem, Ne.symm ht']
  simp only [inner]
  cases c with
  | inl x =>
    rw [tsum_eq_single x.1]
    · simp only [Mem, true_and, size]
      have := σ.card_pre x.2.2
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [this]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (σ.free_pos x.1).ne')
        (ENNReal.natCast_ne_top _)
    · intro j hj
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [Mem, Ne.symm hj]
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    rw [tsum_eq_single j]
    · simp only [Mem, and_self, ite_true, size, Finset.sum_const, Finset.card_univ, card_addr,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast (σ.V_pos j).ne')
        (ENNReal.natCast_ne_top _)
    · intro j' hj
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [Mem, Ne.symm hj]

/-- The proposal halts with probability one and its point probabilities sum to one. -/
theorem total_sampler (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.sampler num).weight (fun _ _ => 1) = 1 := by
  have := weight_sampler hT (fun _ => (1 : ℝ≥0∞))
  rw [this]
  have hc (c : σ.Comp) : (σ.compRun c).weight (fun _ _ => (1 : ℝ≥0∞)) = 1 := by
    cases c with
    | inl x => exact weight_pure _ _
    | inr ji => exact total_seq (fun k => total_axis hb _ k) _ _
  simp only [hc, mul_one]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← total_cw]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hT.ne') (ENNReal.natCast_ne_top _)

theorem sum_pointLaw (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    ∑' p, σ.pointLaw num p = 1 := by
  classical
  unfold pointLaw
  rw [← weight_tsum']
  rw [weight_sampler hT (fun o => ∑' p : σ.Pt,
    if σ.Mem p o then ((σ.size o : ℕ) : ℝ≥0∞)⁻¹ else 0)]
  have hc (c : σ.Comp) : (σ.compRun c).weight (fun _ tr => ∑' p : σ.Pt,
      if σ.Mem p (c, tr.output) then ((σ.size (c, tr.output) : ℕ) : ℝ≥0∞)⁻¹ else 0) = 1 := by
    cases c with
    | inl x =>
      rw [show σ.compRun (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from rfl, weight_pure]
      exact σ.box_sum _ fun x' h => by cases h; rfl
    | inr ji =>
      rw [Run.weight_congr _ fun u tr _ => σ.box_sum (.inr ji, tr.output) fun x h => by cases h]
      exact total_seq (fun k => total_axis hb _ k) _ _
  simp only [hc, mul_one]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← total_cw]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hT.ne') (ENNReal.natCast_ne_top _)

theorem total_pos (hT : 0 < Choice.total (σ.cw num)) : σ.total num ≠ 0 := by
  intro h
  have := σ.total_cw_eq num
  rw [h, mul_zero] at this
  exact hT.ne' (by exact_mod_cast this)

theorem total_ne_top : σ.total num ≠ ⊤ := by
  have := σ.total_cw_eq num
  intro h
  rw [h, ENNReal.mul_top (by simp)] at this
  exact ENNReal.natCast_ne_top _ this

/-- W′ = ∑ e′: the component masses add up to the refined envelope. -/
theorem tsum_env (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    ∑' p, σ.env num p = σ.total num := by
  have h := sum_pointLaw hb hT
  simp only [pointLaw_eq hb hT, div_eq_mul_inv, ENNReal.tsum_mul_right] at h
  rw [← div_eq_mul_inv, ENNReal.div_eq_one_iff (total_pos hT) total_ne_top] at h
  exact h

/-! ## Uniform number of components -/

/-- Section 15.2: at most J b₀^d 2^(d r₀) head rectangles and J d tail components, a bound that
does not depend on the input. -/
theorem card_comp : Fintype.card σ.Comp ≤
    σ.J * (σ.b₀ ^ σ.d * 2 ^ (σ.d * σ.r₀)) + σ.J * σ.d := by
  rw [Fintype.card_sum]
  refine Nat.add_le_add ?_ (by simp)
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_pi,
    Fintype.card_fin]
  refine (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  calc ∏ i, 2 ^ min (σ.e j i) σ.r₀ ≤ ∏ _i : Fin σ.d, 2 ^ σ.r₀ :=
        Finset.prod_le_prod fun i _ => Nat.pow_le_pow_right two_pos (min_le_right _ _)
    _ = 2 ^ (σ.d * σ.r₀) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-! ## Selection bits, selection time and the moments of K -/

/-- Chapter 14: choosing the component reads at most 2 · #components bits on average. -/
theorem choice_bits (hT : 0 < Choice.total (σ.cw num)) :
    (σ.choiceRun num).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * Fintype.card σ.Comp := by
  rw [choiceRun, Choice.weight_mapOut]
  exact Choice.expected_depth hT

/-- Chapter 14 with the EXT-08 charges: the expected selection time. -/
theorem choice_time (hT : 0 < Choice.total (σ.cw num)) :
    (σ.choiceRun num).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (Choice.timeFactor (σ.cw num)) *
        Choice.timeConst (Fintype.card σ.Comp) (Multiply.multiplyBudget.degree + 1) := by
  rw [choiceRun, Choice.weight_mapOut]
  exact Choice.selection_time hT

/-- The bound M = (2 (3/2)^b₀)^d on E (3/2)^K for one proposal. -/
noncomputable def expBound : ℝ≥0∞ := (2 * Choice.base ^ σ.b₀) ^ σ.d

theorem expBound_ne_top : σ.expBound ≠ ⊤ := by
  unfold expBound Choice.base
  exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))

theorem comp_exp (hb : 0 < σ.b₀) (c : σ.Comp) :
    (σ.compRun c).weight (fun _ t => Choice.base ^ (∑ i, t.output i)) ≤ σ.expBound := by
  cases c with
  | inl x =>
    rw [show σ.compRun (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from rfl, weight_pure]
    simp only
    calc Choice.base ^ (∑ i, (x.2.1 i : ℕ)) ≤ Choice.base ^ (σ.d * σ.b₀) :=
          pow_le_pow_right₀ one_le_base (σ.hK_le x)
      _ = (Choice.base ^ σ.b₀) ^ σ.d := by rw [← pow_mul, mul_comm]
      _ ≤ σ.expBound := pow_le_pow_left₀ zero_le
          (le_mul_of_one_le_left zero_le one_le_two) _
  | inr ji =>
    exact seq_exp (fun k => axis_exp hb _ k) _ _

/-- E (3/2)^K ≤ (2 (3/2)^b₀)^d for the block sum K of one proposal, whatever the weights. -/
theorem sampler_exp (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.sampler num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ σ.expBound := by
  rw [weight_sampler hT (fun o => Choice.base ^ (∑ i, o.2 i))]
  calc ∑ c, (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) *
        (σ.compRun c).weight (fun _ tr => Choice.base ^ (∑ i, tr.output i))
      ≤ ∑ c, (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) * σ.expBound :=
        Finset.sum_le_sum fun c _ => mul_le_mul' le_rfl (σ.comp_exp hb c)
    _ = σ.expBound := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, ← total_cw,
        ENNReal.mul_inv_cancel (by exact_mod_cast hT.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Every fixed moment of K + 1 is bounded uniformly in the input. -/
theorem sampler_moment (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (σ.sampler num).weight (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
        C * σ.expBound := by
  obtain ⟨C, hC, h⟩ := Choice.poly_le_base r
  refine ⟨C, hC, ?_⟩
  calc (σ.sampler num).weight (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r)
      ≤ (σ.sampler num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i) * C) :=
        Run.weight_mono _ fun _ t _ => (h _).trans (le_of_eq (mul_comm _ _))
    _ = (σ.sampler num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) * C :=
        Run.weight_mul _ _ _
    _ ≤ σ.expBound * C := mul_le_mul' (sampler_exp hb hT) le_rfl
    _ = C * σ.expBound := mul_comm _ _

/-! ## Bit length of the integer weights -/

theorem free_le_V (j : Fin σ.J) : σ.free j ≤ σ.V j :=
  Finset.prod_le_prod fun _ _ => Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)

/-- Each integer weight is at most 2^(S+d) V_j when the heights are at most one. -/
theorem wt_le (hnum : ∀ x, num x ≤ 2 ^ (σ.P + 1)) (c : σ.Comp) :
    σ.wt num c ≤ 2 ^ (σ.S + σ.d) * ∑ j, σ.V j := by
  cases c with
  | inl x =>
    have hV : σ.V x.1 ≤ ∑ j, σ.V j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x.1)
    calc σ.wt num (.inl x) = 2 ^ (σ.d * σ.b₀ - σ.hK x) * num x * σ.free x.1 := rfl
      _ ≤ 2 ^ (σ.d * σ.b₀) * 2 ^ (σ.P + 1) * σ.V x.1 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)) (hnum x))
            (σ.free_le_V x.1)
      _ = 2 ^ σ.S * σ.V x.1 := by rw [← pow_add, S, Nat.add_assoc]
      _ ≤ 2 ^ (σ.S + σ.d) * ∑ j, σ.V j :=
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)) hV
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    have hV : σ.V j ≤ ∑ j, σ.V j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have hi : σ.b₀ * (i + 1) ≤ σ.S + σ.d := by
      have : σ.b₀ * (i + 1) ≤ σ.b₀ * σ.d := Nat.mul_le_mul_left _ i.isLt
      simp only [S]; nlinarith
    have hD : σ.D ^ (i : ℕ) ≤ 2 ^ (σ.b₀ * (i + 1)) := by
      calc σ.D ^ (i : ℕ) ≤ (2 ^ σ.b₀) ^ (i : ℕ) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ = 2 ^ (σ.b₀ * i) := by rw [← pow_mul]
        _ ≤ 2 ^ (σ.b₀ * (i + 1)) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
    calc σ.wt num (.inr (j, i)) = 2 ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * σ.V j * σ.D ^ (i : ℕ) := rfl
      _ ≤ 2 ^ (σ.S + σ.d - σ.b₀ * (i + 1)) * σ.V j * 2 ^ (σ.b₀ * (i + 1)) := by gcongr
      _ = 2 ^ (σ.S + σ.d) * σ.V j := by
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]
      _ ≤ 2 ^ (σ.S + σ.d) * ∑ j, σ.V j := Nat.mul_le_mul_left _ hV

/-- Section 15.4: the integer weights have S + d + O(1) + bits(∑ V_j) bits, i.e. O(L) bits at fixed
parameters. -/
theorem len_cw (hnum : ∀ x, num x ≤ 2 ^ (σ.P + 1)) :
    Choice.len (σ.cw num) ≤
      (Fintype.card σ.Comp).size + (σ.S + σ.d) + (∑ j, σ.V j).size := by
  rw [Choice.len, total_cw, Nat.size_le]
  have hsum : ∑ c, σ.wt num c ≤ Fintype.card σ.Comp * (2 ^ (σ.S + σ.d) * ∑ j, σ.V j) := by
    calc ∑ c, σ.wt num c ≤ ∑ _c : σ.Comp, 2 ^ (σ.S + σ.d) * ∑ j, σ.V j :=
          Finset.sum_le_sum fun c _ => wt_le hnum c
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine lt_of_le_of_lt hsum ?_
  have h1 := Nat.lt_size_self (Fintype.card σ.Comp)
  have h2 := Nat.lt_size_self (∑ j, σ.V j)
  calc Fintype.card σ.Comp * (2 ^ (σ.S + σ.d) * ∑ j, σ.V j)
      < 2 ^ (Fintype.card σ.Comp).size * (2 ^ (σ.S + σ.d) * 2 ^ (∑ j, σ.V j).size) := by
        exact Nat.mul_lt_mul_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2.le) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- A point of positive refined mass makes the integer weights positive. -/
theorem cw_pos (hb : 0 < σ.b₀) {p : σ.Pt} (hp : σ.env num p ≠ 0) :
    0 < Choice.total (σ.cw num) := by
  rw [total_cw]
  have key : ∃ c, σ.wt num c ≠ 0 := by
    by_cases hh : σ.InHead p.2.1
    · refine ⟨.inl (σ.idx p hh), ?_⟩
      rw [env, dite_eq_left hh, u] at hp
      have hn : num (σ.idx p hh) ≠ 0 := fun h => hp (by simp [h])
      simp only [wt]
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hn) (σ.free_pos _).ne'
    · obtain ⟨i₀, -, -⟩ := first_exit hh
      refine ⟨.inr (p.1, i₀), ?_⟩
      simp only [wt]
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) (σ.V_pos _).ne')
        (pow_ne_zero _ (Nat.one_le_iff_ne_zero.mp (σ.D_pos hb)))
  obtain ⟨c, hc⟩ := key
  exact (Nat.pos_of_ne_zero hc).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ c))

/-- One proposal reads, on average, the selection work plus at most d (truncWork b₀ + 4) for the
block indices; the free residues are left unread. -/
theorem sampler_work (hb : 0 < σ.b₀) :
    (σ.sampler num).weight work ≤ (σ.choiceRun num).weight work + σ.d * (truncWork σ.b₀ + 4) := by
  refine work_bind _ _ (fun c => ?_) fun c => ?_
  · rw [Choice.weight_mapOut]
    cases c with
    | inl x => exact weight_pure _ _
    | inr ji => exact total_seq (fun k => total_axis hb _ k) _ _
  · rw [work_mapOut]
    cases c with
    | inl x =>
      rw [show σ.compRun (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from rfl, weight_pure]
      simp [work]
    | inr ji => exact work_seq (fun k => total_axis hb _ k) (fun k => work_axis hb _ k) _ _

/-- The component choice: at most 2 · #components bits plus the Chapter 14 selection time. -/
theorem choice_work (hT : 0 < Choice.total (σ.cw num)) :
    (σ.choiceRun num).weight work ≤ 2 * Fintype.card σ.Comp +
      ENNReal.ofReal (Choice.timeFactor (σ.cw num)) *
        Choice.timeConst (Fintype.card σ.Comp) (Multiply.multiplyBudget.degree + 1) := by
  have e : (σ.choiceRun num).weight work = (σ.choiceRun num).weight (fun u _ => (u.length : ℝ≥0∞)) +
      (σ.choiceRun num).weight (fun _ t => (t.steps : ℝ≥0∞)) := by
    rw [← Run.weight_add]; exact Run.weight_congr _ fun _ _ _ => by simp [work]
  rw [e]
  exact add_le_add (choice_bits hT) (choice_time hT)

/-! ### Selection by the machine program of ticket 31 -/

/-- A prefix-free code of the selected index. -/
def idxCode (N : ℕ) : Code (Fin N) where
  enc j := Code.nat.enc j.val
  prefix_free h := by
    obtain ⟨h1, h2⟩ := Code.nat.prefix_free h
    exact ⟨Fin.ext h1, h2⟩

/-- The cost function of Chapter 14 changes only the step counts of the leaves. -/
theorem run_leaf_cost {N : ℕ} (W : Fin N → ℕ) (c₁ c₂ : ℕ → ℕ) (u : List Bool) :
    (Choice.run W c₁).leaf u = ((Choice.run W c₂).leaf u).map
      fun t => ⟨t.output, Choice.steps c₁ u.length, 0⟩ := by
  simp only [Choice.run]
  split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- Ticket 31's machine selection `chooseCmd` has the leaves and outputs of the model selection
with any cost function. -/
theorem actual_weight {N : ℕ} (W : Fin N → ℕ) (hS : 0 < Choice.total W) (E : Code (Fin N))
    (cost : ℕ → ℕ) (g : List Bool → Fin N → ℝ≥0∞) :
    (Choice.actual W E).weight (fun u t => g u t.output) =
      (Choice.run W cost).weight (fun u t => g u t.output) := by
  unfold Run.weight
  refine tsum_congr fun u => ?_
  rw [run_leaf_cost W cost (Choice.loopCost (Choice.testCost W E)) u]
  cases e : (Choice.run W (Choice.loopCost (Choice.testCost W E))).leaf u with
  | none => rw [Choice.choose_none W E hS e]; rfl
  | some t =>
    obtain ⟨v, hv, ho, -⟩ := Choice.choose_exec W E e
    rw [hv]
    simp [ho]

/-- The component choice executed by ticket 31's `chooseCmd` on the weights `cw`. -/
noncomputable def choiceAct (σ : Setup) (num : σ.HIdx → ℕ) : Run σ.Comp :=
  Choice.mapOut (Fintype.equivFin σ.Comp).symm (Choice.actual (σ.cw num) (idxCode _))

/-- The proposal with the machine component choice. -/
noncomputable def samplerAct (σ : Setup) (num : σ.HIdx → ℕ) : Run (σ.Comp × (Fin σ.d → ℕ)) :=
  (σ.choiceAct num).bind fun c => Choice.mapOut (fun t => (c, t)) (σ.compRun c)

theorem choiceAct_weight (hT : 0 < Choice.total (σ.cw num)) (g : List Bool → σ.Comp → ℝ≥0∞) :
    (σ.choiceAct num).weight (fun u t => g u t.output) =
      (σ.choiceRun num).weight (fun u t => g u t.output) := by
  rw [choiceAct, choiceRun, Choice.weight_mapOut, Choice.weight_mapOut]
  exact actual_weight _ hT _ _ fun u k => g u ((Fintype.equivFin σ.Comp).symm k)

/-- Every functional of the bits read and the output, in particular the point law, the
selection bits and the moments of K, is the same for the machine choice. -/
theorem samplerAct_weight (hT : 0 < Choice.total (σ.cw num))
    (G : List Bool → σ.Comp × (Fin σ.d → ℕ) → ℝ≥0∞) :
    (σ.samplerAct num).weight (fun u t => G u t.output) =
      (σ.sampler num).weight (fun u t => G u t.output) := by
  rw [samplerAct, sampler, Run.weight_bind, Run.weight_bind]
  exact choiceAct_weight hT fun u c =>
    (Choice.mapOut (fun t => (c, t)) (σ.compRun c)).weight fun v t' => G (u ++ v) t'.output

theorem hasLaw_choiceAct (hT : 0 < Choice.total (σ.cw num)) :
    HasLaw (σ.choiceAct num) fun c => (σ.wt num c : ℝ≥0∞) / Choice.total (σ.cw num) :=
  fun g => (choiceAct_weight hT fun _ c => g c).trans (hasLaw_choiceRun hT g)

open Classical in
theorem pointLaw_act (hT : 0 < Choice.total (σ.cw num)) (p : σ.Pt) :
    (σ.samplerAct num).weight (fun _ tr =>
      if σ.Mem p tr.output then ((σ.size tr.output : ℕ) : ℝ≥0∞)⁻¹ else 0) = σ.pointLaw num p :=
  samplerAct_weight hT fun _ o => if σ.Mem p o then ((σ.size o : ℕ) : ℝ≥0∞)⁻¹ else 0

theorem choiceAct_bits (hT : 0 < Choice.total (σ.cw num)) :
    (σ.choiceAct num).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * Fintype.card σ.Comp :=
  (choiceAct_weight hT fun u _ => (u.length : ℝ≥0∞)).trans_le (choice_bits hT)

/-- Ticket 31, machine level: the expected steps of `chooseCmd`, its setup included. -/
theorem choiceAct_time (hT : 0 < Choice.total (σ.cw num)) :
    (σ.choiceAct num).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      Choice.initCost (σ.cw num) + (Choice.factor (σ.cw num) (idxCode _) : ℝ≥0∞) *
        Choice.timeConst (Fintype.card σ.Comp) 1 := by
  rw [choiceAct, Choice.weight_mapOut]
  exact Choice.choose_time _ _ hT

theorem samplerAct_exp (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.samplerAct num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ σ.expBound :=
  (samplerAct_weight hT fun _ o => Choice.base ^ (∑ i, o.2 i)).trans_le (sampler_exp hb hT)

theorem samplerAct_moment (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (σ.samplerAct num).weight (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
        C * σ.expBound := by
  obtain ⟨C, hC, h⟩ := sampler_moment hb hT r
  exact ⟨C, hC, (samplerAct_weight hT fun _ o => ((∑ i, o.2 i + 1 : ℕ) : ℝ≥0∞) ^ r).trans_le h⟩

/-- One proposal with the machine choice: bits plus steps. -/
theorem samplerAct_work (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.samplerAct num).weight work ≤ 2 * Fintype.card σ.Comp +
      (Choice.initCost (σ.cw num) + (Choice.factor (σ.cw num) (idxCode _) : ℝ≥0∞) *
        Choice.timeConst (Fintype.card σ.Comp) 1) + σ.d * (truncWork σ.b₀ + 4) := by
  have h1 : (σ.samplerAct num).weight work ≤ (σ.choiceAct num).weight work +
      σ.d * (truncWork σ.b₀ + 4) := by
    refine work_bind _ _ (fun c => ?_) fun c => ?_
    · rw [Choice.weight_mapOut]
      cases c with
      | inl x => exact weight_pure _ _
      | inr ji => exact total_seq (fun k => total_axis hb _ k) _ _
    · rw [work_mapOut]
      cases c with
      | inl x =>
        rw [show σ.compRun (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from rfl, weight_pure]
        simp [work]
      | inr ji => exact work_seq (fun k => total_axis hb _ k) (fun k => work_axis hb _ k) _ _
  have e : (σ.choiceAct num).weight work = (σ.choiceAct num).weight (fun u _ => (u.length : ℝ≥0∞)) +
      (σ.choiceAct num).weight (fun _ t => (t.steps : ℝ≥0∞)) := by
    rw [← Run.weight_add]; exact Run.weight_congr _ fun _ _ _ => by simp [work]
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [e]
  exact add_le_add (choiceAct_bits hT) (choiceAct_time hT)

/-! ### Tail indices by the machine program of ticket 31 -/

/-- The truncated geometric index, drawn by `chooseCmd` on the weights 2^(b−1−s). -/
noncomputable def truncAct (b : ℕ) : Run ℕ :=
  Choice.mapOut Fin.val (Choice.actual (truncW b) (idxCode b))

noncomputable def axisAct (b i h : ℕ) : Run ℕ :=
  if h < i then truncAct b else if h = i then shifted b else Choice.geo

theorem truncAct_weight {b : ℕ} (hb : 0 < b) (g : List Bool → ℕ → ℝ≥0∞) :
    (truncAct b).weight (fun u t => g u t.output) = (trunc b).weight (fun u t => g u t.output) := by
  rw [truncAct, trunc, Choice.weight_mapOut, Choice.weight_mapOut]
  exact actual_weight _ (total_truncW_pos hb) _ _ fun u k => g u k.val

theorem axisAct_weight {b : ℕ} (hb : 0 < b) (i h : ℕ) (g : List Bool → ℕ → ℝ≥0∞) :
    (axisAct b i h).weight (fun u t => g u t.output) =
      (axis b i h).weight (fun u t => g u t.output) := by
  unfold axisAct axis
  split_ifs
  · exact truncAct_weight hb g
  · rfl
  · rfl

theorem seq_weight_congr {R R' : ℕ → Run ℕ}
    (h : ∀ k (g : List Bool → ℕ → ℝ≥0∞),
      (R k).weight (fun u t => g u t.output) = (R' k).weight (fun u t => g u t.output)) :
    ∀ n k (g : List Bool → (Fin n → ℕ) → ℝ≥0∞),
      (seq R n k).weight (fun u t => g u t.output) = (seq R' n k).weight (fun u t => g u t.output)
  | 0, _, _ => rfl
  | n + 1, k, g => by
    rw [seq, seq, Run.weight_bind, Run.weight_bind]
    simp only [Choice.weight_mapOut]
    have ih (u : List Bool) (o : ℕ) :
        (seq R n (k + 1)).weight (fun v t' => g (u ++ v) (push o t'.output)) =
          (seq R' n (k + 1)).weight (fun v t' => g (u ++ v) (push o t'.output)) :=
      seq_weight_congr h n (k + 1) fun v o' => g (u ++ v) (push o o')
    simp only [ih]
    exact h k fun u o => (seq R' n (k + 1)).weight (fun v t' => g (u ++ v) (push o t'.output))

/-- Block indices of a component with the truncated draws of `chooseCmd`. -/
noncomputable def compRunM (σ : Setup) : σ.Comp → Run (Fin σ.d → ℕ)
  | .inl x => pureRun fun i => x.2.1 i
  | .inr (_, i) => seq (axisAct σ.b₀ i) σ.d 0

theorem compRunM_weight (hb : 0 < σ.b₀) (c : σ.Comp) (g : List Bool → (Fin σ.d → ℕ) → ℝ≥0∞) :
    (σ.compRunM c).weight (fun u t => g u t.output) = (σ.compRun c).weight (fun u t => g u t.output) := by
  cases c with
  | inl x => rfl
  | inr ji => exact seq_weight_congr (fun k g => axisAct_weight hb _ k g) _ _ g

/-- The proposal on machine commands: component choice and truncated draws by `chooseCmd`,
geometric draws by `Choice.geo`. -/
noncomputable def samplerM (σ : Setup) (num : σ.HIdx → ℕ) : Run (σ.Comp × (Fin σ.d → ℕ)) :=
  (σ.choiceAct num).bind fun c => Choice.mapOut (fun t => (c, t)) (σ.compRunM c)

/-- Every functional of the bits read and the output is that of the model proposal. -/
theorem samplerM_weight (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num))
    (G : List Bool → σ.Comp × (Fin σ.d → ℕ) → ℝ≥0∞) :
    (σ.samplerM num).weight (fun u t => G u t.output) =
      (σ.sampler num).weight (fun u t => G u t.output) := by
  refine Eq.trans ?_ (samplerAct_weight hT G)
  rw [samplerM, samplerAct, Run.weight_bind, Run.weight_bind]
  congr 1
  funext u t
  simp only [Choice.weight_mapOut]
  exact compRunM_weight hb t.output fun v o => G (u ++ v) (t.output, o)

/-- Bits and steps of one truncated draw by `chooseCmd`. -/
noncomputable def truncWorkM (b : ℕ) : ℝ≥0∞ :=
  2 * b + (Choice.initCost (truncW b) + (Choice.factor (truncW b) (idxCode b) : ℝ≥0∞) *
    Choice.timeConst b 1)

theorem work_truncAct {b : ℕ} (hb : 0 < b) : (truncAct b).weight work ≤ truncWorkM b := by
  have e : (truncAct b).weight work = (truncAct b).weight (fun u _ => (u.length : ℝ≥0∞)) +
      (truncAct b).weight (fun _ t => (t.steps : ℝ≥0∞)) := by
    rw [← Run.weight_add]; exact Run.weight_congr _ fun _ _ _ => by simp [work]
  rw [e, truncWorkM]
  gcongr
  · rw [truncAct_weight hb fun u _ => (u.length : ℝ≥0∞), trunc, Choice.weight_mapOut]
    simpa using Choice.expected_depth (total_truncW_pos hb)
  · rw [truncAct, Choice.weight_mapOut]
    exact Choice.choose_time _ _ (total_truncW_pos hb)

theorem total_axisAct {b : ℕ} (hb : 0 < b) (i h : ℕ) :
    (axisAct b i h).weight (fun _ _ => 1) = 1 :=
  (axisAct_weight hb i h fun _ _ => 1).trans (total_axis hb i h)

theorem work_axisAct {b : ℕ} (hb : 0 < b) (i h : ℕ) :
    (axisAct b i h).weight work ≤ truncWorkM b + 4 := by
  unfold axisAct
  split_ifs
  · exact (work_truncAct hb).trans le_self_add
  · rw [shifted, work_mapOut, work_geo]; exact le_add_self
  · rw [work_geo]; exact le_add_self

/-- One proposal on machine commands: bits plus steps. -/
theorem samplerM_work (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.samplerM num).weight work ≤ 2 * Fintype.card σ.Comp +
      (Choice.initCost (σ.cw num) + (Choice.factor (σ.cw num) (idxCode _) : ℝ≥0∞) *
        Choice.timeConst (Fintype.card σ.Comp) 1) + σ.d * (truncWorkM σ.b₀ + 4) := by
  have h1 : (σ.samplerM num).weight work ≤ (σ.choiceAct num).weight work +
      σ.d * (truncWorkM σ.b₀ + 4) := by
    refine work_bind _ _ (fun c => ?_) fun c => ?_
    · rw [Choice.weight_mapOut]
      cases c with
      | inl x => exact weight_pure _ _
      | inr ji => exact total_seq (fun k => total_axisAct hb _ k) _ _
    · rw [work_mapOut]
      cases c with
      | inl x =>
        rw [show σ.compRunM (.inl x) = pureRun (fun i => (x.2.1 i : ℕ)) from rfl, weight_pure]
        simp [work]
      | inr ji => exact work_seq (fun k => total_axisAct hb _ k) (fun k => work_axisAct hb _ k) _ _
  have e : (σ.choiceAct num).weight work = (σ.choiceAct num).weight (fun u _ => (u.length : ℝ≥0∞)) +
      (σ.choiceAct num).weight (fun _ t => (t.steps : ℝ≥0∞)) := by
    rw [← Run.weight_add]; exact Run.weight_congr _ fun _ _ _ => by simp [work]
  refine h1.trans (add_le_add ?_ le_rfl)
  rw [e]
  exact add_le_add (choiceAct_bits hT) (choiceAct_time hT)

theorem samplerM_exp (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) :
    (σ.samplerM num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ σ.expBound :=
  (samplerM_weight hb hT fun _ o => Choice.base ^ (∑ i, o.2 i)).trans_le (sampler_exp hb hT)

theorem samplerM_moment (hb : 0 < σ.b₀) (hT : 0 < Choice.total (σ.cw num)) (r : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (σ.samplerM num).weight (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
        C * σ.expBound := by
  obtain ⟨C, hC, h⟩ := sampler_moment hb hT r
  exact ⟨C, hC, (samplerM_weight hb hT fun _ o => ((∑ i, o.2 i + 1 : ℕ) : ℝ≥0∞) ^ r).trans_le h⟩

end Setup

/-! ## Forming the integer weights by a straight-line program (ticket 23) -/

namespace Form
open WidthCost Cmd

variable (J d b₀ r₀ P : ℕ)

/-- Head indices for every prefix below 2^r₀; a prefix that does not exist on a short axis gets
the numerator zero. The index set depends only on J, d, b₀, r₀. -/
abbrev U := Fin J × (Fin d → Fin b₀) × (Fin d → Fin (2 ^ r₀))

/-- Components with padded head indices. -/
abbrev Comp' := U J d b₀ r₀ ⊕ (Fin J × Fin d)

/-- Register of the width n_{ji}. -/
def widthIdx (j : Fin J) (i : Fin d) : ℕ := (finProdFinEquiv (j, i) : ℕ)

/-- Register of the numerator of u. -/
noncomputable def numIdx (u : U J d b₀ r₀) : ℕ :=
  J * d + (Fintype.equivFin (U J d b₀ r₀) u : ℕ)

/-- Register of the multiplicity of u. -/
noncomputable def cIdx (u : U J d b₀ r₀) : ℕ :=
  J * d + Fintype.card (U J d b₀ r₀) + (Fintype.equivFin (U J d b₀ r₀) u : ℕ)

/-- Number of input registers. -/
def nIn : ℕ := J * d + 2 * Fintype.card (U J d b₀ r₀)

/-- max(a, c) by one sign test. -/
def maxE (a : Expr) (c : ℤ) : Expr := .sel (.sub a (.const c)) (.const c) a

theorem ifT {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifF {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- Sum of a list of expressions. -/
def sumE : List Expr → Expr
  | [] => .const 0
  | e :: es => .add e (sumE es)

/-- 1 when the prefix of u exists on every axis (c_i < n_{ji}), else 0. -/
def validE (u : U J d b₀ r₀) : Expr :=
  prodE (List.ofFn fun i => .sel (.sub (.const (u.2.2 i : ℕ)) (.var (widthIdx J d u.1 i)))
    (.const 1) (.const 0))

/-- Positive exactly when the rectangle is open: some axis with block index 0, prefix 0 and
n_{ji} > 2^r₀. -/
def gateE (u : U J d b₀ r₀) : Expr :=
  sumE (List.ofFn fun i => if (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 then
    .sub (maxE (.var (widthIdx J d u.1 i)) (2 ^ r₀ : ℕ)) (.const (2 ^ r₀ : ℕ)) else .const 0)

/-- The rounded numerator #{k < 2^(P+1) : 128 k c < a}; it equals ⌈a / (128 c)⌉
(`Link.rd_eq`). -/
def rd (a c : ℕ) : ℕ := ((Finset.range (2 ^ (P + 1))).filter fun k => 128 * k * c < a).card

/-- `rd` from the inputs a (upper endpoint numerator of the corner) and c (multiplicity), by
2^(P+1) sign tests. -/
noncomputable def roundE (u : U J d b₀ r₀) : Expr :=
  sumE (List.ofFn fun k : Fin (2 ^ (P + 1)) =>
    .sel (.sub (.mul (.const (128 * k : ℕ)) (.var (cIdx J d b₀ r₀ u))) (.var (numIdx J d b₀ r₀ u)))
      (.const 1) (.const 0))

/-- The numerator used for u: 2^(P+1) on an open rectangle, the rounded input otherwise, and 0
on a missing prefix. -/
noncomputable def numE (u : U J d b₀ r₀) : Expr :=
  .mul (validE J d b₀ r₀ u) (.sel (.sub (.const 0) (gateE J d b₀ r₀ u))
    (.const (2 ^ (P + 1) : ℕ)) (roundE J d b₀ r₀ P u))

/-- The prefix of u exists for the widths n. -/
def ValidN (n : Fin J → Fin d → ℕ) (u : U J d b₀ r₀) : Prop := ∀ i, (u.2.2 i : ℕ) < n u.1 i

/-- The open test for the widths n. -/
def GateN (n : Fin J → Fin d → ℕ) (u : U J d b₀ r₀) : Prop :=
  ∃ i, (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 ∧ 2 ^ r₀ < n u.1 i

instance (n : Fin J → Fin d → ℕ) (u : U J d b₀ r₀) : Decidable (ValidN J d b₀ r₀ n u) :=
  inferInstanceAs (Decidable (∀ _, _))

instance (n : Fin J → Fin d → ℕ) (u : U J d b₀ r₀) : Decidable (GateN J d b₀ r₀ n u) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The selected numerator; `num u` is the pair (a, c). -/
def sn (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) : ℕ :=
  if ValidN J d b₀ r₀ n u then
    (if GateN J d b₀ r₀ n u then 2 ^ (P + 1) else rd P (num u).1 (num u).2) else 0

/-- The weight of a component, times 2^(d r₀): on the head
2^(d b₀ − K) · num · ∏ max(n_{ji}, 2^r₀) with the selected numerator; on the tail
2^(S+d−b₀(i+1)) D^i 2^(d r₀) ∏ n_{ji}. -/
noncomputable def expr : Comp' J d b₀ r₀ → Expr
  | .inl u => .mul (.const (2 ^ (d * b₀ - ∑ i, (u.2.1 i : ℕ)) : ℕ))
      (.mul (numE J d b₀ r₀ P u)
        (prodE (List.ofFn fun i => maxE (.var (widthIdx J d u.1 i)) (2 ^ r₀ : ℕ))))
  | .inr (j, i) => .mul (.const (2 ^ (d * b₀ + P + 1 + d - b₀ * (i + 1)) *
        (2 ^ b₀ - 1) ^ (i : ℕ) * 2 ^ (d * r₀) : ℕ))
      (prodE (List.ofFn fun i' => .var (widthIdx J d j i')))

/-- The fixed program text, in the order of `Fintype.equivFin`. -/
noncomputable def es : List Expr :=
  List.ofFn fun k : Fin (Fintype.card (Comp' J d b₀ r₀)) =>
    expr J d b₀ r₀ P ((Fintype.equivFin (Comp' J d b₀ r₀)).symm k)

/-- Inputs: the widths n_{ji}, then the numerators a, then the multiplicities c. -/
noncomputable def inputs (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) : List ℤ :=
  List.ofFn (fun k : Fin (J * d) => (n (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 : ℤ)) ++
    (List.ofFn (fun k : Fin (Fintype.card (U J d b₀ r₀)) =>
      ((num ((Fintype.equivFin (U J d b₀ r₀)).symm k)).1 : ℤ)) ++
     List.ofFn (fun k : Fin (Fintype.card (U J d b₀ r₀)) =>
      ((num ((Fintype.equivFin (U J d b₀ r₀)).symm k)).2 : ℤ)))

/-- The formed weights. -/
def fw (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) : Comp' J d b₀ r₀ → ℕ
  | .inl u => 2 ^ (d * b₀ - ∑ i, (u.2.1 i : ℕ)) * sn J d b₀ r₀ P n num u *
      ∏ i, max (n u.1 i) (2 ^ r₀)
  | .inr (j, i) => 2 ^ (d * b₀ + P + 1 + d - b₀ * (i + 1)) * (2 ^ b₀ - 1) ^ (i : ℕ) *
      2 ^ (d * r₀) * ∏ i', n j i'

variable {J d b₀ r₀ P}

theorem length_inputs (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) :
    (inputs J d b₀ r₀ n num).length = nIn J d b₀ r₀ := by
  simp [inputs, nIn]; ring

theorem widthIdx_lt (j : Fin J) (i : Fin d) : widthIdx J d j i < J * d :=
  (finProdFinEquiv (j, i)).isLt

theorem get_ofFn {N : ℕ} (f : Fin N → ℤ) (k : Fin N) : WidthCost.get (List.ofFn f) k = f k := by
  simp [WidthCost.get, List.getD_eq_getElem?_getD]

theorem get_width (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (j : Fin J) (i : Fin d) :
    WidthCost.get (inputs J d b₀ r₀ n num) (widthIdx J d j i) = n j i := by
  unfold inputs
  rw [get_append (by simpa using widthIdx_lt j i), widthIdx, get_ofFn]
  simp

theorem get_num (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    WidthCost.get (inputs J d b₀ r₀ n num) (numIdx J d b₀ r₀ u) = (num u).1 := by
  have hu := (Fintype.equivFin (U J d b₀ r₀) u).isLt
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ] at hu
  unfold inputs numIdx WidthCost.get
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_ofFn]; omega),
    List.length_ofFn, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp only [List.length_ofFn]; exact (Fintype.equivFin _ u).isLt),
    List.getElem?_ofFn]
  simp [hu]

theorem get_c (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    WidthCost.get (inputs J d b₀ r₀ n num) (cIdx J d b₀ r₀ u) = (num u).2 := by
  have hu := (Fintype.equivFin (U J d b₀ r₀) u).isLt
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ] at hu
  unfold inputs cIdx WidthCost.get
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [List.length_ofFn]; omega),
    List.length_ofFn, Nat.add_assoc, Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp only [List.length_ofFn]; omega),
    List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn]
  simp [hu]

theorem maxE_val (vs : List ℤ) (a : Expr) (c : ℤ) : (maxE a c).val vs = max (a.val vs) c := by
  simp only [maxE, Expr.val]
  rw [max_def]
  split_ifs <;> omega

theorem sumE_val (vs : List ℤ) : ∀ es : List Expr, (sumE es).val vs = (es.map (Expr.val vs)).sum
  | [] => rfl
  | e :: es => by simp [sumE, Expr.val, sumE_val vs es]

theorem validE_val (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    (validE J d b₀ r₀ u).val (inputs J d b₀ r₀ n num) =
      if ValidN J d b₀ r₀ n u then 1 else 0 := by
  simp only [validE, prodE_val, List.map_ofFn, Function.comp_def, Expr.val, get_width,
    List.prod_ofFn]
  have e (i : Fin d) : (if ((u.2.2 i : ℕ) : ℤ) - (n u.1 i : ℤ) < 0 then (1 : ℤ) else 0) =
      if (u.2.2 i : ℕ) < n u.1 i then 1 else 0 := by
    congr 1; simp only [sub_neg, Nat.cast_lt]
  simp only [e, Fintype.prod_boole, ValidN]
  by_cases h : ∀ i, (u.2.2 i : ℕ) < n u.1 i <;> simp [h]

theorem gateE_val (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    0 ≤ (gateE J d b₀ r₀ u).val (inputs J d b₀ r₀ n num) ∧
      (0 < (gateE J d b₀ r₀ u).val (inputs J d b₀ r₀ n num) ↔ GateN J d b₀ r₀ n u) := by
  simp only [gateE, sumE_val, List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have hg (i : Fin d) : 0 ≤ (if (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 then
      Expr.sub (maxE (.var (widthIdx J d u.1 i)) (2 ^ r₀ : ℕ)) (.const (2 ^ r₀ : ℕ))
      else Expr.const 0).val (inputs J d b₀ r₀ n num) := by
    split
    · simp only [Expr.val, maxE_val, get_width]; omega
    · simp [Expr.val]
  refine ⟨Finset.sum_nonneg fun i _ => hg i, ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg fun i _ => hg i]
  simp only [Finset.mem_univ, true_and, GateN]
  refine exists_congr fun i => ?_
  split
  · rename_i h
    simp only [Expr.val, maxE_val, get_width, h, true_and]
    constructor
    · intro hp; by_contra hc; push Not at hc
      have : max (n u.1 i : ℤ) ((2 ^ r₀ : ℕ) : ℤ) = ((2 ^ r₀ : ℕ) : ℤ) :=
        max_eq_right (by exact_mod_cast hc)
      omega
    · intro hp
      have : max (n u.1 i : ℤ) ((2 ^ r₀ : ℕ) : ℤ) = (n u.1 i : ℤ) :=
        max_eq_left (by exact_mod_cast hp.le)
      have : ((2 ^ r₀ : ℕ) : ℤ) < n u.1 i := by exact_mod_cast hp
      omega
  · rename_i h
    simp only [Expr.val, lt_irrefl, false_iff]
    rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩

theorem roundE_val (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    (roundE J d b₀ r₀ P u).val (inputs J d b₀ r₀ n num) = (rd P (num u).1 (num u).2 : ℤ) := by
  simp only [roundE, sumE_val, List.map_ofFn, Function.comp_def, List.sum_ofFn, Expr.val,
    get_num, get_c, rd]
  rw [Finset.card_filter, Finset.sum_range (fun k => if 128 * k * (num u).2 < (num u).1 then 1 else 0)]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : 128 * (k : ℕ) * (num u).2 < (num u).1
  · rw [ifT (sub_neg.mpr (by exact_mod_cast h)), ifT h]
  · rw [ifF (by intro h'; exact h (by have := sub_neg.mp h'; exact_mod_cast this)), ifF h]

theorem numE_val (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (u : U J d b₀ r₀) :
    (numE J d b₀ r₀ P u).val (inputs J d b₀ r₀ n num) = (sn J d b₀ r₀ P n num u : ℤ) := by
  obtain ⟨h0, hg⟩ := gateE_val n num u
  simp only [numE, Expr.val, validE_val, roundE_val, sn]
  split
  · by_cases hG : GateN J d b₀ r₀ n u
    · rw [ifT (by linarith [hg.mpr hG]), ifT hG]; push_cast; ring
    · rw [ifF (by intro h; exact hG (hg.mp (by linarith))), ifF hG]; ring
  · simp

theorem expr_val (n : Fin J → Fin d → ℕ) (num : U J d b₀ r₀ → ℕ × ℕ) (v : Comp' J d b₀ r₀) :
    (expr J d b₀ r₀ P v).val (inputs J d b₀ r₀ n num) = (fw J d b₀ r₀ P n num v : ℤ) := by
  cases v with
  | inl u =>
    simp only [expr, fw, Expr.val, prodE_val, List.map_ofFn, Function.comp_def, maxE_val,
      get_width, numE_val, List.prod_ofFn]
    push_cast
    ring
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    simp only [expr, fw, Expr.val, prodE_val, List.map_ofFn, Function.comp_def, get_width,
      List.prod_ofFn]
    push_cast
    rfl

theorem sumE_vars {n : ℕ} : ∀ {es : List Expr}, (∀ e ∈ es, e.Vars n) → (sumE es).Vars n
  | [], _ => trivial
  | e :: _, h => ⟨h e (by simp), sumE_vars fun x hx => h x (by simp [hx])⟩

theorem expr_vars (v : Comp' J d b₀ r₀) : (expr J d b₀ r₀ P v).Vars (nIn J d b₀ r₀) := by
  have hw (j : Fin J) (i : Fin d) : widthIdx J d j i < nIn J d b₀ r₀ :=
    (widthIdx_lt j i).trans_le (Nat.le_add_right _ _)
  cases v with
  | inl u =>
    refine ⟨trivial, ⟨prodE_vars fun e he => ?_, ⟨trivial, sumE_vars fun e he => ?_⟩, trivial,
      ?_⟩, prodE_vars fun e he => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨⟨trivial, hw _ _⟩, trivial, trivial⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      split
      · exact ⟨⟨⟨hw _ _, trivial⟩, trivial, hw _ _⟩, trivial⟩
      · trivial
    · have := (Fintype.equivFin (U J d b₀ r₀) u).isLt
      refine sumE_vars fun e he => ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, trivial, trivial⟩ <;> simp only [Expr.Vars, numIdx, cIdx, nIn] <;> omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact ⟨⟨hw _ _, trivial⟩, trivial, hw _ _⟩
  | inr ji =>
    refine ⟨trivial, prodE_vars fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hw _ _

/-- Section 15.4 / 15.8, machine level: for fixed J, d, b₀, r₀, P one program and one budget are
chosen first; for all widths and numerators whose words have at most S digits the program
returns every formed weight in time soft(S), each of O(S) digits. -/
theorem form_exec (J d b₀ r₀ P : ℕ) : ∃ (B : Budget) (C : ℕ), ∀ (n : Fin J → Fin d → ℕ)
    (num : U J d b₀ r₀ → ℕ × ℕ) (S : ℕ), 1 ≤ S →
    (∀ i < nIn J d b₀ r₀, len (WidthCost.get (inputs J d b₀ r₀ n num) i) ≤ S) →
    ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft S ∧
      Runs (program (es J d b₀ r₀ P) (nIn J d b₀ r₀)) (frame (inputs J d b₀ r₀ n num)) T
        (frame (inputs J d b₀ r₀ n num ++ out)) ∧
      (outputs (es J d b₀ r₀ P) (nIn J d b₀ r₀)).map (WidthCost.get (inputs J d b₀ r₀ n num ++ out)) =
        List.ofFn (fun k => (fw J d b₀ r₀ P n num ((Fintype.equivFin (Comp' J d b₀ r₀)).symm k) : ℤ)) ∧
      ∀ v, len (fw J d b₀ r₀ P n num v : ℤ) ≤ C * (S + 1) := by
  obtain ⟨B, hB⟩ := program_spec (es J d b₀ r₀ P) (nIn J d b₀ r₀) fun e he => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
    exact expr_vars _
  refine ⟨B, ((es J d b₀ r₀ P).map Expr.coef).sum, fun n num S hS hlen => ?_⟩
  obtain ⟨T, out, hT, hrun, hval, hl⟩ := hB (inputs J d b₀ r₀ n num) S (length_inputs n num) hS hlen
  refine ⟨T, out, hT, hrun, ?_, fun v => ?_⟩
  · rw [hval, es, List.map_ofFn]
    congr 1
    funext k
    exact expr_val n num _
  · have hm : expr J d b₀ r₀ P v ∈ es J d b₀ r₀ P := List.mem_ofFn.mpr
      ⟨Fintype.equivFin _ v, by simp⟩
    have h1 := hl _ hm
    rw [expr_val] at h1
    refine h1.trans (Nat.mul_le_mul_right _ ?_)
    exact List.le_sum_of_mem (List.mem_map_of_mem hm)

/-! ### The formed weights of a setup -/

section OfSetup
variable (σ : Setup) (num : σ.HIdx → ℕ × ℕ)

/-- The prefixes of u exist on every axis. -/
def Valid (u : U σ.J σ.d σ.b₀ σ.r₀) : Prop := ∀ i, (u.2.2 i : ℕ) < 2 ^ min (σ.e u.1 i) σ.r₀

instance (u : U σ.J σ.d σ.b₀ σ.r₀) : Decidable (Valid σ u) :=
  inferInstanceAs (Decidable (∀ _, _))

def toH (u : U σ.J σ.d σ.b₀ σ.r₀) (h : Valid σ u) : σ.HIdx := ⟨u.1, (u.2.1, fun i => ⟨u.2.2 i, h i⟩)⟩

def emb (x : σ.HIdx) : U σ.J σ.d σ.b₀ σ.r₀ :=
  (x.1, x.2.1, fun i => ⟨x.2.2 i, (x.2.2 i).isLt.trans_le
    (Nat.pow_le_pow_right two_pos (min_le_right _ _))⟩)

theorem valid_emb (x : σ.HIdx) : Valid σ (emb σ x) := fun i => (x.2.2 i).isLt

theorem toH_emb (x : σ.HIdx) : toH σ (emb σ x) (valid_emb σ x) = x := rfl

theorem emb_injective : Function.Injective (emb σ) := by
  rintro ⟨j, t, c⟩ ⟨j', t', c'⟩ h
  simp only [emb, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hc⟩ := h
  have : c = c' := funext fun i => Fin.ext (by simpa using congrFun hc i)
  subst this; rfl

/-- Numerators padded with zero on missing prefixes. -/
def pad (u : U σ.J σ.d σ.b₀ σ.r₀) : ℕ × ℕ := if h : Valid σ u then num (toH σ u h) else 0

/-- Back from padded components to components. -/
def back : Comp' σ.J σ.d σ.b₀ σ.r₀ → Option σ.Comp
  | .inl u => if h : Valid σ u then some (.inl (toH σ u h)) else none
  | .inr ji => some (.inr ji)

theorem back_emb (x : σ.HIdx) : back σ (.inl (emb σ x)) = some (.inl x) := by
  simp only [back, dite_eq_left (valid_emb σ x), toH_emb]

/-- The widths n_{ji} = 2^{e_{ji}} of a setup. -/
def widths : Fin σ.J → Fin σ.d → ℕ := fun j i => 2 ^ σ.e j i

theorem max_two_pow (e r : ℕ) : max (2 ^ e) (2 ^ r) = 2 ^ r * 2 ^ (e - r) := by
  rw [← pow_add]
  rcases le_total e r with h | h
  · rw [max_eq_right (Nat.pow_le_pow_right two_pos h), show e - r = 0 by omega, add_zero]
  · rw [max_eq_left (Nat.pow_le_pow_right two_pos h)]; congr 1; omega

/-- The rounded numerators of the pairs (a, c). -/
def rdF (x : σ.HIdx) : ℕ := rd σ.P (num x).1 (num x).2

/-- The numerators after the open test: 2^(P+1) on an open rectangle. -/
def gated (nm : σ.HIdx → ℕ) (x : σ.HIdx) : ℕ :=
  if ∃ i, (x.2.1 i : ℕ) = 0 ∧ (x.2.2 i : ℕ) = 0 ∧ σ.r₀ < σ.e x.1 i then 2 ^ (σ.P + 1) else nm x

theorem validN_iff (u : U σ.J σ.d σ.b₀ σ.r₀) :
    ValidN σ.J σ.d σ.b₀ σ.r₀ (widths σ) u ↔ Valid σ u := by
  refine forall_congr' fun i => ?_
  have hc := (u.2.2 i).isLt
  simp only [widths]
  rcases le_total (σ.e u.1 i) σ.r₀ with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact ⟨fun _ => hc, fun _ => hc.trans_le (Nat.pow_le_pow_right two_pos h)⟩

theorem gateN_iff (u : U σ.J σ.d σ.b₀ σ.r₀) :
    GateN σ.J σ.d σ.b₀ σ.r₀ (widths σ) u ↔
      ∃ i, (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 ∧ σ.r₀ < σ.e u.1 i := by
  simp only [GateN, widths, Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)]

theorem sn_valid (u : U σ.J σ.d σ.b₀ σ.r₀) (h : Valid σ u) :
    sn σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num) u = gated σ (rdF σ num) (toH σ u h) := by
  have hg' : (∃ i, ((toH σ u h).2.1 i : ℕ) = 0 ∧ ((toH σ u h).2.2 i : ℕ) = 0 ∧
      σ.r₀ < σ.e (toH σ u h).1 i) ↔
      ∃ i, (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 ∧ σ.r₀ < σ.e u.1 i := Iff.rfl
  unfold sn gated
  rw [ifT ((validN_iff σ u).mpr h)]
  by_cases hg : ∃ i, (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 ∧ σ.r₀ < σ.e u.1 i
  · rw [ifT ((gateN_iff σ u).mpr hg), ifT (hg'.mpr hg)]
  · rw [ifF (fun h' => hg ((gateN_iff σ u).mp h')), ifF (fun h' => hg (hg'.mp h')), pad,
      dite_eq_left h]
    rfl

/-- The formed weight is 2^(d r₀) times the weight of its component, and zero on a missing
prefix. -/
theorem fw_eq (v : Comp' σ.J σ.d σ.b₀ σ.r₀) :
    fw σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num) v =
      2 ^ (σ.d * σ.r₀) * (back σ v).elim 0 (σ.wt (gated σ (rdF σ num))) := by
  cases v with
  | inl u =>
    by_cases h : Valid σ u
    · simp only [fw, back, sn_valid σ num u h, dite_eq_left h, Option.elim, Setup.wt, Setup.hK,
        toH, widths, max_two_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Setup.free, ← pow_mul]
      ring
    · simp [fw, back, sn, (validN_iff σ u).not.mpr h, h]
  | inr ji =>
    obtain ⟨j, i⟩ := ji
    simp only [fw, back, Option.elim, Setup.wt, Setup.V, Setup.D, Setup.S, widths]
    ring

/-- Sums over padded components are sums over components. -/
theorem sum_back {M : Type*} [AddCommMonoid M] (φ : Option σ.Comp → M) (h0 : φ none = 0) :
    ∑ v : Comp' σ.J σ.d σ.b₀ σ.r₀, φ (back σ v) = ∑ c, φ (some c) := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb σ))) fun u _ hu => ?_,
    Finset.sum_image fun x _ y _ h => emb_injective σ h]
  · exact Finset.sum_congr rfl fun x _ => by rw [back_emb]
  · by_cases hv : Valid σ u
    · exact absurd (Finset.mem_image.mpr ⟨toH σ u hv, Finset.mem_univ _, rfl⟩) hu
    · simp [back, hv, h0]

/-- The formed weights in the order of the program outputs. -/
noncomputable def fwF : Fin (Fintype.card (Comp' σ.J σ.d σ.b₀ σ.r₀)) → ℕ := fun k =>
  fw σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num) ((Fintype.equivFin _).symm k)

theorem total_fwF : Choice.total (fwF σ num) = 2 ^ (σ.d * σ.r₀) * Choice.total (σ.cw (gated σ (rdF σ num))) := by
  rw [Choice.total, Setup.total_cw]
  simp only [fwF]
  rw [Equiv.sum_comp (Fintype.equivFin (Comp' σ.J σ.d σ.b₀ σ.r₀)).symm
      (fw σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num))]
  simp only [fw_eq, ← Finset.mul_sum]
  rw [sum_back σ (fun o => o.elim 0 (σ.wt (gated σ (rdF σ num)))) rfl]
  rfl

/-- Choosing among the formed weights by Chapter 14 and mapping back gives each component c the
probability wt c / ∑ wt, the law of `Setup.choiceRun`. -/
theorem formed_law (hT : 0 < Choice.total (σ.cw (gated σ (rdF σ num)))) (cost : ℕ → ℕ)
    (g : Option σ.Comp → ℝ≥0∞) :
    (Choice.mapOut (fun k => back σ ((Fintype.equivFin _).symm k))
      (Choice.run (fwF σ num) cost)).weight (fun _ t => g t.output) =
      ∑ c, (σ.wt (gated σ (rdF σ num)) c : ℝ≥0∞) / Choice.total (σ.cw (gated σ (rdF σ num))) * g (some c) := by
  have hT' : 0 < Choice.total (fwF σ num) := by
    rw [total_fwF]; exact Nat.mul_pos (Nat.two_pow_pos _) hT
  rw [hasLaw_mapOut (hasLaw_choice hT' cost) _ g, tsum_fintype]
  simp only [fwF]
  rw [Equiv.sum_comp (Fintype.equivFin (Comp' σ.J σ.d σ.b₀ σ.r₀)).symm
    (fun v => (fw σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num) v : ℝ≥0∞) /
      Choice.total (fwF σ num) * g (back σ v))]
  have e (v : Comp' σ.J σ.d σ.b₀ σ.r₀) :
      (fw σ.J σ.d σ.b₀ σ.r₀ σ.P (widths σ) (pad σ num) v : ℝ≥0∞) / Choice.total (fwF σ num) *
        g (back σ v) =
      (fun o : Option σ.Comp => ((o.elim 0 (σ.wt (gated σ (rdF σ num))) : ℕ) : ℝ≥0∞) /
        Choice.total (σ.cw (gated σ (rdF σ num))) * g o) (back σ v) := by
    simp only
    rw [fw_eq, total_fwF]
    push_cast
    rw [ENNReal.mul_div_mul_left _ _ (by simp) (by simp)]
  rw [Finset.sum_congr rfl fun v _ => e v]
  exact sum_back σ (fun o : Option σ.Comp => ((o.elim 0 (σ.wt (gated σ (rdF σ num))) : ℕ) : ℝ≥0∞) /
    Choice.total (σ.cw (gated σ (rdF σ num))) * g o) (by simp)

/-- The same law when ticket 31's machine selection `chooseCmd` reads the formed weights, the
registers `Prep.outReg` hold after the preparation. -/
theorem formed_act (hT : 0 < Choice.total (σ.cw (gated σ (rdF σ num))))
    (g : Option σ.Comp → ℝ≥0∞) :
    (Choice.mapOut (fun k => back σ ((Fintype.equivFin _).symm k))
      (Choice.actual (fwF σ num) (Setup.idxCode _))).weight (fun _ t => g t.output) =
      ∑ c, (σ.wt (gated σ (rdF σ num)) c : ℝ≥0∞) / Choice.total (σ.cw (gated σ (rdF σ num))) *
        g (some c) := by
  have hT' : 0 < Choice.total (fwF σ num) := by
    rw [total_fwF]; exact Nat.mul_pos (Nat.two_pow_pos _) hT
  rw [Choice.weight_mapOut, Setup.actual_weight _ hT' _ (fun _ => 0)
    (fun _ k => g (back σ ((Fintype.equivFin _).symm k)))]
  rw [← formed_law σ num hT (fun _ => 0) g, Choice.weight_mapOut]

/-- Steps of `chooseCmd` on the formed weights, its setup included. -/
theorem formed_time (hT : 0 < Choice.total (σ.cw (gated σ (rdF σ num)))) :
    (Choice.actual (fwF σ num) (Setup.idxCode _)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      Choice.initCost (fwF σ num) + (Choice.factor (fwF σ num) (Setup.idxCode _) : ℝ≥0∞) *
        Choice.timeConst (Fintype.card (Comp' σ.J σ.d σ.b₀ σ.r₀)) 1 := by
  have hT' : 0 < Choice.total (fwF σ num) := by
    rw [total_fwF]; exact Nat.mul_pos (Nat.two_pow_pos _) hT
  exact Choice.choose_time _ _ hT'

/-! ### Input lengths -/

theorem get_inputs_cases (n : Fin σ.J → Fin σ.d → ℕ) (nm : U σ.J σ.d σ.b₀ σ.r₀ → ℕ × ℕ)
    {k : ℕ} (hk : k < nIn σ.J σ.d σ.b₀ σ.r₀) :
    (∃ j i, WidthCost.get (inputs σ.J σ.d σ.b₀ σ.r₀ n nm) k = n j i) ∨
      (∃ u, WidthCost.get (inputs σ.J σ.d σ.b₀ σ.r₀ n nm) k = (nm u).1) ∨
      ∃ u, WidthCost.get (inputs σ.J σ.d σ.b₀ σ.r₀ n nm) k = (nm u).2 := by
  by_cases h : k < σ.J * σ.d
  · left
    have key := get_width (b₀ := σ.b₀) (r₀ := σ.r₀) n nm (finProdFinEquiv.symm ⟨k, h⟩).1
      (finProdFinEquiv.symm ⟨k, h⟩).2
    simp only [widthIdx, Prod.mk.eta, Equiv.apply_symm_apply] at key
    exact ⟨_, _, key⟩
  · right
    obtain ⟨m, rfl⟩ : ∃ m, k = σ.J * σ.d + m := ⟨k - σ.J * σ.d, by omega⟩
    by_cases h2 : m < Fintype.card (U σ.J σ.d σ.b₀ σ.r₀)
    · left
      have key := get_num n nm ((Fintype.equivFin (U σ.J σ.d σ.b₀ σ.r₀)).symm ⟨m, h2⟩)
      simp only [numIdx, Equiv.apply_symm_apply] at key
      exact ⟨_, key⟩
    · right
      obtain ⟨m', rfl⟩ : ∃ m', m = Fintype.card (U σ.J σ.d σ.b₀ σ.r₀) + m' := ⟨_, (Nat.add_sub_of_le (not_lt.mp h2)).symm⟩
      have hm : m' < Fintype.card (U σ.J σ.d σ.b₀ σ.r₀) := by simp only [nIn] at hk; omega
      have key := get_c n nm ((Fintype.equivFin (U σ.J σ.d σ.b₀ σ.r₀)).symm ⟨m', hm⟩)
      simp only [cIdx, Equiv.apply_symm_apply, Nat.add_assoc] at key
      exact ⟨_, key⟩

theorem len_nat_le {x q : ℕ} (h : x ≤ 2 ^ q) : len (x : ℤ) ≤ q + 1 := by
  unfold len
  rw [Int.natAbs_natCast]
  refine max_le (by omega) ((Nat.size_le).mpr ?_)
  calc x ≤ 2 ^ q := h
    _ < 2 ^ (q + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self q)

/-- The inputs have at most S digits once S ≥ e_{ji} + 1 and every a, c is at most 2^(S-1). -/
theorem len_inputs {S : ℕ} (hS : 1 ≤ S) (hnum : ∀ x, (num x).1 ≤ 2 ^ (S - 1) ∧ (num x).2 ≤ 2 ^ (S - 1))
    (he : ∀ j i, σ.e j i + 1 ≤ S) :
    ∀ k < nIn σ.J σ.d σ.b₀ σ.r₀,
      len (WidthCost.get (inputs σ.J σ.d σ.b₀ σ.r₀ (widths σ) (pad σ num)) k) ≤ S := by
  have hp (u : U σ.J σ.d σ.b₀ σ.r₀) :
      (pad σ num u).1 ≤ 2 ^ (S - 1) ∧ (pad σ num u).2 ≤ 2 ^ (S - 1) := by
    unfold pad; split
    · exact hnum _
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  intro k hk
  rcases get_inputs_cases σ (widths σ) (pad σ num) hk with ⟨j, i, h⟩ | ⟨u, h⟩ | ⟨u, h⟩
  · rw [h]
    exact (len_nat_le le_rfl).trans (he j i)
  · rw [h]; exact (len_nat_le (hp u).1).trans (by omega)
  · rw [h]; exact (len_nat_le (hp u).2).trans (by omega)

end OfSetup

/-- Weight formation for a setup: for fixed J, d, b₀, r₀, P the program and budget are chosen
before the exponents. The inputs are the widths and, per head rectangle, the pair (a, c) of the
corner numerator and the multiplicity. With S ≥ e_{ji} + 1 and a, c ≤ 2^(S-1) it returns the
formed weights 2^(d r₀) wt (zero on missing prefixes; rounding and open test inside) in time
soft(S); `formed_law` shows that choosing among them gives the component law. -/
theorem form_setup (J d b₀ r₀ P : ℕ) : ∃ (B : Budget) (C : ℕ), ∀ (e : Fin J → Fin d → ℕ)
    (num : (Setup.mk J d e b₀ r₀ P).HIdx → ℕ × ℕ) (S : ℕ), 1 ≤ S →
    (∀ x, (num x).1 ≤ 2 ^ (S - 1) ∧ (num x).2 ≤ 2 ^ (S - 1)) → (∀ j i, e j i + 1 ≤ S) →
    ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft S ∧
      Runs (program (es J d b₀ r₀ P) (nIn J d b₀ r₀))
        (frame (inputs J d b₀ r₀ (widths (Setup.mk J d e b₀ r₀ P))
          (pad (Setup.mk J d e b₀ r₀ P) num))) T
        (frame (inputs J d b₀ r₀ (widths (Setup.mk J d e b₀ r₀ P))
          (pad (Setup.mk J d e b₀ r₀ P) num) ++ out)) ∧
      (outputs (es J d b₀ r₀ P) (nIn J d b₀ r₀)).map
        (WidthCost.get (inputs J d b₀ r₀ (widths (Setup.mk J d e b₀ r₀ P))
          (pad (Setup.mk J d e b₀ r₀ P) num) ++ out)) =
        List.ofFn (fun k => (fwF (Setup.mk J d e b₀ r₀ P) num k : ℤ)) ∧
      ∀ k, len (fwF (Setup.mk J d e b₀ r₀ P) num k : ℤ) ≤ C * (S + 1) := by
  obtain ⟨B, C, h⟩ := form_exec J d b₀ r₀ P
  refine ⟨B, C, fun e num S hS hnum he => ?_⟩
  obtain ⟨T, out, hT, hrun, hval, hl⟩ := h (widths (Setup.mk J d e b₀ r₀ P))
    (pad (Setup.mk J d e b₀ r₀ P) num) S hS
    (len_inputs (Setup.mk J d e b₀ r₀ P) num hS hnum he)
  exact ⟨T, out, hT, hrun, hval, fun k => hl _⟩

end Form

/-! ## Connection with the refined envelope of ticket 37 -/

namespace Link
open Head

variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G)
  (π : Head.Params)

/-- The fixed data of the head of ticket 37. -/
noncomputable abbrev setup : Setup := ⟨G.count, F.dim, W.exponent, π.b₀, π.r₀, π.P⟩

/-- Labeled points (j, k) as (j, block indices, residues). -/
def toPt : Fin G.count × Point F.dim ≃ (setup W π).Pt :=
  (Equiv.sigmaEquivProd (Fin G.count) (Point F.dim)).symm.trans
    (Equiv.sigmaCongrRight fun j => Head.split W j)

theorem toPt_apply (p : Fin G.count × Point F.dim) :
    toPt W π p = ⟨p.1, Head.split W p.1 p.2⟩ := rfl

/-- A point of the head rectangle x: its near corner. -/
def rep (x : (setup W π).HIdx) : Point F.dim :=
  W.tuple x.1 (fun i => x.2.1 i) fun i => x.2.2 i * 2 ^ (W.exponent x.1 i - π.r₀)

theorem rep_lt (x : (setup W π).HIdx) (i : Fin F.dim) :
    (x.2.2 i : ℕ) * 2 ^ (W.exponent x.1 i - π.r₀) < W.n x.1 i := by
  have h := (x.2.2 i).isLt
  change (x.2.2 i : ℕ) < 2 ^ min (W.exponent x.1 i) π.r₀ at h
  calc (x.2.2 i : ℕ) * 2 ^ (W.exponent x.1 i - π.r₀)
      < 2 ^ min (W.exponent x.1 i) π.r₀ * 2 ^ (W.exponent x.1 i - π.r₀) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
    _ = W.n x.1 i := by
        change _ = 2 ^ W.exponent x.1 i
        rw [← pow_add]; congr 1; omega

variable (oracle : Corner W → IntervalResult)

/-- Numerators of the heights of ticket 37 on the grid 2^(-P-1) ℤ. -/
noncomputable def headNum (x : (setup W π).HIdx) : ℕ :=
  (⌈height W oracle π x.1 (rep W π x) * 2 ^ (π.P + 1)⌉).toNat

variable {W π oracle} {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}

theorem height_eq (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx) :
    height W oracle π x.1 (rep W π x) = (headNum W π oracle x : ℚ) / 2 ^ (π.P + 1) := by
  obtain ⟨n, hn⟩ := height_grid (oracle := oracle) (W := W) π x.1 (rep W π x)
  have h0 := height_nonneg (W := W) hspec π x.1 (rep W π x)
  rw [hn] at h0 ⊢
  have hn0 : 0 ≤ n := by
    by_contra hc
    exact absurd h0 (not_le.mpr (div_neg_of_neg_of_pos (by exact_mod_cast not_le.mp hc)
      (by positivity)))
  have hc : ⌈(n : ℚ) / 2 ^ (π.P + 1) * 2 ^ (π.P + 1)⌉ = n := by
    rw [div_mul_cancel₀ _ (by positivity), Int.ceil_intCast]
  simp only [headNum, hn, hc]
  rw [show ((n.toNat : ℕ) : ℚ) = (n : ℚ) by exact_mod_cast Int.toNat_of_nonneg hn0]

theorem headNum_le (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx) :
    headNum W π oracle x ≤ 2 ^ (π.P + 1) := by
  have h1 := height_le_one (oracle := oracle) (W := W) π x.1 (rep W π x)
  rw [height_eq hspec x, div_le_one (by positivity)] at h1
  exact_mod_cast h1

/-- The near corner of a head point's rectangle lies in the same rectangle. -/
theorem rect_rep (p : Fin G.count × Point F.dim) (hp : (setup W π).InHead (toPt W π p).2.1) :
    π.Rect W p.1 p.2 (rep W π ((setup W π).idx (toPt W π p) hp)) := by
  rw [Params.rect_iff]
  let a' : W.Address p.1 := fun i =>
    ⟨(Head.split W p.1 p.2).2 i / 2 ^ (W.exponent p.1 i - π.r₀) * 2 ^ (W.exponent p.1 i - π.r₀),
      (Nat.div_mul_le_self _ _).trans_lt ((Head.split W p.1 p.2).2 i).isLt⟩
  have e : rep W π ((setup W π).idx (toPt W π p) hp) =
      W.tuple p.1 (fun i => (Head.split W p.1 p.2).1 i) fun i => (a' i : ℕ) := rfl
  rw [e, Head.split_tuple]
  exact ⟨rfl, fun i => Nat.mul_div_cancel _ (Nat.two_pow_pos _)⟩

/-- The refined envelope of ticket 37 is the e′ of the mixture. -/
theorem refined_eq (hspec : ∀ c, CornerSpec w y B deg c (oracle c))
    (p : Fin G.count × Point F.dim) :
    refined W oracle π p = ((setup W π).env (headNum W π oracle) (toPt W π p)).toReal := by
  unfold refined Setup.env
  have hK : base W p = (1 / 2 : ℝ) ^ (∑ i, (toPt W π p).2.1 i) := rfl
  by_cases hp : (setup W π).InHead (toPt W π p).2.1
  · have hp' : π.InHead W p := hp
    rw [ite_eq_left hp', dite_eq_left hp, hK]
    have hh : height W oracle π p.1 p.2 =
        height W oracle π ((setup W π).idx (toPt W π p) hp).1
          (rep W π ((setup W π).idx (toPt W π p) hp)) :=
      (height_rect (oracle := oracle) (rect_rep p hp)).symm
    rw [hh, height_eq hspec]
    simp only [Setup.u, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    push_cast
    rw [one_div, div_eq_mul_inv, inv_pow, inv_pow]
  · have hp' : ¬ π.InHead W p := hp
    rw [ite_eq_right hp', dite_eq_right hp, hK]
    simp

theorem env_ne_top (σ : Setup) (num : σ.HIdx → ℕ) (q : σ.Pt) : σ.env num q ≠ ⊤ := by
  unfold Setup.env Setup.u
  split <;> simp [ENNReal.mul_eq_top]

variable (W π oracle) in
theorem V_setup (j : Fin G.count) : (setup W π).V j = W.volume j := rfl

/-- W′ of ticket 37 is the total component mass. -/
theorem mass_eq (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀)
    (hT : 0 < Choice.total ((setup W π).cw (headNum W π oracle))) :
    mass W oracle π = ((setup W π).total (headNum W π oracle)).toReal := by
  unfold mass
  simp only [refined_eq hspec]
  rw [← ENNReal.tsum_toReal_eq fun p => env_ne_top _ _ _,
    (toPt W π).tsum_eq ((setup W π).env (headNum W π oracle)), Setup.tsum_env hb hT]

/-- Some labeled point has positive refined mass, so the integer weights are positive. -/
theorem cw_pos (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀) :
    0 < Choice.total ((setup W π).cw (headNum W π oracle)) := by
  by_contra hc
  have h0 : ∀ p, refined W oracle π p = 0 := by
    intro p
    rw [refined_eq hspec]
    by_contra hne
    exact hc (Setup.cw_pos hb fun h => hne (by rw [h]; rfl))
  have hm := (mass_bounds hy hW hG hspec π).1
  have h1 := one_le_relMass (w := w) hy.1
  rw [mass, tsum_congr h0, tsum_zero] at hm
  linarith

/-- Section 15.5: the proposal gives the labeled point p the probability e′(p) / W′ of ticket 37. -/
theorem pointLaw_refined (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀)
    (p : Fin G.count × Point F.dim) :
    (setup W π).pointLaw (headNum W π oracle) (toPt W π p) =
      ENNReal.ofReal (refined W oracle π p / mass W oracle π) := by
  have hT := cw_pos hy hW hG hspec hb
  have hM : 0 < mass W oracle π :=
    lt_of_lt_of_le (one_pos.trans_le (one_le_relMass hy.1)) (mass_bounds hy hW hG hspec π).1
  rw [Setup.pointLaw_eq hb hT, ENNReal.ofReal_div_of_pos hM, refined_eq hspec, mass_eq hspec hb hT,
    ENNReal.ofReal_toReal (env_ne_top _ _ _), ENNReal.ofReal_toReal Setup.total_ne_top]

/-- The parameters of ticket 37 have b₀ ≥ 2. -/
theorem ofDyadic_b₀ (D c q : ℕ) : 0 < (Params.ofDyadic D c q).b₀ := by
  simp [Params.ofDyadic]

/-- Ticket 38. Given the heights of ticket 37 at a mode, with any corner routine satisfying
`CornerSpec` (ticket 30), the finite mixture of Section 15.4 is sampled directly:

* each labeled point (j, k) has probability e′(j,k) / W′ once the free residues are filled
  uniformly;
* the number of components is at most J b₀^d 2^(d r₀) + J d, independently of the input;
* the component choice reads at most 2 · #components bits on average and its expected time is
  bounded by the Chapter 14 factor of the integer weights, which have at most
  size(#components) + S + d + size(∑ V_j) bits;
* E (3/2)^K ≤ (2 (3/2)^b₀)^d and every fixed moment of K + 1 is bounded by a constant times
  that, for the block sum K of one proposal. -/
theorem mixture (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀) :
    (∀ p, (setup W π).pointLaw (headNum W π oracle) (toPt W π p) =
      ENNReal.ofReal (refined W oracle π p / mass W oracle π)) ∧
    Fintype.card (setup W π).Comp ≤
      G.count * (π.b₀ ^ F.dim * 2 ^ (F.dim * π.r₀)) + G.count * F.dim ∧
    ((setup W π).choiceRun (headNum W π oracle)).weight (fun u _ => (u.length : ℝ≥0∞)) ≤
      2 * Fintype.card (setup W π).Comp ∧
    ((setup W π).choiceRun (headNum W π oracle)).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      ENNReal.ofReal (Choice.timeFactor ((setup W π).cw (headNum W π oracle))) *
        Choice.timeConst (Fintype.card (setup W π).Comp) (Multiply.multiplyBudget.degree + 1) ∧
    Choice.len ((setup W π).cw (headNum W π oracle)) ≤
      (Fintype.card (setup W π).Comp).size + ((setup W π).S + F.dim) + (∑ j, W.volume j).size ∧
    ((setup W π).sampler (headNum W π oracle)).weight
      (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ (2 * Choice.base ^ π.b₀) ^ F.dim ∧
    ∀ r : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ((setup W π).sampler (headNum W π oracle)).weight
        (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
        C * (2 * Choice.base ^ π.b₀) ^ F.dim := by
  have hT := cw_pos hy hW hG hspec hb
  refine ⟨pointLaw_refined hy hW hG hspec hb, (setup W π).card_comp, Setup.choice_bits hT,
    Setup.choice_time hT, Setup.len_cw (headNum_le hspec), Setup.sampler_exp hb hT,
    Setup.sampler_moment hb hT⟩

/-- The expected bits plus steps of one proposal (component choice and block indices). -/
theorem proposal_work (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀) :
    ((setup W π).sampler (headNum W π oracle)).weight work ≤
      2 * Fintype.card (setup W π).Comp +
        ENNReal.ofReal (Choice.timeFactor ((setup W π).cw (headNum W π oracle))) *
          Choice.timeConst (Fintype.card (setup W π).Comp) (Multiply.multiplyBudget.degree + 1) +
        F.dim * (truncWork π.b₀ + 4) :=
  (Setup.sampler_work hb).trans (add_le_add_left (Setup.choice_work (cw_pos hy hW hG hspec hb)) _)

open Classical in
/-- Ticket 38 with ticket 31's machine choice `chooseCmd`: the proposal still samples e′/W′, and
one proposal costs at most 2 · #components bits, the machine selection time with its setup, and
the block-index generation. -/
theorem mixture_act (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀) :
    (∀ p, ((setup W π).samplerAct (headNum W π oracle)).weight (fun _ tr =>
        if (setup W π).Mem (toPt W π p) tr.output then
          (((setup W π).size tr.output : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ENNReal.ofReal (refined W oracle π p / mass W oracle π)) ∧
    ((setup W π).samplerAct (headNum W π oracle)).weight work ≤
      2 * Fintype.card (setup W π).Comp +
        (Choice.initCost ((setup W π).cw (headNum W π oracle)) +
          (Choice.factor ((setup W π).cw (headNum W π oracle)) (Setup.idxCode _) : ℝ≥0∞) *
            Choice.timeConst (Fintype.card (setup W π).Comp) 1) +
        F.dim * (truncWork π.b₀ + 4) := by
  have hT := cw_pos hy hW hG hspec hb
  refine ⟨fun p => ?_, Setup.samplerAct_work hb hT⟩
  rw [Setup.pointLaw_act hT, pointLaw_refined hy hW hG hspec hb]

open Classical in
/-- Ticket 38 on machine commands: component choice and truncated tail draws by ticket 31's
`chooseCmd`, geometric draws by `Choice.geo`. Each labeled point has probability e′/W′, and one
proposal costs at most 2 · #components bits, the selection time with its setup, and d times the
machine cost of one axis. -/
theorem mixture_machine (hy : IsMode A w b y) (hW : W.Dominates w y) (hG : G.PatternRule)
    (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (hb : 0 < π.b₀) :
    (∀ p, ((setup W π).samplerM (headNum W π oracle)).weight (fun _ tr =>
        if (setup W π).Mem (toPt W π p) tr.output then
          (((setup W π).size tr.output : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ENNReal.ofReal (refined W oracle π p / mass W oracle π)) ∧
    ((setup W π).samplerM (headNum W π oracle)).weight work ≤
      2 * Fintype.card (setup W π).Comp +
        (Choice.initCost ((setup W π).cw (headNum W π oracle)) +
          (Choice.factor ((setup W π).cw (headNum W π oracle)) (Setup.idxCode _) : ℝ≥0∞) *
            Choice.timeConst (Fintype.card (setup W π).Comp) 1) +
        F.dim * (Setup.truncWorkM π.b₀ + 4) := by
  have hT := cw_pos hy hW hG hspec hb
  refine ⟨fun p => ?_, Setup.samplerM_work hb hT⟩
  refine (Setup.samplerM_weight hb hT fun _ o => if (setup W π).Mem (toPt W π p) o then
    (((setup W π).size o : ℕ) : ℝ≥0∞)⁻¹ else 0).trans ?_
  exact pointLaw_refined hy hW hG hspec hb p

/-! ### Preparation: the corner calls of the head -/

variable (W π oracle) in
/-- Steps of the corner calls that fix the heights: one call per head rectangle, at the near
corner with precision P + 1 (rectangles with an open zero pattern are charged as well). -/
noncomputable def prepSteps : ℕ := ∑ x : (setup W π).HIdx, (oracle (corner W π x.1 (rep W π x))).steps

theorem corner_K (x : (setup W π).HIdx) :
    (corner W π x.1 (rep W π x)).K = ∑ i, (x.2.1 i : ℕ) := by
  let a' : W.Address x.1 := fun i => ⟨_, rep_lt W π x i⟩
  have e : rep W π x = W.tuple x.1 (fun i => (x.2.1 i : ℕ)) fun i => (a' i : ℕ) := rfl
  change W.block x.1 (W.low x.1 (Head.split W x.1 (rep W π x)).1 π.r₀
    (Head.split W x.1 (rep W π x)).2) = _
  rw [e, Head.split_tuple]
  exact Widths.block_low _

/-- Section 15.8: the head preparation makes at most J b₀^d 2^(d r₀) corner calls, each at
fixed precision P + 1 and block sum K < d b₀, so its steps are at most
#rectangles · V^deg · soft(L + V) with V = P + 3 + d b₀. -/
theorem prepSteps_le (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) :
    (prepSteps W π oracle : ℝ) ≤ Fintype.card (setup W π).HIdx *
      (((π.P + 3 + F.dim * π.b₀ : ℕ) : ℝ) ^ deg *
        B.soft (inputLength b + (π.P + 3 + F.dim * π.b₀))) := by
  unfold prepSteps
  push_cast
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := (hspec (corner W π x.1 (rep W π x))).2.2.2.2.2.2
  have hK : (corner W π x.1 (rep W π x)).K + π.P + 1 + 2 ≤ π.P + 3 + F.dim * π.b₀ := by
    rw [corner_K]
    have h0 := (setup W π).hK_le x
    have : ∑ i, (x.2.1 i : ℕ) ≤ F.dim * π.b₀ := h0
    omega
  have hv : (corner W π x.1 (rep W π x)).p + (corner W π x.1 (rep W π x)).K + 2 ≤
      π.P + 3 + F.dim * π.b₀ := by
    simp only [corner] at hK ⊢; omega
  refine h.trans ?_
  have hs := B.soft_nonneg (inputLength b + ((corner W π x.1 (rep W π x)).p +
    (corner W π x.1 (rep W π x)).K + 2))
  gcongr
  · exact_mod_cast hv
  · exact B.soft_mono (by omega)

/-! ### The open test from fixed data -/

/-- The address of the near corner of x. -/
def repAddr (W : Widths G) (π : Head.Params) (x : (setup W π).HIdx) : W.Address x.1 := fun i =>
  ⟨(x.2.2 i : ℕ) * 2 ^ (W.exponent x.1 i - π.r₀), rep_lt W π x i⟩

theorem split_rep (x : (setup W π).HIdx) :
    Head.split W x.1 (rep W π x) = (fun i => (x.2.1 i : ℕ), repAddr W π x) :=
  Head.split_tuple W x.1 _ (repAddr W π x)

/-- A head rectangle is open exactly when some axis has block index 0, prefix 0 and more than r₀
digits. The test reads only the fixed indices and the comparisons r₀ < e_{ji}. -/
theorem open_iff (x : (setup W π).HIdx) :
    π.Open W x.1 (rep W π x) ↔
      ∃ i, (x.2.1 i : ℕ) = 0 ∧ (x.2.2 i : ℕ) = 0 ∧ π.r₀ < W.exponent x.1 i := by
  simp only [Params.Open, Widths.Exceptional, split_rep, Widths.low, Widths.high, Widths.tuple,
    repAddr, Grid.upper, Grid.lower,
    Nat.mul_div_cancel _ (Nat.two_pow_pos (W.exponent x.1 _ - π.r₀))]
  refine exists_congr fun i => ?_
  have hn := W.n_pos x.1 i
  have hp := Nat.two_pow_pos (W.exponent x.1 i - π.r₀)
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨ht, hc⟩ := Nat.add_eq_zero_iff.mp h0
    have ht' : (x.2.1 i : ℕ) = 0 := (Nat.mul_eq_zero.mp ht).resolve_left hn.ne'
    have hc' : (x.2.2 i : ℕ) = 0 := (Nat.mul_eq_zero.mp hc).resolve_right hp.ne'
    refine ⟨ht', hc', ?_⟩
    rw [ht, hc, zero_add, zero_add] at h1
    by_contra hr
    rw [show W.exponent x.1 i - π.r₀ = 0 by omega] at h1
    simp at h1
  · rintro ⟨ht, hc, hr⟩
    refine ⟨by simp [ht, hc], ?_⟩
    rw [ht, hc, mul_zero, zero_mul, zero_add, zero_add]
    have : 1 < 2 ^ (W.exponent x.1 i - π.r₀) := Nat.one_lt_two_pow (by omega)
    omega

/-! ### Section 15.8: rounding the heights on the machine -/

/-- The multiplicity of the near corner of the head rectangle x. -/
noncomputable def copiesAt (W : Widths G) (π : Head.Params) (x : (setup W π).HIdx) : ℕ :=
  Trial.copies (x.1, near W π x.1 (rep W π x))

/-- The fraction a / (2^g · c) whose ceiling on the grid 2^(-P-1) is the numerator of the height
when the corner returns hi = a / 2^g. -/
noncomputable def roundArg (W : Widths G) (π : Head.Params) (x : (setup W π).HIdx) (a : ℤ)
    (g : ℕ) : Division.Fraction :=
  ⟨a, 2 ^ g * copiesAt W π x, Nat.mul_pos (Nat.two_pow_pos g) (Trial.copies_pos _)⟩

theorem copiesAt_le (x : (setup W π).HIdx) : copiesAt W π x ≤ G.count := by
  classical
  unfold copiesAt Trial.copies Fan.multiplicity
  exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans (Fintype.card_fin _)).le

theorem hi_bounds (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx) :
    0 ≤ (oracle (corner W π x.1 (rep W π x))).hi ∧ (oracle (corner W π x.1 (rep W π x))).hi ≤ 1 := by
  obtain ⟨h0, hlo, hhi, h1, -⟩ := spec_near hspec π x.1 (rep W π x)
  refine ⟨?_, h1⟩
  have : (0 : ℝ) ≤ (oracle (corner W π x.1 (rep W π x))).hi :=
    (by exact_mod_cast h0 : (0 : ℝ) ≤ (oracle (corner W π x.1 (rep W π x))).lo).trans
      (hlo.trans hhi)
  exact_mod_cast this

/-- On a closed rectangle the numerator of the height is ⌈(hi / c) · 2^(P+1)⌉. -/
theorem headNum_closed (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx)
    (hx : ¬ π.Open W x.1 (rep W π x)) {a : ℤ} {g : ℕ}
    (ha : (oracle (corner W π x.1 (rep W π x))).hi = (a : ℚ) / 2 ^ g) :
    ((headNum W π oracle x : ℕ) : ℤ) = ⌈(roundArg W π x a g).value * 2 ^ (π.P + 1)⌉ := by
  have hq : (roundArg W π x a g).value =
      (oracle (corner W π x.1 (rep W π x))).hi / (copiesAt W π x : ℚ) := by
    simp only [roundArg, Division.Fraction.value, ha]
    push_cast
    rw [div_div]
  obtain ⟨h0, h1⟩ := hi_bounds hspec x
  have hc : (1 : ℚ) ≤ copiesAt W π x := by exact_mod_cast Trial.copies_pos _
  set q := (roundArg W π x a g).value
  have hq0 : 0 ≤ q := hq ▸ div_nonneg h0 (by positivity)
  have hq1 : q ≤ 1 := hq ▸ (div_le_one (by positivity)).mpr (h1.trans hc)
  set N := ⌈q * 2 ^ (π.P + 1)⌉
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  have hN1 : N ≤ 2 ^ (π.P + 1) := by
    rw [Int.ceil_le]; push_cast
    calc q * 2 ^ (π.P + 1) ≤ 1 * 2 ^ (π.P + 1) := by gcongr
      _ = _ := one_mul _
  have hh : height W oracle π x.1 (rep W π x) = (N : ℚ) / 2 ^ (π.P + 1) := by
    rw [height, ite_eq_right_iff.mpr (fun h => absurd h hx), roundUp, ← copiesAt, ← hq]
    refine min_eq_right ?_
    rw [div_le_one (by positivity)]
    have h' : ((N : ℤ) : ℚ) ≤ ((2 ^ (π.P + 1) : ℤ) : ℚ) := by exact_mod_cast hN1
    push_cast at h' ⊢
    exact h'
  have hc' : ⌈(N : ℚ) / 2 ^ (π.P + 1) * 2 ^ (π.P + 1)⌉ = N := by
    rw [div_mul_cancel₀ _ (by positivity), Int.ceil_intCast]
  rw [headNum, hh, hc', Int.toNat_of_nonneg hN0]

/-- On an open rectangle the numerator of the height is 2^(P+1). -/
theorem headNum_open (x : (setup W π).HIdx) (hx : π.Open W x.1 (rep W π x)) :
    headNum W π oracle x = 2 ^ (π.P + 1) := by
  rw [headNum, height, ite_eq_left_iff.mpr (fun h => absurd hx h), one_mul]
  have e : ((2 : ℚ) ^ (π.P + 1)) = ((2 ^ (π.P + 1) : ℕ) : ℚ) := by push_cast; rfl
  rw [e, Int.ceil_natCast, Int.toNat_natCast]

/-- The numerators selected by the formation program: feeding any numerators that agree with
`headNum` on closed rectangles (for instance the outputs of `round_runs`), the open test inside
the program restores `headNum` everywhere. -/
theorem gated_headNum (rnd : (setup W π).HIdx → ℕ)
    (h : ∀ x, ¬ π.Open W x.1 (rep W π x) → rnd x = headNum W π oracle x) :
    Form.gated (setup W π) rnd = headNum W π oracle := by
  funext x
  unfold Form.gated
  by_cases ho : π.Open W x.1 (rep W π x)
  · rw [Form.ifT ((open_iff x).mp ho), headNum_open x ho]
  · rw [Form.ifF (fun h' => ho ((open_iff x).mpr h')), h x ho]

theorem roundArg_width (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx)
    {a : ℤ} {g : ℕ} (ha : (oracle (corner W π x.1 (rep W π x))).hi = (a : ℚ) / 2 ^ g) :
    (roundArg W π x a g).width ≤ g + 1 + (copiesAt W π x).size := by
  obtain ⟨h0, h1⟩ := hi_bounds hspec x
  have hpos : (0 : ℚ) < 2 ^ g := by positivity
  rw [ha] at h0 h1
  have ha0 : 0 ≤ a := by
    have := (div_nonneg_iff.mp h0)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h
    · exact absurd h (not_le.mpr hpos)
  have ha1 : a ≤ 2 ^ g := by
    rw [div_le_one hpos] at h1; exact_mod_cast h1
  unfold Division.Fraction.width roundArg
  refine max_le ?_ ?_
  · refine (Nat.size_le.mpr ?_).trans (Nat.le_add_right _ _)
    have ha1' : a ≤ ((2 ^ g : ℕ) : ℤ) := by push_cast; exact ha1
    have : a.natAbs ≤ 2 ^ g := by omega
    calc a.natAbs ≤ 2 ^ g := this
      _ < 2 ^ (g + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self g)
  · refine Nat.size_le.mpr ?_
    calc 2 ^ g * copiesAt W π x < 2 ^ g * 2 ^ (copiesAt W π x).size :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (Nat.two_pow_pos g)
      _ = 2 ^ (g + (copiesAt W π x).size) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (g + 1 + (copiesAt W π x).size) := Nat.pow_le_pow_right two_pos (by omega)

/-- Section 15.8, rounding on the machine: when the corner returns hi = a / 2^g, ticket 30's grid
program applied to a / (2^g c) writes the numerator `headNum` of the height of a closed
rectangle in arithStepCost(n) steps, n = max(g + 1 + size c, P + 1, 2). -/
theorem round_runs (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx)
    (hx : ¬ π.Open W x.1 (rep W π x)) {a : ℤ} {g : ℕ}
    (ha : (oracle (corner W π x.1 (rep W π x))).hi = (a : ℚ) / 2 ^ g) :
    ∃ τ, Cmd.Runs (Division.Fraction.gridProgram true)
        (Corner.gridStore (roundArg W π x a g) (π.P + 1))
        (Corner.arithStepCost (max (max (g + 1 + (copiesAt W π x).size) (π.P + 1)) 2)) τ ∧
      τ 24 = intBits ((headNum W π oracle x : ℕ) : ℤ) := by
  obtain ⟨τ, hr, h24, -⟩ := Corner.grid_runs true
    (n := max (max (g + 1 + (copiesAt W π x).size) (π.P + 1)) 2) (le_max_right _ _)
    ((roundArg_width hspec x ha).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨τ, hr, ?_⟩
  rw [h24, headNum_closed hspec x hx ha]
  rfl

/-! ### Rounding inside the straight-line program -/

/-- `Form.rd` is the ceiling ⌈(a / (2^g c)) · 2^(P+1)⌉ for g = P + 8, c ≥ 1, a ≤ 2^g. -/
theorem rd_eq (P g a c : ℕ) (hg : g = P + 8) (hc : 1 ≤ c) (ha : a ≤ 2 ^ g) :
    (Form.rd P a c : ℤ) = ⌈(a : ℚ) / (2 ^ g * c) * 2 ^ (P + 1)⌉ := by
  subst hg
  have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
  have hq : (a : ℚ) / (2 ^ (P + 8) * c) * 2 ^ (P + 1) = a / (128 * c) := by
    rw [show (2 : ℚ) ^ (P + 8) = 2 ^ (P + 1) * 128 by ring]
    field_simp
  rw [hq]
  have hq0 : (0 : ℚ) ≤ a / (128 * c) := by positivity
  have hqM : (a : ℚ) / (128 * c) ≤ 2 ^ (P + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (a : ℚ) ≤ 2 ^ (P + 8) := by exact_mod_cast ha
    have h2 : (0 : ℚ) ≤ 2 ^ (P + 1) := by positivity
    calc (a : ℚ) ≤ 2 ^ (P + 8) := h1
      _ = 2 ^ (P + 1) * 128 := by ring
      _ ≤ 2 ^ (P + 1) * (128 * c) := by nlinarith
  set N := ⌈(a : ℚ) / (128 * c)⌉
  have hN0 : 0 ≤ N := Int.ceil_nonneg hq0
  have hNM : N ≤ 2 ^ (P + 1) := Int.ceil_le.mpr (by push_cast; exact hqM)
  have key (k : ℕ) : 128 * k * c < a ↔ k < N.toNat := by
    have e : ((128 * k * c : ℕ) : ℚ) = (k : ℚ) * (128 * c) := by push_cast; ring
    rw [show k < N.toNat ↔ (k : ℤ) < N by omega, Int.lt_ceil, lt_div_iff₀ (by positivity),
      Int.cast_natCast, ← e, Nat.cast_lt]
  have hM : N.toNat ≤ 2 ^ (P + 1) := by
    have hNM' : N ≤ ((2 ^ (P + 1) : ℕ) : ℤ) := by push_cast; exact hNM
    omega
  unfold Form.rd
  rw [Finset.filter_congr fun k _ => key k]
  have hr : (Finset.range (2 ^ (P + 1))).filter (fun k => k < N.toNat) = Finset.range N.toNat := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hr, Finset.card_range, Int.toNat_of_nonneg hN0]

/-- The numerator of the corner's upper endpoint on the grid 2^(-gridPrec(P+1)). -/
noncomputable def hiNum (W : Widths G) (π : Head.Params) (oracle : Corner W → IntervalResult)
    (x : (setup W π).HIdx) : ℕ :=
  (⌊(oracle (corner W π x.1 (rep W π x))).hi * 2 ^ Exp.gridPrec (π.P + 1)⌋).toNat

theorem hi_num (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx) {a : ℤ}
    (ha : (oracle (corner W π x.1 (rep W π x))).hi = (a : ℚ) / 2 ^ Exp.gridPrec (π.P + 1)) :
    0 ≤ a ∧ a ≤ 2 ^ Exp.gridPrec (π.P + 1) ∧ hiNum W π oracle x = a.toNat := by
  obtain ⟨h0, h1⟩ := hi_bounds hspec x
  have hpos : (0 : ℚ) < 2 ^ Exp.gridPrec (π.P + 1) := by positivity
  rw [ha] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · have := (div_nonneg_iff.mp h0)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h
    · exact absurd h (not_le.mpr hpos)
  · rw [div_le_one hpos] at h1; exact_mod_cast h1
  · rw [hiNum, ha, div_mul_cancel₀ _ hpos.ne', Int.floor_intCast]

/-- On a closed rectangle the rounding inside the program returns `headNum`. -/
theorem rd_headNum (hspec : ∀ c, CornerSpec w y B deg c (oracle c)) (x : (setup W π).HIdx)
    (hx : ¬ π.Open W x.1 (rep W π x)) {a : ℤ}
    (ha : (oracle (corner W π x.1 (rep W π x))).hi = (a : ℚ) / 2 ^ Exp.gridPrec (π.P + 1)) :
    Form.rd π.P (hiNum W π oracle x) (copiesAt W π x) = headNum W π oracle x := by
  obtain ⟨h0, h1, hn⟩ := hi_num hspec x ha
  have hc : 1 ≤ copiesAt W π x := Trial.copies_pos _
  have h1' : a.toNat ≤ 2 ^ Exp.gridPrec (π.P + 1) := by
    have : ((2 ^ Exp.gridPrec (π.P + 1) : ℕ) : ℤ) = 2 ^ Exp.gridPrec (π.P + 1) := by push_cast; rfl
    omega
  have e := rd_eq π.P (Exp.gridPrec (π.P + 1)) a.toNat (copiesAt W π x) rfl hc h1'
  have e2 := headNum_closed hspec x hx ha
  rw [hn]
  have : ((a.toNat : ℕ) : ℚ) = (a : ℚ) := by exact_mod_cast Int.toNat_of_nonneg h0
  rw [this] at e
  have e3 : (roundArg W π x a (Exp.gridPrec (π.P + 1))).value =
      (a : ℚ) / (2 ^ Exp.gridPrec (π.P + 1) * copiesAt W π x) := by
    simp [roundArg, Division.Fraction.value]
  rw [e3] at e2
  exact_mod_cast e.trans e2.symm

end Link

/-! ## Fixed ε with the corner routine of ticket 30 -/

open Head in
/-- Ticket 38 for a fixed model, fixed positive rational weights and a fan family. For every
ε > 0 the parameters b₀, r₀, P (ticket 37), the degree and budget of the corner routine
(ticket 30) are chosen before the right-hand side. At every mode the mixture built from the
heights computed by `cornerOracle` samples e′/W′, has acceptance Z/W′ ≥ 1 − ε, a uniform number
of components, selection bits, selection time, weight length, moments of K, and the corner
calls of the preparation cost at most #rectangles · V^deg · soft(L + V). -/
theorem family {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ π : Params, 0 < π.b₀ ∧ ∃ (deg : ℕ) (B : Budget), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (_ : IsMode A w.toReal b y),
      let W := T.widths w.toReal F y
      let oracle := Corner.cornerOracle (G := T.fan F) w y T.entry
      (∀ p, (Link.setup W π).pointLaw (Link.headNum W π oracle) (Link.toPt W π p) =
        ENNReal.ofReal (refined W oracle π p / mass W oracle π)) ∧
      1 - ε ≤ relMass A w.toReal b y / mass W oracle π ∧
      Fintype.card (Link.setup W π).Comp ≤
        (T.fan F).count * (π.b₀ ^ F.dim * 2 ^ (F.dim * π.r₀)) + (T.fan F).count * F.dim ∧
      ((Link.setup W π).choiceRun (Link.headNum W π oracle)).weight
        (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * Fintype.card (Link.setup W π).Comp ∧
      ((Link.setup W π).choiceRun (Link.headNum W π oracle)).weight
        (fun _ t => (t.steps : ℝ≥0∞)) ≤
        ENNReal.ofReal (Choice.timeFactor ((Link.setup W π).cw (Link.headNum W π oracle))) *
          Choice.timeConst (Fintype.card (Link.setup W π).Comp)
            (Multiply.multiplyBudget.degree + 1) ∧
      Choice.len ((Link.setup W π).cw (Link.headNum W π oracle)) ≤
        (Fintype.card (Link.setup W π).Comp).size + ((Link.setup W π).S + F.dim) +
          (∑ j, W.volume j).size ∧
      ((Link.setup W π).sampler (Link.headNum W π oracle)).weight
        (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ (2 * Choice.base ^ π.b₀) ^ F.dim ∧
      (∀ r : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ((Link.setup W π).sampler (Link.headNum W π oracle)).weight
          (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
          C * (2 * Choice.base ^ π.b₀) ^ F.dim) ∧
      ((Link.setup W π).sampler (Link.headNum W π oracle)).weight work ≤
        2 * Fintype.card (Link.setup W π).Comp +
          ENNReal.ofReal (Choice.timeFactor ((Link.setup W π).cw (Link.headNum W π oracle))) *
            Choice.timeConst (Fintype.card (Link.setup W π).Comp)
              (Multiply.multiplyBudget.degree + 1) +
          F.dim * (truncWork π.b₀ + 4) ∧
      (Link.prepSteps W π oracle : ℝ) ≤ Fintype.card (Link.setup W π).HIdx *
        (((π.P + 3 + F.dim * π.b₀ : ℕ) : ℝ) ^ deg *
          B.soft (inputLength b + (π.P + 3 + F.dim * π.b₀))) := by
  obtain ⟨q, hq⟩ := dyadic_exists hε
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max T.loss 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_spec T w
  refine ⟨Params.ofDyadic m c q, Link.ofDyadic_b₀ m c q, deg, B, fun {b} F {y} hy => ?_⟩
  intro W oracle
  have hspec : ∀ c, CornerSpec w.toReal y B deg c (oracle c) := fun c => (hcs F hy c).1
  obtain ⟨hW, -, -, hC, -⟩ := T.envelope (w := w.toReal) F hy
  have hG := T.pattern F
  have hZ : 0 ≤ relMass A w.toReal b y := zero_le_one.trans (one_le_relMass hy.1)
  have hC' : ((T.widths w.toReal F y).total : ℝ) ≤ max T.loss 1 * relMass A w.toReal b y :=
    hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ)
  have hπ := ofDyadic_le (d := F.dim) F.dim_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hc.le hq
  have hb := Link.ofDyadic_b₀ m c q
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Link.mixture hy hW hG hspec hb
  exact ⟨h1, (acceptance hy hW hG hspec _ (lt_of_lt_of_le one_pos (le_max_right _ _)) hε.le hC'
    hπ).2, h2, h3, h4, h5, h6, h7, Link.proposal_work hy hW hG hspec hb,
    Link.prepSteps_le hspec⟩

open Head in
/-- Section 15.8 with the corner routine of ticket 30: the upper endpoint returned by
`cornerOracle` lies on the grid 2^(-gridPrec(P+1)), so on every closed head rectangle ticket 30's
grid program computes the numerator of the height in
arithStepCost(max(gridPrec(P+1) + 1 + size c, P+1, 2)) steps, c the multiplicity. -/
theorem family_round {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m)
    (π : Params) {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (x : (Link.setup (T.widths w.toReal F y) π).HIdx)
    (hx : ¬ π.Open (T.widths w.toReal F y) x.1 (Link.rep (T.widths w.toReal F y) π x)) :
    ∃ (a : ℤ) (τ : Cmd.Store), Cmd.Runs (Division.Fraction.gridProgram true)
        (Corner.gridStore (Link.roundArg (T.widths w.toReal F y) π x a
          (Exp.gridPrec (π.P + 1))) (π.P + 1))
        (Corner.arithStepCost (max (max (Exp.gridPrec (π.P + 1) + 1 +
          (Link.copiesAt (T.widths w.toReal F y) π x).size) (π.P + 1)) 2)) τ ∧
      τ 24 = intBits ((Link.headNum (T.widths w.toReal F y) π
        (Corner.cornerOracle (G := T.fan F) w y T.entry) x : ℕ) : ℤ) := by
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_spec T w
  have hspec : ∀ c, CornerSpec w.toReal y B deg c
      (Corner.cornerOracle (G := T.fan F) w y T.entry c) := fun c => (hcs F hy c).1
  obtain ⟨-, -, a, ha⟩ := hcs F hy (corner (T.widths w.toReal F y) π x.1
    (Link.rep (T.widths w.toReal F y) π x))
  obtain ⟨τ, hr, h24⟩ := Link.round_runs hspec x hx ha
  exact ⟨a, τ, hr, h24⟩

/-! ## Bit length of V_j from ticket 23 -/

/-- Ticket 23: for fixed weights, G, dimension and encoded fan, ∑_j V_j has O(L) bits at every
mode, so the integer weights of the mixture have O(L) bits at fixed refinement parameters. -/
theorem volume_bits (w : RatWeights m) (G d : ℕ) (tab : WidthCost.Table m) :
    ∃ C : ℕ, ∀ {s : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} (fan : Fan F),
      WidthCost.table fan = tab → F.dim = d → ∀ y, IsMode A w.toReal b y →
        (∑ j, (Ray.widths fan w.toReal y G).volume j).size ≤ C * inputLength b := by
  obtain ⟨B, C, hC⟩ := WidthCost.widths_compute w G d tab
  refine ⟨C, fun fan htab hd y hy => ?_⟩
  obtain ⟨T, out, -, -, hval, hlen⟩ := hC fan htab hd y hy
  have hmem : (((2 ^ d * ∑ j, WidthCost.volume fan w y G j : ℕ) : ℤ)) ∈
      (WidthCost.widthOutputs w G d tab).map (WidthCost.get (WidthCost.ys y ++ out)) := by
    rw [hval]; simp
  have h := hlen _ hmem
  simp only [WidthCost.len, Int.natAbs_natCast] at h
  refine le_trans ?_ ((le_max_right _ _).trans h)
  refine Nat.size_le_size ?_
  change ∑ j, WidthCost.volume fan w y G j ≤ 2 ^ d * ∑ j, WidthCost.volume fan w y G j
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)


/-- Ticket 23: every width n_{ji} = 2^{e_{ji}} has e_{ji} + 1 ≤ C L, so the weight formation of
`Form.form_setup` runs with S = C L + P + 2. -/
theorem width_bits (w : RatWeights m) (G d : ℕ) (tab : WidthCost.Table m) :
    ∃ C : ℕ, ∀ {s : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} (fan : Fan F),
      WidthCost.table fan = tab → F.dim = d → ∀ y, IsMode A w.toReal b y →
        ∀ j i, (Ray.widths fan w.toReal y G).exponent j i + 1 ≤ C * inputLength b := by
  obtain ⟨B, C, hC⟩ := WidthCost.widths_compute w G d tab
  refine ⟨C, fun fan htab hd y hy j i => ?_⟩
  obtain ⟨T, out, -, -, hval, hlen⟩ := hC fan htab hd y hy
  have hmem : (((Ray.widths fan w.toReal y G).n j i : ℕ) : ℤ) ∈
      (WidthCost.widthOutputs w G d tab).map (WidthCost.get (WidthCost.ys y ++ out)) := by
    rw [hval]
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    simp only [WidthCost.widthVals, List.mem_flatten]
    exact ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  have h := hlen _ hmem
  have e : WidthCost.len (((Ray.widths fan w.toReal y G).n j i : ℕ) : ℤ) =
      (Ray.widths fan w.toReal y G).exponent j i + 1 := by
    have := WidthCost.Expr.len_pow ((Ray.widths fan w.toReal y G).exponent j i)
    rw [Widths.n]; push_cast; exact this
  omega

/-! ## Uniform constants over a fan family -/

/-- Transport does not change the encoding of a fan. -/
theorem table_transport {s : ℕ} {A : Model s m} {b b' : RHS s} {F : Face A b} (fan : Fan F)
    (F' : Face A b') (h : F.I = F'.I) : WidthCost.table (fan.transport F' h) = WidthCost.table fan := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  rfl

theorem dim_eq_of_I {s : ℕ} {A : Model s m} {b b' : RHS s} {F : Face A b} {F' : Face A b'}
    (h : F.I = F'.I) : F.dim = F'.dim := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  rfl

/-- In a fan family the encoding and the dimension depend only on the support I, so finitely
many tables occur. -/
theorem family_tables {s : ℕ} {A : Model s m} (T : FanFamily A) :
    ∃ (tab : Finset (Fin m) → WidthCost.Table m) (dim : Finset (Fin m) → ℕ),
      ∀ {b : RHS s} (F : Face A b), WidthCost.table (T.fan F) = tab F.I ∧ F.dim = dim F.I := by
  classical
  let Occ (I : Finset (Fin m)) : Prop := ∃ p : Σ b, Face A b, p.2.I = I
  refine ⟨fun I => if h : Occ I then WidthCost.table (T.fan h.choose.2) else [],
    fun I => if h : Occ I then h.choose.2.dim else 0, fun {b} F => ?_⟩
  have h : Occ F.I := ⟨⟨b, F⟩, rfl⟩
  simp only [dite_eq_left h]
  have hI : h.choose.2.I = F.I := h.choose_spec
  refine ⟨?_, dim_eq_of_I hI.symm⟩
  rw [T.same h.choose.2 F hI, table_transport]

/-- Ticket 23, uniform over the faces of a fan family: one constant C with e_{ji} + 1 ≤ C L at
every mode of every face. -/
theorem family_width_bits {s : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ C : ℕ, ∀ {b : RHS s} (F : Face A b) {y : Point m}, IsMode A w.toReal b y →
      ∀ j i, (T.widths w.toReal F y).exponent j i + 1 ≤ C * inputLength b := by
  classical
  obtain ⟨tab, dim, htab⟩ := family_tables T
  choose C hC using fun I : Finset (Fin m) => width_bits w T.entry (dim I) (tab I)
  refine ⟨∑ I, C I, fun {b} F {y} hy j i => ?_⟩
  obtain ⟨h1, h2⟩ := htab F
  refine (hC F.I (T.fan F) h1 h2 y hy j i).trans (Nat.mul_le_mul_right _ ?_)
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- Ticket 23, uniform over the faces of a fan family: size(∑_j V_j) ≤ C L. -/
theorem family_volume_bits {s : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) :
    ∃ C : ℕ, ∀ {b : RHS s} (F : Face A b) {y : Point m}, IsMode A w.toReal b y →
      (∑ j, (T.widths w.toReal F y).volume j).size ≤ C * inputLength b := by
  classical
  obtain ⟨tab, dim, htab⟩ := family_tables T
  choose C hC using fun I : Finset (Fin m) => volume_bits w T.entry (dim I) (tab I)
  refine ⟨∑ I, C I, fun {b} F {y} hy => ?_⟩
  obtain ⟨h1, h2⟩ := htab F
  refine (hC F.I (T.fan F) h1 h2 y hy).trans (Nat.mul_le_mul_right _ ?_)
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- Finitely many budgets are dominated by one. -/
theorem budget_sup {ι : Type*} [Fintype ι] (B : ι → Budget) :
    ∃ B' : Budget, ∀ i n, (B i).soft n ≤ B'.soft n := by
  classical
  suffices h : ∀ S : Finset ι, ∃ B' : Budget, ∀ i ∈ S, ∀ n, (B i).soft n ≤ B'.soft n by
    obtain ⟨B', h'⟩ := h Finset.univ
    exact ⟨B', fun i => h' i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Budget.unit, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a S _ ih =>
    obtain ⟨B', h'⟩ := ih
    refine ⟨(B a).join B', fun i hi n => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Budget.soft_le_join_left _ _ n
    · exact (h' i hi n).trans (Budget.soft_le_join_right _ _ n)

open Head in
/-- Section 15.8, the preparation of ticket 38 for a fan family and fixed parameters π. The
degree, budgets and constants are chosen before the right-hand side. At every mode: the corner
calls cost at most #rectangles · V^deg · soft(L + V) (V = P + 3 + d b₀, ticket 30's step charge);
then one straight-line program of ticket 23's machine reads the widths and, per head rectangle,
the numerator a of the corner's upper endpoint and the multiplicity c, performs the rounding and
the open test, and writes every integer weight in time soft(C L + P + 9 + labels); the written
weights are 2^(d r₀) times the weights of the mixture of `Link.mixture`. -/
theorem family_prep {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) (π : Params) :
    ∃ (deg : ℕ) (B Bf : Budget) (C : ℕ), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (_ : IsMode A w.toReal b y),
      let W := T.widths w.toReal F y
      let oracle := Corner.cornerOracle (G := T.fan F) w y T.entry
      let σ := Link.setup W π
      let ac : σ.HIdx → ℕ × ℕ := fun x => (Link.hiNum W π oracle x, Link.copiesAt W π x)
      (Link.prepSteps W π oracle : ℝ) ≤ Fintype.card σ.HIdx *
        (((π.P + 3 + F.dim * π.b₀ : ℕ) : ℝ) ^ deg *
          B.soft (inputLength b + (π.P + 3 + F.dim * π.b₀))) ∧
      (∃ (Tf : ℕ) (out : List ℤ),
        (Tf : ℝ) ≤ Bf.soft (C * inputLength b + π.P + 9 + T.labels) ∧
        Cmd.Runs (WidthCost.program (Form.es σ.J σ.d σ.b₀ σ.r₀ σ.P) (Form.nIn σ.J σ.d σ.b₀ σ.r₀))
          (WidthCost.frame (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac))) Tf
          (WidthCost.frame (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac) ++ out)) ∧
        (WidthCost.outputs (Form.es σ.J σ.d σ.b₀ σ.r₀ σ.P) (Form.nIn σ.J σ.d σ.b₀ σ.r₀)).map
          (WidthCost.get (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac) ++ out)) =
          List.ofFn (fun k => (Form.fwF σ ac k : ℤ))) ∧
      ∀ v, Form.fw σ.J σ.d σ.b₀ σ.r₀ σ.P (Form.widths σ) (Form.pad σ ac) v =
        2 ^ (σ.d * σ.r₀) * (Form.back σ v).elim 0 (σ.wt (Link.headNum W π oracle)) := by
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_spec T w
  obtain ⟨C, hC⟩ := family_width_bits T w
  choose B0 C0 hform using fun J d : ℕ => Form.form_setup J d π.b₀ π.r₀ π.P
  obtain ⟨Bf, hBf⟩ := budget_sup fun q : Fin (T.labels + 1) × Fin (m + 1) => B0 q.1 q.2
  refine ⟨deg, B, Bf, C, fun {b} F {y} hy => ?_⟩
  intro W oracle σ ac
  have hspec : ∀ c, CornerSpec w.toReal y B deg c (oracle c) := fun c => (hcs F hy c).1
  have hdy (x : σ.HIdx) : ∃ a : ℤ, (oracle (corner W π x.1 (Link.rep W π x))).hi =
      (a : ℚ) / 2 ^ Exp.gridPrec (π.P + 1) := (hcs F hy _).2.2
  refine ⟨Link.prepSteps_le hspec, ?_, fun v => ?_⟩
  · have hJ : (T.fan F).count < T.labels + 1 := Nat.lt_succ_of_le (T.labels_le F)
    have hd : F.dim < m + 1 := Nat.lt_succ_of_le F.dim_le
    set S := C * inputLength b + π.P + 9 + T.labels
    have hac (x : σ.HIdx) : (ac x).1 ≤ 2 ^ (S - 1) ∧ (ac x).2 ≤ 2 ^ (S - 1) := by
      obtain ⟨a, ha⟩ := hdy x
      obtain ⟨h0, h1, hn⟩ := Link.hi_num hspec x ha
      refine ⟨?_, ?_⟩
      · show Link.hiNum W π oracle x ≤ _
        rw [show Link.hiNum W π oracle x = a.toNat from hn]
        have h2 : (2 : ℕ) ^ Exp.gridPrec (π.P + 1) ≤ 2 ^ (S - 1) :=
          Nat.pow_le_pow_right two_pos (by simp only [Exp.gridPrec, S]; omega)
        have : ((2 ^ Exp.gridPrec (π.P + 1) : ℕ) : ℤ) = 2 ^ Exp.gridPrec (π.P + 1) := by
          push_cast; rfl
        omega
      · show Link.copiesAt W π x ≤ _
        calc Link.copiesAt W π x ≤ T.labels := (Link.copiesAt_le x).trans (T.labels_le F)
          _ ≤ 2 ^ T.labels := (Nat.lt_two_pow_self).le
          _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right two_pos (by simp only [S]; omega)
    obtain ⟨Tf, out, hT, hr, hv, -⟩ := hform (T.fan F).count F.dim W.exponent ac S
      (by simp only [S]; omega) hac (fun j i => (hC F hy j i).trans (by simp only [S]; omega))
    exact ⟨Tf, out, hT.trans (hBf (⟨_, hJ⟩, ⟨_, hd⟩) _), hr, hv⟩
  · rw [Form.fw_eq]
    congr 3
    refine Link.gated_headNum _ fun x hx => ?_
    obtain ⟨a, ha⟩ := hdy x
    exact Link.rd_headNum hspec x hx ha

open Head in
/-- `family_prep` with the machine corner program of ticket 30 (`Corner.programOracle`). Each
head rectangle runs the same finite command `Corner.cornerProgram` for exactly its counted steps
and leaves the grid numerator of the upper endpoint, which is the input a of the straight-line
program. The corner calls cost at most #rectangles · V^deg · soft(L + V) machine steps;
then one straight-line program of ticket 23's machine reads the widths and, per head rectangle,
the numerator a of the corner's upper endpoint and the multiplicity c, performs the rounding and
the open test, and writes every integer weight in time soft(C L + P + 9 + labels); the written
weights are 2^(d r₀) times the weights of the mixture of `Link.mixture`. -/
theorem family_prep_program {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) (π : Params) :
    ∃ (deg : ℕ) (B Bf : Budget) (C : ℕ), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y),
      let W := T.widths w.toReal F y
      let oracle := Corner.programOracle T w F hy
      let σ := Link.setup W π
      let ac : σ.HIdx → ℕ × ℕ := fun x => (Link.hiNum W π oracle x, Link.copiesAt W π x)
      (Link.prepSteps W π oracle : ℝ) ≤ Fintype.card σ.HIdx *
        (((π.P + 3 + F.dim * π.b₀ : ℕ) : ℝ) ^ deg *
          B.soft (inputLength b + (π.P + 3 + F.dim * π.b₀))) ∧
      (∀ x : σ.HIdx, ∃ lo hi : ℤ,
        Cmd.Exec (Corner.cornerProgram T w)
          (Corner.Query.args ⟨b, F, y, hy, corner W π x.1 (Link.rep W π x)⟩).store []
          (oracle (corner W π x.1 (Link.rep W π x))).steps 0
          ((Corner.Query.args ⟨b, F, y, hy, corner W π x.1 (Link.rep W π x)⟩).output lo hi) ∧
        Link.hiNum W π oracle x = hi.toNat) ∧
      (∃ (Tf : ℕ) (out : List ℤ),
        (Tf : ℝ) ≤ Bf.soft (C * inputLength b + π.P + 9 + T.labels) ∧
        Cmd.Runs (WidthCost.program (Form.es σ.J σ.d σ.b₀ σ.r₀ σ.P) (Form.nIn σ.J σ.d σ.b₀ σ.r₀))
          (WidthCost.frame (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac))) Tf
          (WidthCost.frame (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac) ++ out)) ∧
        (WidthCost.outputs (Form.es σ.J σ.d σ.b₀ σ.r₀ σ.P) (Form.nIn σ.J σ.d σ.b₀ σ.r₀)).map
          (WidthCost.get (Form.inputs σ.J σ.d σ.b₀ σ.r₀ (Form.widths σ) (Form.pad σ ac) ++ out)) =
          List.ofFn (fun k => (Form.fwF σ ac k : ℤ))) ∧
      ∀ v, Form.fw σ.J σ.d σ.b₀ σ.r₀ σ.P (Form.widths σ) (Form.pad σ ac) v =
        2 ^ (σ.d * σ.r₀) * (Form.back σ v).elim 0 (σ.wt (Link.headNum W π oracle)) := by
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_program_spec T w
  obtain ⟨C, hC⟩ := family_width_bits T w
  choose B0 C0 hform using fun J d : ℕ => Form.form_setup J d π.b₀ π.r₀ π.P
  obtain ⟨Bf, hBf⟩ := budget_sup fun q : Fin (T.labels + 1) × Fin (m + 1) => B0 q.1 q.2
  refine ⟨deg, B, Bf, C, fun {b} F {y} hy => ?_⟩
  intro W oracle σ ac
  have hspec : ∀ c, CornerSpec w.toReal y B deg c (oracle c) := fun c => (hcs F hy c).1
  have hdy (x : σ.HIdx) : ∃ a : ℤ, (oracle (corner W π x.1 (Link.rep W π x))).hi =
      (a : ℚ) / 2 ^ Exp.gridPrec (π.P + 1) := by
    obtain ⟨-, -, lo, hi, -, -, h⟩ := hcs F hy (corner W π x.1 (Link.rep W π x))
    exact ⟨hi, h⟩
  refine ⟨Link.prepSteps_le hspec, fun x => ?_, ?_, fun v => ?_⟩
  · obtain ⟨-, -, lo, hi, hex, -, h⟩ := hcs F hy (corner W π x.1 (Link.rep W π x))
    exact ⟨lo, hi, hex, (Link.hi_num hspec x h).2.2⟩
  · have hJ : (T.fan F).count < T.labels + 1 := Nat.lt_succ_of_le (T.labels_le F)
    have hd : F.dim < m + 1 := Nat.lt_succ_of_le F.dim_le
    set S := C * inputLength b + π.P + 9 + T.labels
    have hac (x : σ.HIdx) : (ac x).1 ≤ 2 ^ (S - 1) ∧ (ac x).2 ≤ 2 ^ (S - 1) := by
      obtain ⟨a, ha⟩ := hdy x
      obtain ⟨h0, h1, hn⟩ := Link.hi_num hspec x ha
      refine ⟨?_, ?_⟩
      · show Link.hiNum W π oracle x ≤ _
        rw [show Link.hiNum W π oracle x = a.toNat from hn]
        have h2 : (2 : ℕ) ^ Exp.gridPrec (π.P + 1) ≤ 2 ^ (S - 1) :=
          Nat.pow_le_pow_right two_pos (by simp only [Exp.gridPrec, S]; omega)
        have : ((2 ^ Exp.gridPrec (π.P + 1) : ℕ) : ℤ) = 2 ^ Exp.gridPrec (π.P + 1) := by
          push_cast; rfl
        omega
      · show Link.copiesAt W π x ≤ _
        calc Link.copiesAt W π x ≤ T.labels := (Link.copiesAt_le x).trans (T.labels_le F)
          _ ≤ 2 ^ T.labels := (Nat.lt_two_pow_self).le
          _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right two_pos (by simp only [S]; omega)
    obtain ⟨Tf, out, hT, hr, hv, -⟩ := hform (T.fan F).count F.dim W.exponent ac S
      (by simp only [S]; omega) hac (fun j i => (hC F hy j i).trans (by simp only [S]; omega))
    exact ⟨Tf, out, hT.trans (hBf (⟨_, hJ⟩, ⟨_, hd⟩) _), hr, hv⟩
  · rw [Form.fw_eq]
    congr 3
    refine Link.gated_headNum _ fun x hx => ?_
    obtain ⟨a, ha⟩ := hdy x
    exact Link.rd_headNum hspec x hx ha

/-! ## Preparation as one machine command

`Prep.prepCmd` is the whole preparation of Section 15.4 as a command of the machine model. One
straight-line program of ticket 23 computes from the mode registers the arguments of every corner
call (coordinates n t + c 2^(e − r₀) of the near corner, support indicators, label, precision), the
widths and the multiplicities; ticket 30's `cornerProgram` runs once per padded head index, renamed
into its own register region (`callMap`, `Cmd.rename`); the weight formation program runs renamed so
that it reads the widths, the upper numerators and the multiplicities where they lie (`formMap`).
`Prep.family_prep_machine` gives the run, its step count and the formed weights. -/

namespace Prep
open WidthCost Cmd Function

/-- Relocation: register r < n goes to `src r`, register n + t to base + t. -/
def reloc (n base : ℕ) (src : ℕ → ℕ) (r : ℕ) : ℕ := if r < n then src r else base + (r - n)

theorem reloc_lt {n base : ℕ} {src : ℕ → ℕ} {r : ℕ} (h : r < n) : reloc n base src r = src r :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

theorem reloc_ge {n base : ℕ} {src : ℕ → ℕ} {r : ℕ} (h : n ≤ r) :
    reloc n base src r = base + (r - n) :=
  ite_eq_right_iff.mpr fun h' => absurd h' (by omega)

theorem reloc_injective {n base : ℕ} {src : ℕ → ℕ}
    (hs : ∀ a < n, ∀ c < n, src a = src c → a = c) (hb : ∀ a < n, src a < base) :
    Injective (reloc n base src) := by
  intro a c h
  rcases lt_or_ge a n with ha | ha <;> rcases lt_or_ge c n with hc | hc
  · rw [reloc_lt ha, reloc_lt hc] at h; exact hs a ha c hc h
  · rw [reloc_lt ha, reloc_ge hc] at h; have := hb a ha; omega
  · rw [reloc_ge ha, reloc_lt hc] at h; have := hb c hc; omega
  · rw [reloc_ge ha, reloc_ge hc] at h; omega

/-- A store that already holds σ on the image of f is its own graft. -/
theorem graft_self {f : ℕ → ℕ} (hf : Injective f) {σ κ : Store} (h : ∀ r, κ (f r) = σ r) :
    graft f σ κ = κ := by
  funext x
  by_cases hx : ∃ r, f r = x
  · obtain ⟨r, rfl⟩ := hx
    rw [graft_apply hf, h]
  · simp only [graft, Function.extend_apply' _ _ _ hx]

theorem getD_eq {l : List ℕ} {n d : ℕ} (hn : n < l.length) : l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem frame_pair (L : List ℤ) (a c : ℤ) :
    update (update (frame L) L.length (intBits a)) (L.length + 1) (intBits c) =
      frame (L ++ [a, c]) := by
  rw [show L ++ [a, c] = (L ++ [a]) ++ [c] by simp, frame_snoc, frame_snoc]
  simp

/-- A relocated program run on a frame: the inputs are read from `src`, the scratch space starts
at `base`. -/
theorem runs_reloc {c : Cmd} {vs out : List ℤ} {T n base : ℕ} {src : ℕ → ℕ}
    (hc : Runs c (frame vs) T (frame (vs ++ out))) (hn : vs.length = n) (L : List ℤ)
    (hL : L.length ≤ base) (hs : ∀ a < n, ∀ c < n, src a = src c → a = c)
    (hb : ∀ a < n, src a < base) (hval : ∀ r < n, frame L (src r) = frame vs r) :
    ∃ τ, Runs (c.rename (reloc n base src)) (frame L) T τ ∧
      ∀ r, τ (reloc n base src r) = frame (vs ++ out) r := by
  have hf := reloc_injective hs hb
  have hpre : ∀ r, frame L (reloc n base src r) = frame vs r := fun r => by
    rcases lt_or_ge r n with h | h
    · rw [reloc_lt h]; exact hval r h
    · rw [reloc_ge h, frame_ge (by omega), frame_ge (by omega)]
  refine ⟨graft (reloc n base src) (frame (vs ++ out)) (frame L), ?_, fun r => graft_apply hf _ _ r⟩
  have := hc.rename hf (frame L)
  rwa [graft_self hf hpre] at this

/-! ### One corner call per head index -/

/-- The register map of corner call k: inputs from `val`, outputs at n1 + 2k and n1 + 2k + 1,
scratch from n1 + 2N on. -/
def callMap (m : ℕ) (val : ℕ → ℕ) (n1 N k : ℕ) : ℕ → ℕ :=
  reloc (Corner.outputBase m + 2) (n1 + 2 * N)
    fun r => if r < Corner.outputBase m then val r else n1 + 2 * k + (r - Corner.outputBase m)

theorem call_step {m : ℕ} {c : Cmd} {a : Corner.Arguments m} {st : ℕ} {lo hi : ℤ}
    (hc : Exec c a.store [] st 0 (a.output lo hi)) (L : List ℤ) (val : ℕ → ℕ) {N k n1 : ℕ}
    (hk : k < N) (hL : L.length = n1 + 2 * k)
    (hv : ∀ r < Corner.outputBase m, val r < n1)
    (hvi : ∀ r < Corner.outputBase m, ∀ r' < Corner.outputBase m, val r = val r' → r = r')
    (hval : ∀ r < Corner.outputBase m, frame L (val r) = a.store r) :
    Exec (c.rename (callMap m val n1 N k)) (frame L) [] st 0 (frame (L ++ [lo, hi])) := by
  have hf : Injective (callMap m val n1 N k) := by
    refine reloc_injective (fun r hr r' hr' h => ?_) (fun r hr => ?_)
    · by_cases h1 : r < Corner.outputBase m <;> by_cases h2 : r' < Corner.outputBase m <;>
        simp only [h1, h2, ↓reduceIte] at h
      · exact hvi r h1 r' h2 h
      · have := hv r h1; omega
      · have := hv r' h2; omega
      · omega
    · by_cases h1 : r < Corner.outputBase m <;> simp only [h1, ↓reduceIte]
      · have := hv r h1; omega
      · omega
  have hpre : ∀ r, frame L (callMap m val n1 N k r) = a.store r := fun r => by
    unfold callMap
    rcases lt_or_ge r (Corner.outputBase m + 2) with h | h
    · rw [reloc_lt h]
      by_cases h1 : r < Corner.outputBase m
      · simp only [h1, ↓reduceIte]; exact hval r h1
      · simp only [h1, ↓reduceIte]
        rw [frame_ge (by omega), a.free r (by omega)]
    · rw [reloc_ge h, frame_ge (by omega), a.free r (by omega)]
  have e1 := graft_self hf hpre
  have hr := hc.rename hf (frame L)
  rw [e1] at hr
  convert hr using 1
  have hB : callMap m val n1 N k (Corner.outputBase m) = L.length := by
    unfold callMap; rw [reloc_lt (by omega)]; simp only [lt_irrefl, ↓reduceIte]; omega
  have hB1 : callMap m val n1 N k (Corner.outputBase m + 1) = L.length + 1 := by
    unfold callMap; rw [reloc_lt (by omega)]
    simp only [show ¬ Corner.outputBase m + 1 < Corner.outputBase m by omega, ↓reduceIte]; omega
  unfold Corner.Arguments.output
  rw [graft_update hf, graft_update hf, e1, hB, hB1, frame_pair]

/-- The corner calls for k = i, …, i + t − 1. -/
def chain (c : Cmd) (f : ℕ → ℕ → ℕ) : List ℕ → Cmd
  | [] => .skip
  | k :: l => c.rename (f k) ;; chain c f l

/-- The pairs (lo, hi) of the first i calls. -/
def results (lo hi : ℕ → ℤ) (i : ℕ) : List ℤ := (List.range i).flatMap fun k => [lo k, hi k]

theorem length_results (lo hi : ℕ → ℤ) (i : ℕ) : (results lo hi i).length = 2 * i := by
  induction i with
  | zero => simp [results]
  | succ i ih =>
    simp only [results, List.range_succ, List.flatMap_append] at ih ⊢
    simp [ih]; ring

theorem results_succ (lo hi : ℕ → ℤ) (i : ℕ) :
    results lo hi (i + 1) = results lo hi i ++ [lo i, hi i] := by
  simp [results, List.range_succ, List.flatMap_append]

theorem chain_runs {m : ℕ} (c : Cmd) (N : ℕ) (V : List ℤ) (val : ℕ → ℕ → ℕ)
    (args : ℕ → Corner.Arguments m) (st : ℕ → ℕ) (lo hi : ℕ → ℤ)
    (hc : ∀ k < N, Exec c (args k).store [] (st k) 0 ((args k).output (lo k) (hi k)))
    (hv : ∀ k < N, ∀ r < Corner.outputBase m, val k r < V.length)
    (hvi : ∀ k < N, ∀ r < Corner.outputBase m, ∀ r' < Corner.outputBase m,
      val k r = val k r' → r = r')
    (hval : ∀ k < N, ∀ r < Corner.outputBase m, frame V (val k r) = (args k).store r) :
    ∀ t i, i + t = N →
      Runs (chain c (fun k => callMap m (val k) V.length N k) (List.range' i t))
        (frame (V ++ results lo hi i)) (∑ k ∈ Finset.range t, st (i + k))
        (frame (V ++ results lo hi N)) := by
  intro t
  induction t with
  | zero => intro i hi; subst hi; simpa [chain] using Runs.skip
  | succ t ih =>
    intro i hit
    rw [List.range'_succ, Finset.sum_range_succ']
    have step : Runs (c.rename (callMap m (val i) V.length N i)) (frame (V ++ results lo hi i))
        (st i) (frame (V ++ results lo hi (i + 1))) := by
      refine ⟨st i, le_rfl, ?_⟩
      rw [results_succ, ← List.append_assoc]
      refine call_step (hc i (by omega)) _ (val i) (by omega)
        (by simp [length_results]) (hv i (by omega)) (hvi i (by omega)) fun r hr => ?_
      have h := hv i (by omega) r hr
      rw [frame_lt (by simp; omega), get_append h, ← frame_lt h]
      exact hval i (by omega) r hr
    refine (step.seq (ih (i + 1) (by omega))).mono (le_of_eq ?_)
    rw [Nat.add_zero, add_comm]
    exact congrArg (· + st i) (Finset.sum_congr rfl fun k _ => congrArg st (by omega))

/-! ### Output registers of straight-line programs -/

theorem ops_add (a c : Expr) (n : ℕ) :
    ((Expr.add a c).ops n).2 + 1 = n + ((Expr.add a c).ops n).1.length ∧
      1 ≤ ((Expr.add a c).ops n).1.length := by
  simp only [Expr.ops, List.length_append, List.length_singleton]
  omega

theorem opsAll_add : ∀ (es : List Expr) (n : ℕ), (∀ e ∈ es, ∃ a c, e = .add a c) →
    (opsAll es n).2.length = es.length ∧ (opsAll es n).2.Nodup ∧
    ∀ r ∈ (opsAll es n).2, n ≤ r ∧ r < n + (opsAll es n).1.length
  | [], _, _ => by simp [opsAll]
  | e :: es, n, h => by
    obtain ⟨a, c, rfl⟩ := h e (by simp)
    obtain ⟨he, he1⟩ := ops_add a c n
    obtain ⟨l1, l2, l3⟩ := opsAll_add es (n + ((Expr.add a c).ops n).1.length)
      fun e' he' => h e' (by simp [he'])
    simp only [opsAll, List.length_cons, l1, List.nodup_cons, List.mem_cons, List.length_append,
      true_and]
    refine ⟨⟨fun hm => ?_, l2⟩, fun r hr => ?_⟩
    · have := (l3 _ hm).1; omega
    · rcases hr with rfl | hr
      · omega
      · have := l3 r hr; omega

/-! ### Output registers of any straight-line program -/

theorem opsAll_length : ∀ (es : List Expr) (n : ℕ), (opsAll es n).2.length = es.length
  | [], _ => rfl
  | e :: es, n => by simp [opsAll, opsAll_length es]

theorem opsAll_lt : ∀ (es : List Expr) (n : ℕ), (∀ e ∈ es, e.Vars n) →
    ∀ r ∈ (opsAll es n).2, r < n + (opsAll es n).1.length
  | [], _, _ => by simp [opsAll]
  | e :: es, n, h => by
    have he := (Expr.spec e (List.replicate n 0) 0 (by simpa using h e (by simp))).2.1
    rw [length_run, List.length_replicate] at he
    have ih := opsAll_lt es (n + (e.ops n).1.length)
      fun e' he' => Expr.vars_mono (by omega) e' (h e' (by simp [he']))
    simp only [opsAll, List.mem_cons, List.length_append]
    rintro r (rfl | hr)
    · omega
    · have := ih r hr; omega

/-- The value of output k, read from the final frame. -/
theorem frame_output {es : List Expr} {n : ℕ} (hv : ∀ e ∈ es, e.Vars n) {vs out : List ℤ}
    (hvs : vs.length = n) (hout : out.length = (opsAll es n).1.length)
    (hval : (outputs es n).map (get (vs ++ out)) = es.map (Expr.val vs)) {k : ℕ}
    (hk : k < es.length) :
    frame (vs ++ out) ((outputs es n).getD k 0) = intBits (es[k].val vs) := by
  have hl : (outputs es n).length = es.length := opsAll_length es n
  have hk' : k < (outputs es n).length := by omega
  rw [getD_eq hk']
  have hm : (outputs es n)[k] ∈ (opsAll es n).2 := List.getElem_mem _
  have hlt := opsAll_lt es n hv _ hm
  rw [frame_lt (by simp; omega)]
  have h := List.getElem_of_eq hval (by simpa using hk')
  simp only [List.getElem_map] at h
  rw [h]

/-- Ticket 23's `program_spec`, also returning the number of scratch registers. -/
theorem program_spec' (es : List Expr) (n : ℕ) (hv : ∀ e ∈ es, e.Vars n) :
    ∃ B : Budget, ∀ (vs : List ℤ) (S : ℕ), vs.length = n → 1 ≤ S →
      (∀ i < n, len (get vs i) ≤ S) →
      ∃ (T : ℕ) (out : List ℤ), (T : ℝ) ≤ B.soft S ∧
        Runs (program es n) (frame vs) T (frame (vs ++ out)) ∧
        out.length = (opsAll es n).1.length ∧
        (outputs es n).map (get (vs ++ out)) = es.map (Expr.val vs) := by
  obtain ⟨D, hD⟩ := soft_linear Expr.opBudget (es.map Expr.nodes).sum
    (4 * (es.map Expr.coef).sum + 2)
  refine ⟨D, fun vs S hn hS hlen => ?_⟩
  subst hn
  obtain ⟨wf, vals, time⟩ := opsAll_spec S es vs hv
  obtain ⟨out, ho⟩ := run_prefix vs (opsAll es vs.length).1
  have sm : ∀ e ∈ es, e.Small vs S := fun e he => Expr.small_of hlen e (hv e he)
  refine ⟨progTime vs (opsAll es vs.length).1, out, ?_, ?_, ?_, ?_⟩
  · refine (time sm).trans ((mul_le_mul_of_nonneg_left (Expr.opBudget.soft_mono ?_)
      (Nat.cast_nonneg _)).trans (hD S hS))
    have := Nat.mul_le_mul_left (es.map Expr.coef).sum hS
    ring_nf; nlinarith
  · rw [← ho]; exact compile_runs vs _ wf
  · have := length_run vs (opsAll es vs.length).1
    rw [ho, List.length_append] at this; omega
  · rw [outputs, ← ho]; exact vals


/-! ### The inputs of the corner calls, as one straight-line program -/

section Fan
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} (G : Fan F) (w : RatWeights m)
  (Gent : ℕ) (π : Head.Params)

/-- Padded head indices (j, block indices, depth-r₀ prefixes). -/
abbrev UU := Form.U G.count F.dim π.b₀ π.r₀

/-- Values computed before the corner calls: the 2m+2 non-mode arguments of every call, the widths
and the multiplicities. -/
abbrev Idx := (UU G π × Fin (2 * m + 2)) ⊕ (Fin G.count × Fin F.dim) ⊕ UU G π

/-- The width n_{ji} (ticket 23). -/
def nE (j : Fin G.count) (i : Fin F.dim) : Expr := widthE w (G.ray j i) Gent

/-- Coordinate q of the near corner of u: n t_q + c_q 2^(e − r₀), with 2^(e − r₀) = gap(n, 2^r₀). -/
noncomputable def coordE (u : UU G π) (q : ℕ) : Expr :=
  if h : q < F.dim then
    .add (.mul (.const ((u.2.1 ⟨q, h⟩ : ℕ) : ℤ)) (nE G w Gent u.1 ⟨q, h⟩))
      (.mul (.const ((u.2.2 ⟨q, h⟩ : ℕ) : ℤ))
        (.gap (nE G w Gent u.1 ⟨q, h⟩) (.const ((2 ^ π.r₀ : ℕ) : ℤ))))
  else .const 0

/-- Argument m + q of the corner call of u. -/
noncomputable def blockE (u : UU G π) (q : ℕ) : Expr :=
  if q < m then coordE G w Gent π u q
  else if h : q < 2 * m then .const (if (⟨q - m, by omega⟩ : Fin m) ∈ F.I then 1 else 0)
  else if q = 2 * m then .const ((u.1 : ℕ) : ℤ) else .const ((π.P + 1 : ℕ) : ℤ)

/-- A point with the zero pattern of the near corner of u. -/
noncomputable def pattern (u : UU G π) : Point F.dim := fun i =>
  if (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 then 0 else 1

/-- The multiplicity of u; by the pattern rule it is that of the near corner. -/
noncomputable def cconst (u : UU G π) : ℕ := G.multiplicity (G.displacement u.1 (pattern G π u))

noncomputable def preE : Idx G π → Expr :=
  Sum.elim (fun p => blockE G w Gent π p.1 p.2)
    (Sum.elim (fun p => nE G w Gent p.1 p.2) fun u => .const (cconst G π u))

/-- The program text; each value gets a fresh register. -/
noncomputable def pre : List Expr :=
  List.ofFn fun k : Fin (Fintype.card (Idx G π)) =>
    .add (preE G w Gent π ((Fintype.equivFin _).symm k)) (.const 0)

theorem pre_add : ∀ e ∈ pre G w Gent π, ∃ a c, e = .add a c := fun e he => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
  exact ⟨_, _, rfl⟩

theorem nE_vars (j : Fin G.count) (i : Fin F.dim) : (nE G w Gent j i).Vars m := widthE_vars _ _ _

theorem blockE_vars (u : UU G π) (q : ℕ) : (blockE G w Gent π u q).Vars m := by
  unfold blockE coordE
  split_ifs <;> simp only [Expr.Vars, nE_vars, and_self]

theorem pre_vars : ∀ e ∈ pre G w Gent π, e.Vars m := fun e he => by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
  refine ⟨?_, trivial⟩
  rcases ((Fintype.equivFin (Idx G π)).symm k) with ⟨u, q⟩ | ⟨j, i⟩ | u
  · exact blockE_vars G w Gent π u q
  · exact nE_vars G w Gent j i
  · trivial

/-- Number of registers after the first program. -/
noncomputable def n1 : ℕ := m + (opsAll (pre G w Gent π) m).1.length

/-- Register of a value of the first program. -/
noncomputable def reg (a : Idx G π) : ℕ :=
  (outputs (pre G w Gent π) m).getD (Fintype.equivFin _ a) 0

theorem outputs_pre :
    (outputs (pre G w Gent π) m).length = Fintype.card (Idx G π) ∧
      (outputs (pre G w Gent π) m).Nodup ∧
      ∀ r ∈ outputs (pre G w Gent π) m, m ≤ r ∧ r < n1 G w Gent π := by
  obtain ⟨h1, h2, h3⟩ := opsAll_add (pre G w Gent π) m (pre_add G w Gent π)
  refine ⟨by rw [outputs, h1, pre, List.length_ofFn], h2, h3⟩

theorem reg_mem (a : Idx G π) : reg G w Gent π a ∈ outputs (pre G w Gent π) m := by
  have := (outputs_pre G w Gent π).1
  have hk := (Fintype.equivFin (Idx G π) a).isLt
  unfold reg
  rw [getD_eq (by omega)]
  exact List.getElem_mem _

theorem reg_bounds (a : Idx G π) : m ≤ reg G w Gent π a ∧ reg G w Gent π a < n1 G w Gent π :=
  (outputs_pre G w Gent π).2.2 _ (reg_mem G w Gent π a)

theorem reg_injective : Function.Injective (reg G w Gent π) := by
  intro a a' h
  obtain ⟨hl, hn, -⟩ := outputs_pre G w Gent π
  have hk := (Fintype.equivFin (Idx G π) a).isLt
  have hk' := (Fintype.equivFin (Idx G π) a').isLt
  unfold reg at h
  rw [getD_eq (by omega), getD_eq (by omega)] at h
  have := (List.Nodup.getElem_inj_iff hn).mp h
  exact (Fintype.equivFin (Idx G π)).injective (Fin.ext this)

/-- The value in the register of a, after the first program. -/
theorem get_reg {vs out : List ℤ}
    (hv : (outputs (pre G w Gent π) m).map (get (vs ++ out)) = (pre G w Gent π).map (Expr.val vs))
    (a : Idx G π) : get (vs ++ out) (reg G w Gent π a) = (preE G w Gent π a).val vs := by
  obtain ⟨hl, -, -⟩ := outputs_pre G w Gent π
  have hk := (Fintype.equivFin (Idx G π) a).isLt
  have hi1 : (Fintype.equivFin (Idx G π) a : ℕ) < (outputs (pre G w Gent π) m).length := by
    rw [hl]; exact hk
  have h := List.getElem_of_eq hv (by simpa using hi1)
  simp only [List.getElem_map] at h
  unfold reg
  rw [getD_eq hi1, h]
  simp [Expr.val, pre]

end Fan

/-! ### Values at a mode -/

section Values
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} (G : Fan F) (π : Head.Params)

/-- The near corner of u: n t_i + c_i 2^(e − r₀). -/
def kf (W : Widths G) (u : UU G π) : Point F.dim := fun i =>
  W.n u.1 i * (u.2.1 i : ℕ) + (u.2.2 i : ℕ) * 2 ^ (W.exponent u.1 i - π.r₀)

/-- The corner call of u. -/
def cu (W : Widths G) (u : UU G π) : Corner W := ⟨u.1, kf G π W u, π.P + 1, Nat.le_add_left 1 π.P⟩

theorem len_two_pow (e : ℕ) : len ((2 ^ e : ℕ) : ℤ) = e + 1 := by
  unfold len
  rw [Int.natAbs_natCast, Nat.size_pow]
  omega

variable {w : RatWeights m} {y : Point m} (Gent : ℕ)

theorem nE_val (hy : IsMode A w.toReal b y) (j : Fin G.count) (i : Fin F.dim) :
    (nE G w Gent j i).val (ys y) = ((Ray.widths G w.toReal y Gent).n j i : ℤ) := by
  rw [nE, widthE_val w Gent y (Ray.ray_ne_zero G j i) (Ray.rho_le_one (G.kernel j i) hy)]
  simp [Ray.widths, Widths.n]

theorem coordE_val (hy : IsMode A w.toReal b y) (u : UU G π) (q : ℕ) :
    (coordE G w Gent π u q).val (ys y) =
      if h : q < F.dim then (kf G π (Ray.widths G w.toReal y Gent) u ⟨q, h⟩ : ℤ) else 0 := by
  unfold coordE
  split_ifs with h
  · simp only [Expr.val, nE_val G Gent hy, Widths.n]
    rw [len_two_pow, len_two_pow, Nat.add_sub_add_right]
    simp only [kf, Widths.n]
    push_cast
    ring
  · rfl

end Values

section Family
variable {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
  {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)

/-- The arguments of the corner call of u. -/
noncomputable def callArgs (u : UU (T.fan F) π) : Corner.Arguments m :=
  Corner.Query.args (⟨b, F, y, hy, cu (T.fan F) π (T.widths w.toReal F y) u⟩ : Corner.Query T w)

theorem store_mode (u : UU (T.fan F) π) {r : ℕ} (hr : r < m) :
    (callArgs T w π F hy u).store r = intBits (get (ys y) r) := by
  rw [show r = ((⟨r, hr⟩ : Fin m) : ℕ) from rfl, Corner.Arguments.modeAt, get_ys]
  rfl

theorem store_block (u : UU (T.fan F) π) {q : ℕ} (hq : q < 2 * m + 2) :
    (callArgs T w π F hy u).store (m + q) =
      intBits ((blockE (T.fan F) w T.entry π u q).val (ys y)) := by
  unfold blockE
  by_cases h1 : q < m
  · rw [Form.ifT h1, Corner.Arguments.coordAt _ _ h1, coordE_val _ _ _ hy]
    simp only [callArgs, Corner.Query.args]
    split_ifs <;> rfl
  · rw [Form.ifF h1]
    by_cases h2 : q < 2 * m
    · rw [dite_eq_left_of_eq_true (eq_true h2)]
      have := Corner.Arguments.supportAt (callArgs T w π F hy u) ⟨q - m, by omega⟩
      rw [show 2 * m + (⟨q - m, by omega⟩ : Fin m).val = m + q by simp; omega] at this
      rw [this]
      simp only [callArgs, Corner.Query.args]
      split_ifs <;> rfl
    · rw [dite_eq_right_of_eq_false (eq_false h2)]
      by_cases h3 : q = 2 * m
      · rw [Form.ifT h3, show m + q = 3 * m by omega, Corner.Arguments.labelAt]
        rfl
      · rw [Form.ifF h3, show m + q = 3 * m + 1 by omega, Corner.Arguments.precisionAt]
        rfl

end Family

section Near
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G)
  (π : Head.Params)

theorem near_eq (x : (Link.setup W π).HIdx) :
    Head.near W π x.1 (Link.rep W π x) = kf G π W (Form.emb (Link.setup W π) x) := by
  funext i
  simp only [Head.near, Link.split_rep, Widths.low, Widths.tuple, Link.repAddr, Grid.lower, kf,
    Form.emb]
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem cu_emb (x : (Link.setup W π).HIdx) :
    cu G π W (Form.emb (Link.setup W π) x) = Head.corner W π x.1 (Link.rep W π x) := by
  simp only [cu, Head.corner, near_eq]
  rfl

theorem kf_zero (u : UU G π) (i : Fin F.dim) :
    kf G π W u i = 0 ↔ (u.2.1 i : ℕ) = 0 ∧ (u.2.2 i : ℕ) = 0 := by
  have h1 : W.n u.1 i ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : 2 ^ (W.exponent u.1 i - π.r₀) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp [kf, h1]

theorem cconst_emb (hG : G.PatternRule) (x : (Link.setup W π).HIdx) :
    cconst G π (Form.emb (Link.setup W π) x) = Link.copiesAt W π x := by
  unfold cconst Link.copiesAt Trial.copies Fan.multiplicity
  congr 2
  funext h
  refine propext (hG _ _ _ (fun i => ?_) h)
  rw [near_eq, kf_zero]
  simp only [pattern]
  split_ifs with hc
  · simpa using hc
  · simpa using hc

theorem cconst_le (u : UU G π) : cconst G π u ≤ G.count := by
  classical
  unfold cconst Fan.multiplicity
  exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans (Fintype.card_fin _)).le

end Near

/-! ### The preparation program -/

section Program
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} (G : Fan F) (w : RatWeights m)
  (Gent : ℕ) (π : Head.Params)

/-- The number of padded head indices. -/
noncomputable abbrev NU : ℕ := Fintype.card (UU G π)

noncomputable def uAt (k : ℕ) (h : k < NU G π) : UU G π := (Fintype.equivFin _).symm ⟨k, h⟩

/-- Input registers of corner call k: the mode in 0, …, m − 1, the rest from the first program. -/
noncomputable def valMap (k r : ℕ) : ℕ :=
  if h : k < NU G π ∧ m ≤ r ∧ r < 3 * m + 2 then
    reg G w Gent π (.inl (uAt G π k h.1, ⟨r - m, by omega⟩))
  else r

/-- Input registers of the formation program: widths, upper numerators, multiplicities. -/
noncomputable def formSrc (r : ℕ) : ℕ :=
  if h : r < G.count * F.dim then reg G w Gent π (.inr (.inl (finProdFinEquiv.symm ⟨r, h⟩)))
  else if r < G.count * F.dim + NU G π then n1 G w Gent π + 2 * (r - G.count * F.dim) + 1
  else if h : r < G.count * F.dim + 2 * NU G π then
    reg G w Gent π (.inr (.inr (uAt G π (r - G.count * F.dim - NU G π) (by omega))))
  else 0

theorem nIn_eq : Form.nIn G.count F.dim π.b₀ π.r₀ = G.count * F.dim + 2 * NU G π := rfl

noncomputable def formMap : ℕ → ℕ :=
  reloc (Form.nIn G.count F.dim π.b₀ π.r₀) (n1 G w Gent π + 2 * NU G π) (formSrc G w Gent π)

/-- The preparation: the first program, one corner call per padded head index, and weight
formation. -/
noncomputable def prepCmd (c : Cmd) : Cmd :=
  (program (pre G w Gent π) m ;;
    chain c (fun k => callMap m (valMap G w Gent π k) (n1 G w Gent π) (NU G π) k)
      (List.range' 0 (NU G π))) ;;
  (program (Form.es G.count F.dim π.b₀ π.r₀ π.P) (Form.nIn G.count F.dim π.b₀ π.r₀)).rename
    (formMap G w Gent π)

/-- Register of the formed weight of v. -/
noncomputable def outReg (v : Form.Comp' G.count F.dim π.b₀ π.r₀) : ℕ :=
  formMap G w Gent π ((outputs (Form.es G.count F.dim π.b₀ π.r₀ π.P)
    (Form.nIn G.count F.dim π.b₀ π.r₀)).getD (Fintype.equivFin _ v) 0)

theorem valMap_mode {k r : ℕ} (hr : r < m) : valMap G w Gent π k r = r :=
  dite_eq_right_iff.mpr fun h => absurd h.2.1 (by omega)

theorem valMap_block {k r : ℕ} (hk : k < NU G π) (h1 : m ≤ r) (h2 : r < 3 * m + 2) :
    valMap G w Gent π k r = reg G w Gent π (.inl (uAt G π k hk, ⟨r - m, by omega⟩)) := by
  unfold valMap
  rw [dite_eq_left_of_eq_true (eq_true ⟨hk, h1, h2⟩)]

theorem valMap_lt {k r : ℕ} (hk : k < NU G π) (hr : r < 3 * m + 2) :
    valMap G w Gent π k r < n1 G w Gent π := by
  rcases lt_or_ge r m with h | h
  · rw [valMap_mode G w Gent π h]
    have := (reg_bounds G w Gent π (.inr (.inr (uAt G π k hk)))).1
    have := (reg_bounds G w Gent π (.inr (.inr (uAt G π k hk)))).2
    omega
  · rw [valMap_block G w Gent π hk h hr]; exact (reg_bounds G w Gent π _).2

theorem valMap_inj {k r r' : ℕ} (hk : k < NU G π) (hr : r < 3 * m + 2) (hr' : r' < 3 * m + 2)
    (h : valMap G w Gent π k r = valMap G w Gent π k r') : r = r' := by
  rcases lt_or_ge r m with h1 | h1 <;> rcases lt_or_ge r' m with h2 | h2
  · rwa [valMap_mode G w Gent π h1, valMap_mode G w Gent π h2] at h
  · rw [valMap_mode G w Gent π h1, valMap_block G w Gent π hk h2 hr'] at h
    have := (reg_bounds G w Gent π (.inl (uAt G π k hk, ⟨r' - m, by omega⟩))).1; omega
  · rw [valMap_mode G w Gent π h2, valMap_block G w Gent π hk h1 hr] at h
    have := (reg_bounds G w Gent π (.inl (uAt G π k hk, ⟨r - m, by omega⟩))).1; omega
  · rw [valMap_block G w Gent π hk h1 hr, valMap_block G w Gent π hk h2 hr'] at h
    have := congrArg (fun a : Idx G π => match a with | .inl p => (p.2 : ℕ) | _ => 0)
      (reg_injective G w Gent π h)
    simp only at this
    omega

theorem formSrc_width {r : ℕ} (h : r < G.count * F.dim) :
    formSrc G w Gent π r = reg G w Gent π (.inr (.inl (finProdFinEquiv.symm ⟨r, h⟩))) := by
  unfold formSrc; rw [dite_eq_left_of_eq_true (eq_true h)]

theorem formSrc_num {r : ℕ} (h1 : G.count * F.dim ≤ r) (h2 : r < G.count * F.dim + NU G π) :
    formSrc G w Gent π r = n1 G w Gent π + 2 * (r - G.count * F.dim) + 1 := by
  unfold formSrc
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), Form.ifT h2]

theorem formSrc_c {r : ℕ} (h1 : G.count * F.dim + NU G π ≤ r)
    (h2 : r < G.count * F.dim + 2 * NU G π) :
    formSrc G w Gent π r =
      reg G w Gent π (.inr (.inr (uAt G π (r - G.count * F.dim - NU G π) (by omega)))) := by
  unfold formSrc
  rw [dite_eq_right_of_eq_false (eq_false (by omega)), Form.ifF (by omega),
    dite_eq_left_of_eq_true (eq_true h2)]

theorem formSrc_lt {r : ℕ} (h : r < Form.nIn G.count F.dim π.b₀ π.r₀) :
    formSrc G w Gent π r < n1 G w Gent π + 2 * NU G π := by
  rw [nIn_eq] at h
  by_cases h1 : r < G.count * F.dim
  · rw [formSrc_width G w Gent π h1]
    exact (reg_bounds G w Gent π _).2.trans_le (Nat.le_add_right _ _)
  by_cases h2 : r < G.count * F.dim + NU G π
  · rw [formSrc_num G w Gent π (by omega) h2]; omega
  · rw [formSrc_c G w Gent π (by omega) h]
    exact (reg_bounds G w Gent π _).2.trans_le (Nat.le_add_right _ _)

theorem uAt_inj {k k' : ℕ} (hk : k < NU G π) (hk' : k' < NU G π)
    (h : uAt G π k hk = uAt G π k' hk') : k = k' := by
  have := congrArg (fun u => (Fintype.equivFin (UU G π) u : ℕ)) h
  simpa [uAt] using this

theorem get_inputs_width (n : Fin G.count → Fin F.dim → ℕ) (num : UU G π → ℕ × ℕ) {r : ℕ}
    (h : r < G.count * F.dim) :
    get (Form.inputs G.count F.dim π.b₀ π.r₀ n num) r =
      n (finProdFinEquiv.symm ⟨r, h⟩).1 (finProdFinEquiv.symm ⟨r, h⟩).2 := by
  have e := Form.get_width n num (finProdFinEquiv.symm ⟨r, h⟩).1 (finProdFinEquiv.symm ⟨r, h⟩).2
  simpa only [Form.widthIdx, Prod.mk.eta, Equiv.apply_symm_apply] using e

theorem get_inputs_num (n : Fin G.count → Fin F.dim → ℕ) (num : UU G π → ℕ × ℕ) {k : ℕ}
    (h : k < NU G π) :
    get (Form.inputs G.count F.dim π.b₀ π.r₀ n num) (G.count * F.dim + k) =
      (num (uAt G π k h)).1 := by
  have e := Form.get_num n num (uAt G π k h)
  simpa only [Form.numIdx, uAt, Equiv.apply_symm_apply] using e

theorem get_inputs_c (n : Fin G.count → Fin F.dim → ℕ) (num : UU G π → ℕ × ℕ) {k : ℕ}
    (h : k < NU G π) :
    get (Form.inputs G.count F.dim π.b₀ π.r₀ n num) (G.count * F.dim + NU G π + k) =
      (num (uAt G π k h)).2 := by
  have e := Form.get_c n num (uAt G π k h)
  simpa only [Form.cIdx, uAt, Equiv.apply_symm_apply] using e

theorem formSrc_inj {r r' : ℕ} (h : r < Form.nIn G.count F.dim π.b₀ π.r₀)
    (h' : r' < Form.nIn G.count F.dim π.b₀ π.r₀)
    (e : formSrc G w Gent π r = formSrc G w Gent π r') : r = r' := by
  rw [nIn_eq] at h h'
  have hb := fun a => (reg_bounds G w Gent π a).2
  by_cases h1 : r < G.count * F.dim
  · rw [formSrc_width G w Gent π h1] at e
    by_cases h1' : r' < G.count * F.dim
    · rw [formSrc_width G w Gent π h1'] at e
      have := reg_injective G w Gent π e
      simp only [Sum.inr.injEq, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at this
      exact this
    by_cases h2' : r' < G.count * F.dim + NU G π
    · rw [formSrc_num G w Gent π (by omega) h2'] at e
      have := hb (.inr (.inl (finProdFinEquiv.symm ⟨r, h1⟩))); omega
    · rw [formSrc_c G w Gent π (by omega) h'] at e
      have := reg_injective G w Gent π e
      simp at this
  by_cases h2 : r < G.count * F.dim + NU G π
  · rw [formSrc_num G w Gent π (by omega) h2] at e
    by_cases h1' : r' < G.count * F.dim
    · rw [formSrc_width G w Gent π h1'] at e
      have := hb (.inr (.inl (finProdFinEquiv.symm ⟨r', h1'⟩))); omega
    by_cases h2' : r' < G.count * F.dim + NU G π
    · rw [formSrc_num G w Gent π (by omega) h2'] at e; omega
    · rw [formSrc_c G w Gent π (by omega) h'] at e
      have := hb (.inr (.inr (uAt G π (r' - G.count * F.dim - NU G π) (by omega)))); omega
  · rw [formSrc_c G w Gent π (by omega) h] at e
    by_cases h1' : r' < G.count * F.dim
    · rw [formSrc_width G w Gent π h1'] at e
      have := reg_injective G w Gent π e
      simp at this
    by_cases h2' : r' < G.count * F.dim + NU G π
    · rw [formSrc_num G w Gent π (by omega) h2'] at e
      have := hb (.inr (.inr (uAt G π (r - G.count * F.dim - NU G π) (by omega)))); omega
    · rw [formSrc_c G w Gent π (by omega) h'] at e
      have := reg_injective G w Gent π e
      simp only [Sum.inr.injEq] at this
      have := uAt_inj G π _ _ this
      omega

end Program

theorem results_prefix (lo hi : ℕ → ℤ) {k N : ℕ} (h : k ≤ N) :
    ∃ X, results lo hi N = results lo hi k ++ X := by
  induction N with
  | zero => exact ⟨[], by rw [Nat.le_zero.mp h]; simp⟩
  | succ N ih =>
    rcases Nat.lt_or_ge k (N + 1) with h' | h'
    · obtain ⟨X, hX⟩ := ih (by omega)
      exact ⟨X ++ [lo N, hi N], by rw [results_succ, hX, List.append_assoc]⟩
    · exact ⟨[], by rw [show k = N + 1 by omega]; simp⟩

theorem get_results (V : List ℤ) (lo hi : ℕ → ℤ) {k N : ℕ} (hk : k < N) :
    get (V ++ results lo hi N) (V.length + 2 * k + 1) = hi k := by
  obtain ⟨X, hX⟩ := results_prefix lo hi (show k + 1 ≤ N by omega)
  rw [hX, results_succ]
  have hl := length_results lo hi k
  unfold WidthCost.get
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), List.append_assoc,
    List.getElem?_append_right (by omega)]
  simp [hl, show V.length + 2 * k + 1 - V.length - 2 * k = 1 by omega]

theorem frame_results (V : List ℤ) (lo hi : ℕ → ℤ) {k N : ℕ} (hk : k < N) :
    frame (V ++ results lo hi N) (V.length + 2 * k + 1) = intBits (hi k) := by
  rw [frame_lt (by simp [length_results]; omega), get_results V lo hi hk]

section Bounds
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F} {W : Widths G}
  {w : Weights m} {y : Point m} {B : Budget} {deg : ℕ}

theorem hi_range {c : Corner W} {r : IntervalResult} (h : CornerSpec w y B deg c r) {a : ℤ}
    {g : ℕ} (ha : r.hi = (a : ℚ) / 2 ^ g) : 0 ≤ a ∧ a ≤ 2 ^ g := by
  obtain ⟨h0, hlo, hhi, h1, -⟩ := h
  have hr : (0 : ℝ) ≤ r.hi := (by exact_mod_cast h0 : (0 : ℝ) ≤ r.lo).trans (hlo.trans hhi)
  have hr' : (0 : ℚ) ≤ r.hi := by exact_mod_cast hr
  have hpos : (0 : ℚ) < 2 ^ g := by positivity
  rw [ha] at hr' h1
  refine ⟨?_, ?_⟩
  · have := (div_nonneg_iff.mp hr')
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact_mod_cast h
    · exact absurd h (not_le.mpr hpos)
  · rw [div_le_one hpos] at h1; exact_mod_cast h1

theorem cu_K (π : Head.Params) (u : UU G π) :
    (cu G π W u).K ≤ F.dim * (π.b₀ + 2 ^ π.r₀) := by
  unfold Corner.K
  calc ∑ i, (cu G π W u).k i / W.n (cu G π W u).j i
      ≤ ∑ _i : Fin F.dim, (π.b₀ + 2 ^ π.r₀) := Finset.sum_le_sum fun i _ => ?_
    _ = F.dim * (π.b₀ + 2 ^ π.r₀) := by simp
  have hn : 0 < W.n u.1 i := Nat.two_pow_pos _
  have ht := (u.2.1 i).isLt
  have hc := (u.2.2 i).isLt
  have h2 : 2 ^ (W.exponent u.1 i - π.r₀) ≤ W.n u.1 i :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  refine (Nat.div_le_of_le_mul ?_).trans (show (u.2.1 i : ℕ) + u.2.2 i ≤ _ by omega)
  show W.n u.1 i * (u.2.1 i : ℕ) + (u.2.2 i : ℕ) * 2 ^ (W.exponent u.1 i - π.r₀) ≤
    W.n u.1 i * ((u.2.1 i : ℕ) + u.2.2 i)
  nlinarith [Nat.mul_le_mul_left (u.2.2 i : ℕ) h2]

end Bounds

theorem fw_congr {J d b₀ r₀ P : ℕ} (n : Fin J → Fin d → ℕ) {num num' : Form.U J d b₀ r₀ → ℕ × ℕ}
    (h : ∀ u, Form.ValidN J d b₀ r₀ n u → num u = num' u) (v : Form.Comp' J d b₀ r₀) :
    Form.fw J d b₀ r₀ P n num v = Form.fw J d b₀ r₀ P n num' v := by
  cases v with
  | inl u =>
    simp only [Form.fw, Form.sn]
    by_cases hv : Form.ValidN J d b₀ r₀ n u
    · rw [h u hv]
    · rw [Form.ifF hv, Form.ifF hv]
  | inr ji => rfl

theorem emb_toH (σ : Setup) (u : Form.U σ.J σ.d σ.b₀ σ.r₀) (h : Form.Valid σ u) :
    Form.emb σ (Form.toH σ u h) = u := rfl

/-! ### The preparation at one mode -/

section Main
variable {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) (π : Head.Params)

/-- The bound on v = p + K + 2 for every corner call. -/
def vMax (d : ℕ) : ℕ := π.P + 3 + d * (π.b₀ + 2 ^ π.r₀)

theorem prep_face {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    {deg : ℕ} {B : Budget}
    (hspec : ∀ c, CornerSpec w.toReal y B deg c (Corner.programOracle T w F hy c))
    (hex : ∀ c, ∃ lo hi : ℤ, Cmd.Exec (Corner.cornerProgram T w)
      (Corner.Query.args (⟨b, F, y, hy, c⟩ : Corner.Query T w)).store []
      (Corner.programOracle T w F hy c).steps 0
      ((Corner.Query.args (⟨b, F, y, hy, c⟩ : Corner.Query T w)).output lo hi) ∧
      (Corner.programOracle T w F hy c).hi = (hi : ℚ) / 2 ^ Exp.gridPrec c.p)
    {B1 : Budget} (hB1 : ∀ (vs : List ℤ) (S : ℕ), vs.length = m → 1 ≤ S →
      (∀ i < m, len (get vs i) ≤ S) →
      ∃ (t : ℕ) (out : List ℤ), (t : ℝ) ≤ B1.soft S ∧
        Runs (program (pre (T.fan F) w T.entry π) m) (frame vs) t (frame (vs ++ out)) ∧
        out.length = (opsAll (pre (T.fan F) w T.entry π) m).1.length ∧
        (outputs (pre (T.fan F) w T.entry π) m).map (get (vs ++ out)) =
          (pre (T.fan F) w T.entry π).map (Expr.val vs))
    {Bf : Budget} (hBf : ∀ (vs : List ℤ) (S : ℕ),
      vs.length = Form.nIn (T.fan F).count F.dim π.b₀ π.r₀ → 1 ≤ S →
      (∀ i < Form.nIn (T.fan F).count F.dim π.b₀ π.r₀, len (get vs i) ≤ S) →
      ∃ (t : ℕ) (out : List ℤ), (t : ℝ) ≤ Bf.soft S ∧
        Runs (program (Form.es (T.fan F).count F.dim π.b₀ π.r₀ π.P)
          (Form.nIn (T.fan F).count F.dim π.b₀ π.r₀)) (frame vs) t (frame (vs ++ out)) ∧
        out.length = (opsAll (Form.es (T.fan F).count F.dim π.b₀ π.r₀ π.P)
          (Form.nIn (T.fan F).count F.dim π.b₀ π.r₀)).1.length ∧
        (outputs (Form.es (T.fan F).count F.dim π.b₀ π.r₀ π.P)
          (Form.nIn (T.fan F).count F.dim π.b₀ π.r₀)).map (get (vs ++ out)) =
          (Form.es (T.fan F).count F.dim π.b₀ π.r₀ π.P).map (Expr.val vs))
    {C : ℕ} (hC : ∀ j i, (T.widths w.toReal F y).exponent j i + 1 ≤ C * inputLength b) :
    ∃ (t : ℕ) (τ : Store),
      Runs (prepCmd (T.fan F) w T.entry π (Corner.cornerProgram T w)) (frame (ys y)) t τ ∧
      (t : ℝ) ≤ B1.soft (inputLength b) + NU (T.fan F) π *
          ((vMax π F.dim : ℝ) ^ deg * B.soft (inputLength b + vMax π F.dim)) +
        Bf.soft (C * inputLength b + π.P + 9 + T.labels) ∧
      ∀ v, τ (outReg (T.fan F) w T.entry π v) =
        intBits (Form.fw (T.fan F).count F.dim π.b₀ π.r₀ π.P
          (Form.widths (Link.setup (T.widths w.toReal F y) π))
          (Form.pad (Link.setup (T.widths w.toReal F y) π) fun x =>
            (Link.hiNum (T.widths w.toReal F y) π (Corner.programOracle T w F hy) x,
              Link.copiesAt (T.widths w.toReal F y) π x)) v : ℤ) := by
  set G := T.fan F with hG
  set W := T.widths w.toReal F y with hW
  set σ := Link.setup W π with hσ
  set N := NU G π with hN
  set L := inputLength b with hL
  have hL2 : 2 ≤ L := A.two_le_inputLength b
  -- the first program
  obtain ⟨T1, out1, hT1, hr1, hl1, hv1⟩ := hB1 (ys y) L (length_ys y) (by omega) fun i hi => by
    rw [show get (ys y) i = (y ⟨i, hi⟩ : ℤ) from get_ys y ⟨i, hi⟩]
    exact len_le_input hy.1 _
  set V := ys y ++ out1 with hVdef
  have hV : V.length = n1 G w T.entry π := by simp [V, length_ys, hl1, n1]
  have hVg (a : Idx G π) : frame V (reg G w T.entry π a) =
      intBits ((preE G w T.entry π a).val (ys y)) := by
    rw [frame_lt (by rw [hV]; exact (reg_bounds G w T.entry π a).2), get_reg G w T.entry π hv1]
  -- the corner calls
  choose lo hi hx hh using fun u : UU G π => hex (cu G π W u)
  let ext {α : Type} (f : UU G π → α) (d : α) (k : ℕ) : α :=
    if h : k < N then f (uAt G π k h) else d
  have ext_lt {α : Type} (f : UU G π → α) (d : α) {k : ℕ} (h : k < N) :
      ext f d k = f (uAt G π k h) := dite_eq_left_of_eq_true (eq_true h)
  let args : ℕ → Corner.Arguments m := ext (callArgs T w π F hy) ⟨y, fun _ => 0, ∅, 0, 0⟩
  let st : ℕ → ℕ := ext (fun u => (Corner.programOracle T w F hy (cu G π W u)).steps) 0
  have hchain := chain_runs (Corner.cornerProgram T w) N V (valMap G w T.entry π) args st
    (ext lo 0) (ext hi 0)
    (fun k hk => by
      simp only [args, st, ext_lt _ _ hk]
      exact hx _)
    (fun k hk r hr => by rw [hV]; exact valMap_lt G w T.entry π hk hr)
    (fun k hk r hr r' hr' e => valMap_inj G w T.entry π hk hr hr' e)
    (fun k hk r hr => by
      simp only [args, ext_lt _ _ hk]
      rcases lt_or_ge r m with h1 | h1
      · have hm : r < V.length := by simp [V, length_ys]; omega
        rw [valMap_mode G w T.entry π h1, store_mode T w π F hy _ h1, frame_lt hm, hVdef,
          get_append (by rw [length_ys]; exact h1)]
      · rw [valMap_block G w T.entry π hk h1 hr, hVg]
        have := store_block T w π F hy (uAt G π k hk) (q := r - m) (by
          show r - m < 2 * m + 2; unfold Corner.outputBase at hr; omega)
        rw [show m + (r - m) = r by omega] at this
        rw [this]
        rfl)
    N 0 (by simp)
  simp only [Nat.zero_add, results, List.range_zero, List.flatMap_nil, List.append_nil] at hchain
  rw [hV] at hchain
  -- weight formation
  set R := results (ext lo 0) (ext hi 0) N with hR
  have hrng (u : UU G π) : 0 ≤ hi u ∧ hi u ≤ 2 ^ Exp.gridPrec (π.P + 1) :=
    hi_range (hspec (cu G π W u)) (hh u)
  let num' : UU G π → ℕ × ℕ := fun u => ((hi u).toNat, cconst G π u)
  set nW := Form.widths σ with hnW
  set vs2 := Form.inputs G.count F.dim π.b₀ π.r₀ nW num' with hvs2
  set S := C * L + π.P + 9 + T.labels with hS
  have hlen : ∀ i < Form.nIn G.count F.dim π.b₀ π.r₀, len (get vs2 i) ≤ S := fun i hi' => by
    rcases Form.get_inputs_cases σ nW num' hi' with ⟨j, i', h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;> rw [h]
    · show len ((2 ^ W.exponent j i' : ℕ) : ℤ) ≤ S
      rw [len_two_pow]; have := hC j i'; omega
    · refine (Form.len_nat_le (q := Exp.gridPrec (π.P + 1)) ?_).trans (by simp [Exp.gridPrec, S]; omega)
      have h0 := hrng u
      have : ((hi u).toNat : ℤ) = hi u := Int.toNat_of_nonneg h0.1
      have h2 : ((2 ^ Exp.gridPrec (π.P + 1) : ℕ) : ℤ) = 2 ^ Exp.gridPrec (π.P + 1) := by push_cast; rfl
      show (hi u).toNat ≤ _
      omega
    · refine (Form.len_nat_le (q := T.labels) ?_).trans (by omega)
      exact ((cconst_le π u).trans (T.labels_le F)).trans Nat.lt_two_pow_self.le
  obtain ⟨Tf, out2, hTf, hr2, hl2, hv2⟩ := hBf vs2 S (Form.length_inputs nW num') (by omega) hlen
  have hval2 : ∀ r < Form.nIn G.count F.dim π.b₀ π.r₀,
      frame (V ++ R) (formSrc G w T.entry π r) = frame vs2 r := fun r hr => by
    rw [frame_lt (vs := vs2) (by rw [Form.length_inputs]; exact hr)]
    have hfV (a : Idx G π) : frame (V ++ R) (reg G w T.entry π a) =
        intBits ((preE G w T.entry π a).val (ys y)) := by
      have := (reg_bounds G w T.entry π a).2
      rw [frame_lt (vs := V ++ R) (by simp; omega), get_append (by omega), ← frame_lt (by omega), hVg]
    have hnr := hr
    rw [nIn_eq] at hnr
    by_cases h1 : r < G.count * F.dim
    · rw [formSrc_width G w T.entry π h1, hfV]
      rw [hvs2, get_inputs_width G π nW num' h1]
      simp only [preE, Sum.elim_inr, Sum.elim_inl, nE_val G T.entry hy]
      rfl
    by_cases h2 : r < G.count * F.dim + N
    · rw [formSrc_num G w T.entry π (by omega) h2, ← hV,
        frame_results V _ _ (show r - G.count * F.dim < N by omega), ext_lt _ _ (by omega)]
      have e := get_inputs_num G π nW num' (k := r - G.count * F.dim) (by omega)
      rw [show G.count * F.dim + (r - G.count * F.dim) = r by omega] at e
      rw [hvs2, e]
      simp only [num', Int.toNat_of_nonneg (hrng _).1]
    · rw [formSrc_c G w T.entry π (by omega) hnr, hfV]
      have e := get_inputs_c G π nW num' (k := r - G.count * F.dim - N) (by omega)
      rw [show G.count * F.dim + NU G π + (r - G.count * F.dim - N) = r by omega] at e
      rw [hvs2, e]
      rfl
  obtain ⟨τ, hrτ, hτ⟩ := runs_reloc hr2 (Form.length_inputs nW num') (V ++ R)
    (by simp only [R, List.length_append, length_results, hV, N]; exact le_rfl) (fun a ha c hc e => formSrc_inj G w T.entry π ha hc e)
    (fun a ha => formSrc_lt G w T.entry π ha) hval2
  refine ⟨T1 + ∑ k ∈ Finset.range N, st k + Tf, τ, (hr1.seq hchain).seq hrτ, ?_, fun v => ?_⟩
  · have hst : ∀ k ∈ Finset.range N, (st k : ℝ) ≤
        (vMax π F.dim : ℝ) ^ deg * B.soft (L + vMax π F.dim) := fun k hk => by
      have hk' := Finset.mem_range.mp hk
      simp only [st, ext_lt _ _ hk']
      obtain ⟨-, -, -, -, -, -, hs⟩ := hspec (cu G π W (uAt G π k hk'))
      have hK := cu_K (G := G) (W := W) π (uAt G π k hk')
      have hv : (cu G π W (uAt G π k hk')).p + (cu G π W (uAt G π k hk')).K + 2 ≤ vMax π F.dim := by
        show π.P + 1 + _ + 2 ≤ _
        unfold vMax; omega
      refine hs.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hv) _)
        (B.soft_mono (by omega)) (B.soft_nonneg _) (by positivity))
    have hsum := Finset.sum_le_sum hst
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    push_cast
    linarith
  · have hk := (Fintype.equivFin (Form.Comp' G.count F.dim π.b₀ π.r₀) v).isLt
    have hes : (Form.es G.count F.dim π.b₀ π.r₀ π.P).length =
        Fintype.card (Form.Comp' G.count F.dim π.b₀ π.r₀) := by simp [Form.es]
    have hvars : ∀ e ∈ Form.es G.count F.dim π.b₀ π.r₀ π.P,
        e.Vars (Form.nIn G.count F.dim π.b₀ π.r₀) := fun e he => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      exact Form.expr_vars _
    unfold outReg formMap
    rw [hτ, frame_output hvars (Form.length_inputs nW num') hl2 hv2 (by rw [hes]; exact hk)]
    simp only [Form.es, List.getElem_ofFn, Fin.eta]
    rw [Form.expr_val]
    have ev : (Fintype.equivFin (Form.Comp' G.count F.dim π.b₀ π.r₀)).symm
        ((Fintype.equivFin (Form.Comp' (T.fan F).count F.dim π.b₀ π.r₀)) v) = v :=
      Equiv.symm_apply_apply _ v
    rw [ev]
    congr 2
    have key : ∀ x : (Link.setup W π).HIdx, num' (Form.emb (Link.setup W π) x) =
        (Link.hiNum W π (Corner.programOracle T w F hy) x, Link.copiesAt W π x) := fun x => by
      refine Prod.ext ?_ (cconst_emb W π (T.pattern F) x)
      show (hi (Form.emb (Link.setup W π) x)).toNat = _
      have e := hh (Form.emb (Link.setup W π) x)
      rw [cu_emb W π x] at e
      unfold Link.hiNum
      rw [e]
      simp only [Head.corner]
      rw [div_mul_cancel₀ _ (by positivity), Int.floor_intCast]
    refine fw_congr nW (fun u hu => ?_) v
    have hvalid := (Form.validN_iff σ u).mp hu
    have := key (Form.toH σ u hvalid)
    rw [emb_toH] at this
    rw [this]
    unfold Form.pad
    rw [dite_eq_left_of_eq_true (eq_true hvalid)]

theorem pre_transport (Gent : ℕ) {b b' : RHS s} {F : Face A b} (G : Fan F) (F' : Face A b')
    (h : F.I = F'.I) : pre (G.transport F' h) w Gent π = pre G w Gent π := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  rfl

theorem prepCmd_transport (Gent : ℕ) (c : Cmd) {b b' : RHS s} {F : Face A b} (G : Fan F)
    (F' : Face A b') (h : F.I = F'.I) :
    prepCmd (G.transport F' h) w Gent π c = prepCmd G w Gent π c := by
  obtain ⟨I, e, a⟩ := F
  obtain ⟨I', e', a'⟩ := F'
  obtain rfl : I = I' := h
  rfl

/-- The preparation command of a face depends only on its support I: finitely many fixed
commands occur. -/
theorem prepCmd_support {b b' : RHS s} (F : Face A b) (F' : Face A b') (h : F.I = F'.I) :
    prepCmd (T.fan F) w T.entry π (Corner.cornerProgram T w) =
      prepCmd (T.fan F') w T.entry π (Corner.cornerProgram T w) := by
  rw [T.same F F' h, prepCmd_transport]

/-- The first program text depends only on the support. -/
theorem family_pre :
    ∃ es : Finset (Fin m) → List Expr, (∀ I, ∀ e ∈ es I, e.Vars m) ∧
      ∀ {b : RHS s} (F : Face A b), pre (T.fan F) w T.entry π = es F.I := by
  classical
  let Occ (I : Finset (Fin m)) : Prop := ∃ p : Σ b, Face A b, p.2.I = I
  refine ⟨fun I => if h : Occ I then pre (T.fan h.choose.2) w T.entry π else [],
    fun I e he => ?_, fun {b} F => ?_⟩
  · dsimp only at he
    by_cases h : Occ I
    · rw [dite_eq_left_of_eq_true (eq_true h)] at he
      exact pre_vars _ _ _ _ e he
    · rw [dite_eq_right_of_eq_false (eq_false h)] at he
      simp at he
  · have h : Occ F.I := ⟨⟨b, F⟩, rfl⟩
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true h)]
    have hI : h.choose.2.I = F.I := h.choose_spec
    rw [T.same h.choose.2 F hI, pre_transport]

/-- Section 15.4, preparation as one machine command. For fixed weights, fan family and head
parameters, the constants are chosen first. At every mode of every face, the command
`prepCmd` (which depends only on the support I) runs from the mode registers and leaves in
register `outReg v` the integer weight 2^(d r₀) e′_v of every padded component v (zero on a
missing prefix): it computes the corner arguments and multiplicities by one straight-line program
of ticket 23, calls the corner program of ticket 30 once per padded head index in its own
register region, and forms the weights with the rounding and open test inside. The total step
count is at most soft(L) + #U v^deg soft(L + v) + soft(C L + P + 9 + J), where #U and v depend
only on J, d and π. -/
theorem family_prep_machine :
    ∃ (deg : ℕ) (B B1 Bf : Budget) (C : ℕ), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y),
      ∃ (t : ℕ) (τ : Store),
        Runs (prepCmd (T.fan F) w T.entry π (Corner.cornerProgram T w)) (frame (ys y)) t τ ∧
        (t : ℝ) ≤ B1.soft (inputLength b) + NU (T.fan F) π *
            ((vMax π F.dim : ℝ) ^ deg * B.soft (inputLength b + vMax π F.dim)) +
          Bf.soft (C * inputLength b + π.P + 9 + T.labels) ∧
        ∀ v, τ (outReg (T.fan F) w T.entry π v) =
          intBits ((2 ^ (F.dim * π.r₀) *
            (Form.back (Link.setup (T.widths w.toReal F y) π) v).elim 0
              ((Link.setup (T.widths w.toReal F y) π).wt
                (Link.headNum (T.widths w.toReal F y) π (Corner.programOracle T w F hy))) : ℕ) : ℤ) := by
  obtain ⟨deg, B, hcs⟩ := Corner.FanFamily.corner_program_spec T w
  obtain ⟨C, hC⟩ := family_width_bits T w
  obtain ⟨es, hesv, hes⟩ := family_pre T w π
  choose B1I hB1I using fun I => program_spec' (es I) m (hesv I)
  obtain ⟨B1, hB1⟩ := budget_sup B1I
  choose BfI hBfI using fun q : Fin (T.labels + 1) × Fin (m + 1) =>
    program_spec' (Form.es q.1 q.2 π.b₀ π.r₀ π.P) (Form.nIn q.1 q.2 π.b₀ π.r₀) fun e he => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
      exact Form.expr_vars _
  obtain ⟨Bf, hBf⟩ := budget_sup BfI
  obtain ⟨_, _, _, _, hfam⟩ := family_prep_program T w π
  refine ⟨deg, B, B1, Bf, C, fun {b} F {y} hy => ?_⟩
  have hJ : (T.fan F).count < T.labels + 1 := Nat.lt_succ_of_le (T.labels_le F)
  have hd : F.dim < m + 1 := Nat.lt_succ_of_le F.dim_le
  obtain ⟨t, τ, hr, ht, hv⟩ := prep_face T w π F hy (deg := deg) (B := B)
    (fun c => (hcs F hy c).1)
    (fun c => by
      obtain ⟨-, -, lo, hi, hx, -, h⟩ := hcs F hy c
      exact ⟨lo, hi, hx, h⟩)
    (B1 := B1) (fun vs S hl hS hlen => by
      obtain ⟨t, out, h1, h2, h3, h4⟩ := hB1I F.I vs S hl hS hlen
      rw [← hes F] at h2 h3 h4
      exact ⟨t, out, h1.trans (hB1 _ _), h2, h3, h4⟩)
    (Bf := Bf) (fun vs S hl hS hlen => by
      obtain ⟨t, out, h1, h2, h3, h4⟩ := hBfI (⟨_, hJ⟩, ⟨_, hd⟩) vs S hl hS hlen
      exact ⟨t, out, h1.trans (hBf _ _), h2, h3, h4⟩)
    (C := C) (hC F hy)
  obtain ⟨-, -, -, hf⟩ := hfam F hy
  refine ⟨t, τ, hr, ht, fun v => ?_⟩
  rw [hv v, hf v]

end Main

end Prep

open Head Classical in
/-- Ticket 38 on machine commands, uniform over a fan family. For every ε > 0 the head parameters
π and all constants are chosen first. At every mode of every face: with the corner program of
ticket 30, each labeled point has proposal probability e′/W′ under `samplerM` (component choice
and truncated tail draws by ticket 31's `chooseCmd`), the accepted mass is at least 1 − ε, the
number of components is bounded uniformly, the selection reads at most 2 · #components bits,
E (3/2)^K and every moment of K + 1 are bounded, one proposal costs the stated bits and steps, and
the preparation `Prep.prepCmd` runs from the mode registers in
soft(L) + #U v^deg soft(L + v) + soft(C L + P + 9 + J) steps and leaves 2^(d r₀) e′ of every
component in its output register. -/
theorem family_machine {s m : ℕ} {A : Model s m} (T : FanFamily A) (w : RatWeights m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ π : Params, 0 < π.b₀ ∧ ∃ (deg : ℕ) (B B1 Bf : Budget) (C : ℕ),
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y),
      let W := T.widths w.toReal F y
      let oracle := Corner.programOracle T w F hy
      let σ := Link.setup W π
      let num := Link.headNum W π oracle
      (∀ p, (σ.samplerM num).weight (fun _ tr =>
          if σ.Mem (Link.toPt W π p) tr.output then ((σ.size tr.output : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        ENNReal.ofReal (refined W oracle π p / mass W oracle π)) ∧
      1 - ε ≤ relMass A w.toReal b y / mass W oracle π ∧
      Fintype.card σ.Comp ≤
        (T.fan F).count * (π.b₀ ^ F.dim * 2 ^ (F.dim * π.r₀)) + (T.fan F).count * F.dim ∧
      (σ.choiceAct num).weight (fun u _ => (u.length : ℝ≥0∞)) ≤ 2 * Fintype.card σ.Comp ∧
      (σ.samplerM num).weight (fun _ t => Choice.base ^ (∑ i, t.output.2 i)) ≤ σ.expBound ∧
      (∀ r : ℕ, ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧
        (σ.samplerM num).weight (fun _ t => ((∑ i, t.output.2 i + 1 : ℕ) : ℝ≥0∞) ^ r) ≤
          C' * σ.expBound) ∧
      (σ.samplerM num).weight work ≤ 2 * Fintype.card σ.Comp +
        (Choice.initCost (σ.cw num) + (Choice.factor (σ.cw num) (Setup.idxCode _) : ℝ≥0∞) *
          Choice.timeConst (Fintype.card σ.Comp) 1) + F.dim * (Setup.truncWorkM π.b₀ + 4) ∧
      ∃ (t : ℕ) (τ : Cmd.Store),
        Cmd.Runs (Prep.prepCmd (T.fan F) w T.entry π (Corner.cornerProgram T w))
          (WidthCost.frame (WidthCost.ys y)) t τ ∧
        (t : ℝ) ≤ B1.soft (inputLength b) + Prep.NU (T.fan F) π *
            ((Prep.vMax π F.dim : ℝ) ^ deg * B.soft (inputLength b + Prep.vMax π F.dim)) +
          Bf.soft (C * inputLength b + π.P + 9 + T.labels) ∧
        ∀ v, τ (Prep.outReg (T.fan F) w T.entry π v) =
          intBits ((2 ^ (F.dim * π.r₀) * (Form.back σ v).elim 0 (σ.wt num) : ℕ) : ℤ) := by
  obtain ⟨q, hq⟩ := dyadic_exists hε
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max T.loss 1) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨deg', B', hcs⟩ := Corner.FanFamily.corner_program_spec T w
  obtain ⟨deg, B, B1, Bf, C, hprep⟩ := Prep.family_prep_machine T w (Params.ofDyadic m c q)
  refine ⟨Params.ofDyadic m c q, Link.ofDyadic_b₀ m c q, deg, B, B1, Bf, C,
    fun {b} F {y} hy => ?_⟩
  intro W oracle σ num
  have hspec : ∀ c, CornerSpec w.toReal y B' deg' c (oracle c) := fun c => (hcs F hy c).1
  obtain ⟨hW, -, -, hC, -⟩ := T.envelope (w := w.toReal) F hy
  have hG := T.pattern F
  have hZ : 0 ≤ relMass A w.toReal b y := zero_le_one.trans (one_le_relMass hy.1)
  have hC' : ((T.widths w.toReal F y).total : ℝ) ≤ max T.loss 1 * relMass A w.toReal b y :=
    hC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ)
  have hπ := ofDyadic_le (d := F.dim) F.dim_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hc.le hq
  have hb := Link.ofDyadic_b₀ m c q
  have hT := Link.cw_pos hy hW hG hspec hb
  obtain ⟨hl, hw⟩ := Link.mixture_machine hy hW hG hspec hb
  obtain ⟨-, h2, -⟩ := Link.mixture hy hW hG hspec hb
  exact ⟨hl, (acceptance hy hW hG hspec _ (lt_of_lt_of_le one_pos (le_max_right _ _)) hε.le hC'
    hπ).2, h2, Setup.choiceAct_bits hT, Setup.samplerM_exp hb hT, Setup.samplerM_moment hb hT,
    hw, hprep F hy⟩

end EntropyFiber.Mixture
