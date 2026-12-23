module
public import EntropyFiber.Envelope
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace EntropyFiber.Trial
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {s m : ℕ} {A : Model s m} {b : RHS s} {F : Face A b} {G : Fan F}

/-! ## Label, geometric blocks and residues -/

theorem count_pos (G : Fan F) : 0 < G.count := by
  obtain ⟨j, _⟩ := G.cover 0 ⟨Matrix.mulVec_zero _, fun _ _ => rfl⟩
  exact j.pos

variable (W : Widths G)

theorem total_pos : 0 < W.total :=
  Nat.mul_pos (Nat.two_pow_pos _)
    (Finset.sum_pos (fun j _ => W.volume_pos j) ⟨⟨0, count_pos G⟩, Finset.mem_univ _⟩)

instance (j : Fin G.count) (i : Fin F.dim) : NeZero (W.n j i) := ⟨(W.n_pos j i).ne'⟩

/-- Probability 2^d V_j / W of the label j. -/
def labelWeight (j : Fin G.count) : ℝ≥0∞ := (2 ^ F.dim * W.volume j : ℕ) / (W.total : ℝ≥0∞)

theorem sum_labelWeight : ∑ j, labelWeight W j = 1 := by
  simp only [labelWeight, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.mul_sum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (total_pos W).ne') (ENNReal.natCast_ne_top _)

def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem half_ne : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h
  norm_num [half] at this

/-- Pr(t) = 2^(-t-1). -/
def blockLaw : Measure ℕ := geometricMeasure half

instance : IsProbabilityMeasure blockLaw := by unfold blockLaw; infer_instance

theorem blockLaw_singleton (t : ℕ) : blockLaw {t} = 2⁻¹ ^ (t + 1) := by
  rw [blockLaw, geometricMeasure_singleton half_ne]
  have : (1 - (half : ℝ)) ^ t * half = (2⁻¹ : ℝ) ^ (t + 1) := by
    rw [pow_succ]; norm_num [half]
  rw [this, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

theorem uniform_univ (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := ⟨by
  rw [Measure.uniformOfFinset_apply]
  simpa using ENNReal.div_self (by exact_mod_cast NeZero.ne n) (ENNReal.natCast_ne_top n)⟩

/-- Independent uniform residues a_i in {0, …, n_ji - 1}. -/
def residueLaw (j : Fin G.count) : Measure (∀ i, Fin (W.n j i)) :=
  Measure.pi fun i => Measure.uniformOfFinset (Finset.univ : Finset (Fin (W.n j i)))

instance (j : Fin G.count) : IsProbabilityMeasure (residueLaw W j) := by
  have (i : Fin F.dim) :
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (W.n j i)))) :=
    uniform_univ _
  unfold residueLaw; infer_instance

theorem residueLaw_singleton (j : Fin G.count) (a : ∀ i, Fin (W.n j i)) :
    residueLaw W j {a} = (W.volume j : ℝ≥0∞)⁻¹ := by
  have (i : Fin F.dim) :
      IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin (W.n j i)))) :=
    uniform_univ _
  rw [residueLaw, Measure.pi_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
  rw [Widths.volume, Nat.cast_prod, ENNReal.prod_inv_distrib]
  exact fun i _ l _ _ => Or.inr (ENNReal.natCast_ne_top _)

/-- All blocks and residues of one label, independently. -/
def rawLaw (j : Fin G.count) : Measure (Point F.dim × ∀ i, Fin (W.n j i)) :=
  (Measure.pi fun _ => blockLaw).prod (residueLaw W j)

instance (j : Fin G.count) : IsProbabilityMeasure (rawLaw W j) := by unfold rawLaw; infer_instance

/-- k_i = n_ji t_i + a_i. -/
def encode (j : Fin G.count) (r : Point F.dim × ∀ i, Fin (W.n j i)) : Point F.dim :=
  fun i => W.n j i * r.1 i + r.2 i

theorem encode_block (j : Fin G.count) (r : Point F.dim × ∀ i, Fin (W.n j i)) :
    W.block j (encode W j r) = ∑ i, r.1 i :=
  Finset.sum_congr rfl fun i _ => by
    rw [encode, Nat.mul_add_div (W.n_pos j i), Nat.div_eq_of_lt (r.2 i).isLt, add_zero]

/-- Euclidean division recovers the block indices and residues. -/
theorem encode_eq_iff (j : Fin G.count) (r : Point F.dim × ∀ i, Fin (W.n j i)) (k : Point F.dim) :
    encode W j r = k ↔
      r = (fun i => k i / W.n j i, fun i => ⟨k i % W.n j i, Nat.mod_lt _ (W.n_pos j i)⟩) := by
  constructor
  · rintro rfl
    refine Prod.ext (funext fun i => ?_) (funext fun i => Fin.ext ?_)
    · simp only [encode]
      rw [Nat.mul_add_div (W.n_pos j i), Nat.div_eq_of_lt (r.2 i).isLt, add_zero]
    · simp only [encode]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (r.2 i).isLt]
  · rintro rfl
    exact funext fun i => Nat.div_add_mod _ _

theorem rawLaw_singleton (j : Fin G.count) (r : Point F.dim × ∀ i, Fin (W.n j i)) :
    rawLaw W j {r} = 2⁻¹ ^ (∑ i, r.1 i + F.dim) * (W.volume j : ℝ≥0∞)⁻¹ := by
  rw [rawLaw, ← Set.singleton_prod_singleton (a := r.1) (b := r.2), Measure.prod_prod,
    residueLaw_singleton, Measure.pi_singleton]
  simp only [blockLaw_singleton]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  simp

/-- The tuple k drawn for the label j. -/
def coneLaw (j : Fin G.count) : Measure (Point F.dim) := (rawLaw W j).map (encode W j)

instance (j : Fin G.count) : IsProbabilityMeasure (coneLaw W j) := by
  unfold coneLaw; infer_instance

theorem coneLaw_singleton (j : Fin G.count) (k : Point F.dim) :
    coneLaw W j {k} = 2⁻¹ ^ (W.block j k + F.dim) * (W.volume j : ℝ≥0∞)⁻¹ := by
  rw [coneLaw, Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton k)]
  have : encode W j ⁻¹' {k} =
      {(fun i => k i / W.n j i, fun i => ⟨k i % W.n j i, Nat.mod_lt _ (W.n_pos j i)⟩)} := by
    ext r; exact encode_eq_iff W j r k
  rw [this, rawLaw_singleton]
  rfl

/-- The labeled proposal (j,k). -/
def proposal : Measure (Fin G.count × Point F.dim) :=
  ∑ j, labelWeight W j • (coneLaw W j).map (Prod.mk j)

instance : IsProbabilityMeasure (proposal W) := ⟨by
  simp [proposal, sum_labelWeight]⟩

/-- Section 12.1: the pair (j,k) has probability 2^(-K)/W, feasible or not. -/
theorem proposal_singleton (p : Fin G.count × Point F.dim) :
    proposal W {p} = 2⁻¹ ^ W.block p.1 p.2 / W.total := by
  obtain ⟨j, k⟩ := p
  have term (l : Fin G.count) : ((coneLaw W l).map (Prod.mk l)) {(j, k)} =
      if l = j then coneLaw W j {k} else 0 := by
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton _)]
    split
    · next h =>
      subst h
      congr 1
      ext; simp
    · next h =>
      rw [show Prod.mk l ⁻¹' {(j, k)} = ∅ by ext; simp [h], measure_empty]
  simp only [proposal, sum_apply, smul_apply, smul_eq_mul, term, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hV : (W.volume j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (W.volume_pos j).ne'
  have h2 : (2 : ℝ≥0∞) ^ F.dim * 2⁻¹ ^ F.dim = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  rw [coneLaw_singleton, labelWeight, pow_add]
  push_cast
  calc _ = (2 ^ F.dim * 2⁻¹ ^ F.dim) * ((W.volume j : ℝ≥0∞) * (W.volume j : ℝ≥0∞)⁻¹) *
        (2⁻¹ ^ W.block j k / W.total) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [h2, ENNReal.mul_inv_cancel hV (ENNReal.natCast_ne_top _), one_mul, one_mul]

/-! ## Threshold and output -/

variable (w : Weights m) (y : Point m)

/-- m(U_j k), the number of labels carrying the proposed point. -/
def copies (p : Fin G.count × Point F.dim) : ℕ := G.multiplicity (G.displacement p.1 p.2)

theorem copies_pos (p : Fin G.count × Point F.dim) : 0 < copies p :=
  G.multiplicity_pos _ (G.displacement_kernel _ _)

/-- (12.1): f = 2^K R / m. -/
def threshold (p : Fin G.count × Point F.dim) : ℝ :=
  2 ^ W.block p.1 p.2 * G.rel w y p.1 p.2 / copies p

/-- The proposed table, meaningful when all its cells are nonnegative. -/
def point (p : Fin G.count × Point F.dim) : Point m :=
  fun h => (shifted (G := G) y p.1 p.2 h).toNat

/-- Proposal and an independent uniform U on [0,1). -/
def law : Measure ((Fin G.count × Point F.dim) × ℝ) :=
  (proposal W).prod (volume.restrict (Set.Ico 0 1))

/-- Accept when U < f and return the table. -/
def outcome (ω : (Fin G.count × Point F.dim) × ℝ) : Outcome m :=
  if ω.2 < threshold W w y ω.1 then some (point y ω.1) else none

instance uniform_prob : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by
  rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

instance : IsProbabilityMeasure (law W) := by unfold law; infer_instance

variable {W w y}

theorem threshold_nonneg (p : Fin G.count × Point F.dim) : 0 ≤ threshold W w y p :=
  div_nonneg (mul_nonneg (by positivity) (G.rel_nonneg _ _)) (Nat.cast_nonneg _)

theorem threshold_le_one (hW : W.Dominates w y) (p : Fin G.count × Point F.dim) :
    threshold W w y p ≤ 1 := by
  have : (1 : ℝ) ≤ copies p := by exact_mod_cast copies_pos p
  exact (div_le_one (by linarith)).mpr ((hW.scaled _ _).2.trans this)

/-- An infeasible tuple is never accepted. -/
theorem threshold_pos_iff (p : Fin G.count × Point F.dim) :
    0 < threshold W w y p ↔ ∀ h, 0 ≤ shifted (G := G) y p.1 p.2 h := by
  have : (0 : ℝ) < copies p := by exact_mod_cast copies_pos p
  rw [threshold, div_pos_iff_of_pos_right this, mul_pos_iff_of_pos_left (by positivity),
    G.rel_pos_iff]

theorem point_mem (hy : y ∈ A.fiber b) {p : Fin G.count × Point F.dim}
    (h : 0 < threshold W w y p) : point y p ∈ A.fiber b :=
  shift_mem hy (G.displacement_kernel p.1 p.2) ((threshold_pos_iff p).mp h)

theorem uniform_lt {t : ℝ} (h1 : t ≤ 1) :
    volume.restrict (Set.Ico (0 : ℝ) 1) {u | u < t} = ENNReal.ofReal t := by
  have hm : MeasurableSet {u : ℝ | u < t} := measurableSet_lt measurable_id measurable_const
  rw [Measure.restrict_apply hm]
  have : {u : ℝ | u < t} ∩ Set.Ico 0 1 = Set.Ico 0 t := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩
  rw [this, Real.volume_Ico, sub_zero]

theorem measurable_some (x : Point m) : MeasurableSet {ω | outcome W w y ω = some x} := by
  have : {ω | outcome W w y ω = some x} =
      {ω | point y ω.1 = x} ∩ {ω | ω.2 < threshold W w y ω.1} := by
    ext ω
    simp only [outcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
    split <;> simp [*]
  rw [this]
  exact (measurable_fst (Set.to_countable {p | point y p = x}).measurableSet).inter
    (measurableSet_lt measurable_snd ((measurable_of_countable (threshold W w y)).comp measurable_fst))

/-- A single tuple is proposed and accepted with probability 2^(-K) f / W. -/
theorem law_tuple (hW : W.Dominates w y) (p : Fin G.count × Point F.dim) :
    law W {ω | ω.1 = p ∧ ω.2 < threshold W w y p} =
      2⁻¹ ^ W.block p.1 p.2 / W.total * ENNReal.ofReal (threshold W w y p) := by
  have : {ω : (Fin G.count × Point F.dim) × ℝ | ω.1 = p ∧ ω.2 < threshold W w y p} =
      {p} ×ˢ {u | u < threshold W w y p} := by ext; simp
  rw [this, law, Measure.prod_prod, proposal_singleton,
    uniform_lt (threshold_le_one hW p)]

/-- 2^K cancels in every label separately. -/
theorem cancel (p : Fin G.count × Point F.dim) :
    2⁻¹ ^ W.block p.1 p.2 / W.total * ENNReal.ofReal (threshold W w y p) =
      ENNReal.ofReal (G.rel w y p.1 p.2 / W.total / copies p) := by
  have h : (2⁻¹ : ℝ≥0∞) ^ W.block p.1 p.2 / W.total =
      ENNReal.ofReal ((1 / 2) ^ W.block p.1 p.2 / W.total) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast total_pos W), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [h, ← ENNReal.ofReal_mul (by positivity), threshold]
  congr 1
  have : (1 / 2 : ℝ) ^ W.block p.1 p.2 * 2 ^ W.block p.1 p.2 = 1 := by
    rw [← mul_pow]; norm_num
  calc _ = ((1 / 2 : ℝ) ^ W.block p.1 p.2 * 2 ^ W.block p.1 p.2) *
        (G.rel w y p.1 p.2 / W.total / copies p) := by ring
    _ = _ := by rw [this, one_mul]

theorem law_some_tsum (hW : W.Dominates w y) (x : Point m) :
    law W {ω | outcome W w y ω = some x} =
      ∑' p : Fin G.count × Point F.dim, if point y p = x then
        ENNReal.ofReal (G.rel w y p.1 p.2 / W.total / copies p) else 0 := by
  rw [law, Measure.prod_apply (measurable_some x), lintegral_countable']
  refine tsum_congr fun p => ?_
  have : Prod.mk p ⁻¹' {ω | outcome W w y ω = some x} =
      if point y p = x then {u | u < threshold W w y p} else ∅ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, outcome]
    split <;> split <;> simp_all
  rw [this, proposal_singleton]
  split
  · rw [uniform_lt (threshold_le_one hW p), mul_comm, cancel]
  · simp

/-- The labels containing z contribute one tuple each. -/
theorem tsum_copies (z : Move m) (c : ℝ≥0∞) :
    ∑' p : Fin G.count × Point F.dim, (if G.displacement p.1 p.2 = z then c else 0) =
      G.multiplicity z * c := by
  classical
  rw [tsum_prod', tsum_fintype]
  have (j : Fin G.count) : ∑' k, (if G.displacement j k = z then c else 0) =
      if G.contains j z then c else 0 := by
    split
    · next h =>
      obtain ⟨k, hk⟩ := h
      rw [tsum_eq_single k fun l hl => ite_eq_right fun h =>
        hl (G.displacement_injective j (h.trans hk.symm)), ite_eq_left hk]
    · next h => exact tsum_eq_zero_iff.mpr fun k => ite_eq_right fun hk => h ⟨k, hk⟩
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fan.multiplicity]

/-- Proposition 12.1 at a point of the fiber. All labels of a common face are summed. -/
theorem law_some (hy : y ∈ A.fiber b) (hW : W.Dominates w y) {x : Point m} (hx : x ∈ A.fiber b) :
    law W {ω | outcome W w y ω = some x} = ENNReal.ofReal (q w x / q w y / W.total) := by
  set z : Move m := fun h => (x h : ℤ) - y h with hz
  have hm : 0 < G.multiplicity z := G.multiplicity_pos z (difference_kernel F hx hy)
  have hm' : (0 : ℝ) < G.multiplicity z := by exact_mod_cast hm
  have hxz (p : Fin G.count × Point F.dim) (h : G.displacement p.1 p.2 = z) :
      shifted (G := G) y p.1 p.2 = fun h => (x h : ℤ) := by
    funext i
    have := congrFun h i
    simp only [Fan.displacement, hz] at this
    simp only [shifted, this]
    ring
  rw [law_some_tsum hW, tsum_congr (g := fun p => if G.displacement p.1 p.2 = z then
    ENNReal.ofReal (q w x / q w y / W.total / G.multiplicity z) else 0) fun p => ?_, tsum_copies,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hm'.ne']
  by_cases h : G.displacement p.1 p.2 = z
  · have hs := hxz p h
    rw [ite_eq_left h, ite_eq_left (by funext i; simp [point, hs]), Fan.rel, hs, ratio_of_mem, copies, h]
  · rw [ite_eq_right h]
    split
    · next hp =>
      have : G.rel w y p.1 p.2 = 0 := by
        refine le_antisymm (not_lt.mp fun h0 => h (funext fun i => ?_)) (G.rel_nonneg _ _)
        have hi := G.rel_pos_iff.mp h0 i
        have := congrArg (fun v : Point m => ((v i : ℕ) : ℤ)) hp
        simp only [point, Int.toNat_of_nonneg hi] at this
        simp only [shifted] at this
        simp only [Fan.displacement, hz]
        linarith
      simp [this]
    · rfl

/-- No other table is ever returned. -/
theorem law_outside (hy : y ∈ A.fiber b) (hW : W.Dominates w y) {x : Point m}
    (hx : x ∉ A.fiber b) : law W {ω | outcome W w y ω = some x} = 0 := by
  rw [law_some_tsum hW, tsum_eq_zero_iff]
  intro p
  split
  · next hp =>
    have h0 : ¬0 < threshold W w y p := fun h => hx (hp ▸ point_mem hy h)
    rw [← cancel, ENNReal.ofReal_eq_zero.mpr (not_lt.mp h0), mul_zero]
  · rfl

/-! ## Acceptance and the conditional law -/

variable (W w y) in
def accept : Set ((Fin G.count × Point F.dim) × ℝ) := {ω | outcome W w y ω ≠ none}

theorem accept_eq : accept W w y = ⋃ x, {ω | outcome W w y ω = some x} := by
  ext ω
  simp [accept, Option.ne_none_iff_exists']

theorem measurable_accept : MeasurableSet (accept W w y) :=
  accept_eq (W := W) ▸ MeasurableSet.iUnion fun x => measurable_some x

/-- The acceptance probability is Z/W. -/
theorem law_accept (hy : y ∈ A.fiber b) (hW : W.Dominates w y) :
    law W (accept W w y) = ENNReal.ofReal (relMass A w b y / W.total) := by
  have hd : Pairwise (Function.onFun Disjoint fun x => {ω | outcome W w y ω = some x}) := by
    intro x x' hne
    refine Set.disjoint_left.mpr fun ω h h' => hne (Option.some_injective _ ?_)
    exact Eq.trans (Eq.symm h) h'
  rw [accept_eq, measure_iUnion hd fun x => measurable_some x,
    tsum_eq_sum (s := A.fiber b) fun x hx => law_outside hy hW hx,
    Finset.sum_congr rfl fun x hx => law_some hy hW hx,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ => div_nonneg
      (div_pos (q_pos w x) (q_pos w y)).le (Nat.cast_nonneg _), ← Finset.sum_div]
  rfl

theorem law_reject (hy : y ∈ A.fiber b) (hW : W.Dominates w y) :
    law W {ω | outcome W w y ω = none} = 1 - ENNReal.ofReal (relMass A w b y / W.total) := by
  rw [← law_accept hy hW, ← prob_compl_eq_one_sub measurable_accept]
  congr 1
  ext ω
  simp [accept]

/-- The conditional output law is the target. -/
theorem law_cond (hy : y ∈ A.fiber b) (hW : W.Dominates w y) (hne : (A.fiber b).Nonempty)
    (x : Point m) : cond (law W) (accept W w y) {ω | outcome W w y ω = some x} =
      ENNReal.ofReal (A.prob w b hne x) := by
  have hZ : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy)
  have hT : (0 : ℝ) < W.total := by exact_mod_cast total_pos W
  have hsub : accept W w y ∩ {ω | outcome W w y ω = some x} = {ω | outcome W w y ω = some x} :=
    Set.inter_eq_right.mpr fun ω h => by simp_all [accept]
  rw [cond_apply measurable_accept, hsub, law_accept hy hW]
  by_cases hx : x ∈ A.fiber b
  · rw [law_some hy hW hx, ← ENNReal.ofReal_inv_of_pos (div_pos hZ hT),
      ← ENNReal.ofReal_mul (by positivity), Model.prob, ite_eq_left hx, relMass_eq]
    congr 1
    have h1 := (A.mass_pos w b hne).ne'
    have h2 := (q_pos w y).ne'
    field_simp
  · rw [law_outside hy hW hx, mul_zero, Model.prob, ite_eq_right hx, ENNReal.ofReal_zero]

/-- Proposition 12.1 with the constant C of the fixed model. -/
theorem family (T : FanFamily A) (F : Face A b) (hy : IsMode A w b y) :
    let W := T.widths w F y
    0 < T.loss ∧ ENNReal.ofReal (1 / T.loss) ≤ law W (accept W w y) ∧
    law W (accept W w y) = ENNReal.ofReal (relMass A w b y / W.total) ∧
    ∀ (hne : (A.fiber b).Nonempty) x,
      cond (law W) (accept W w y) {ω | outcome W w y ω = some x} =
        ENNReal.ofReal (A.prob w b hne x) := by
  intro W
  obtain ⟨hW, -, -, hC, -⟩ := T.envelope (w := w) F hy
  have hZ : 0 < relMass A w b y := one_pos.trans_le (one_le_relMass hy.1)
  have hT : (0 : ℝ) < W.total := by exact_mod_cast total_pos W
  have hL : 0 < T.loss := pos_of_mul_pos_left (hT.trans_le hC) hZ.le
  refine ⟨hL, ?_, law_accept hy.1 hW, law_cond hy.1 hW⟩
  rw [law_accept hy.1 hW]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ hL hT]
  linarith

end
end EntropyFiber.Trial
