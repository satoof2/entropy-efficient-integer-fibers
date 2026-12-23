module

public import EntropyFiber.Machine
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace EntropyFiber

/-! ## Fair bits and cylinders -/

noncomputable def fair : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fair := ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

theorem fair_singleton (c : Bool) : fair {c} = 2⁻¹ := by
  cases c <;> simp [fair]

/-- One infinite stream of independent fair bits. -/
noncomputable def bits : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fair

instance : IsProbabilityMeasure bits := by unfold bits; infer_instance

/-- Streams starting with the word u. -/
def cyl (u : List Bool) : Set (ℕ → Bool) := {ω | ∀ i (h : i < u.length), ω i = u[i]}

def shift (n : ℕ) (ω : ℕ → Bool) : ℕ → Bool := fun m => ω (n + m)

/-- The word of the first n bits. -/
def word (ω : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => ω i

@[simp] theorem word_length (ω : ℕ → Bool) (n : ℕ) : (word ω n).length = n := List.length_ofFn

theorem word_get (ω : ℕ → Bool) (n i : ℕ) (h : i < (word ω n).length) : (word ω n)[i] = ω i :=
  List.getElem_ofFn h

theorem mem_word (ω : ℕ → Bool) (n : ℕ) : ω ∈ cyl (word ω n) :=
  fun i h => (word_get ω n i h).symm

@[simp] theorem cyl_nil : cyl [] = univ := by ext; simp [cyl]

theorem mem_cyl_cons {b : Bool} {u : List Bool} {ω : ℕ → Bool} :
    ω ∈ cyl (b :: u) ↔ ω 0 = b ∧ shift 1 ω ∈ cyl u := by
  constructor
  · intro h
    exact ⟨h 0 (by simp), fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [shift, add_comm] using this⟩
  · rintro ⟨h₀, h⟩ i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      have := h i (by simpa using hi)
      simpa [shift, add_comm] using this

@[simp] theorem shift_zero (ω : ℕ → Bool) : shift 0 ω = ω := by funext m; simp [shift]

theorem mem_cyl_append {u v : List Bool} : ∀ {ω : ℕ → Bool},
    ω ∈ cyl (u ++ v) ↔ ω ∈ cyl u ∧ shift u.length ω ∈ cyl v := by
  induction u with
  | nil => intro ω; simp
  | cons b u ih =>
    intro ω
    have : shift u.length (shift 1 ω) = shift (b :: u).length ω := by
      funext m; simp only [shift, List.length_cons]; congr 1; omega
    rw [List.cons_append, mem_cyl_cons, mem_cyl_cons, ih, this, and_assoc]

theorem prefix_of_mem {u v : List Bool} {ω : ℕ → Bool} (hu : ω ∈ cyl u) (hv : ω ∈ cyl v)
    (h : u.length ≤ v.length) : u <+: v := by
  rw [List.prefix_iff_eq_take]
  exact List.ext_getElem (by simp [h]) fun i h₁ _ => by
    rw [List.getElem_take, ← hu i h₁, ← hv i (h₁.trans_le h)]

theorem measurableSet_cyl (u : List Bool) : MeasurableSet (cyl u) := by
  have : cyl u = ⋂ i : Fin u.length, (fun ω : ℕ → Bool => ω i) ⁻¹' {u[i]} := by
    ext ω; simp [cyl, Fin.forall_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem measurable_shift (n : ℕ) : Measurable (shift n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem isPiSystem_cyl : IsPiSystem (range cyl) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ ⟨ω, hu, hv⟩
  have key : ∀ {u v : List Bool}, ω ∈ cyl u → ω ∈ cyl v → u.length ≤ v.length →
      cyl u ∩ cyl v = cyl v := by
    intro u v hu hv h
    obtain ⟨w, rfl⟩ := prefix_of_mem hu hv h
    exact inter_eq_right.mpr fun η h => (mem_cyl_append.mp h).1
  rcases le_total u.length v.length with h | h
  · exact ⟨v, (key hu hv h).symm⟩
  · exact ⟨u, by rw [inter_comm, key hv hu h]⟩

theorem generateFrom_cyl :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) = MeasurableSpace.generateFrom (range cyl) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨s, -, rfl⟩
    have : (fun ω : ℕ → Bool => ω i) ⁻¹' s =
        ⋃ u ∈ {u : List Bool | ∃ h : i < u.length, u[i] ∈ s}, cyl u := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro h
        exact ⟨word ω (i + 1), ⟨by simp, by rwa [word_get]⟩, mem_word _ _⟩
      · rintro ⟨u, ⟨hi, h⟩, hω⟩
        rwa [hω i hi]
    rw [this]
    exact MeasurableSet.biUnion (to_countable _) fun u _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    exact measurableSet_cyl u

/-- Finite words determine the law of a stream. -/
theorem ext_cyl {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ]
    (h : ∀ u, μ (cyl u) = ν (cyl u)) : μ = ν :=
  ext_of_generate_finite _ generateFrom_cyl isPiSystem_cyl (by rintro _ ⟨u, rfl⟩; exact h u)
    (by simpa using h [])

/-! ## Several rows read in an adaptive order -/

section Rows
variable {ρ : Type*} [DecidableEq ρ]

/-- Independent fair bits, with one infinite row for each element of ρ. -/
noncomputable def rows (ρ : Type*) : Measure (ρ × ℕ → Bool) := Measure.infinitePi fun _ => fair

instance : IsProbabilityMeasure (rows ρ) := by unfold rows; infer_instance

/-- Remove the first bit of the row r. -/
def drop (r : ρ) (ω : ρ × ℕ → Bool) : ρ × ℕ → Bool :=
  fun c => ω (c.1, if c.1 = r then c.2 + 1 else c.2)

theorem measurable_drop (r : ρ) : Measurable (drop r) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- One request: the reply is fair and all the bits left on all the rows are fair,
independently of the reply. -/
theorem rows_step (r : ρ) (b : Bool) {B : Set (ρ × ℕ → Bool)} (hB : MeasurableSet B) :
    rows ρ {ω | ω (r, 0) = b ∧ drop r ω ∈ B} = 2⁻¹ * rows ρ B := by
  classical
  let g : ρ × ℕ ↪ ρ × ℕ := ⟨fun c => (c.1, if c.1 = r then c.2 + 1 else c.2), by
    rintro ⟨a, n⟩ ⟨a', n'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    split at h <;> simp_all⟩
  have hg : ∀ c, g c ≠ (r, 0) := by
    intro c h
    have h₁ : c.1 = r := congrArg Prod.fst h
    have h₂ : (if c.1 = r then c.2 + 1 else c.2) = 0 := congrArg Prod.snd h
    simp [h₁] at h₂
  have hm : MeasurableSet {ω : ρ × ℕ → Bool | ω (r, 0) = b} :=
    (measurable_pi_apply (X := fun _ : ρ × ℕ => Bool) (r, 0)) (measurableSet_singleton b)
  have law : (2 : ℝ≥0∞) • ((rows ρ).restrict {ω | ω (r, 0) = b}).map (drop r) = rows ρ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have box : drop r ⁻¹' (Set.pi s t) ∩ {ω | ω (r, 0) = b} =
        Set.pi (insert (r, 0) (s.map g) : Finset (ρ × ℕ))
          (fun c => if c = (r, 0) then {b} else ⋃ d ∈ {d | g d = c}, t d) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_map, mem_ofPred_eq, forall_eq_or_imp, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, ite_true, mem_singleton_iff]
      rw [and_comm]
      refine and_congr_right fun _ => forall₂_congr fun d _ => ?_
      rw [ite_eq_right (hg d)]
      simp only [mem_iUnion, exists_prop, g.injective.eq_iff, exists_eq_left]
      rfl
    have ht' : ∀ c ∈ (insert (r, 0) (s.map g) : Finset (ρ × ℕ)),
        MeasurableSet (if c = (r, 0) then {b} else ⋃ d ∈ {d | g d = c}, t d) := fun _ _ =>
      Set.Finite.measurableSet (Set.toFinite _)
    rw [smul_apply, Measure.map_apply (measurable_drop r)
      (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i),
      Measure.restrict_apply (measurable_drop r
        (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i)), box, rows,
      Measure.infinitePi_pi _ ht', Finset.prod_insert (by simp [hg]), Finset.prod_map]
    have : ∀ d, (⋃ e ∈ {e | g e = g d}, t e) = t d := fun d => by
      ext x; simp [g.injective.eq_iff]
    simp only [ite_true, ite_eq_right (hg _), this, fair_singleton, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h := congrArg (· B) law
  simp only [smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply (measurable_drop r) hB,
    Measure.restrict_apply (measurable_drop r hB)] at h
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  congr 1
  ext ω
  exact and_comm

/-- The strategy after the reply b. A strategy names the next row from the replies so far. -/
def after (ask : List Bool → ρ) (b : Bool) : List Bool → ρ := fun u => ask (b :: u)

/-- The rows after the replies u. -/
def rest : (List Bool → ρ) → List Bool → (ρ × ℕ → Bool) → ρ × ℕ → Bool
  | _, [], ω => ω
  | ask, b :: u, ω => rest (after ask b) u (drop (ask []) ω)

/-- The event that the first replies are u. -/
def sees : (List Bool → ρ) → List Bool → Set (ρ × ℕ → Bool)
  | _, [] => univ
  | ask, b :: u => {ω | ω (ask [], 0) = b ∧ drop (ask []) ω ∈ sees (after ask b) u}

/-- The rows requested while the replies are u. -/
def requests : (List Bool → ρ) → List Bool → List ρ
  | _, [] => []
  | ask, b :: u => ask [] :: requests (after ask b) u

/-- The unread bits: each row has lost exactly as many bits as it had requests. -/
theorem rest_apply (u : List Bool) : ∀ (ask : List Bool → ρ) (ω : ρ × ℕ → Bool) (r : ρ) (n : ℕ),
    rest ask u ω (r, n) = ω (r, (requests ask u).count r + n) := by
  induction u with
  | nil => intros; simp [rest, requests]
  | cons b u ih =>
    intro ask ω r n
    rw [rest, ih, drop, requests, List.count_cons]
    by_cases h : r = ask []
    · subst h; simp [add_right_comm]
    · simp [h, Ne.symm h]

theorem measurable_rest (u : List Bool) : ∀ ask : List Bool → ρ, Measurable (rest ask u) := by
  induction u with
  | nil => exact fun _ => measurable_id
  | cons b u ih => exact fun ask => (ih _).comp (measurable_drop _)

theorem measurableSet_sees (u : List Bool) : ∀ ask : List Bool → ρ,
    MeasurableSet (sees ask u) := by
  induction u with
  | nil => exact fun _ => MeasurableSet.univ
  | cons b u ih =>
    exact fun ask => ((measurable_pi_apply (X := fun _ : ρ × ℕ => Bool) (ask [], 0))
      (measurableSet_singleton b)).inter
      (measurable_drop _ (ih _))

/-- Section 14.1. A transcript of n replies has probability 2^(-n), whatever the strategy,
and given the transcript the unread parts of all rows are again independent fair rows. -/
theorem rows_transcript (u : List Bool) : ∀ (ask : List Bool → ρ) {B : Set (ρ × ℕ → Bool)},
    MeasurableSet B → rows ρ (sees ask u ∩ rest ask u ⁻¹' B) = 2⁻¹ ^ u.length * rows ρ B := by
  induction u with
  | nil => intro _ _ _; simp [sees, rest]
  | cons b u ih =>
    intro ask B hB
    have : sees ask (b :: u) ∩ rest ask (b :: u) ⁻¹' B = {ω | ω (ask [], 0) = b ∧
        drop (ask []) ω ∈ sees (after ask b) u ∩ rest (after ask b) u ⁻¹' B} := by
      ext ω; exact and_assoc
    rw [this, rows_step _ _ ((measurableSet_sees _ _).inter (measurable_rest _ _ hB)), ih _ hB,
      List.length_cons, pow_succ', mul_assoc]

theorem rows_sees (ask : List Bool → ρ) (u : List Bool) :
    rows ρ (sees ask u) = 2⁻¹ ^ u.length := by
  simpa using rows_transcript u ask MeasurableSet.univ

/-- The replies in the order of the requests. -/
def replies : (List Bool → ρ) → (ρ × ℕ → Bool) → ℕ → Bool
  | ask, ω, 0 => ω (ask [], 0)
  | ask, ω, n + 1 => replies (after ask (ω (ask [], 0))) (drop (ask []) ω) n

theorem mem_sees (u : List Bool) : ∀ {ask : List Bool → ρ} {ω : ρ × ℕ → Bool},
    ω ∈ sees ask u ↔ replies ask ω ∈ cyl u := by
  induction u with
  | nil => simp [sees]
  | cons b u ih =>
    intro ask ω
    rw [mem_cyl_cons, sees, mem_ofPred_eq, ih]
    refine and_congr_right fun h => ?_
    have : shift 1 (replies ask ω) = replies (after ask b) (drop (ask []) ω) := by
      funext n; rw [shift, add_comm, replies, h]
    rw [this]

theorem measurable_replies (ask : List Bool → ρ) : Measurable (replies ask) := by
  rw [generateFrom_cyl]
  refine measurable_generateFrom ?_
  rintro _ ⟨u, rfl⟩
  have : replies ask ⁻¹' cyl u = sees ask u := by ext; exact (mem_sees u).symm
  rw [this]
  exact measurableSet_sees u ask

end Rows

theorem bits_cyl (u : List Bool) : bits (cyl u) = 2⁻¹ ^ u.length := by
  have hs : cyl u = Set.pi (Finset.range u.length) fun i => {u.getD i false} := by
    ext ω
    simp only [cyl, mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio, mem_singleton_iff]
    exact forall₂_congr fun i h => by simp [h]
  rw [hs, bits, Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
  simp [fair_singleton]

/-- A machine with one stream serves every adaptive reading of many rows. -/
theorem replies_law {ρ : Type*} [DecidableEq ρ] (ask : List Bool → ρ) :
    (rows ρ).map (replies ask) = bits := by
  have : IsProbabilityMeasure ((rows ρ).map (replies ask)) :=
    ⟨by rw [Measure.map_apply (measurable_replies ask) MeasurableSet.univ]; simp⟩
  refine ext_cyl fun u => ?_
  rw [Measure.map_apply (measurable_replies ask) (measurableSet_cyl u), bits_cyl,
    ← rows_sees ask u]
  congr 1
  ext; exact (mem_sees u).symm

/-- The rows are independent copies of the single stream. -/
theorem rows_curry (ρ : Type*) :
    (rows ρ).map (fun ω r n => ω (r, n)) = Measure.infinitePi fun _ : ρ => bits :=
  Measure.infinitePi_map_curry fun _ _ => fair

/-- The unread suffix of the single stream. -/
theorem bits_suffix (u : List Bool) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    bits (cyl u ∩ shift u.length ⁻¹' B) = 2⁻¹ ^ u.length * bits B := by
  have hu : bits (cyl u) ≠ 0 := by rw [bits_cyl]; simp
  let μ := ((bits (cyl u))⁻¹ • (bits.restrict (cyl u))).map (shift u.length)
  have hμ : ∀ {B}, MeasurableSet B →
      μ B = (bits (cyl u))⁻¹ * bits (cyl u ∩ shift u.length ⁻¹' B) := by
    intro B hB
    rw [Measure.map_apply (measurable_shift _) hB, smul_apply,
      Measure.restrict_apply (measurable_shift _ hB), smul_eq_mul, inter_comm]
  have cancel := ENNReal.inv_mul_cancel hu (measure_ne_top bits _)
  have : IsProbabilityMeasure μ := ⟨by rw [hμ MeasurableSet.univ]; simpa using cancel⟩
  have law : μ = bits := ext_cyl fun v => by
    have : cyl u ∩ shift u.length ⁻¹' cyl v = cyl (u ++ v) := by ext; exact mem_cyl_append.symm
    rw [hμ (measurableSet_cyl v), this, bits_cyl (u ++ v), List.length_append, pow_add,
      ← bits_cyl u, ← mul_assoc, cancel, one_mul, bits_cyl]
  have h := hμ hB
  rw [law] at h
  rw [h, ← bits_cyl, ← mul_assoc, mul_comm (bits _), cancel, one_mul]

theorem bits_suffix_cond (u : List Bool) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    ProbabilityTheory.cond bits (cyl u) (shift u.length ⁻¹' B) = bits B := by
  have h0 : bits (cyl u) ≠ 0 := by rw [bits_cyl]; simp
  rw [ProbabilityTheory.cond_apply (measurableSet_cyl u), bits_suffix u hB, ← bits_cyl,
    ← mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), one_mul]

/-! ## Stopping leaves -/

namespace Run
variable {α β : Type} (r : Run α)

theorem ext_leaf {r r' : Run α} (h : ∀ u, r.leaf u = r'.leaf u) : r = r' := by
  cases r; cases r'
  simp only [Run.mk.injEq]
  exact funext h

variable {r} in
theorem split {u v u' v' : List Bool} {t t' : Trace α} (h : r.leaf u = some t)
    (h' : r.leaf u' = some t') (e : u ++ v = u' ++ v') : u = u' ∧ v = v' := by
  have key : ∀ {u v u' v' : List Bool} {t t' : Trace α}, r.leaf u = some t →
      r.leaf u' = some t' → u ++ v = u' ++ v' → u.length ≤ u'.length → u = u' := by
    intro u v u' v' t t' h h' e l
    obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le ⟨v, e⟩ ⟨v', rfl⟩ l
    by_contra hn
    rw [r.terminal u t h w fun hw => hn (by simp [hw])] at h'
    cases h'
  have : u = u' := by
    rcases le_total u.length u'.length with l | l
    · exact key h h' e l
    · exact (key h' h e.symm l).symm
  subst this
  exact ⟨rfl, List.append_cancel_left e⟩

variable {r} in
theorem leaf_unique {u u' : List Bool} {t t' : Trace α} {ω : ℕ → Bool} (h : r.leaf u = some t)
    (h' : r.leaf u' = some t') (hu : ω ∈ cyl u) (hu' : ω ∈ cyl u') : u = u' ∧ t = t' := by
  have : u = u' := by
    rcases le_total u.length u'.length with l | l
    · obtain ⟨v, rfl⟩ := prefix_of_mem hu hu' l
      exact (split h h' (v := v) (v' := []) (by simp)).1
    · obtain ⟨v, rfl⟩ := prefix_of_mem hu' hu l
      exact (split h h' (v := []) (v' := v) (by simp)).1
  subst this
  exact ⟨rfl, Option.some_injective _ (h.symm.trans h')⟩

theorem prefixFree : InformationTheory.IsPrefixFree {u | r.leaf u ≠ none} := by
  rintro u hu v hv ⟨w, rfl⟩
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hu
  obtain ⟨t', ht'⟩ := Option.ne_none_iff_exists'.mp hv
  exact (split ht ht' (v := w) (v' := []) (by simp)).1

/-- The streams on which the run stops with a leaf satisfying P. -/
def stops (P : List Bool → Trace α → Prop) : Set (ℕ → Bool) :=
  {ω | ∃ u t, r.leaf u = some t ∧ P u t ∧ ω ∈ cyl u}

/-- Sum over the leaves, in [0,∞]. -/
noncomputable def weight (g : List Bool → Trace α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' u, (r.leaf u).elim 0 fun t => g u t * 2⁻¹ ^ u.length

open Classical in
noncomputable def mass (P : List Bool → Trace α → Prop) : ℝ≥0∞ :=
  r.weight fun u t => if P u t then 1 else 0

/-- The cost read off at the leaf reached by ω, and zero when ω does not stop. -/
noncomputable def along (g : List Bool → Trace α → ℝ≥0∞) (ω : ℕ → Bool) : ℝ≥0∞ :=
  ∑' u, (r.leaf u).elim 0 fun t => (cyl u).indicator (fun _ => g u t) ω

theorem along_of_mem (g : List Bool → Trace α → ℝ≥0∞) {u : List Bool} {t : Trace α}
    {ω : ℕ → Bool} (h : r.leaf u = some t) (hω : ω ∈ cyl u) : r.along g ω = g u t := by
  rw [along, tsum_eq_single u, h]
  · simp [hω]
  · intro v hv
    cases h' : r.leaf v with
    | none => rfl
    | some t' =>
      exact indicator_of_notMem (f := fun _ => g v t')
        (fun hm => hv (leaf_unique h' h hm hω).1)

theorem along_of_diverges (g : List Bool → Trace α → ℝ≥0∞) {ω : ℕ → Bool}
    (h : ω ∉ r.stops fun _ _ => True) : r.along g ω = 0 := by
  refine tsum_eq_zero_iff.mpr fun u => ?_
  cases h' : r.leaf u with
  | none => rfl
  | some t =>
    exact indicator_of_notMem (f := fun _ => g u t) fun hm => h ⟨u, t, h', trivial, hm⟩

/-- Expectations over the stream are sums over the leaves. -/
theorem lintegral_along (g : List Bool → Trace α → ℝ≥0∞) :
    ∫⁻ ω, r.along g ω ∂bits = r.weight g := by
  unfold along weight
  rw [lintegral_tsum]
  · refine tsum_congr fun u => ?_
    cases r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      rw [lintegral_indicator_const (measurableSet_cyl u), bits_cyl]
  · intro u
    cases r.leaf u with
    | none => exact aemeasurable_const
    | some t => exact (measurable_const.indicator (measurableSet_cyl u)).aemeasurable

theorem measurableSet_stops (P : List Bool → Trace α → Prop) : MeasurableSet (r.stops P) := by
  have : r.stops P = ⋃ u ∈ {u | ∃ t, r.leaf u = some t ∧ P u t}, cyl u := by
    ext ω
    simp only [stops, mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, t, h, p, hω⟩; exact ⟨u, ⟨t, h, p⟩, hω⟩
    · rintro ⟨u, ⟨t, h, p⟩, hω⟩; exact ⟨u, t, h, p, hω⟩
  rw [this]
  exact MeasurableSet.biUnion (to_countable _) fun u _ => measurableSet_cyl u

/-- The leaf sum of an event is its probability. -/
theorem bits_stops (P : List Bool → Trace α → Prop) : bits (r.stops P) = r.mass P := by
  classical
  rw [mass, ← lintegral_along, ← lintegral_indicator_one (r.measurableSet_stops P)]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω ∈ r.stops fun _ _ => True
  · obtain ⟨u, t, h, -, hω⟩ := h
    rw [r.along_of_mem _ h hω]
    by_cases p : P u t
    · rw [indicator_of_mem (show ω ∈ r.stops P from ⟨u, t, h, p, hω⟩)]; simp [p]
    · rw [indicator_of_notMem]
      · simp [p]
      · rintro ⟨u', t', h', p', hω'⟩
        obtain ⟨rfl, rfl⟩ := leaf_unique h h' hω hω'
        exact p p'
  · rw [r.along_of_diverges _ h, indicator_of_notMem]
    rintro ⟨u, t, h', -, hω⟩
    exact h ⟨u, t, h', trivial, hω⟩

theorem mass_le_one (P : List Bool → Trace α → Prop) : r.mass P ≤ 1 :=
  r.bits_stops P ▸ prob_le_one

/-- A leaf of length n has mass 2^(-n). -/
theorem mass_leaf {u : List Bool} {t : Trace α} (h : r.leaf u = some t) :
    r.mass (fun v _ => v = u) = 2⁻¹ ^ u.length := by
  classical
  rw [mass, weight, tsum_eq_single u]
  · simp [h]
  · intro v hv; cases r.leaf v <;> simp [hv]

/-- Stopping and divergence share the total probability one. -/
theorem diverges : bits (r.stops fun _ _ => True)ᶜ = 1 - r.mass fun _ _ => True := by
  rw [prob_compl_eq_one_sub (r.measurableSet_stops _), bits_stops]

/-- Whatever is decided at the stopping leaf is independent of the bits after it. -/
theorem stops_suffix (P : List Bool → Trace α → Prop) {B : Set (ℕ → Bool)}
    (hB : MeasurableSet B) :
    bits {ω | ∃ u t, r.leaf u = some t ∧ P u t ∧ ω ∈ cyl u ∧ shift u.length ω ∈ B} =
      bits (r.stops P) * bits B := by
  classical
  let I : Set (List Bool) := {u | ∃ t, r.leaf u = some t ∧ P u t}
  have dis : ∀ F : List Bool → Set (ℕ → Bool), I.PairwiseDisjoint fun u => cyl u ∩ F u := by
    rintro F u ⟨t, h, -⟩ v ⟨t', h', -⟩ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ => hne (leaf_unique h h' h₁.1 h₂.1).1
  have e₁ : {ω | ∃ u t, r.leaf u = some t ∧ P u t ∧ ω ∈ cyl u ∧ shift u.length ω ∈ B} =
      ⋃ u ∈ I, cyl u ∩ shift u.length ⁻¹' B := by
    ext ω
    simp only [I, mem_ofPred_eq, mem_iUnion, exists_prop, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨u, t, h, p, hω⟩; exact ⟨u, ⟨t, h, p⟩, hω⟩
    · rintro ⟨u, ⟨t, h, p⟩, hω⟩; exact ⟨u, t, h, p, hω⟩
  have e₂ : r.stops P = ⋃ u ∈ I, cyl u ∩ univ := by
    ext ω
    simp only [I, stops, mem_ofPred_eq, mem_iUnion, exists_prop, inter_univ]
    constructor
    · rintro ⟨u, t, h, p, hω⟩; exact ⟨u, ⟨t, h, p⟩, hω⟩
    · rintro ⟨u, ⟨t, h, p⟩, hω⟩; exact ⟨u, t, h, p, hω⟩
  rw [e₁, e₂, measure_biUnion (to_countable _) (dis _) fun u _ =>
      (measurableSet_cyl u).inter (measurable_shift _ hB),
    measure_biUnion (to_countable _) (dis _) fun u _ =>
      (measurableSet_cyl u).inter MeasurableSet.univ, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun u => by rw [bits_suffix _ hB, inter_univ, bits_cyl]

/-- The same probabilities when the bits are requested from several rows. -/
theorem rows_stops {ρ : Type*} [DecidableEq ρ] (ask : List Bool → ρ)
    (P : List Bool → Trace α → Prop) :
    rows ρ {ω | replies ask ω ∈ r.stops P} = r.mass P := by
  rw [← bits_stops, ← replies_law ask,
    Measure.map_apply (measurable_replies ask) (r.measurableSet_stops P)]
  rfl

/-! ### The real-valued means of the contracts -/

/-- A nonnegative mean is a finite leaf sum. It never implies that the run stops. -/
theorem mean_iff {f : List Bool → Trace α → ℝ} (hf : ∀ u t, 0 ≤ f u t) {a : ℝ} :
    r.mean f a ↔ 0 ≤ a ∧ r.weight (fun u t => ENNReal.ofReal (f u t)) = ENNReal.ofReal a := by
  let φ : List Bool → ℝ := fun u => match r.leaf u with
    | none => (0 : ℝ)
    | some t => f u t / 2 ^ u.length
  have hφ : ∀ u, 0 ≤ φ u := fun u => by
    simp only [φ]; split
    · exact le_rfl
    · exact div_nonneg (hf _ _) (by positivity)
  have hw : r.weight (fun u t => ENNReal.ofReal (f u t)) = ∑' u, ENNReal.ofReal (φ u) := by
    refine tsum_congr fun u => ?_
    simp only [φ]
    cases r.leaf u with
    | none => simp
    | some t =>
      simp only [Option.elim_some]
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]
  rw [hw]
  change HasSum φ a ↔ _
  constructor
  · intro h
    exact ⟨h.nonneg hφ, by rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hφ h.summable]⟩
  · rintro ⟨ha, h⟩
    have hs : Summable φ := by
      have := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
      simpa [ENNReal.toReal_ofReal (hφ _)] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg hφ hs,
      ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hφ) ha] at h
    exact h ▸ hs.hasSum

theorem event_iff {P : Trace α → Prop} {a : ℝ} :
    r.event P a ↔ 0 ≤ a ∧ r.mass (fun _ t => P t) = ENNReal.ofReal a := by
  classical
  rw [event, mean_iff _ (fun _ _ => by split <;> norm_num), mass]
  have : (fun (_ : List Bool) t => ENNReal.ofReal (if P t then 1 else 0)) =
      fun _ t => if P t then 1 else 0 := by
    funext _ t; split <;> simp
  convert Iff.rfl using 4
  exact this.symm

/-- Total mass one, the first clause of Theorem A, is almost sure termination. -/
theorem mean_one_iff : r.mean (fun _ _ => 1) 1 ↔ bits (r.stops fun _ _ => True)ᶜ = 0 := by
  rw [mean_iff _ (fun _ _ => zero_le_one), diverges, tsub_eq_zero_iff_le, mass]
  simp only [zero_le_one, true_and, ENNReal.ofReal_one, ite_true]
  have := r.mass_le_one fun _ _ => True
  simp only [mass, ite_true] at this
  exact ⟨fun h => h.ge, fun h => le_antisymm this h⟩

/-! ### Sequential composition -/

theorem weight_mono {g g' : List Bool → Trace α → ℝ≥0∞}
    (h : ∀ u t, r.leaf u = some t → g u t ≤ g' u t) : r.weight g ≤ r.weight g' := by
  refine tsum_le_tsum fun u => ?_
  cases e : r.leaf u with
  | none => exact le_rfl
  | some t => exact mul_le_mul_left (h u t e) _

theorem weight_congr {g g' : List Bool → Trace α → ℝ≥0∞}
    (h : ∀ u t, r.leaf u = some t → g u t = g' u t) : r.weight g = r.weight g' :=
  le_antisymm (r.weight_mono fun u t e => (h u t e).le) (r.weight_mono fun u t e => (h u t e).ge)

theorem weight_add (g g' : List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => g u t + g' u t) = r.weight g + r.weight g' := by
  unfold weight
  rw [← tsum_add]
  refine tsum_congr fun u => ?_
  cases r.leaf u <;> simp [add_mul]

theorem weight_mul (c : ℝ≥0∞) (g : List Bool → Trace α → ℝ≥0∞) :
    r.weight (fun u t => g u t * c) = r.weight g * c := by
  unfold weight
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  cases r.leaf u <;> simp [mul_right_comm]

/-- A run with the single leaf [] . -/
theorem weight_of_nil {t : Trace α} (h : r.leaf [] = some t)
    (g : List Bool → Trace α → ℝ≥0∞) : r.weight g = g [] t := by
  rw [weight, tsum_eq_single [], h]
  · simp
  · intro u hu
    rw [show r.leaf u = none from r.terminal [] t h u hu]; rfl

def Joins (k : α → Run β) (w : List Bool) (s : Trace β) : Prop :=
  ∃ u v t t', w = u ++ v ∧ r.leaf u = some t ∧ (k t.output).leaf v = some t' ∧
    s = ⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩

open Classical in
/-- Continue with a run chosen by the output, on the bits that were not read. -/
noncomputable def bind (k : α → Run β) : Run β where
  leaf w := if h : ∃ s, Joins r k w s then some h.choose else none
  terminal := by
    intro w s h x hx
    split at h
    · next h₁ =>
      refine dite_eq_right ?_
      rintro ⟨_, u', v', _, _, e', hu', hv', -⟩
      obtain ⟨_, u, v, t, t', rfl, hu, hv, -⟩ := h₁
      obtain ⟨rfl, rfl⟩ := split hu hu' ((List.append_assoc u v x).symm.trans e')
      obtain rfl := Option.some_injective _ (hu.symm.trans hu')
      rw [(k t.output).terminal v t' hv x hx] at hv'
      cases hv'
    · cases h

theorem bind_leaf {k : α → Run β} {w : List Bool} {s : Trace β} :
    (r.bind k).leaf w = some s ↔ Joins r k w s := by
  have uniq : ∀ {s s'}, Joins r k w s → Joins r k w s' → s = s' := by
    rintro _ _ ⟨u, v, t, t', rfl, hu, hv, rfl⟩ ⟨u', v', _, _, e, hu', hv', rfl⟩
    obtain ⟨rfl, rfl⟩ := split hu hu' e
    obtain rfl := Option.some_injective _ (hu.symm.trans hu')
    obtain rfl := Option.some_injective _ (hv.symm.trans hv')
    rfl
  constructor
  · intro h
    simp only [bind] at h
    split at h
    · next h₁ => cases h; exact h₁.choose_spec
    · cases h
  · intro h
    have h₁ : ∃ s, Joins r k w s := ⟨s, h⟩
    simp only [bind, dite_eq_left h₁]
    exact congrArg some (uniq h₁.choose_spec h)

/-- Expectations of a composition are iterated, because the unread suffix is fresh. -/
theorem weight_bind (k : α → Run β) (g : List Bool → Trace β → ℝ≥0∞) :
    (r.bind k).weight g = r.weight fun u t => (k t.output).weight fun v t' =>
      g (u ++ v) ⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩ := by
  classical
  let F : List Bool × List Bool → ℝ≥0∞ := fun p => (r.leaf p.1).elim 0 fun t =>
    ((k t.output).leaf p.2).elim 0 fun t' =>
      g (p.1 ++ p.2) ⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩ *
        2⁻¹ ^ (p.1 ++ p.2).length
  have right : (r.weight fun u t => (k t.output).weight fun v t' =>
      g (u ++ v) ⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩) = ∑' p, F p := by
    rw [tsum_prod', weight]
    refine tsum_congr fun u => ?_
    cases h : r.leaf u with
    | none => simp [F, h]
    | some t =>
      simp only [F, h, Option.elim_some]
      rw [weight, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun v => ?_
      cases (k t.output).leaf v with
      | none => simp
      | some t' => simp only [Option.elim_some, List.length_append, pow_add]; ring
  have left : ∀ w, ((r.bind k).leaf w).elim 0 (fun s => g w s * 2⁻¹ ^ w.length) =
      ∑' p : List Bool × List Bool, if w = p.1 ++ p.2 then F p else 0 := by
    intro w
    cases h : (r.bind k).leaf w with
    | none =>
      refine (tsum_eq_zero_iff.mpr fun p => ?_).symm
      split
      · next e =>
        cases hu : r.leaf p.1 with
        | none => simp [F, hu]
        | some t =>
          cases hv : (k t.output).leaf p.2 with
          | none => simp [F, hu, hv]
          | some t' =>
            rw [(r.bind_leaf).mpr ⟨p.1, p.2, t, t', e, hu, hv, rfl⟩] at h
            cases h
      · rfl
    | some s =>
      obtain ⟨u, v, t, t', rfl, hu, hv, rfl⟩ := r.bind_leaf.mp h
      rw [tsum_eq_single (u, v)]
      · simp [F, hu, hv]
      · rintro ⟨u', v'⟩ hne
        split
        · next e =>
          cases hu' : r.leaf u' with
          | none => simp [F, hu']
          | some t₁ =>
            obtain ⟨rfl, rfl⟩ := split hu hu' e
            exact absurd rfl hne
        · rfl
  rw [right, weight, tsum_congr left, tsum_comm]
  exact tsum_congr fun p => tsum_ite_eq (p.1 ++ p.2) fun _ => F p

/-- Charge n further steps on every leaf. -/
def tick (n : ℕ) : Run α where
  leaf u := (r.leaf u).map fun t => ⟨t.output, t.steps + n, t.proposals⟩
  terminal u t h v hv := by
    obtain ⟨t', h', -⟩ := Option.map_eq_some_iff.mp h
    rw [r.terminal u t' h' v hv]; rfl

theorem weight_tick (n : ℕ) (g : List Bool → Trace α → ℝ≥0∞) :
    (r.tick n).weight g = r.weight fun u t => g u ⟨t.output, t.steps + n, t.proposals⟩ := by
  refine tsum_congr fun u => ?_
  simp only [tick]
  cases r.leaf u <;> rfl

end Run

/-! ## Programs -/

namespace Cmd
variable {c d : Cmd} {σ : Store} {r : ℕ}

open Classical in
/-- All halting executions from σ, with the final store as output. -/
noncomputable def tree (c : Cmd) (σ : Store) : Run Store where
  leaf u := if h : ∃ t : Trace Store, Exec c σ u t.steps t.proposals t.output
    then some h.choose else none
  terminal := by
    intro u t h v hv
    split at h
    · next h₁ =>
      refine dite_eq_right ?_
      rintro ⟨t', h₂⟩
      obtain ⟨t, h₁⟩ := h₁
      exact hv (by simpa using (h₁.unique h₂ (w := v) (w' := []) (by simp)).1)
    · cases h

theorem tree_leaf {u : List Bool} {t : Trace Store} :
    (tree c σ).leaf u = some t ↔ Exec c σ u t.steps t.proposals t.output := by
  constructor
  · intro h
    simp only [tree] at h
    split at h
    · next h₁ => cases h; exact h₁.choose_spec
    · cases h
  · intro h
    have h₁ : ∃ t : Trace Store, Exec c σ u t.steps t.proposals t.output := ⟨t, h⟩
    simp only [tree, dite_eq_left h₁, Option.some.injEq]
    obtain ⟨-, hn, hp, ho⟩ := h₁.choose_spec.unique h (w := []) (w' := []) rfl
    generalize h₁.choose = t' at *
    cases t; cases t'
    simp_all

/-- The public record keeps the leaves whose register 0 decodes. -/
theorem toRun_leaf {α : Type} {E : Code α} {u : List Bool} {t : Trace α} :
    (toRun c σ E).leaf u = some t ↔
      ∃ τ, (tree c σ).leaf u = some ⟨τ, t.steps, t.proposals⟩ ∧ τ 0 = E.enc t.output := by
  simp only [leaf_iff, tree_leaf]

theorem run_ext {α : Type} {r r' : Run α}
    (h : ∀ u t, r.leaf u = some t ↔ r'.leaf u = some t) : r = r' :=
  Run.ext_leaf fun u => Option.ext fun t => h u t

theorem tree_seq : tree (c ;; d) σ = (tree c σ).bind (tree d) := by
  refine run_ext fun w s => ?_
  rw [tree_leaf, Run.bind_leaf, Exec.seq_iff]
  constructor
  · rintro ⟨u, v, n, m, p, q, τ, h, h', rfl, hn, hp⟩
    exact ⟨u, v, ⟨τ, n, p⟩, ⟨s.output, m, q⟩, rfl, tree_leaf.mpr h, tree_leaf.mpr h',
      by cases s; simp_all⟩
  · rintro ⟨u, v, t, t', rfl, h, h', rfl⟩
    exact ⟨u, v, t.steps, t'.steps, t.proposals, t'.proposals, t.output, tree_leaf.mp h,
      tree_leaf.mp h', rfl, rfl, rfl⟩

theorem tree_branch {e z o : Cmd} :
    tree (branch r e z o) σ = (tree (select (σ r) e z o) σ).tick 1 := by
  refine run_ext fun w s => ?_
  rw [tree_leaf, Exec.branch_iff]
  simp only [Run.tick, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨⟨s.output, k, s.proposals⟩, tree_leaf.mpr h, by cases s; simp_all⟩
  · rintro ⟨t, h, rfl⟩
    exact ⟨t.steps, rfl, tree_leaf.mp h⟩

/-- One iteration, then the loop again on fresh bits. -/
theorem tree_loop (h : σ r ≠ []) :
    tree (loop r c) σ = ((tree c σ).bind (tree (loop r c))).tick 1 := by
  refine run_ext fun w s => ?_
  rw [tree_leaf]
  simp only [Run.tick, Option.map_eq_some_iff, Run.bind_leaf]
  constructor
  · intro h'
    generalize hn : s.steps = N at h'
    generalize hp : s.proposals = P at h'
    cases h' with
    | done h₀ => exact absurd h₀ h
    | @again _ _ _ τ _ u v n m p q _ a b =>
      exact ⟨⟨s.output, n + m, p + q⟩, ⟨u, v, ⟨τ, n, p⟩, ⟨s.output, m, q⟩, rfl,
        tree_leaf.mpr a, tree_leaf.mpr b, rfl⟩, by cases s; simp_all⟩
  · rintro ⟨_, ⟨u, v, t, t', rfl, a, b, rfl⟩, rfl⟩
    exact .again h (tree_leaf.mp a) (tree_leaf.mp b)

section Weight
variable (g : List Bool → Trace Store → ℝ≥0∞)

/-- A program that reads no bits. -/
theorem weight_det {τ : Store} {n p : ℕ} (h : Exec c σ [] n p τ) :
    (tree c σ).weight g = g [] ⟨τ, n, p⟩ :=
  Run.weight_of_nil _ (t := ⟨τ, n, p⟩) (tree_leaf.mpr h) g

theorem weight_readBit : (tree (readBit r) σ).weight g =
    2⁻¹ * g [false] ⟨Function.update σ r (false :: σ r), 1, 0⟩ +
      2⁻¹ * g [true] ⟨Function.update σ r (true :: σ r), 1, 0⟩ := by
  have hl : ∀ a : Bool, (tree (readBit r) σ).leaf [a] =
      some ⟨Function.update σ r (a :: σ r), 1, 0⟩ := fun a => tree_leaf.mpr (.readBit a)
  rw [Run.weight, tsum_eq_sum (s := {[false], [true]})]
  · rw [Finset.sum_pair (by decide), hl, hl]
    simp [mul_comm]
  · intro u hu
    cases h : (tree (readBit r) σ).leaf u with
    | none => rfl
    | some t =>
      exfalso
      have h := tree_leaf.mp h
      generalize t.steps = n, t.proposals = p, t.output = τ at h
      cases h with
      | readBit a => cases a <;> simp at hu

theorem weight_seq : (tree (c ;; d) σ).weight g = (tree c σ).weight fun u t =>
    (tree d t.output).weight fun v t' =>
      g (u ++ v) ⟨t'.output, t.steps + t'.steps, t.proposals + t'.proposals⟩ := by
  rw [tree_seq, Run.weight_bind]

theorem weight_branch {e z o : Cmd} : (tree (branch r e z o) σ).weight g =
    (tree (select (σ r) e z o) σ).weight fun u t =>
      g u ⟨t.output, t.steps + 1, t.proposals⟩ := by
  rw [tree_branch, Run.weight_tick]

theorem weight_loop (h : σ r ≠ []) : (tree (loop r c) σ).weight g =
    (tree c σ).weight fun u t => (tree (loop r c) t.output).weight fun v t' =>
      g (u ++ v) ⟨t'.output, t.steps + t'.steps + 1, t.proposals + t'.proposals⟩ := by
  rw [tree_loop h, Run.weight_tick, Run.weight_bind]

end Weight

/-! ### Retries -/

theorem fixed_point {m p f : ℝ≥0∞} (hm : m ≠ ⊤) (hf : f < 1) (h : m = p + f * m) :
    m = p / (1 - f) := by
  have hs : 1 - f ≠ 0 := (tsub_pos_of_lt hf).ne'
  have ht : 1 - f ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [ENNReal.eq_div_iff hs ht, mul_comm, ENNReal.mul_sub fun _ _ => hm, mul_one, mul_comm m]
  exact ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top hf.ne_top hm) h

/-- A loop whose body either restores the store or ends the loop. The law of the result is the
law of one trial conditioned on success. Divergent trials count neither way. -/
theorem retry (Q : Store → Prop) (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1) :
    (tree (loop r c) σ).mass (fun _ t => Q t.output) =
      (tree c σ).mass (fun _ t => t.output r = [] ∧ Q t.output) /
        (1 - (tree c σ).mass fun _ t => t.output = σ) := by
  classical
  refine fixed_point (ne_top_of_le_ne_top ENNReal.one_ne_top (Run.mass_le_one _ _)) fail ?_
  conv_lhs => rw [Run.mass, weight_loop _ h]
  rw [Run.mass, Run.mass, ← Run.weight_mul, ← Run.weight_add]
  refine Run.weight_congr _ fun u t ht => ?_
  rcases body u t ht with e | e
  · rw [e]; simp [h, Run.mass]
  · have : t.output ≠ σ := fun e' => h (e' ▸ e)
    rw [weight_det _ (.done e)]
    simp [e, this]

/-- Almost sure termination of the loop from one trial. -/
theorem retry_halts (h : σ r ≠ [])
    (body : ∀ u t, (tree c σ).leaf u = some t → t.output = σ ∨ t.output r = [])
    (halts : (tree c σ).mass (fun _ _ => True) = 1)
    (fail : (tree c σ).mass (fun _ t => t.output = σ) < 1) :
    (tree (loop r c) σ).mass (fun _ _ => True) = 1 := by
  classical
  have split : (tree c σ).mass (fun _ t => t.output r = [] ∧ True) +
      (tree c σ).mass (fun _ t => t.output = σ) = 1 := by
    rw [← halts, Run.mass, Run.mass, Run.mass, ← Run.weight_add]
    refine Run.weight_congr _ fun u t ht => ?_
    rcases body u t ht with e | e
    · simp [e, h]
    · have : t.output ≠ σ := fun e' => h (e' ▸ e)
      simp [e, this]
  rw [retry (fun _ => True) h body fail, ← ENNReal.sub_eq_of_eq_add fail.ne_top split.symm]
  exact ENNReal.div_self (tsub_pos_of_lt fail).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top)

end Cmd
end EntropyFiber
