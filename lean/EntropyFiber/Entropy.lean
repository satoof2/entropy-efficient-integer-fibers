module

public import EntropyFiber.Exact
public import EntropyFiber.Lower

@[expose] public section
open scoped ENNReal
namespace EntropyFiber.Exact
open Cmd
variable {s m : ℕ} {A : Model s m} {w : RatWeights m}

/-- §14.11. Charge the prefix on every attempt and the suffix once. -/
theorem Contract.split_bits {r : ℕ} {c : Cmd} {σ : Store} {α P V : ℝ} {π : Point m → ℝ}
    (h : Contract r c σ α π) (pre : List Bool → Trace Store → ℝ≥0∞)
    (hp : 0 ≤ P) (hv : 0 ≤ V) (hw : (tree c σ).weight pre ≤ ENNReal.ofReal P)
    (hl : ∀ u t, (tree c σ).leaf u = some t →
      (u.length : ℝ≥0∞) ≤ pre u t + if t.output r = [] then ENNReal.ofReal V else 0) :
    ∃ E, (record (m := m) r c σ).mean (fun u _ => u.length) E ∧ E ≤ P / α + V := by
  have ha := h.pos
  refine mean_of_weight_le (f := fun u _ => u.length) (by positivity) ?_
  have key := retry_weight_bits_split h.guard h.shape h.halts h.fail_lt pre _ hl
  rw [h.success_mass] at key
  rw [record, toRun_weight_of_decodes (loop r c) σ (out m) h.decodes
    (fun u _ _ => u.length), ENNReal.ofReal_add (by positivity) hv, ENNReal.ofReal_div_of_pos ha]
  exact key.trans (by gcongr)

def Upper (A : Model s m) (w : RatWeights m) (C : ℝ) (b : RHS s) (R : Run (Outcome m)) :=
  ∀ h : (A.fiber b).Nonempty, ∃ E, R.mean (fun u _ => u.length) E ∧
    E ≤ A.entropy w.toReal b h + C

theorem joint_of_upper {B : Limits} {b : RHS s} {R : Run (Outcome m)}
    (ha : TheoremA A w B b R) (hu : Upper A w B.overhead b R) : Joint A w B b R := by
  refine ⟨ha, fun h => ?_⟩
  obtain ⟨E, he, hi⟩ := hu h
  exact ⟨E, he, entropy_le_of_theoremA ha h he, hi⟩

theorem theoremAB_of_rest (rest : Cmd) (Bt : Budget) {N C : ℝ} (hN : 0 ≤ N)
    (hr : ∀ (b : RHS s) (l : List (Point m)), l ≠ [] → l.Nodup →
      (∀ y, y ∈ l ↔ IsMode A w.toReal b y) →
      let R := toRun rest (Function.update (load b) (s + 2) ((Code.point m).list.enc l)) (out m)
      Case A w Bt N b R ∧ Upper A w C b R) :
    TheoremAB (bitMachine s m) A w := by
  obtain ⟨pre, Bp, hf⟩ := frame_cases A w
  obtain ⟨Bt', hc⟩ := case_of_frame hf rest Bt (N := N)
    (fun b l hn hd hm => (hr b l hn hd hm).1)
  refine ⟨sampler pre rest s, ⟨Bt', N, C⟩, fun b =>
    joint_of_upper (theoremA_of_case hN (hc b)) ?_⟩
  intro h
  obtain ⟨_, _, he | ⟨l, hn, hd, hm, hp⟩⟩ := hf rest b
  · exact (h.ne_empty he.1).elim
  · obtain ⟨E, he, hi⟩ := (hr b l hn hd hm).2 h
    exact ⟨E, hp.bits he, hi⟩

def preCost (J d : ℕ) := 2 * J + (2 * d + (d + 1) * (2 * Decision.tailConst d))

noncomputable def overhead (T : FanFamily A) : ℝ :=
  preCost T.labels m * T.loss + max (Real.logb 2 T.cone) 0

open Sampler in
theorem upper_of_billed {b : RHS s} (T : FanFamily A) (F : Face A b) {y : Point m}
    (hy : IsMode A w.toReal b y) {B : Budget} {deg : ℕ}
    {oracle : Corner (T.widths w.toReal F y) → IntervalResult}
    (hs : ∀ c, CornerSpec w.toReal y B deg c (oracle c))
    {rc : Pre (T.fan F).count F.dim → ℕ} {c : Cmd} {σ : Store} {K L k q : ℕ}
    {extra : ℕ} {fee : Pre (T.fan F).count F.dim → ℕ} {R : Run (Outcome m)}
    (he : Restart.Implements c σ K L
      (billed (preRun oracle) (postRun (T.widths w.toReal F y) y rc) fee extra))
    (hp : Prefixed (Contract.record (m := m) 1 (Restart.body K c) (Restart.layout K σ σ)) R k q) :
    Upper A w (overhead T) b R := by
  intro hn
  obtain ⟨hw, _, _, _, hv⟩ := T.envelope F hy
  obtain ⟨hb, hd⟩ := body_fill_bits hy hw (T.pattern F) hs he
  obtain ⟨hl, ha⟩ := loss_bound T F hy
  have hc := contract_of_billed T F hy hs he hn
  let P := preCost T.labels m
  let V := A.entropy w.toReal b hn + max (Real.logb 2 T.cone) 0
  have hv0 : 0 ≤ V := add_nonneg (A.entropy_nonneg _ _ _) (le_max_right _ _)
  have hcost : preCost (T.fan F).count F.dim ≤ P := by
    have := T.labels_le F
    have hd' := F.dim_le
    unfold P preCost Decision.tailConst
    gcongr
  have hbound := hc.split_bits (fun u _ => beforeFill (preRun oracle) u)
    (Nat.cast_nonneg P) hv0 (hb.trans (by
      rw [ENNReal.ofReal_natCast]
      exact_mod_cast (show 2 * (T.fan F).count + (2 * F.dim + (F.dim + 1) *
        (2 * Decision.tailConst F.dim)) ≤ P from hcost)))
  obtain ⟨E, hm, hi⟩ := hbound (by
    intro u t ht
    obtain ⟨l,v,p,rfl,_,hh,hf,hsuc⟩ := hd u t ht
    simp only [hh, List.length_append, Nat.cast_add]
    split
    next h =>
      have hle : (v.length : ℝ) ≤ V := (hsuc h).2.trans
        ((hv hn p.output.j).trans (add_le_add le_rfl (le_max_left _ _)))
      simpa using add_le_add (le_refl (l.length : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal hle)
    next h => simp [hf h])
  refine ⟨E, hp.bits hm, hi.trans ?_⟩
  have hmul := (retry_costs_le hl ha (le_refl (0 : ℝ)) (Nat.cast_nonneg (α := ℝ) P)).2
  unfold overhead
  unfold V
  unfold P at *
  linarith

theorem upper_of_det {b : RHS s} {R : Run (Outcome m)} {t : Trace (Outcome m)}
    (h : R.leaf [] = some t) {C : ℝ} (hc : 0 ≤ C) : Upper A w C b R := by
  intro hn
  refine ⟨0, ?_, add_nonneg (A.entropy_nonneg _ _ hn) hc⟩
  simpa using Run.mean_of_nil h (fun u _ => (u.length : ℝ))

theorem overhead_nonneg {b : RHS s} (T : FanFamily A) (F : Face A b) {y : Point m}
    (hy : IsMode A w.toReal b y) : 0 ≤ overhead T :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (loss_bound T F hy).1.le)
    (le_max_right _ _)

open Sampler

/-- Apply the split estimate to the very same compiled calls used in Link.machine_trial. -/
theorem upper_of_start {b : RHS s} (T : FanFamily A) (F : Face A b) {y : Point m}
    (hy : IsMode A w.toReal b y) {R : Run (Outcome m)} {k : ℕ}
    (hp : Prefixed (toRun (retryOf T w F.I) (startOf T w F y) (out m)) R k 0) :
    Upper A w (overhead T) b R := by
  obtain ⟨deg, B, hs⟩ := Corner.FanFamily.program_oracle_spec T w
  obtain ⟨_, _, ht⟩ := calls_trial T (Link.ioBudget T B) (deg + 2)
  have spec := fun z => Link.actual_spec T w B deg F hy z (hs F hy z).1
  obtain ⟨he, _, _⟩ := ht F hy _ spec _ _ (Link.calls T w F hy)
  unfold retryOf startOf kOf at hp
  rw [trialOf_eq] at hp
  exact upper_of_billed T F hy (Stage.account_spec T spec) he hp

/-- Chapters 3 and 14. One fixed program and one set of limits for all right-hand sides. -/
theorem theoremAB (A : Model s m) (w : RatWeights m) : TheoremAB (bitMachine s m) A w := by
  obtain ⟨T⟩ := fanFamily_exists A
  obtain ⟨_, Bl, _, hlen⟩ := frame_bound A w
  obtain ⟨P, B, hs⟩ := prepSpec_exists A w T Bl
  obtain ⟨Bq, hr⟩ := prepares_of_spec A w T Bl P B hs
  obtain ⟨Bm, hm⟩ := case_of_start T w
  have hl := loss_nonneg T
  obtain ⟨Bt, ht⟩ := budget_affine Bq Bm (a := T.loss) (c := T.loss + 1) hl (by linarith)
  refine theoremAB_of_rest (restCmd A w T P) Bt (N := 0 + 1 * T.loss)
    (C := overhead T) (by linarith) ?_
  intro b l hne hd hmem
  rcases hr b l hne hd hmem (hlen b l hd hmem) with
    ⟨x, n, hx, hR, hn⟩ | ⟨F, y, k, hy, hp, hk⟩
  · refine ⟨Or.inl ⟨some x, n, hR, Or.inr ⟨x, rfl, hx⟩, ?_⟩,
      upper_of_det hR (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hl) (le_max_right _ _))⟩
    have hL : 1 ≤ inputLength b := by have := A.two_le_inputLength b; omega
    have := ht _ hL
    have := Budget.soft_nonneg Bm (inputLength b)
    nlinarith
  · exact ⟨hm Bq Bt ht F hy hp hk, upper_of_start T F hy hp⟩

end EntropyFiber.Exact
