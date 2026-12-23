module

public import EntropyFiber.Sampler
public import EntropyFiber.Head
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Sections 15.6–15.8. Sequential comparison on shortened blocks

The threshold remains at precision p while the two corner queries run at p+q.
The factor 2^q cancels against the height denominator in scaled_grid.
-/

@[expose] public section
namespace EntropyFiber.RefinedStage
open Sampler Sampler.Stage Sampler.Link Cmd Function
variable {s m : ℕ} {A : Model s m} {b : RHS s}

def short {b : RHS s} {F : Face A b} {G : Fan F} (W : Widths G) (r : ℕ) : Widths G :=
  ⟨fun j i => W.exponent j i - r⟩

def scaled {b : RHS s} {F : Face A b} {G : Fan F} {W : Widths G}
    (O : Corner W → IntervalResult) (r q h : ℕ)
    (c : Corner (short W r)) : IntervalResult :=
  let v := O ⟨c.j, c.k, c.p + q, by have := c.positive; omega⟩
  let u : ℚ := (h : ℚ) / 2 ^ q
  ⟨v.lo / u, v.hi / u, v.steps⟩

noncomputable def baseOracle (T : FanFamily A) (w : RatWeights m) (_π : Head.Params)
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y) :=
  account T (actual T w F hy)

theorem baseOracle_spec (T : FanFamily A) (w : RatWeights m) (π : Head.Params) :
    ∃ (deg : ℕ) (B : Budget), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y) (c : Corner (T.widths w.toReal F y)),
      CornerSpec w.toReal y B deg c (baseOracle T w π F hy c) := by
  obtain ⟨deg,B,hs⟩ := Corner.FanFamily.program_oracle_spec T w
  exact ⟨deg+2,accountBudget T (ioBudget T B),fun {_} F {_} hy =>
    account_spec T (fun c => actual_spec T w B deg F hy c (hs F hy c).1)⟩

theorem baseOracle_values (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y)) :
    (baseOracle T w π F hy c).lo = (Corner.programOracle T w F hy c).lo ∧
    (baseOracle T w π F hy c).hi = (Corner.programOracle T w F hy c).hi := ⟨rfl,rfl⟩

theorem same_probe (T : FanFamily A) (w : RatWeights m) {b' : RHS s}
    (F : Face A b) (F' : Face A b') (h : F.I = F'.I) :
    probeCmd T w F = probeCmd T w F' := by
  have ht : Stage.multiplicityCmd (T.fan F) = Stage.multiplicityCmd (T.fan F') := by
    rw [T.same F F' h]
    generalize T.fan F = G
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    unfold Stage.multiplicityCmd
    congr 2
    apply List.map_congr_left
    intro j _
    let F₀ : Face A b := ⟨I,e,a⟩
    let F₁ : Face A b' := ⟨I,e',a'⟩
    have eq (is : List (Fin F₀.dim)) (k : Point F₀.dim) :
        Stage.patternCmd G j is k = Stage.patternCmd (G.transport F₁ rfl) j is k := by
      induction is generalizing k with
      | nil => rfl
      | cons i is ih =>
        exact congrArg₂ (Stage.ifZero (Stage.edgeSlot m G.count (i,false)))
          (ih (update k i 0)) (ih (update k i 1))
    exact eq _ _
  have hp : probeCmd T w F = probeCmd T w F' := by
    unfold probeCmd callsProbe calculate
    rw [ht,T.same F F' h]
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    rfl
  exact hp

noncomputable def tailCmd (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m)) : Cmd := by
  classical
  exact if h : ∃ (b : RHS s) (F : Face A b), F.I = I then
    probeCmd T w h.choose_spec.choose else .skip

theorem base_tail_runs (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (j : Fin (T.fan F).count) (t : Point F.dim) :
    ProbeRuns (baseOracle T w π F hy) j t (tailCmd T w F.I)
      (Ready (T.widths w.toReal F y) y j t) := by
  classical
  have h : ∃ (b' : RHS s) (F' : Face A b'), F'.I = F.I := ⟨b,F,rfl⟩
  rw [tailCmd,dite_eq_left h,same_probe T w _ F h.choose_spec.choose_spec]
  obtain ⟨deg,B,hs⟩ := baseOracle_spec T w π
  exact probe_runs (prepares (interior (hs F hy)
    (onEdges (T.pattern F) (calls_pair T F hy (calls T w F hy))))) j t

section
variable {F : Face A b} {G : Fan F} (W : Widths G)

/-- Shortening can merge at most 2^r consecutive indices along each axis. -/
theorem block_le (r : ℕ) (j : Fin G.count) (k : Point F.dim) :
    (short W r).block j k ≤ 2^r * (W.block j k + F.dim) := by
  have he : W.block j k + F.dim = ∑ i, (k i / W.n j i + 1) := by
    simp [Widths.block, Finset.sum_add_distrib]
  rw [he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hn : W.n j i ≤ (short W r).n j i * 2^r := by
    simp only [Widths.n,short,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_lt
  rw [Nat.div_lt_iff_lt_mul ((short W r).n_pos _ _)]
  calc
    _ < (k i / W.n j i + 1) * W.n j i :=
      (Nat.div_lt_iff_lt_mul (W.n_pos j i)).mp (Nat.lt_succ_self _)
    _ ≤ _ := by
      refine (Nat.mul_le_mul_left _ hn).trans ?_
      exact le_of_eq (by ring)

theorem scaled_grid (p q h μ : ℕ) (z : ℤ) :
    (z : ℚ) / 2 ^ Exp.gridPrec (p+q) / ((h : ℚ) / 2 ^ q) / μ =
      (z : ℚ) / 2 ^ Exp.gridPrec p / (μ*h : ℕ) := by
  rw [show Exp.gridPrec (p+q) = Exp.gridPrec p + q by unfold Exp.gridPrec; omega,
    pow_add,Nat.cast_mul,div_mul_eq_div_div,div_div_div_cancel_right₀ (by positivity : (2 : ℚ)^q ≠ 0),
    ← div_mul_eq_div_div, mul_comm (h : ℚ)]

end

open WidthCost
open scoped BigOperators
variable {F : Face A b} {G : Fan F} {W : Widths G}
  {j : Fin G.count} {t : Point F.dim} {y : Point m} {p : ℕ} {u : List Bool} {σ : Store}

theorem large_cmp (J p u μ : ℕ) (lo hi : ℤ) (hu : u < 2^p)
    (hm : 0 < μ) (hj : μ ≤ J) (hl : len lo ≤ p + J + 8) (hh : len hi ≤ p + J + 8) :
    let vs : List ℤ := [u, μ, lo, hi]
    ∃ out, Cmd.Runs (program [stageExpr] 4) (frame vs) (cmpCost J p) (frame (vs ++ out)) ∧
      (outputs [stageExpr] 4).map (get (vs ++ out)) =
        [stageFlag (Decision.stageDecision u p
          ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ))] := by
  intro vs
  obtain ⟨T, out, ht, he, hv⟩ := stage_exec.choose_spec u p μ hm lo hi (p + J + 9) (by omega) (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have := Nat.size_le.mpr hu
      simp only [len, Int.natAbs_natCast]; omega
    · have : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [len, Int.natAbs_natCast]; omega
    · omega
    · omega)
  refine ⟨out, he.mono ?_, hv⟩
  have h : (T : ℝ) ≤ (cmpCost J p : ℝ) := ht.trans (Nat.le_ceil _)
  exact_mod_cast h

theorem large_eval {m J d p μ M : ℕ} {σ : Store} {lo hi : ℤ} {f : Option Bool}
    (hs : ∀ i, σ (slot m J d i) = []) (hg : (σ (2*d+1)).length ≤ 1)
    (hz : (σ (2*d+2)).length ≤ 1) (hp : (σ (2*d)).length = p)
    (hμ : 0 < μ) (hj : μ ≤ M) (hl : len lo ≤ p+M+8) (hh : len hi ≤ p+M+8)
    (hf : Decision.stageDecision (Decision.bitsToNat (σ (2*d)).reverse) p
          ((lo : ℚ) / 2 ^ Exp.gridPrec p / μ, (hi : ℚ) / 2 ^ Exp.gridPrec p / μ) = f) :
    Runs (evaluate m J d) (graft (slot m J d) (args μ lo hi) σ) (probeCost M p)
      (reported σ (2*d+1) (2*d+2) f) := by
  let u := Decision.bitsToNat (σ (2*d)).reverse
  have hu : u < 2^p := by
    have h := Decision.bitsToNat_lt (σ (2*d)).reverse
    rwa [List.length_reverse,hp] at h
  obtain ⟨out,he,ho⟩ := large_cmp M p u μ lo hi hu hμ hj hl hh
  change Decision.stageDecision u p _ = f at hf
  rw [hf] at ho
  have hc := compare_runs (L := p+M+9) rfl (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · have := Nat.size_le.mpr hu
      simp only [len,Int.natAbs_natCast]; omega
    · have : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [len,Int.natAbs_natCast]; omega
    · omega
    · omega) he ho
  have hk := AddressPack.pack_runs (update (args μ lo hi) 0 (σ (2*d))) 4 0 (by decide) (by rfl)
  rw [update_self,update_idem,args_fill,hp] at hk
  have heval := (hk.seq hc).rename (inj m J d) σ
  rw [graft_update (inj m J d),result,graft_update (inj m J d),restore _ _ _ _ hs] at heval
  have h0 := high m J d 0
  have h4 := high m J d 4
  have ht : slot m J d 0 ≠ slot m J d 4 := (inj m J d).ne (by decide)
  have hcopy := copy_runs (a := 2*d) (b := slot m J d 0) (t := slot m J d 4)
    (by omega) (by omega) ht (graft (slot m J d) (args μ lo hi) σ)
    (by rw [graft_apply (inj m J d)]; rfl)
  have hlow : graft (slot m J d) (args μ lo hi) σ (2*d) = σ (2*d) :=
    Function.extend_apply' _ _ _ (by rintro ⟨i,e⟩; have := high m J d i; omega)
  rw [hlow,hp,graft_apply (inj m J d),show args μ lo hi 0 = [] by rfl,List.append_nil] at hcopy
  have hr := report_runs σ (hs 0) hg hz (by omega) (by omega) (by omega) f
  exact (hcopy.seq (heval.seq hr)).mono (by unfold probeCost chargeFor Transfer.cost; rw [Nat.zero_mul]; omega)

section
variable (H : ℕ)
/-- Store the scaled multiplicity directly in each leaf of the fixed pattern table. -/
noncomputable def multPattern (G : Fan F) (j : Fin G.count) :
    List (Fin F.dim) → Point F.dim → Cmd
  | [], k => pushList (slot m G.count F.dim 1)
      (intBits (G.multiplicity (G.displacement j k) * H : ℕ))
  | i :: is, k => ifZero (edgeSlot m G.count (i,false))
      (multPattern G j is (update k i 0)) (multPattern G j is (update k i 1))

theorem multPatternRuns (hg : G.PatternRule) (j : Fin G.count) (l : Point F.dim)
    (hl : ∀ i, σ (edgeSlot m G.count (i,false)) = intBits (l i))
    (ho : σ (slot m G.count F.dim 1) = [])
    (is : List (Fin F.dim)) (k : Point F.dim) (hk : ∀ i, i ∉ is → (k i = 0 ↔ l i = 0)) :
    Runs (multPattern H G j is k) σ (9*is.length + G.count * H + 2)
      (update σ (slot m G.count F.dim 1) (intBits (G.multiplicity (G.displacement j l) * H : ℕ))) := by
  classical
  induction is generalizing k with
  | nil =>
    let μ := G.multiplicity (G.displacement j l) * H
    have hu : μ ≤ G.count * H := by
      unfold μ Fan.multiplicity
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hs : μ.size ≤ μ := Nat.size_le.mpr Nat.lt_two_pow_self
    rw [multPattern,G.multiplicity_pattern hg j k l (fun i => hk i (by simp))]
    have hw := pushList_runs (slot m G.count F.dim 1) (intBits μ) σ
    rw [ho,List.append_nil] at hw
    exact hw.mono (by rw [length_intBits,Int.natAbs_natCast]; omega)
  | cons i is ih =>
    rw [multPattern,List.length_cons]
    refine (ifZero_runs (T := 9*is.length + G.count * H + 2) (hl i) ?_).mono (by omega)
    split
    · rename_i hi
      apply ih
      intro r hr
      by_cases he : r = i
      · subst r; simp [hi]
      rw [update_of_ne he]
      exact hk r (by simp [he,hr])
    · rename_i hi
      apply ih
      intro r hr
      by_cases he : r = i
      · subst r; simp [hi]
      rw [update_of_ne he]
      exact hk r (by simp [he,hr])

noncomputable def multCmd (G : Fan F) : Cmd :=
  copy (Setup.base G.count F.dim) (slot m G.count F.dim 0) (slot m G.count F.dim 1) ;;
  Setup.pick (slot m G.count F.dim 0) ((List.finRange G.count).map fun j =>
    multPattern H G j (List.finRange F.dim) 0)

def multTime (J d : ℕ) := 12*J + J*H + 9*d + 4

noncomputable def multFrame (W : Widths G) (j : Fin G.count) (t : Point F.dim)
    (p : ℕ) (u : List Bool) (σ : Store) :=
  let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
  update (edgeFrame W j t p u σ) (slot m G.count F.dim 1)
    (intBits (G.multiplicity (G.displacement j l) * H : ℕ))

theorem multRuns (hg : G.PatternRule) (hr : Ready W y j t p σ) :
    Runs (multCmd H G) (edgeFrame W j t p u σ) (multTime H G.count F.dim)
      (multFrame H W j t p u σ) := by
  let ρ := edgeFrame W j t p u σ
  let r := slot m G.count F.dim 0
  let a := Setup.base G.count F.dim
  let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
  have hfree (k : ℕ) (hk : k < 2) : ρ (slot m G.count F.dim k) = [] := by
    refine (placed_out _ _ _ _ _ _ ?_).trans (hr.2.1 k)
    exact fun _ _ => (inj _ _ _).ne (by omega)
  have ha (k : ℕ) : a ≠ slot m G.count F.dim k := by
    unfold a slot Setup.cell Setup.work
    omega
  have hj : ρ a = Choice.unary j.val := by
    refine (placed_out _ _ _ _ _ _ ?_).trans hr.1.label
    exact fun _ _ => ha _
  have hc := copy_runs (ha 0) (ha 1) ((inj _ _ _).ne (by decide)) ρ (hfree 1 (by decide))
  rw [hj,hfree 0 (by decide),List.append_nil,Choice.length_unary] at hc
  have ht := multPatternRuns H (σ := ρ) hg j l
    (fun i => edgeFrame_get (W := W) (j := j) (t := t) (p := p) (u := u) (σ := σ) i false)
    (hfree 1 (by decide)) (List.finRange F.dim) 0 (by simp)
  let cs := (List.finRange G.count).map fun k => multPattern H G k (List.finRange F.dim) 0
  have hp := Setup.pick_runs ρ (r := r) (hfree 0 (by decide)) cs j.val (by simp [cs])
    (T := 9*F.dim + G.count * H + 2) (τ := multFrame H W j t p u σ)
    (by simpa [cs,multFrame,l,ρ] using ht)
  exact (hc.seq hp).mono (by unfold multTime; omega)

end

theorem mult_output (H : ℕ) (hr : Ready W y j t p σ) (lo hi : ℤ) :
    let l := Decision.boxLow W j t p (Decision.decodePref W j p u)
    let μ := G.multiplicity (G.displacement j l) * H
    edgeFrame W j t p u (graft (slot m G.count F.dim) (args μ lo hi) σ) =
      update (update (multFrame H W j t p u σ) (slot m G.count F.dim 2) (intBits lo))
        (slot m G.count F.dim 3) (intBits hi) := by
  intro l μ
  have ha : args μ lo hi =
      update (update (update empty 1 (intBits μ)) 2 (intBits lo)) 3 (intBits hi) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | k+4 => simp [args,frame,empty]
  rw [ha,graft_update (inj _ _ _),graft_update (inj _ _ _),graft_update (inj _ _ _),
    restore _ _ _ _ hr.2.1,frame_update (r := 3) (by decide),frame_update (r := 2) (by decide),
    frame_update (r := 1) (by decide)]
  rfl

/-- The corner loader uses only the length of the threshold register. -/
def raised (d q : ℕ) (σ : Store) :=
  update σ (2*d) (List.replicate q false ++ σ (2*d))

def dropDigits (r : ℕ) : ℕ → Cmd
  | 0 => .skip
  | q+1 => .seq (.pop r) (dropDigits r q)

theorem drop_runs (d q : ℕ) (σ : Store) :
    Runs (dropDigits (2*d) q) (raised d q σ) q σ := by
  induction q with
  | zero => simp [raised,dropDigits]; exact Runs.skip
  | succ q ih =>
    have h : Runs (.pop (2*d)) (raised d (q+1) σ) 1 (raised d q σ) := by
      apply Runs.pop.congr
      simp [raised,List.replicate_succ]
    exact (h.seq ih).mono (by omega)

theorem raised_write (m J d q i : ℕ) (bs : List Bool) (σ : Store) :
    update (raised d q σ) (slot m J d i) bs =
      raised d q (update σ (slot m J d i) bs) := by
  have hn : 2*d ≠ slot m J d i := by have := high m J d i; omega
  unfold raised
  rw [update_of_ne hn,update_comm hn.symm]

theorem live_scaled (H q : ℕ) (hp : PrefixState W j p u σ) (hr : Ready W y j t p σ)
    (v : Bool) (I : Finset (Fin m)) :
    Live ⟨y,(fun r => if h : r < F.dim then edge W j t p u (⟨r,h⟩,v) else 0),I,j.val,p+q⟩
      G.count F.dim v (raised F.dim q (multFrame H W j t p u σ)) := by
  have keep (r : ℕ) (h : r ≠ slot m G.count F.dim 1)
      (he : ∀ x : Fin F.dim × Bool, r ≠ edgeSlot m G.count x) :
      multFrame H W j t p u σ r = σ r := by
    unfold multFrame
    rw [update_of_ne h]
    exact placed_out _ _ _ _ _ _ fun x _ => he x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold raised
    rw [update_of_ne (by unfold bank; have := high m G.count F.dim (4+2*F.dim+i); omega),keep (bank m G.count F.dim i) ((inj _ _ _).ne (by omega)) (fun x => (inj _ _ _).ne (by
      obtain ⟨k,b⟩ := x
      cases b <;> simp <;> omega))]
    exact hr.2.1 _
  · have ha (i : ℕ) : Setup.base G.count F.dim ≠ slot m G.count F.dim i := by
      unfold slot Setup.cell Setup.work; omega
    unfold raised
    rw [update_of_ne (by unfold Setup.base; omega),keep _ (ha _) (fun _ => ha _)]
    exact hr.1.label
  · unfold raised
    rw [update_self,List.length_append,List.length_replicate,keep _ (by have := high m G.count F.dim 1; omega)
      (fun x => (show 2*F.dim < edgeSlot m G.count x from
        lt_trans (by omega : 2*F.dim < 2*F.dim+2) (high _ _ _ _)).ne),
      hp.2.2.1,List.length_reverse,Decision.extract_length _ hp.1.symm,
      Decision.decisionSchedule_count_none,add_comm]
  · intro i
    have ha (k : ℕ) : Setup.cell G.count F.dim i.val ≠ slot m G.count F.dim k := by
      unfold slot Setup.cell Setup.work; omega
    unfold raised
    rw [update_of_ne (by unfold Setup.cell Setup.work Setup.base; omega),keep _ (ha _) (fun _ => ha _)]
    exact hr.1.mode i
  · intro i
    unfold raised multFrame
    rw [update_of_ne (by unfold edgeSlot slot Setup.cell Setup.work Setup.base; omega),update_of_ne (show edgeSlot m G.count (i,v) ≠ slot m G.count F.dim 1 from (inj _ _ _).ne (by omega)),edgeFrame_get]
    simp [i.isLt]
  · have hd : dest v < 4 ∧ dest v ≠ 1 := by cases v <;> decide
    unfold raised
    rw [update_of_ne (by have := high m G.count F.dim (dest v); omega),keep _ ((inj _ _ _).ne hd.2) (fun x => (inj _ _ _).ne (by omega))]
    exact hr.2.1 _

theorem comparison_budget (m M K : ℕ) :
    ∃ C : Budget, ∀ (d J r n : ℕ), d ≤ m → J ≤ M → 1 ≤ n → r ≤ n →
      ((3*d + 4 + Stage.totalFor K d J r : ℕ) : ℝ) ≤ C.soft n := by
  obtain ⟨D, hD⟩ := WidthCost.soft_linear cmpBudget 1 (M + 10)
  let H := (m+2)*(3*K+30)
  let E := Budget.unit.scale (3 * (m : ℝ) + 4 + H * ((M : ℝ)+12)) (by positivity)
  have hh : (0 : ℝ) < H := by unfold H; positivity
  refine ⟨(D.scale H hh).join E, fun d J r n hd hj hn hr => ?_⟩
  have he : r + J + 9 ≤ (M + 10) * n + 2 := by
    nlinarith [Nat.mul_le_mul_left M hn]
  have hs := hD n hn
  simp only [Nat.cast_one, one_mul] at hs
  have hb := (cmpBudget.soft_mono he).trans hs
  have hu : (cmpCost J r : ℝ) < cmpBudget.soft (r + J + 9) + 1 :=
    Nat.ceil_lt_add_one (cmpBudget.soft_nonneg _)
  have hstage : Stage.totalFor K d J r ≤ H * (r + J + 10 + cmpCost J r) := by
    rw [Stage.totalFor, ← Nat.succ_mul]
    unfold H
    rw [mul_assoc]
    exact Nat.mul_le_mul (by omega) (Stage.chargeFor_le _ _ _ _)
  have hsmall : 3*d + 4 + H*(r+J+11) ≤ (3*m+4+H*(M+12))*n := by
    rw [add_mul, mul_assoc H]
    exact Nat.add_le_add (by nlinarith) (Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left M hn]))
  have hsmall' : (3*(d:ℝ) + 4 + H*(r+J+11)) ≤
      (3*(m:ℝ)+4+H*((M:ℝ)+12))*n := by exact_mod_cast hsmall
  have hcast : (Stage.totalFor K d J r : ℝ) ≤ H*((r:ℝ)+J+10+cmpCost J r) := by exact_mod_cast hstage
  refine le_trans ?_ (Budget.soft_add_le _ _ n)
  unfold E
  rw [Budget.soft_scale, Budget.soft_scale, Budget.soft_unit]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (hu.le.trans (add_le_add_left hb 1)) hh.le]

noncomputable def pairCmd (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
    (J d q : ℕ) :=
  pushList (2*d) (List.replicate q false) ;;
  call T w I J d true ;; call T w I J d false ;; dropDigits (2*d) q

theorem pair_runs (T : FanFamily A) (w : RatWeights m) (F : Face A b)
    (hy : IsMode A w.toReal b y) (r q H : ℕ)
    (j : Fin (T.fan F).count) (t : Point F.dim) (hp : 1 ≤ p)
    (hs : PrefixState (short (T.widths w.toReal F y) r) j p u σ)
    (hr : Ready (short (T.widths w.toReal F y) r) y j t p σ) :
    let W := T.widths w.toReal F y
    let V := short W r
    let l := Decision.boxLow V j t p (Decision.decodePref V j p u)
    let h := Decision.boxHigh V j t p (Decision.decodePref V j p u)
    let μ := (T.fan F).multiplicity ((T.fan F).displacement j l)
    let cl : Corner W := ⟨j,l,p+q,by omega⟩
    let ch : Corner W := ⟨j,h,p+q,by omega⟩
    let O := actual T w F hy
    ∃ lo hi : ℤ, (O ch).lo = (lo : ℚ) / 2 ^ Exp.gridPrec (p+q) ∧
      (O cl).hi = (hi : ℚ) / 2 ^ Exp.gridPrec (p+q) ∧
      Runs (pairCmd T w F.I (T.fan F).count F.dim q) (multFrame H V j t p u σ)
        (q + ((O ch).steps + ((O cl).steps + q)))
        (edgeFrame V j t p u (graft (slot m (T.fan F).count F.dim) (args (μ*H) lo hi) σ)) := by
  intro W V l h μ cl ch O
  let qh : Corner.Query T w := ⟨b,F,y,hy,ch⟩
  let ql : Corner.Query T w := ⟨b,F,y,hy,cl⟩
  let ρ := multFrame H V j t p u σ
  have hh : Live qh.args (T.fan F).count F.dim true (raised F.dim q ρ) :=
    live_scaled H q hs hr true F.I
  have hl : Live ql.args (T.fan F).count F.dim false (raised F.dim q ρ) :=
    live_scaled H q hs hr false F.I
  refine ⟨qh.tick false,ql.tick true,qh.tick_value false,ql.tick_value true,?_⟩
  rw [mult_output H hr]
  have hpush := pushList_runs (2*F.dim) (List.replicate q false) ρ
  rw [List.length_replicate] at hpush
  refine hpush.seq ((call_runs qh true hh).seq ((call_runs ql false (second hl _)).seq ?_))
  change Runs _ (update (update (raised F.dim q ρ) (slot m (T.fan F).count F.dim 2)
    (intBits (qh.tick false))) (slot m (T.fan F).count F.dim 3) (intBits (ql.tick true))) q _
  rw [raised_write,raised_write]
  exact drop_runs _ _ _

def limitM (T : FanFamily A) (π : Head.Params) :=
  T.labels * 2^(π.P+1) + (π.P+1)

def overhead (T : FanFamily A) (π : Head.Params) :=
  42 * 2^π.r₀ * (1+m) + limitM T π + 2*(π.P+1) + 1

/-- Each endpoint pays for one edge pass. The two charges together cover the table, precision changes and comparison. -/
noncomputable def oracle (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y)) :=
  let v := baseOracle T w π F hy c
  {v with steps := v.steps + overhead T π * (inputLength b + (c.p+c.K+2)) +
    probeCost (limitM T π) c.p}

theorem oracle_spec (T : FanFamily A) (w : RatWeights m) (π : Head.Params) :
    ∃ (deg : ℕ) (B : Budget), ∀ {b : RHS s} (F : Face A b) {y : Point m}
      (hy : IsMode A w.toReal b y) (c : Corner (T.widths w.toReal F y)),
      CornerSpec w.toReal y B deg c (oracle T w π F hy c) := by
  obtain ⟨d,B,hs⟩ := baseOracle_spec T w π
  obtain ⟨C,hC⟩ := comparison_budget m (limitM T π) cap
  let D := Budget.unit.scale (overhead T π) (by unfold overhead; positivity)
  refine ⟨d,(B.join D).join C,?_⟩
  intro b F y hy c
  obtain ⟨a,e,f,g,h,i,ht⟩ := hs F hy c
  refine ⟨a,e,f,g,h,i,?_⟩
  let v := c.p+c.K+2
  let n := inputLength b + v
  have hv : (1 : ℝ) ≤ (v : ℝ)^d := one_le_pow₀ (by unfold v; norm_cast; omega)
  have hc := hC 0 (limitM T π) c.p n (by omega) le_rfl (by unfold n v; omega) (by unfold n v; omega)
  have he : (probeCost (limitM T π) c.p : ℝ) ≤ C.soft n := by
    refine le_trans ?_ hc
    exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  change (((baseOracle T w π F hy c).steps + overhead T π * n +
    probeCost (limitM T π) c.p : ℕ) : ℝ) ≤ (v:ℝ)^d * ((B.join D).join C).soft n
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Budget.soft_add_le _ _ n) (by positivity))
  rw [mul_add]
  refine add_le_add ?_ (he.trans (le_mul_of_one_le_left (C.soft_nonneg n) hv))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Budget.soft_add_le _ _ n) (by positivity))
  rw [mul_add]
  refine add_le_add ht ?_
  unfold D
  rw [Budget.soft_scale,Budget.soft_unit]
  exact le_mul_of_one_le_left (by positivity) hv

theorem probe_mono (J : ℕ) {p k : ℕ} (h : p ≤ k) : probeCost J p ≤ probeCost J k := by
  have he : cmpCost J p ≤ cmpCost J k :=
    Nat.ceil_mono (cmpBudget.soft_mono (by omega : p + J + 9 ≤ k + J + 9))
  unfold probeCost chargeFor
  gcongr

theorem covers (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) (hy : IsMode A w.toReal b y) (r q H : ℕ)
    (hr : r ≤ π.r₀) (hq : q ≤ π.P+1) (hH : H ≤ 2^q)
    (c : Corner (T.widths w.toReal F y)) (t : Point F.dim)
    (hk : (short (T.widths w.toReal F y) r).block c.j c.k = ∑ i, t i) :
    let J := (T.fan F).count
    let V := short (T.widths w.toReal F y) r
    (actual T w F hy c).steps + edgeTime V c.j t + multTime H J F.dim +
      2*q + probeCost (limitM T π) c.p ≤ (oracle T w π F hy c).steps := by
  intro J V
  have hj : J ≤ T.labels := T.labels_le F
  have hd := F.dim_le
  have hb := block_le (T.widths w.toReal F y) r c.j c.k
  rw [hk] at hb
  have ht : ∑ i, t i ≤ 2^π.r₀ * (c.K + m) :=
    hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.add_le_add_left hd _))
  have he : edgeTime V c.j t ≤ edgeTime (T.widths w.toReal F y) c.j t := by
    apply Finset.sum_le_sum
    intro i _
    simp only [V,short]
    omega
  have hu := he.trans (edgeTime_le T F hy c.j t)
  have hm := Nat.mul_le_mul_right (Ray.multExp T.entry + inputLength b + 2) hd
  have hmul : J * H ≤ limitM T π :=
    (Nat.mul_le_mul hj (hH.trans (Nat.pow_le_pow_right (by decide) hq))).trans (Nat.le_add_right _ _)
  let n := inputLength b + (c.p+c.K+2)
  have hn : 1 ≤ n := by unfold n; omega
  have hK : c.K + m ≤ (1+m)*n := by
    rw [add_mul,one_mul]
    have := Nat.mul_le_mul_left m hn
    unfold n at *
    omega
  have hex : 42 * (∑ i, t i) + limitM T π + 2*q ≤ overhead T π * n := by
    unfold overhead
    rw [add_mul,add_mul,add_mul,mul_assoc (42*_),mul_assoc 42]
    have := Nat.mul_le_mul_left 42 (ht.trans (Nat.mul_le_mul_left _ hK))
    have := Nat.mul_le_mul_left (limitM T π) hn
    have := Nat.mul_le_mul_left (2*(π.P+1)) hn
    omega
  change _ ≤ (actual T w F hy c).steps + allowance T (inputLength b) c.K +
    overhead T π * n + probeCost (limitM T π) c.p
  unfold allowance multiplicityTime multTime
  omega

theorem oracle_values (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (c : Corner (T.widths w.toReal F y)) :
    (oracle T w π F hy c).lo = (Corner.programOracle T w F hy c).lo ∧
    (oracle T w π F hy c).hi = (Corner.programOracle T w F hy c).hi := ⟨rfl,rfl⟩

noncomputable def ordinary (T : FanFamily A) (w : RatWeights m) (F : Face A b) (q H : ℕ) :=
  let J := (T.fan F).count
  coreCmd m J F.dim (multCmd H (T.fan F) ;; pairCmd T w F.I J F.dim q ;;
    eraseEdges m J (edgeList F.dim)) ;; evaluate m J F.dim

theorem sum_cost {a b c d e f g h i : ℕ}
    (hl : a + c + d + 2*e + f ≤ g) (hh : b + c + d + 2*e + f ≤ h)
    (hf : i ≤ f) :
    (c + (d + ((e + (b + (a + e))) + c))) + i ≤ g + h := by omega

set_option maxHeartbeats 1600000 in
theorem ordinary_runs (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) (hy : IsMode A w.toReal b y) (r q H : ℕ)
    (hr : r ≤ π.r₀) (hq : q ≤ π.P+1) (hpos : 0 < H) (hH : H ≤ 2^q)
    (j : Fin (T.fan F).count) (t : Point F.dim) (hp : 1 ≤ p)
    (hs : PrefixState (short (T.widths w.toReal F y) r) j p u σ)
    (hy' : Ready (short (T.widths w.toReal F y) r) y j t p σ)
    (hx : ¬∃ i, hit (short (T.widths w.toReal F y) r) j t p u i) :
    let O := scaled (oracle T w π F hy) r q H
    Runs (ordinary T w F q H) σ (Decision.stepsOfWord O j t p hp u)
      (reported σ (2*F.dim+1) (2*F.dim+2) (Decision.stageOfWord O j t p hp u)) := by
  classical
  intro O
  let W := T.widths w.toReal F y
  let V := short W r
  let l := Decision.boxLow V j t p (Decision.decodePref V j p u)
  let h := Decision.boxHigh V j t p (Decision.decodePref V j p u)
  let μ := (T.fan F).multiplicity ((T.fan F).displacement j l)
  let cl : Corner W := ⟨j,l,p+q,by omega⟩
  let ch : Corner W := ⟨j,h,p+q,by omega⟩
  let M := limitM T π
  have hn : ¬∃ i, l i = 0 ∧ 0 < h i := hx
  have hu : Decision.bitsAt V j p ≤ u.length := hs.1.symm.le
  have hkl : V.block j l = ∑ i, t i := by
    unfold l
    rw [← boxAddress_low V j t p u hu]
    exact Widths.block_low _
  have hkh : V.block j h = ∑ i, t i := by
    unfold h
    rw [← boxAddress_high V j t p u hu]
    exact Widths.block_high _
  have hlc := covers T w π F hy r q H hr hq hH cl t hkl
  have hhc := covers T w π F hy r q H hr hq hH ch t hkh
  obtain ⟨lo,hi,hlo,hhi,he⟩ := pair_runs T w F hy r q H j t hp hs hy'
  change (actual T w F hy ch).lo = _ at hlo
  change (actual T w F hy cl).hi = _ at hhi
  obtain ⟨deg,B,hb⟩ := baseOracle_spec T w π
  have hle (c : Corner W) : (actual T w F hy c).lo ≤ (actual T w F hy c).hi := by
    change (baseOracle T w π F hy c).lo ≤ (baseOracle T w π F hy c).hi
    exact_mod_cast (hb F hy c).2.1.trans (hb F hy c).2.2.1
  have hm : μ ≤ (T.fan F).count := by
    unfold μ Fan.multiplicity
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hj : μ*H ≤ M :=
    (Nat.mul_le_mul (hm.trans (T.labels_le F))
      (hH.trans (Nat.pow_le_pow_right (by decide) hq))).trans (Nat.le_add_right _ _)
  have hμ : 0 < μ*H := Nat.mul_pos
    ((T.fan F).multiplicity_pos _ ((T.fan F).displacement_kernel j l)) hpos
  have hqM : q ≤ M := hq.trans (Nat.le_add_left _ _)
  have hl : len lo ≤ p+M+8 := by
    apply le_trans (grid_len (p+q) lo _ _) (by omega)
    · rw [← hlo]; exact (hb F hy ch).1
    · rw [← hlo]; exact (hle ch).trans (hb F hy ch).2.2.2.1
  have hh : len hi ≤ p+M+8 := by
    apply le_trans (grid_len (p+q) hi _ _) (by omega)
    · rw [← hhi]; exact (hb F hy cl).1.trans (hle cl)
    · rw [← hhi]; exact (hb F hy cl).2.2.2.1
  have hlen : (σ (2*F.dim)).length = p := by
    rw [hs.2.2.1,List.length_reverse,Decision.extract_length _ hs.1.symm,
      Decision.decisionSchedule_count_none]
  have hval : Decision.bitsToNat (σ (2*F.dim)).reverse = Decision.decodeU V j p u := by
    rw [hs.2.2.1,List.reverse_reverse,Decision.decodeU,← hs.1,List.take_length]
  have hc := large_eval (f := Decision.stageOfWord O j t p hp u)
    hy'.2.1 hy'.2.2.1 hy'.2.2.2 hlen hμ hj hl hh (by
      rw [hval]
      apply congrArg (Decision.stageDecision _ _)
      change _ = Decision.boxInterval O j p hp l h
      rw [Decision.boxInterval,ite_eq_right hn]
      let a := (H : ℚ) / 2^q
      change _ = ((actual T w F hy ch).lo / a / μ, (actual T w F hy cl).hi / a / μ)
      rw [hlo,hhi]
      exact Prod.ext (scaled_grid p q H μ lo).symm (scaled_grid p q H μ hi).symm)
  have hw := (all_edges_runs hs hy').seq ((multRuns H (u := u) (T.pattern F) hy').seq
    (he.seq (eraseFrame_runs hs t (μ*H) lo hi)))
  refine (hw.seq hc).mono ?_
  change _ ≤ Decision.boxSteps O j p hp l h
  rw [Decision.boxSteps,ite_eq_right hn]
  exact sum_cost hlc hhc (probe_mono M (Nat.le_add_right p q))

/-- Crossings use the original wide interval and need no corner charges. -/
noncomputable def faceCmd (T : FanFamily A) (w : RatWeights m) (F : Face A b) (q H : ℕ) :=
  let J := (T.fan F).count
  scan m J (wide m J F.dim ;; evaluate m J F.dim)
    (ordinary T w F q H) (List.finRange F.dim)

theorem face_runs (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) (hy : IsMode A w.toReal b y) (r q H : ℕ)
    (hr : r ≤ π.r₀) (hq : q ≤ π.P+1) (hpos : 0 < H) (hH : H ≤ 2^q)
    (j : Fin (T.fan F).count) (t : Point F.dim) (hp : 1 ≤ p)
    (hs : PrefixState (short (T.widths w.toReal F y) r) j p u σ)
    (hy' : Ready (short (T.widths w.toReal F y) r) y j t p σ) :
    let O := scaled (oracle T w π F hy) r q H
    Runs (faceCmd T w F q H) σ
      (Decision.stepsOfWord O j t p hp u + total F.dim (T.fan F).count p)
      (reported σ (2*F.dim+1) (2*F.dim+2) (Decision.stageOfWord O j t p hp u)) := by
  classical
  intro O
  let V := short (T.widths w.toReal F y) r
  let J := (T.fan F).count
  let f := Decision.stageOfWord O j t p hp u
  let n := Decision.stepsOfWord O j t p hp u
  have hb := scan_budget F.dim J p
  have he : (∃ i ∈ List.finRange F.dim, hit V j t p u i) ↔ ∃ i, hit V j t p u i := by simp
  unfold faceCmd
  refine (scan_runs hs hy' (List.finRange F.dim) (T := n + probeCost J p + probeCost J p)
    (yes := wide m J F.dim ;; evaluate m J F.dim) (no := ordinary T w F q H)
    (τ := reported σ (2*F.dim+1) (2*F.dim+2) f) ?_ ?_).mono ?_
  · intro hx
    have hlen : (σ (2*F.dim)).length = p := by
      rw [hs.2.2.1,List.length_reverse,Decision.extract_length _ hs.1.symm,
        Decision.decisionSchedule_count_none]
    have hval : Decision.bitsToNat (σ (2*F.dim)).reverse = Decision.decodeU V j p u := by
      rw [hs.2.2.1,List.reverse_reverse,Decision.decodeU,← hs.1,List.take_length]
    have hw := wide_runs hy'.2.1 hlen
    have hc := evaluate_runs (f := f) (lo := 0) (hi := (2:ℤ)^Exp.gridPrec p)
      hy'.2.1 hy'.2.2.1 hy'.2.2.2 hlen (by decide : 0 < 1) (Nat.succ_le_of_lt
        (lt_of_le_of_lt (Nat.zero_le _) j.isLt)) (by simp [len])
      (by rw [Expr.len_pow,Exp.gridPrec]) (by
        unfold f Decision.stageOfWord
        dsimp only
        rw [hval,Decision.boxInterval]
        split
        · simp [V]
        · rename_i hn
          exact False.elim (hn (he.mp hx)))
    have haux (K T : ℕ) : 12*p+16 ≤ chargeFor K J p T := by unfold chargeFor; omega
    have hl : 12*p+16 ≤ probeCost J p := haux _ _
    exact (hw.seq hc).mono (Nat.add_le_add_right (hl.trans (Nat.le_add_left _ _)) _)
  · intro hx
    exact (ordinary_runs T w π F hy r q H hr hq hpos hH j t hp hs hy'
      (fun h => hx (he.mpr h))).mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · rw [List.length_finRange]
    change F.dim*(20*p+27) + (n + probeCost J p + probeCost J p) ≤
      n + ((F.dim+1)*probeCost J p + probeCost J p)
    omega

theorem face_probe (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) (hy : IsMode A w.toReal b y) (r q H : ℕ)
    (hr : r ≤ π.r₀) (hq : q ≤ π.P+1) (hpos : 0 < H) (hH : H ≤ 2^q)
    (j : Fin (T.fan F).count) (t : Point F.dim) :
    ProbeRuns (scaled (oracle T w π F hy) r q H) j t (faceCmd T w F q H)
      (Ready (short (T.widths w.toReal F y) r) y j t) := by
  intro k u v σ ρ n hpre hready hv he
  obtain ⟨ρ',n',he',_,hp⟩ := hpre.step v hv
  obtain rfl := (he.unique he' (w := []) (w' := []) rfl).2.2.2
  have hready' := ready_read hready he
  exact ⟨_,face_runs T w π F hy r q H hr hq hpos hH j t (Nat.succ_pos k) hp hready',
    reported_spec hp hready' _⟩

theorem same_faceCmd (q H : ℕ) (T : FanFamily A) (w : RatWeights m) {b' : RHS s}
    (F : Face A b) (F' : Face A b') (h : F.I = F'.I) :
    faceCmd T w F q H = faceCmd T w F' q H := by
  have ht : multCmd H (T.fan F) = multCmd H (T.fan F') := by
    rw [T.same F F' h]
    generalize T.fan F = G
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    unfold multCmd
    congr 2
    apply List.map_congr_left
    intro j _
    let F₀ : Face A b := ⟨I,e,a⟩
    let F₁ : Face A b' := ⟨I,e',a'⟩
    have eq (is : List (Fin F₀.dim)) (k : Point F₀.dim) :
        multPattern H G j is k = multPattern H (G.transport F₁ rfl) j is k := by
      induction is generalizing k with
      | nil => rfl
      | cons i is ih =>
        exact congrArg₂ (Stage.ifZero (Stage.edgeSlot m G.count (i,false)))
          (ih (update k i 0)) (ih (update k i 1))
    exact eq _ _
  have hp : faceCmd T w F q H = faceCmd T w F' q H := by
    unfold faceCmd ordinary
    rw [ht,T.same F F' h]
    obtain ⟨I,e,a⟩ := F
    obtain ⟨I',e',a'⟩ := F'
    obtain rfl : I = I' := h
    rfl
  exact hp

/-- The prepared widths already encode r. Only q and H affect the instructions. -/
noncomputable def bySupport (T : FanFamily A) (w : RatWeights m) (I : Finset (Fin m))
    (_r q H : ℕ) : Cmd := by
  classical
  exact if h : ∃ (b : RHS s) (F : Face A b), F.I = I then
    faceCmd T w h.choose_spec.choose q H else .skip

theorem probe_exists (T : FanFamily A) (w : RatWeights m) (π : Head.Params) :
    ∃ P : Finset (Fin m) → ℕ → ℕ → ℕ → Cmd,
      ∀ {b : RHS s} (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
        (r q h : ℕ), r ≤ π.r₀ → q ≤ π.P + 1 → 0 < h → h ≤ 2 ^ q →
      ∀ (j : Fin (T.fan F).count) (t : Point F.dim),
        Sampler.ProbeRuns (scaled (oracle T w π F hy) r q h) j t (P F.I r q h)
          (Sampler.Stage.Ready (short (T.widths w.toReal F y) r) y j t) := by
  classical
  refine ⟨bySupport T w,?_⟩
  intro b F y hy r q H hr hq hpos hH j t
  have h : ∃ (b' : RHS s) (F' : Face A b'), F'.I = F.I := ⟨b,F,rfl⟩
  rw [bySupport,dite_eq_left h,same_faceCmd q H T w _ F h.choose_spec.choose_spec]
  exact face_probe T w π F hy r q H hr hq hpos hH j t

theorem tail_runs (T : FanFamily A) (w : RatWeights m) (π : Head.Params)
    (F : Face A b) {y : Point m} (hy : IsMode A w.toReal b y)
    (j : Fin (T.fan F).count) (t : Point F.dim) :
    ProbeRuns (oracle T w π F hy) j t (tailCmd T w F.I)
      (Ready (T.widths w.toReal F y) y j t) := by
  classical
  intro k u v σ ρ n hp hr hv he
  obtain ⟨τ,ht,hs⟩ := base_tail_runs T w π F hy j t k u v σ ρ n hp hr hv he
  refine ⟨τ,ht.mono (Nat.add_le_add_right ?_ _),hs⟩
  unfold Decision.stepsOfWord Decision.boxSteps
  dsimp only
  split
  · exact le_rfl
  · exact Nat.add_le_add ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end EntropyFiber.RefinedStage
