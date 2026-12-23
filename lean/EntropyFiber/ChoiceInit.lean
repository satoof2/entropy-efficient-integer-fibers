module
public import EntropyFiber.ChoiceTest
@[expose] public section
namespace EntropyFiber.Choice
open Cmd Division
variable {J : ℕ} (W : Fin J → ℕ)

/-- The only variable data in the input store are the J signed weights.
Slots 3,4 start at +1; slots 5 through 5+2J-1 start at -1. -/
def baseReg (J : ℕ) := 5+2*J
def scratch (J : ℕ) := baseReg J + J
def seed (r : ℕ) : ℤ := if r < 5 then 1 else -1
def negative (r : ℕ) := decide (r = 4)
def used (r : ℕ) (j : Fin J) : Bool :=
  if r < 5 then decide (r = 4)
  else if (r-5)%2 = 0 then decide (j.val < (r-5)/2)
  else decide ((r-5)/2+1 ≤ j.val)

def amount (r : ℕ) (js : List (Fin J)) : ℕ :=
  (js.map fun j => if used r j then W j else 0).sum

def accum (r : ℕ) (js : List (Fin J)) : ℤ :=
  if negative r then seed r - 2*amount W r js else seed r + 2*amount W r js

theorem sum_all (f : Fin J → ℕ) :
    ((List.finRange J).map f).sum = ∑ j, f j := by
  rw [← List.sum_toFinset _ (List.nodup_finRange J)]
  rw [show (List.finRange J).toFinset = Finset.univ by ext; simp]

theorem accum_full (r : ℕ) (hr : 3 ≤ r) :
    accum W r (List.finRange J) =
      if r < 5 then offsetVal W r else gap W 0 0 (r-5) := by
  unfold accum amount
  rw [sum_all]
  by_cases h : r < 5
  · have : r = 3 ∨ r = 4 := by omega
    rcases this with rfl | rfl <;> simp [used, seed, negative, offsetVal, total]
  simp only [h, ite_false, negative, show r ≠ 4 by omega, decide_false, Bool.false_eq_true,
    seed, gap, pow_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul, zero_add]
  by_cases p : (r-5)%2 = 0
  · simp [used, h, p, cum]; ring
  have eq : (∑ j : Fin J, if (r-5)/2+1 ≤ j.val then W j else 0) + cum W ((r-5)/2+1) = total W := by
    unfold cum total
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> split <;> omega
  simp only [used, h, p, ite_false, decide_eq_true_eq]
  omega

def addSlot (minus : Bool) (r j d : ℕ) : Cmd :=
  wordCall (Multiply.Stack.arithCmd minus) r j d ;;
  clear r ;; copy d r (d+1) ;; clear d

theorem addSlot_runs (σ : Store) (minus : Bool) {r j d L : ℕ} (hr : r < d) (hj : j < d)
    {x y : ℤ} (hx : σ r = intBits x) (hy : σ j = intBits y)
    (hz : ∀ t, d ≤ t → σ t = [])
    (h₁ : (intBits x).length ≤ L) (h₂ : (intBits y).length ≤ L)
    (h₃ : (intBits (if minus then x-y else x+y)).length ≤ L) :
    Runs (addSlot minus r j d) σ (500*L+250)
      (Function.update σ r (intBits (if minus then x-y else x+y))) := by
  let z := if minus then x-y else x+y
  let τ := Function.update σ d (intBits z)
  let κ := Function.update τ r []
  let μ := Function.update κ r (κ d ++ κ r)
  have a := arith_call minus x y σ r j d hr hj hx hy hz
  have b := clear_runs r τ
  have c := copy_runs (a := d) (b := r) (t := d+1) (by omega) (by omega) (by omega) κ
    (by simp [κ, τ, Function.update_of_ne (show d+1 ≠ r by omega), hz])
  have f := clear_runs d μ
  have eq : Function.update μ d [] = Function.update σ r (intBits z) := by
    funext i
    by_cases h : i = d
    · subst i; simp [Function.update, hz, show d ≠ r by omega]
    simp [μ, κ, τ, Function.update, h, show d ≠ r by omega]
  change Runs _ _ _ (Function.update σ r (intBits z))
  rw [← eq]
  refine (a.seq (b.seq (c.seq f))).mono ?_
  simp [argLength, μ, κ, τ, Function.update, hx, show d ≠ r by omega, show r ≠ d by omega, z]
  omega

def loadSlot (r : ℕ) : List (Fin J) → Cmd
  | [] => .skip
  | j::js =>
    let add := addSlot (negative r) r (baseReg J+j.val) (scratch J)
    loadSlot r js ;; if used r j then add ;; add else .skip

def ready (σ : Store) : Prop :=
  (∀ j : Fin J, σ (baseReg J+j.val) = intBits (W j)) ∧ (∀ i, scratch J ≤ i → σ i = [])

theorem small {z : ℤ} (h : z.natAbs ≤ 4*total W+2) :
    (intBits z).length ≤ width W 0 := within_width W (by simpa using h)

theorem loadSlot_runs (σ : Store) (hσ : ready W σ) (r : ℕ) (hr : r < baseReg J)
    (hseed : σ r = intBits (seed r)) (js : List (Fin J)) (bound : amount W r js ≤ total W) :
    Runs (loadSlot r js) σ (js.length * (2*(500*width W 0+250)))
      (Function.update σ r (intBits (accum W r js))) := by
  induction js with
  | nil =>
    have h : accum W r [] = seed r := by simp [accum, amount]
    rw [List.length_nil, zero_mul, h, ← hseed, Function.update_eq_self]
    exact Runs.skip
  | cons j js ih =>
    have eq : amount W r (j::js) = (if used r j then W j else 0) + amount W r js := by simp [amount]
    rw [eq] at bound
    rw [loadSlot, List.length_cons, Nat.succ_mul js.length]
    apply Runs.seq (ih (by omega))
    cases e : used r j with
    | false =>
      have he : accum W r (j::js) = accum W r js := by simp [accum, eq, e]
      rw [he, ite_eq_right_of_eq_false _ _ (by simp)]
      exact Runs.skip.mono (by omega)
    | true =>
      simp only [ite_true] at ⊢
      simp only [e, ite_true] at bound eq
      let x := accum W r js
      let y : ℤ := W j
      let z := if negative r then x-y else x+y
      have last : (if negative r then z-y else z+y) = accum W r (j::js) := by
        unfold z x y accum
        rw [eq]
        cases negative r <;> simp <;> ring
      have sz : (intBits x).length ≤ width W 0 ∧ (intBits y).length ≤ width W 0 ∧
          (intBits z).length ≤ width W 0 ∧ (intBits (accum W r (j::js))).length ≤ width W 0 := by
        unfold z x y accum
        rw [eq]
        unfold seed negative
        refine ⟨small W ?_, small W ?_, small W ?_, small W ?_⟩ <;> (try split_ifs) <;> omega
      have step (v : ℤ) (hv : (intBits v).length ≤ width W 0)
          (hw : (intBits (if negative r then v-y else v+y)).length ≤ width W 0) :
          Runs (addSlot (negative r) r (baseReg J+j.val) (scratch J))
            (Function.update σ r (intBits v)) (500*width W 0+250)
            (Function.update σ r (intBits (if negative r then v-y else v+y))) := by
        have lt : baseReg J+j.val < scratch J := by unfold scratch; omega
        have s := addSlot_runs (Function.update σ r (intBits v)) (negative r)
          (r := r) (j := baseReg J+j.val) (d := scratch J) (x := v) (y := y)
          (by omega) lt (by simp) (by rw [Function.update_of_ne (by omega), hσ.1])
          (by intro i hi; rw [Function.update_of_ne (by omega), hσ.2 i hi]) hv sz.2.1 hw
        simpa using s
      rw [two_mul, ← last]
      exact (step x sz.1 sz.2.2.1).seq (step z sz.2.2.1 (last ▸ sz.2.2.2))


def raw : Store := fun r =>
  if r < 3 then (if r = 1 then [true] else [])
  else if r < baseReg J then intBits (seed r)
  else if h : r-baseReg J < J then intBits (W ⟨r-baseReg J,h⟩) else []

def partialStore (k : ℕ) : Store := fun r =>
  if r < k then frame W (gap W 0 0) r else raw W r

def setup (J : ℕ) : ℕ → Cmd
  | 0 => .skip
  | k+1 => setup J k ;; if k < 3 then .skip else
      if k < baseReg J then loadSlot k (List.finRange J) else .clear k

def slotCost := J * (2*(500*width W 0+250)) + (2*width W 0+1)

theorem raw_weight (j : Fin J) : raw W (baseReg J+j.val) = intBits (W j) := by
  have hb : 5 ≤ baseReg J := by unfold baseReg; omega
  simp [raw, show ¬baseReg J+j.val < 3 by omega, j.isLt]

theorem raw_empty (r : ℕ) (h : scratch J ≤ r) : raw W r = [] := by
  unfold scratch baseReg at h
  simp [raw, baseReg, show ¬r < 3 by omega, show ¬r < 5+2*J by omega,
    show ¬r-(5+2*J) < J by omega]

theorem setup_runs (k : ℕ) (hk : k ≤ scratch J) :
    Runs (setup J k) (raw W) (k*slotCost W) (partialStore W k) := by
  induction k with
  | zero =>
    rw [zero_mul, show partialStore W 0 = raw W by funext i; simp [partialStore]]
    exact Runs.skip
  | succ k ih =>
    rw [setup, Nat.succ_mul k]
    apply Runs.seq (ih (by omega))
    have eq : partialStore W (k+1) = Function.update (partialStore W k) k (frame W (gap W 0 0) k) := by
      funext i
      by_cases e : i = k
      · subst i; simp [partialStore]
      simp [partialStore, Function.update, e, show i < k+1 ↔ i < k by omega]
    rw [eq]
    by_cases h : k < 3
    · have e : frame W (gap W 0 0) k = partialStore W k k := by simp [partialStore, raw, h, frame]
      rw [ite_eq_left h, e, Function.update_eq_self]
      exact Runs.skip.mono (by omega)
    rw [ite_eq_right h]
    have hb : 5 ≤ baseReg J := by unfold baseReg; omega
    by_cases l : k < baseReg J
    · have ready' : ready W (partialStore W k) := by
        constructor
        · intro j
          simp [partialStore, show ¬baseReg J+j.val < k by omega, raw_weight]
        · intro i hi
          simp [partialStore, show ¬i < k by omega, raw_empty W i hi]
      have b : amount W k (List.finRange J) ≤ total W := by
        rw [amount, sum_all, total]
        apply Finset.sum_le_sum
        intro i _
        split <;> simp
      have f : frame W (gap W 0 0) k = intBits (accum W k (List.finRange J)) := by
        rw [accum_full W k (by omega)]
        simp [frame, h, show k ≠ 1 by omega, show k < 5+2*J from l]
        split <;> rfl
      rw [ite_eq_left l, f]
      refine (loadSlot_runs W _ ready' k l (by simp [partialStore, raw, h, l]) _ b).mono ?_
      simp [slotCost]
    · have f : frame W (gap W 0 0) k = [] := by
        simp [frame, h, show k ≠ 1 by omega, show ¬k < 5 by omega, show ¬k < 5+2*J from l]
      rw [ite_eq_right l, f]
      apply (clear_runs k _).mono
      unfold scratch at hk
      let j : Fin J := ⟨k-baseReg J, by omega⟩
      have e : partialStore W k k = intBits (W j) := by
        simp only [partialStore, lt_self_iff_false, ite_false]
        convert raw_weight W j using 2
        dsimp [j]; omega
      have b : W j ≤ total W := Finset.single_le_sum (f := W) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have sz : (intBits (W j)).length ≤ width W 0 := small W (by omega)
      rw [e, slotCost]
      omega

def initCost := scratch J * slotCost W

theorem setup_exec : Runs (setup J (scratch J)) (raw W) (initCost W) (inputState W 0 0) := by
  have eq : partialStore W (scratch J) = inputState W 0 0 := by
    funext r
    rw [partialStore, inputState]
    split
    · rfl
    next h =>
      rw [raw_empty W r (by omega)]
      unfold scratch baseReg at h
      simp [frame, show r ≠ 1 by omega, show ¬r < 3 by omega, show ¬r < 5 by omega,
        show ¬r < 5+2*J by omega]
  rw [← eq]
  exact setup_runs W _ le_rfl

open scoped ENNReal
open MeasureTheory
variable (E : Code (Fin J))

/-- One fixed program for all vectors of J weights. -/
def chooseCmd := setup J (scratch J) ;; selector (labelTest E)
noncomputable def actual := Cmd.toRun (chooseCmd E) (raw W) E
def model := run W (loopCost (testCost W E))

theorem choose_exec {u : List Bool} {t : Trace (Fin J)} (h : (model W E).leaf u = some t) :
    ∃ v, (actual W E).leaf u = some v ∧ v.output = t.output ∧ v.proposals = 0 ∧
      v.steps ≤ initCost W + t.steps := by
  obtain ⟨m, hm, prep⟩ := setup_exec W
  obtain ⟨τ, n, he, ho, hn⟩ := selector_exec (labelTest_spec W E) h
  refine ⟨⟨t.output, m+n, 0⟩, Cmd.leaf_iff.mpr ⟨τ, ?_, ho⟩, rfl, rfl, Nat.add_le_add hm hn⟩
  exact prep.seq he

theorem choose_none (hS : 0 < total W) {u : List Bool} (hu : (model W E).leaf u = none) :
    (actual W E).leaf u = none := by
  cases e : (actual W E).leaf u with
  | none => rfl
  | some v =>
    have sub : cyl u ⊆ ((model W E).stops fun _ _ => True)ᶜ := by
      rintro ω hω ⟨w, t, ht, _, hw⟩
      obtain ⟨s, hs, _⟩ := choose_exec W E ht
      obtain ⟨rfl, _⟩ := (actual W E).leaf_unique e hs hω hw
      rw [hu] at ht
      contradiction
    have le := measure_mono (μ := bits) sub
    rw [bits_cyl, show bits ((model W E).stops fun _ _ => True)ᶜ = 0 from halts hS] at le
    exact absurd (le_antisymm le bot_le) (pow_ne_zero _ (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0))

theorem choose_mass (hS : 0 < total W) (P : List Bool → Fin J → Prop) :
    (actual W E).mass (fun u t => P u t.output) = (model W E).mass (fun u t => P u t.output) := by
  classical
  unfold Run.mass Run.weight
  apply tsum_congr
  intro u
  cases e : (model W E).leaf u with
  | none => rw [choose_none W E hS e]
  | some t =>
    obtain ⟨v, hv, ho, _⟩ := choose_exec W E e
    simp [hv, ho]

theorem choose_label (hS : 0 < total W) (j : Fin J) :
    (actual W E).mass (fun _ t => t.output = j) = (W j : ℝ≥0∞) / total W := by
  rw [choose_mass W E hS (fun _ y => y = j)]
  exact mass_label hS j

theorem choose_tail (hS : 0 < total W) (p : ℕ) :
    (actual W E).mass (fun u _ => p < u.length) ≤ min 1 (2 * (J : ℝ≥0∞) * 2⁻¹ ^ p) := by
  rw [choose_mass W E hS (fun u _ => p < u.length)]
  exact tail_min hS p

theorem choose_time (hS : 0 < total W) :
    (actual W E).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      initCost W + (factor W E : ℝ≥0∞) * timeConst J 1 := by
  have cmp : (actual W E).weight (fun _ t => (t.steps : ℝ≥0∞)) ≤
      (model W E).weight (fun _ t => 1 * (initCost W : ℝ≥0∞) + t.steps) := by
    unfold Run.weight
    apply tsum_le_tsum
    intro u
    dsimp only
    cases e : (model W E).leaf u with
    | none => simp [choose_none W E hS e]
    | some t =>
      obtain ⟨v, hv, _, _, hn⟩ := choose_exec W E e
      simp only [hv, Option.elim_some, one_mul]
      exact mul_le_mul_left (by exact_mod_cast hn) _
  rw [Run.weight_add, Run.weight_mul] at cmp
  refine cmp.trans (add_le_add ?_ ?_)
  · have h : (model W E).weight (fun _ _ => 1) ≤ 1 := by
      simpa [Run.mass] using (model W E).mass_le_one (fun _ _ => True)
    exact mul_le_of_le_one_left bot_le h
  · apply expected_time_poly hS
    intro q
    rw [pow_one]
    norm_cast
    unfold factor loopCost testCost prepCost width
    nlinarith [Nat.zero_le (q * J * len W), Nat.zero_le (q * J),
      Nat.zero_le (q * scanCost E (List.finRange J))]

end EntropyFiber.Choice
