module
public import EntropyFiber.ChoiceMachine
@[expose] public section
namespace EntropyFiber.Choice
open Cmd Division
variable {J : ℕ} (W : Fin J → ℕ)

/-- Twice the signed violation minus one, so equality is accepted by a sign test. -/
def gap (q a i : ℕ) : ℤ :=
  if i % 2 = 0 then
    2 * ((2:ℤ)^q * cum W (i/2) - (a:ℤ)*total W) - 1
  else
    2 * (((a:ℤ)+1)*total W - (2:ℤ)^q * cum W (i/2+1)) - 1

def offsetReg (b : Bool) (i : ℕ) := if i%2 = b.toNat then 3 else 4

def offsetVal (r : ℕ) : ℤ := if r = 3 then 1 else 1 - 2*(total W:ℤ)

theorem gap_next (q a i : ℕ) (b : Bool) :
    gap W (q+1) (2*a+b.toNat) i = 2*gap W q a i + offsetVal W (offsetReg b i) := by
  have h : i%2 = 0 ∨ i%2 = 1 := by omega
  rcases h with h | h <;> cases b <;>
    simp [gap, offsetReg, offsetVal, h, pow_succ] <;> ring

theorem gap_fits (q a : ℕ) (j : Fin J) :
    fits W q a j = true ↔ gap W q a (2*j.val) < 0 ∧ gap W q a (2*j.val+1) < 0 := by
  rw [fits_iff]
  simp only [gap, show 2*j.val%2 = 0 by omega, show (2*j.val+1)%2 = 1 by omega,
    show 2*j.val/2 = j.val by omega, show (2*j.val+1)/2 = j.val by omega, ite_true,
    one_ne_zero, ite_false]
  have l : 2^q*cum W j ≤ a*total W ↔ (2:ℤ)^q*cum W j ≤ (a:ℤ)*total W := by norm_cast
  have r : (a+1)*total W ≤ 2^q*cum W (j+1) ↔
      ((a:ℤ)+1)*total W ≤ (2:ℤ)^q*cum W (j+1) := by norm_cast
  rw [l, r]
  omega

def width (W : Fin J → ℕ) (q : ℕ) := q + len W + 6

theorem gap_bound {q a : ℕ} (ha : a < 2^q) (i : ℕ) :
    (gap W q a i).natAbs ≤ 2*(2^q*total W)+1 := by
  have h (k : ℕ) : (2:ℤ)^q*cum W k ≤ (2:ℤ)^q*total W := by
    exact_mod_cast Nat.mul_le_mul_left (2^q) (cum_le_total W k)
  have h' : ((a:ℤ)+1)*total W ≤ (2:ℤ)^q*total W := by
    exact_mod_cast Nat.mul_le_mul_right _ ha
  have z : (a:ℤ)*total W ≤ (2:ℤ)^q*total W := by
    exact_mod_cast Nat.mul_le_mul_right _ ha.le
  have e : -(2*((2:ℤ)^q*total W)+1) ≤ gap W q a i ∧
      gap W q a i ≤ 2*((2:ℤ)^q*total W)+1 := by
    unfold gap
    have := h (i/2)
    have := h (i/2+1)
    split <;> constructor <;> linarith [show 0 ≤ (2:ℤ)^q*cum W (i/2) by positivity,
      show 0 ≤ (2:ℤ)^q*cum W (i/2+1) by positivity, show 0 ≤ (a:ℤ)*total W by positivity,
      show 0 ≤ ((a:ℤ)+1)*total W by positivity]
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast
  exact abs_le.mpr e

theorem within_width {q : ℕ} {z : ℤ} (h : z.natAbs ≤ 4*(2^q*total W)+2) :
    (intBits z).length ≤ width W q := by
  have lt : 2^q*total W < 2^(q+len W) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)
  have sz : z.natAbs.size ≤ q+len W+3 := by
    rw [Nat.size_le, pow_add _ (q+len W)]
    omega
  rw [length_intBits, width]
  omega

/-- Replace register i with twice its value plus register j. Scratch starts at d. -/
def updateGap (i j d : ℕ) : Cmd :=
  wordCall (Multiply.Stack.arithCmd false) i i d ;;
  wordCall (Multiply.Stack.arithCmd false) d j (d+1) ;;
  clear i ;; copy (d+1) i (d+2) ;; clear d ;; clear (d+1)

theorem updateGap_runs (σ : Store) {i j d L : ℕ} (hi : i < d) (hj : j < d)
    {x y : ℤ} (hx : σ i = intBits x) (hy : σ j = intBits y)
    (hz : ∀ r, d ≤ r → σ r = [])
    (h₁ : (intBits x).length ≤ L) (h₂ : (intBits y).length ≤ L)
    (h₃ : (intBits (x+x)).length ≤ L) (h₄ : (intBits (2*x+y)).length ≤ L) :
    Runs (updateGap i j d) σ (1000*L+500) (Function.update σ i (intBits (2*x+y))) := by
  have a := arith_call false x x σ i i d hi hi hx hx hz
  simp only [Bool.false_eq_true, ite_false] at a
  let τ := Function.update σ d (intBits (x+x))
  have b := arith_call false (x+x) y τ d j (d+1) (by omega) (by omega)
    (by simp [τ]) (by simp [τ, Function.update_of_ne (show j ≠ d by omega), hy])
    (by intro r hr; simp [τ, Function.update_of_ne (show r ≠ d by omega), hz r (by omega)])
  simp only [Bool.false_eq_true, ite_false, ← two_mul x] at b
  let ρ := Function.update τ (d+1) (intBits (2*x+y))
  let κ := Function.update ρ i []
  have c := clear_runs i ρ
  have e := copy_runs (a := d+1) (b := i) (t := d+2) (by omega) (by omega) (by omega) κ
    (by simp [κ, ρ, τ, Function.update_of_ne (show d+2 ≠ i by omega), hz])
  let μ := Function.update κ i (κ (d+1) ++ κ i)
  have f := clear_runs d μ
  have g := clear_runs (d+1) (Function.update μ d [])
  have eq : Function.update (Function.update μ d []) (d+1) [] =
      Function.update σ i (intBits (2*x+y)) := by
    funext r
    by_cases h : r = i
    · subst r; simp [μ, κ, ρ, Function.update, show i ≠ d by omega, show i ≠ d+1 by omega,
        show d+1 ≠ i by omega]
    by_cases k : r = d
    · subst r; simp [Function.update, h, hz]
    by_cases l : r = d+1
    · subst r; simp [Function.update, h, hz]
    simp [μ, κ, ρ, τ, Function.update, h, k, l]
  rw [← eq]
  refine (a.seq (b.seq (c.seq (e.seq (f.seq g))))).mono ?_
  simp [argLength, μ, κ, ρ, τ, Function.update, hx, show i ≠ d by omega,
    show i ≠ d+1 by omega, show d ≠ i by omega, show d+1 ≠ i by omega, ← two_mul x] at *
  omega

def frame (f : ℕ → ℤ) : Store := fun r =>
  if r = 1 then [true] else if r < 3 then [] else if r < 5 then intBits (offsetVal W r)
  else if r < 5+2*J then intBits (f (r-5)) else []

def advance (J : ℕ) (b : Bool) : ℕ → Cmd
  | 0 => .skip
  | k+1 => advance J b k ;; updateGap (5+k) (offsetReg b k) (5+2*J)

def mixed (q a : ℕ) (b : Bool) (k i : ℕ) : ℤ :=
  if i < k then gap W (q+1) (2*a+b.toNat) i else gap W q a i

theorem advance_runs {q a : ℕ} (ha : a < 2^q) (b : Bool) (k : ℕ) (hk : k ≤ 2*J) :
    Runs (advance J b k) (frame W (gap W q a)) (k*(1000*width W (q+1)+500))
      (frame W (mixed W q a b k)) := by
  induction k with
  | zero =>
    simp only [advance, zero_mul, show mixed W q a b 0 = gap W q a by funext i; simp [mixed]]
    exact Runs.skip
  | succ k ih =>
    let σ := frame W (mixed W q a b k)
    have hj : 3 ≤ offsetReg b k ∧ offsetReg b k < 5 := by unfold offsetReg; split <;> omega
    have hx : σ (5+k) = intBits (gap W q a k) := by
      simp [σ, frame, mixed, show 5+k ≠ 1 by omega, show ¬5+k < 3 by omega, show k < 2*J by omega]
    have hy : σ (offsetReg b k) = intBits (offsetVal W (offsetReg b k)) := by
      simp [σ, frame, show offsetReg b k ≠ 1 by omega, show ¬offsetReg b k < 3 by omega, hj.2]
    have hz (r : ℕ) (hr : 5+2*J ≤ r) : σ r = [] := by
      simp [σ, frame, show r ≠ 1 by omega, show ¬r < 3 by omega, show ¬r < 5 by omega, not_lt.mpr hr]
    have eq : frame W (mixed W q a b (k+1)) =
        Function.update σ (5+k) (intBits (2*gap W q a k + offsetVal W (offsetReg b k))) := by
      funext r
      by_cases e : r = 5+k
      · subst r; simp [frame, mixed, show 5+k ≠ 1 by omega, show ¬5+k < 3 by omega, gap_next, show k < 2*J by omega]
      rw [Function.update_of_ne e]
      by_cases h : r < 5
      · simp [σ, frame, h]
      simp [σ, frame, mixed, show r-5 < k+1 ↔ r-5 < k by omega]
    have hb := gap_bound W ha k
    have ht : total W ≤ 2^q*total W := Nat.le_mul_of_pos_left _ (by positivity)
    have hq : 2^(q+1)*total W = 2*(2^q*total W) := by ring
    rw [advance, Nat.succ_mul k (1000*width W (q+1)+500), eq]
    apply Runs.seq (ih (by omega))
    refine (updateGap_runs σ (i := 5+k) (j := offsetReg b k) (d := 5+2*J) (L := width W (q+1)) (x := gap W q a k) (y := offsetVal W (offsetReg b k)) (by omega) (by omega) hx hy hz ?_ ?_ ?_ ?_)
    · apply within_width; omega
    · apply within_width
      unfold offsetVal
      split <;> omega
    · apply within_width
      exact (Int.natAbs_add_le _ _).trans (by omega)
    · rw [← gap_next]
      apply within_width
      have := gap_bound W (q := q+1) (a := 2*a+b.toNat)
        (by rw [pow_succ]; have := Bool.toNat_le b; omega) k
      omega

theorem advance_all {q a : ℕ} (ha : a < 2^q) (b : Bool) :
    Runs (advance J b (2*J)) (frame W (gap W q a)) (2*J*(1000*width W (q+1)+500))
      (frame W (gap W (q+1) (2*a+b.toNat))) := by
  have eq : frame W (mixed W q a b (2*J)) = frame W (gap W (q+1) (2*a+b.toNat)) := by
    funext r
    by_cases h : r < 5
    · simp [frame, h]
    by_cases l : r < 5+2*J
    · simp [frame, mixed, show r-5 < 2*J by omega]
    simp [frame, l]
  rw [← eq]
  exact advance_runs W ha b _ le_rfl


def emit : List Bool → Cmd
  | [] => .skip
  | b::bs => emit bs ;; .push 0 b

theorem emit_runs (bs : List Bool) (σ : Store) :
    Runs (emit bs) σ bs.length (Function.update σ 0 (bs ++ σ 0)) := by
  induction bs with
  | nil => simpa [emit] using (Runs.skip (σ := σ))
  | cons b bs ih =>
    simpa [emit] using ih.seq (Runs.push (r := 0) (a := b))

def checkSign (i : ℕ) (yes no : Cmd) := Cmd.branch i .skip no yes

theorem sign_runs {i : ℕ} {σ τ : Store} {yes no : Cmd} {x : ℤ} {n : ℕ}
    (hx : σ i = intBits x) (h : Runs (if x < 0 then yes else no) σ n τ) :
    Runs (checkSign i yes no) σ (n+1) τ := by
  apply Runs.branch
  rw [hx]
  by_cases e : x < 0 <;> simpa [intBits, select, e] using h

variable (E : Code (Fin J))

def scan : List (Fin J) → Cmd
  | [] => .skip
  | j::js =>
    let rest := scan js
    checkSign (5+2*j.val) (checkSign (5+(2*j.val+1)) (.pop 1 ;; emit (E.enc j)) rest) rest

def scanCost (js : List (Fin J)) := (js.map fun j => (E.enc j).length + 3).sum

def finish (σ : Store) : Option (Fin J) → Store
  | none => σ
  | some j => Function.update (Function.update σ 1 []) 0 (E.enc j)

theorem frame_gap (f : ℕ → ℤ) (k : ℕ) (h : k < 2*J) :
    frame W f (5+k) = intBits (f k) := by
  simp [frame, h, show 5+k ≠ 1 by omega, show ¬5+k < 3 by omega]

theorem scan_runs (q a : ℕ) (js : List (Fin J)) :
    Runs (scan E js) (frame W (gap W q a)) (scanCost E js)
      (finish E (frame W (gap W q a)) (js.find? (fits W q a))) := by
  induction js with
  | nil => exact Runs.skip
  | cons j js ih =>
    let σ := frame W (gap W q a)
    have done : Runs (.pop 1 ;; emit (E.enc j)) σ (1+(E.enc j).length) (finish E σ (some j)) := by
      have h := (Runs.pop (r := 1) (σ := σ)).seq (emit_runs (E.enc j) _)
      simpa [finish, σ, frame] using h
    have l := frame_gap W (gap W q a) (2*j.val) (by omega)
    have r := frame_gap W (gap W q a) (2*j.val+1) (by omega)
    have find : (j::js).find? (fits W q a) = (if fits W q a j = true then some j else js.find? (fits W q a)) := by
      rw [List.find?_cons]; cases fits W q a j <;> rfl
    rw [scan, find, show scanCost E (j::js) = (E.enc j).length + 3 + scanCost E js by
      simp [scanCost]]
    simp only [gap_fits]
    by_cases hl : gap W q a (2*j.val) < 0
    · by_cases hr : gap W q a (2*j.val+1) < 0
      · rw [ite_eq_left ⟨hl, hr⟩]
        refine (sign_runs (yes := checkSign _ _ _) (no := scan E js) (n := 1+(E.enc j).length+1)
          l ?_).mono (by omega)
        rw [ite_eq_left hl]
        apply sign_runs r
        rw [ite_eq_left hr]
        exact done
      · rw [ite_eq_right (by simp [hr])]
        refine (sign_runs (yes := checkSign _ _ _) (no := scan E js) (n := scanCost E js+1)
          l ?_).mono (by omega)
        rw [ite_eq_left hl]
        apply sign_runs r
        rw [ite_eq_right hr]
        exact ih
    · rw [ite_eq_right (by simp [hl])]
      refine (sign_runs (yes := checkSign _ _ _) (no := scan E js) (n := scanCost E js)
        l ?_).mono (by omega)
      rw [ite_eq_right hl]
      exact ih

def pending (σ : Store) (b : Bool) := Function.update σ 2 [b]

def inputState : ℕ → ℕ → Store
  | 0, a => frame W (gap W 0 a)
  | q+1, a => pending (frame W (gap W q (a/2))) (decide (a%2 = 1))

theorem input_next (q a : ℕ) (b : Bool) :
    inputState W (q+1) (2*a+b.toNat) = pending (frame W (gap W q a)) b := by
  have hb := Bool.toNat_le b
  rw [inputState, show (2*a+b.toNat)/2 = a by omega, show (2*a+b.toNat)%2 = b.toNat by omega]
  cases b <;> rfl

def prepareRound (J : ℕ) : Cmd :=
  .branch 2 .skip (.pop 2 ;; advance J false (2*J)) (.pop 2 ;; advance J true (2*J))

def prepCost (q : ℕ) := 2*J*(1000*width W q+500)+2

theorem prepare_runs {q a : ℕ} (ha : a < 2^q) :
    Runs (prepareRound J) (inputState W q a) (prepCost W q) (frame W (gap W q a)) := by
  cases q with
  | zero =>
    refine (Runs.branch (T := 0) ?_).mono (by unfold prepCost; omega)
    exact Runs.skip
  | succ q =>
    let b := decide (a%2 = 1)
    have hb : a = 2*(a/2)+b.toNat := by
      unfold b
      by_cases h : a%2 = 1 <;> simp [h] <;> omega
    have aux (x : ℕ) (h : x < 2^q) (bit : Bool) :
        Runs (prepareRound J) (inputState W (q+1) (2*x+bit.toNat)) (prepCost W (q+1))
          (frame W (gap W (q+1) (2*x+bit.toNat))) := by
      rw [input_next]
      let σ := frame W (gap W q x)
      have e : Function.update (pending σ bit) 2 ((pending σ bit 2).tail) = σ := by
        funext r
        by_cases hr : r = 2 <;> simp [pending, Function.update, hr, σ, frame]
      have popBit : Runs (.pop 2) (pending σ bit) 1 σ := by simpa only [e] using (Runs.pop (σ := pending σ bit) (r := 2))
      have hr := popBit.seq (advance_all W h bit)
      rw [prepCost, show 2*J*(1000*width W (q+1)+500)+2 = 1+(2*J*(1000*width W (q+1)+500))+1 by omega]
      apply Runs.branch
      cases bit <;> simpa [pending, select, σ] using hr
    have h : a/2 < 2^q := by rw [pow_succ] at ha; omega
    simpa only [← hb] using aux (a/2) h b

def labelTest : Cmd := prepareRound J ;; scan E (List.finRange J)

def testCost (q : ℕ) := prepCost W q + scanCost E (List.finRange J)

theorem labelTest_runs {q a : ℕ} (ha : a < 2^q) :
    Runs (labelTest E) (inputState W q a) (testCost W E q)
      (finish E (frame W (gap W q a)) (pick W q a)) :=
  (prepare_runs W ha).seq (scan_runs W E q a _)

theorem labelTest_spec : TestSpec W (labelTest E) (testCost W E) (inputState W) E.enc where
  active q a _ := by cases q <;> simp [inputState, pending, frame]
  miss q a ha h := by
    have r := labelTest_runs W E ha
    rw [h, finish] at r
    refine ⟨_, r, by simp [frame], fun b => ?_⟩
    rw [input_next]
    rfl
  hit q a j ha h := by
    have r := labelTest_runs W E ha
    rw [h, finish] at r
    exact ⟨_, r, by simp, by simp⟩

open scoped ENNReal

def factor := loopCost (testCost W E) 0

theorem label_time (hS : 0 < total W) :
    (Cmd.toRun (selector (labelTest E)) (inputState W 0 0) E).weight
      (fun _ t => (t.steps : ℝ≥0∞)) ≤ (factor W E : ℝ≥0∞) * timeConst J 1 := by
  apply selector_time hS (labelTest_spec W E)
  intro q
  rw [pow_one]
  norm_cast
  unfold factor loopCost testCost prepCost width
  nlinarith [Nat.zero_le (q * J * len W), Nat.zero_le (q * J),
    Nat.zero_le (q * scanCost E (List.finRange J))]
end EntropyFiber.Choice
